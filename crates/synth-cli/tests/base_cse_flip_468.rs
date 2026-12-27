//! #468 base-CSE / const-address-fold — DEFAULT-ON flip gates (#242, the
//! SYNTH_SPILL_REALLOC-flip template).
//!
//! The lever: `optimizer_bridge::plan_base_cse` hoists the linear-memory base
//! into realloc-immune R11 once at entry and folds each single-use
//! const-address access to `[R11, #imm]`, dropping the per-access
//! `movw/movt` base re-materialization AND the dead address materialization.
//! It only activates on the narrow provably-profitable shape (every opcode
//! enumerated, ≥2 foldable accesses inside the imm12 window — anything else
//! declines the whole function), so on the 72-fixture corpus it fires on
//! exactly two fixtures and grows none.
//!
//! Execution differentials were re-run green on the new DEFAULT bytes BEFORE
//! these goldens were pinned (base_cse, volatile_segment_543, const_cse,
//! flight_seam, frame_slot_dce, spill_rung_581, control_step — see the flip
//! PR). What THIS file locks:
//!
//!   1. DEFAULT GOLDEN: the shipped default emits the folded `.text` on the
//!      two firing fixtures (pinned sha256 + length).
//!   2. ESCAPE HATCH: `SYNTH_BASE_CSE=0` restores the PRE-flip bytes
//!      byte-for-byte — the rollback proof and a tripwire against the planner
//!      leaking into the opt-out path. NOTE: pre-flip the gate was
//!      `is_ok()` (ANY value enabled it, including "0"); post-flip "0" is the
//!      documented opt-out, so these pre-flip goldens are the UNSET-env bytes
//!      of the pre-flip tree (captured on the parent commit).
//!   3. NO-GROW: across the measured corpus, no function grows
//!      default-vs-opt-out; the firing fixtures shrink (non-vacuity).
//!
//! The frozen `--relocatable` anchors (`frozen_codegen_bytes.rs`) are
//! untouched by construction: base-CSE lives only in the optimized path's
//! `ir_to_arm`. Semantic equivalence is `base_cse_differential.py` /
//! `volatile_segment_543_differential.py` (unicorn vs wasmtime).

use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};
use sha2::{Digest, Sha256};

// #977 RQ-59-FRESHNESS: nothing here parses an artifact until the artifact is
// proven to be THIS invocation's output — see `artifact_guard`. A stale read
// in a flip gate does not fail, it re-confirms last run's golden as this
// run's evidence.
mod artifact_guard;

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

fn fixture(rel: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

/// Compile `rel` on the optimized ARM path. `default_on` = the shipped
/// default (env vars removed so a stray opt-out in the test environment can't
/// skew the gate); `false` = the `SYNTH_BASE_CSE=0` opt-out (pre-flip bytes).
///
/// COMPOSITION NOTE (#242): const-CSE is default-ON since its own flip, so
/// rolling back to the pre-BASE-CSE-flip bytes now also requires
/// `SYNTH_CONST_CSE=0` on the opt-out arm (const-CSE would otherwise rewrite
/// the verbatim per-access materializations these goldens pin). The DEFAULT
/// arm leaves both env vars untouched — verified at const-CSE-flip time that
/// the default goldens below are byte-identical under const-CSE (its
/// size-guarded passes find nothing left on the folded shape), so this gate
/// keeps pinning the TRUE shipped default.
fn compile(rel: &str, tag: &str, default_on: bool) -> Vec<u8> {
    // #977: unique per call + remove-first + status/exists/non-empty guards —
    // a stale ELF at a fixed /tmp path must never be parsed as this run's.
    let out = artifact_guard::unique_artifact(tag, "elf");
    let mut cmd = Command::new(synth());
    if default_on {
        cmd.env_remove("SYNTH_CONST_CSE");
        cmd.env_remove("SYNTH_BASE_CSE");
    } else {
        cmd.env("SYNTH_CONST_CSE", "0");
        cmd.env("SYNTH_BASE_CSE", "0");
    }
    cmd.args([
        "compile",
        "--optimize",
        fixture(rel).to_str().unwrap(),
        "-o",
        out.to_str().unwrap(),
        "-b",
        "arm",
        "--target",
        "cortex-m4",
        "--all-exports",
    ]);
    artifact_guard::compile_bytes_or_panic(
        &mut cmd,
        &out,
        &format!("{rel} (default_on={default_on})"),
    )
}

fn text_bytes(elf: &[u8]) -> Vec<u8> {
    let obj = object::File::parse(elf).expect("parse ELF");
    obj.section_by_name(".text")
        .expect(".text present")
        .data()
        .expect("read .text")
        .to_vec()
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Every function symbol → its `.text` byte size.
fn func_sizes(elf: &[u8]) -> HashMap<String, usize> {
    let obj = object::File::parse(elf).expect("parse ELF");
    let mut out = HashMap::new();
    for sym in obj.symbols() {
        if sym.kind() == SymbolKind::Text
            && sym.size() > 0
            && let Ok(name) = sym.name()
        {
            out.insert(name.to_string(), sym.size() as usize);
        }
    }
    out
}

/// (fixture, DEFAULT golden sha256, len, PRE-flip/opt-out golden sha256, len)
/// — the two corpus fixtures the planner fires on. Default goldens pinned
/// AFTER the execution differentials passed on the new default bytes;
/// opt-out goldens captured from the parent (pre-flip) commit's default.
///
/// CORRECTNESS RE-PIN (#499): the redundant_base_materialization opt-out
/// golden originally pinned MISCOMPILED bytes — the flag-off spill frame
/// (`sub sp,#24`) was never deallocated before `pop {…,pc}` (PC read from a
/// spill slot; base_cse_differential.py tolerated it as "known #499"). The
/// fix adds the `add sp,#24` teardown (+4 B) and, with a balanced epilogue,
/// frame-slot DCE now removes the dead spill stores the mis-paired `pop`
/// previously appeared to read (−20 B): 342 → 326 B. New opt-out bytes
/// execution-validated (spill_frame_499_differential.py +
/// base_cse_differential.py, unicorn vs wasmtime) before re-pinning.
///
/// RE-PIN (#791): `Opcode::Const` now records its dest as `last_result_vreg`
/// like every other value-producing arm (a const-only body previously never
/// moved its result to R0 — the export returned caller residue from r4).
/// Both fixtures here are single VOID functions whose final IR values are
/// stored consts, so the epilogue now appends one spurious-but-harmless
/// `mov r0, rX` (+2 B on BOTH arms) — the behavior void functions ending in
/// any OTHER producer (Add, Select, ...) always had. Full scripts/repro
/// differential sweep re-run green on the new bytes (incl.
/// base_cse_differential.py + volatile_segment_543_differential.py, unicorn
/// vs wasmtime) before re-pinning.
///
/// RE-PIN (#1203, RQ-65-PARITY): the self-contained startup now seeds R11
/// with the function-visible linear-memory base (0x2000_0100) instead of
/// the raw SRAM start — a mixed optimized/direct image addressed wasm byte N
/// at two SRAM addresses 0x100 apart. `.text` here INCLUDES the startup
/// blob, so all four hashes move by exactly ONE byte each (the `MOVW R11`
/// immediate at Reset_Handler+11); every function body and every length is
/// unchanged, proved over all 183 scripts/repro/*.wat by the parity lane's
/// base-vs-branch byte comparison (156 self-contained images: startup-only,
/// 1 byte; 132 relocatable images: identical). The base-CSE flip/rollback
/// claim this gate pins is untouched by that byte.
/// RQ-67-CALLEESAVE (#1204, v0.67) — ALL FOUR goldens re-recorded. The
/// optimized path writes R9/R10/R11 (base-CSE's R11 hoist, the i64 pair table,
/// synthetic local 255) and `ensure_callee_saved_prologue` saved only R4-R8, so
/// a callee-saved register was destroyed across the AAPCS boundary. The
/// prologue now saves any reserved register the body DEFINES, which changes the
/// prologue/epilogue register lists on both of these modules.
///
/// BOTH legs moved, which is expected rather than surprising: the ON leg writes
/// R11 through the base-CSE hoist, and the OFF leg still reaches R9/R10/R11
/// through the i64 pair table, so disabling base-CSE does not remove the
/// clobber. The flip/rollback claim this gate exists to pin is unaffected —
/// what moved is the prologue, identically in kind on both legs.
///
///   redundant_base_materialization  ON 226 -> 226   OFF 328 -> 328
///   volatile_segment_543            ON 196 -> 200   OFF 258 -> 258
///
/// THREE OF FOUR ARE SAME-LENGTH: the 32-bit STMDB/LDMIA form was already in
/// use, so only the register-list bits changed. `volatile_segment_543`'s ON leg
/// grows 4 bytes because its 16-bit `push {r4-r7,lr}` cannot encode a high
/// register and becomes the 32-bit form. That is the real cost of the fix on a
/// function that was silently wrong before.
///
/// THE NEW BYTES ARE PROVEN, NOT ASSUMED. Both modules are EXECUTED by
/// `self_contained_boot_sweep_1189_differential.py` on both legs (`self` and
/// `self-noopt`, 12 vectors each), booted through their own shipped
/// `Reset_Handler` on zeroed RAM and compared against wasmtime; that oracle
/// passes on this tree. Re-recording a golden without an execution oracle
/// behind it is what this repo refuses.
///
/// RQ-93-CLEARRAM: all four re-recorded, each 32 bytes longer. The start code
/// now clears linear memory; every function's bytes are the same as before.
/// The boot sweep named above fills RAM with a pattern since then and passes.
const GOLDENS: [(&str, &str, usize, &str, usize); 2] = [
    (
        "scripts/repro/redundant_base_materialization.wat",
        "7ab824c85c02154e32721c08a0f9e64c6ea0f0c1cc67c8297cd367d7e0f888a0",
        258,
        "3b50eaf5fd9007b96242fc0d14901da5dd6ca06ccc4283b2384530b2c953f9c5",
        360,
    ),
    (
        "scripts/repro/volatile_segment_543.wat",
        "8afb0445c7a7483bc2dea26365b6f681a8e779d096155f4584876f2d7ca7cdf2",
        232,
        "6f794cdd47828ee07b3ce4d5a4c530152b40907170557e463465828e8a49b153",
        290,
    ),
];

/// GATES 1+2 — the shipped default emits the folded bytes; `SYNTH_BASE_CSE=0`
/// restores the pre-flip bytes byte-for-byte (rollback proof).
#[test]
fn base_cse_escape_hatch_restores_old_bytes_468() {
    for &(rel, on_sha, on_len, off_sha, off_len) in &GOLDENS {
        let tag = Path::new(rel).file_stem().unwrap().to_str().unwrap();
        let on = text_bytes(&compile(rel, &format!("bcse468_{tag}_on"), true));
        assert_eq!(
            (on.len(), sha256_hex(&on).as_str()),
            (on_len, on_sha),
            "{rel}: shipped DEFAULT .text drifted from the flip golden"
        );
        let off = text_bytes(&compile(rel, &format!("bcse468_{tag}_off"), false));
        assert_eq!(
            (off.len(), sha256_hex(&off).as_str()),
            (off_len, off_sha),
            "{rel}: SYNTH_BASE_CSE=0 must restore the pre-flip bytes (rollback broken)"
        );
    }
}

/// GATE 3 — NO-GROW + non-vacuity: across the measured corpus no function
/// grows default-vs-opt-out, and the two firing fixtures genuinely shrink
/// (redundant_base_materialization −118 B, volatile_segment_543 −62 B at
/// flip time). Since the #242 const-CSE flip the opt-out arm disables BOTH
/// levers (see `compile`), so this is a combined-default no-grow claim;
/// flat_flight / flight_seam / const_cse decline for the base-CSE planner
/// (control flow / non-const addresses) but may shrink under const-CSE —
/// per-lever equality is pinned in each lever's own gate file.
#[test]
fn base_cse_no_grow_corpus_468() {
    let corpus = [
        "scripts/repro/redundant_base_materialization.wat",
        "scripts/repro/volatile_segment_543.wat",
        "scripts/repro/base_cse_branch.wat",
        "scripts/repro/const_cse.wat",
        "scripts/repro/flight_seam.wat",
        "scripts/repro/flat_flight/flat_flight.loom.wasm",
    ];
    let mut fired = 0usize;
    for rel in corpus {
        let tag = format!(
            "ng_{}",
            Path::new(rel).file_stem().unwrap().to_str().unwrap()
        );
        let off = func_sizes(&compile(rel, &format!("bcse468_{tag}_off"), false));
        let on = func_sizes(&compile(rel, &format!("bcse468_{tag}_on"), true));
        for (name, &o) in &off {
            let n = *on.get(name).unwrap_or(&o);
            assert!(
                n <= o,
                "no function may grow under default base-CSE: {name} opt-out={o}B default={n}B ({rel})"
            );
            if n < o {
                fired += 1;
            }
        }
    }
    assert!(
        fired >= 2,
        "non-vacuity: base-CSE must shrink at least the two firing fixtures, saw {fired} shrinking function(s)"
    );
}

/// #977 RQ-59-FRESHNESS — the SILENT-direction demonstration for the flip-gate
/// batch (base_cse_flip_468, const_cse_reduction_242, flag_flip_wave_242,
/// spill_realloc_242, rv32_*_flip_472, volatile_segment_*_543,
/// vcr_ver_001_gate_242 — all now compile through `artifact_guard`).
///
/// The counterfactual, proven not asserted: plant a VALID ELF (minted by this
/// file's own compile shape) at the output path, show it parses and carries a
/// `.text` — i.e. the pre-conversion `fs::read` + `File::parse` shape WOULD
/// have passed a flip gate on last run's bytes — then fail the compile at that
/// same path and require the guard to refuse AND to leave nothing behind. A
/// stale read in a flip gate is worse than a crash: `off == on` re-confirms
/// the previous run's golden as this run's rollback evidence.
#[test]
fn freshness_guard_refuses_stale_flip_artifact_977() {
    // 1. Mint a genuine ELF with this batch's own compile shape.
    let good = compile(
        "scripts/repro/redundant_base_materialization.wat",
        "bcse468_fresh_demo",
        true,
    );

    // 2. Plant it, and prove the OLD shape would have passed on it.
    let planted_at = artifact_guard::unique_artifact("bcse468_stale_planted", "elf");
    std::fs::write(&planted_at, &good).expect("plant the stale artifact");
    let stale_bytes = std::fs::read(&planted_at).expect("read planted");
    let obj = object::File::parse(&*stale_bytes).expect("planted artifact is a valid ELF");
    assert!(
        obj.section_by_name(".text").is_some(),
        "the planted artifact must carry .text — substantial enough to fool an unguarded flip gate"
    );

    // 3. A FAILING compile aimed at that exact path (nonexistent input).
    let mut cmd = Command::new(synth());
    cmd.args([
        "compile",
        "--optimize",
        fixture("scripts/repro/does_not_exist_977.wat")
            .to_str()
            .unwrap(),
        "-o",
        planted_at.to_str().unwrap(),
        "-b",
        "arm",
        "--target",
        "cortex-m4",
        "--all-exports",
    ]);
    let err = artifact_guard::compile_artifact(&mut cmd, &planted_at)
        .expect_err("REFUSAL REQUIRED: a failed compile must not return last run's bytes");

    // 4. The refusal names the compile, not the parser — and nothing is left.
    assert!(
        err.contains("synth compile FAILED"),
        "the refusal must name the compile failure, got: {err}"
    );
    assert!(
        !err.contains("file magic"),
        "and must not surface as a parse error, got: {err}"
    );
    assert!(
        !planted_at.exists(),
        "the stale artifact must be GONE — left in place, a later reader picks it up"
    );
}
