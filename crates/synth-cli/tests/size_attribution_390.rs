//! #390 / VCR-PERF-001 — tracked size oracle for the gust hot path.
//!
//! gale measured synth v0.11.50 lowering the gust mini-RTOS scheduler hot path
//! at ~3.9x the code size of native rustc/LLVM (gust_poll 816 B vs 208 B;
//! gust_mix 44 B vs 12 B). The gap is almost entirely synth-side lowering. The
//! companion harness `scripts/repro/size_attribution_390.py` attributes synth's
//! OWN measured `.text` into named causal buckets (spill/reload, addressing-mode
//! folding misses, redundant const, prologue/shadow-stack, guard/bool, copy) —
//! the map the perf lanes (VCR-RA-001 et al.) follow. The attribution report is
//! `artifacts/size_attribution_390.md`.
//!
//! This test is the *gate*: it pins the exact per-function `.text` size of the
//! gust fixture on the DEFAULT (optimized) path — the path #390's numbers
//! describe. A size regression reddens CI; a size WIN reddens it too and forces
//! a deliberate pin update (the pin going DOWN is the visible evidence a perf
//! lane landed). The fuzzy bucket attribution deliberately does NOT enter this
//! gate — instruction->cause is a judgement call owned by the report, exact
//! bytes are the machine-checkable fact.
//!
//! Method: per-function size = delta between sorted `.text` symbol addresses
//! (next symbol / section end) — the same symtab the frozen-fixture
//! differentials read; `st_size` is not relied upon. Identical to the helper in
//! `shift_mask_elide_686.rs`.

use std::collections::BTreeMap;
use std::process::Command;

use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};

// #977 RQ-59-FRESHNESS: nothing here parses an artifact until the artifact is
// proven to be THIS invocation's output — see `artifact_guard`.
mod artifact_guard;

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

fn fixture() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("scripts/repro/gust_kernel.wasm")
}

/// Compile gust_kernel on the DEFAULT optimized path (no `--relocatable`) and
/// return per-function `.text` sizes by symbol name (sorted-address deltas).
fn per_function_sizes() -> BTreeMap<String, u64> {
    // #977: unique per call + remove-first + status/exists/non-empty guards —
    // a stale ELF at a fixed /tmp path must never be parsed as this run's.
    let elf = artifact_guard::unique_artifact("size_attribution_390_gate", "o");
    let mut cmd = Command::new(synth());
    cmd.args([
        "compile",
        "--optimize",
        fixture().to_str().unwrap(),
        "-o",
        elf.to_str().unwrap(),
        "-b",
        "arm",
        "--target",
        "cortex-m4",
        "--all-exports",
    ]);
    let bytes = artifact_guard::compile_bytes_or_panic(&mut cmd, &elf, "gust_kernel.wasm");
    let obj = object::File::parse(&*bytes).expect("parse elf");
    let text = obj.section_by_name(".text").expect(".text");
    let end = text.address() + text.size();

    let mut starts: Vec<(u64, String)> = obj
        .symbols()
        .filter(|s| {
            // #1831: AAELF mapping symbols (`$t`/`$a`/`$d`) mark code/data runs, not
            // functions; a function's extent still runs to the next FUNCTION symbol.
            !s.name().unwrap_or("").is_empty()
                && !s.name().unwrap_or("").starts_with('$')
                && matches!(
                    s.kind(),
                    SymbolKind::Text | SymbolKind::Label | SymbolKind::Unknown
                )
                && s.address() >= text.address()
                && s.address() < end
        })
        .map(|s| (s.address(), s.name().unwrap().to_string()))
        .collect();
    starts.sort();
    starts.dedup_by(|a, b| a.0 == b.0); // aliases (func_N + export name) — keep one

    let mut sizes = BTreeMap::new();
    for (i, (addr, name)) in starts.iter().enumerate() {
        let next = starts.get(i + 1).map(|(a, _)| *a).unwrap_or(end);
        sizes.insert(name.clone(), next - addr);
    }
    sizes
}

/// Locked per-function `.text` sizes (bytes), default optimized path, synth
/// v0.39.1. Numbers are MEASURED (see `artifacts/size_attribution_390.md`).
/// gust_poll/gust_mix are gale's #390 benchmark functions; func_0 is the kiln
/// `transition` body, func_1 the internal `mix`. To repin after a deliberate
/// size change, run the test and copy the printed REPIN block.
///
/// REPINNED (#390 spill-reduction, v0.42 lane): gust_poll 740 → 724 (−16 B by
/// this oracle's symbol-delta method; machine code is 722 + 2 B alignment
/// pad, −18) — `forward_stack_reloads` upgraded to a
/// conditional-branch-transparent holder-lattice walk (19 reloads forwarded /
/// deleted across gust_poll's br_if compare→branch ladders). Correctness
/// evidence on the new bytes BEFORE this repin: the full
/// scripts/repro/*_differential.py sweep incl. the new
/// gust_spill_fwd_390_differential.py (gust_poll state+return vs wasmtime in
/// default + both lever opt-outs).
///
/// REPINNED (#390 spill-reduction, v0.44 Lane D): gust_poll 724 → 716 (−8 B by
/// this oracle's symbol-delta method; machine code 722 → 716, −6, one redundant
/// `str.w r0,[sp,#40]` + 2 B realignment) — `forward_stack_reloads` extended
/// with REDUNDANT-STORE elimination: a `str rd,[sp,#N]` whose slot `#N` the
/// holder lattice PROVES already holds `rd`'s value (a caller-save re-spilled
/// unchanged between two calls) writes bytes the slot already has and is
/// deleted. Same `#606` frozen-span guard as reload-deletion (a deletion inside
/// a resolved branch→target span would shift the pre-resolved displacement); on
/// deletion the holder set is left UNCHANGED (the slot content is unaltered, so
/// every co-holder stays valid). Correctness evidence on the new bytes BEFORE
/// this repin: full scripts/repro/*_differential.py sweep (90 PASS; the 6
/// failures — 5 fact_spec require `--features verify`, 1 u64_unpack_riscv a
/// pre-existing RISC-V unicorn harness issue — fail IDENTICALLY on the pristine
/// origin/main binary), incl. gust_spill_fwd_390_differential.py (gust_poll
/// return + post-call state struct vs wasmtime in default + both lever
/// opt-outs). Only gust_poll's bytes changed; func_0/func_1/gust_mix identical.
// RE-PINNED for the #846 SYNTH_SHIFT_MASK_ELIDE default-on flip (v0.50.0): the
// scheduler's pin/shift bit-arithmetic drops the redundant #682 mod-32 re-mask,
// shrinking gust_poll 716→692 (−24), func_0 408→380 (−28), func_1 76→60 (−16);
// gust_mix (no register shifts) is unchanged. Execution UNCHANGED — re-pinned
// only after gust_spill_fwd_390_differential.py PASSED on the new default-on
// bytes (gust_poll return + post-call state struct vs wasmtime).
// RE-PINNED for the #872 range-realloc cross-barrier soundness fix (v0.53):
// gust_poll 692→696 (+4). This is a SOUNDNESS COST, deliberately paid. The pass
// no longer treats a segment live-in as dead at its last IN-SEGMENT use, so a
// register holding a value post-segment code may still read is no longer a
// recolouring target. gust_poll carries the exact #869 shape the issue reported:
//     base:  movw r3, #0     mvns r5, r3     <- writes pass-through r3
//     now:   movw r5, #0     mvns r5, r5     <- r3's exit value preserved
// The +4 is the knock-on colouring change in the udiv/mls block downstream (one
// const materialization the tighter colouring leaves un-DCE'd, `lsl.w`→`lsls`
// recovering 2 B of it). func_0/func_1/gust_mix are byte-IDENTICAL.
// Execution UNCHANGED — re-pinned only after gust_spill_fwd_390_differential.py
// PASSED on the new bytes (gust_poll return + post-call state struct vs
// wasmtime, in default and both lever opt-outs), alongside the full
// trap-semantics oracle set and the #494 bounds differential.
// RE-PINNED for the #990 zero-init domination fix (RQ-59-ZEROINIT, v0.59):
// gust_poll 696→700 (+4). A SOUNDNESS COST, deliberately paid: the shared
// `read_before_write_locals` classifier no longer lets a conditionally-skipped
// `local.set` (one arm of a br_if/if) suppress the #457 zero-init — gust_poll
// carries one such local, whose frame slot now gets the wasm-mandated entry
// zero. Measured by capstone diff of the old/new gust_poll: the ONLY content
// change is `movs r2,#0; str.w r2,[sp,#0x24]` in the prologue (223→225
// insns); every other diff line is branch-target renumbering from the 6-byte
// shift (net +4 after one branch narrows). func_0/func_1/gust_mix are
// byte-IDENTICAL. Execution UNCHANGED — re-pinned only after
// gust_spill_fwd_390_differential.py PASSED on the new bytes (gust_poll
// return + post-call state struct vs wasmtime, in default and both lever
// opt-outs) and the #990 leak oracle went 22/34 -> 34/34 on each backend
// (brif_local_zeroinit_990_{arm,riscv}_differential.py).
// RE-PINNED for the void-call phantom-push fix (RQ-66-BOTHWRONG, #1210):
// gust_poll 700→684 (−16), a real win, not a cost. `gust_poll` calls
// `TaskTable::transition` (type 0: 5 i32 params, NO result — a genuinely
// void callee) and, before this fix, `call`'s ARM lowering unconditionally
// pushed a phantom operand-stack result for every callee regardless of its
// actual WASM arity, corrupting the surrounding preserve/restore traffic
// around that call site. Fixed: the callee's declared result count
// (`CompileConfig::func_result_counts`, already computed, previously never
// reaching the ARM selector) now gates whether `call` pushes anything at
// all. func_0/func_1/gust_mix are byte-IDENTICAL — the win is local to the
// one void call site. Execution UNCHANGED — re-pinned only after
// gust_spill_fwd_390_differential.py PASSED on the new bytes (default +
// both lever opt-outs) and the #990 leak oracle held 34/34 on ARM
// (brif_local_zeroinit_990_arm_differential.py).
const LOCKED: &[(&str, u64)] = &[
    ("gust_poll", 684),
    ("gust_mix", 32),
    ("func_0", 380),
    ("func_1", 60),
];

#[test]
fn gust_hot_path_text_size_is_pinned_390() {
    let sizes = per_function_sizes();

    // Print an easy-to-copy repin block for whoever lands a size change.
    let mut repin = String::from("\nREPIN (per-function .text bytes):\n");
    for (name, _) in LOCKED {
        let got = sizes.get(*name).copied().unwrap_or(0);
        repin.push_str(&format!("    (\"{name}\", {got}),\n"));
    }
    println!("{repin}");

    let mut mismatches = Vec::new();
    for (name, locked) in LOCKED {
        let got = sizes
            .get(*name)
            .copied()
            .unwrap_or_else(|| panic!("function {name} not found in .text (renamed/dropped?)"));
        if got != *locked {
            mismatches.push(format!(
                "  {name}: {got} B (locked {locked} B, delta {:+})",
                got as i64 - *locked as i64
            ));
        }
    }
    assert!(
        mismatches.is_empty(),
        "gust hot-path .text size changed — this is the #390 size gate.\n{}\n\
         If a perf lane INTENTIONALLY shrank these (a win!), or a change grew them, \
         update LOCKED (copy the REPIN block above) and regenerate the attribution \
         report:\n    SYNTH=$CARGO_TARGET_DIR/debug/synth \
         python3 scripts/repro/size_attribution_390.py --report",
        mismatches.join("\n")
    );
}
