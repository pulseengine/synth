//! VCR-MEM-004 / #901 follow-up — `--proven-safe` keys `(func, pc)` in the
//! RAW wasmparser operator index space, and a `nop` must not skew it.
//!
//! The decoder drops `nop` (it is the one intentionally-ignored operator), so
//! the decoded `FunctionOps::ops` stream is one shorter than the body's raw
//! operator sequence for every `nop` before a site. Before this fix the
//! ingest indexed `ops[pc]` directly: a producer (scry, loom) using the
//! documented raw index for an access after a `nop` had the NEXT decoded
//! operator validated instead — and when that was an access of the same
//! width, ITS guard was stripped while the proven access kept its own. The
//! width check cannot catch it.
//!
//! The fixture is a load-of-a-load, so the op after the first load IS a
//! same-width load:
//!
//! ```text
//!   raw pc   decoded   op
//!   0        -         nop          (dropped by the decoder)
//!   1        0         local.get 0
//!   2        1         i32.load     A  (offset 0)
//!   3        2         i32.load     B  (offset 4)
//!   4        3         end
//! ```
//!
//! The byte oracle is the SAME function without the `nop` (which lowers to
//! nothing): there, decoded == raw - 1, so eliding A there by its own pc is
//! the ground truth the `nop` build is compared against, byte for byte.

use object::{Object, ObjectSection, ObjectSymbol};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};
use synth_core::proven_safe::hex_sha256;

mod artifact_guard;

fn wat(with_nop: bool) -> Vec<u8> {
    let nop = if with_nop { "nop" } else { "" };
    let src = format!(
        r#"(module
  (memory 1)
  (func (export "probe") (param i32) (result i32)
    {nop}
    local.get 0
    i32.load offset=0
    i32.load offset=4))"#
    );
    wat::parse_str(src).expect("fixture wat must parse")
}

fn doc(hash: &str, sites: &[u32]) -> String {
    let entries: Vec<String> = sites
        .iter()
        .map(|pc| format!(r#"{{"func":0,"pc":{pc},"op":"i32.load","width":4}}"#))
        .collect();
    format!(
        r#"{{ "schema": "scry/safe-accesses/v1", "scry_version": "3.2.4",
              "module_sha256": "{hash}", "memory_min_bytes": 65536,
              "proven_safe": [{}] }}"#,
        entries.join(",")
    )
}

struct Compiled {
    probe: Vec<u8>,
    stderr: String,
    attestation: Option<serde_json::Value>,
}

impl Compiled {
    /// Guards standing, counted by the instruction each one opens with on
    /// this (self-contained, no R10 floor) build since RQ-92-GUARDSHAPE:
    /// `ADDS.W ip, rN, #k` (`F110|rN`, `0Cxx` with the imm3 bits) or, for a
    /// materialized `k`, `ADDS.W ip, rN, ip` (`EB10|rN`, `0C0C`). A `UDF #0`
    /// count is no longer a guard count: the trap is shared, not per guard.
    fn guard_count(&self) -> usize {
        let hw: Vec<u16> = self
            .probe
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&c| u16::from_le_bytes(c))
            .collect();
        hw.windows(2)
            .filter(|w| {
                (w[0] & 0xFBF0 == 0xF110 && w[1] & 0x8F00 == 0x0C00)
                    || (w[0] & 0xFFF0 == 0xEB10 && w[1] == 0x0C0C)
            })
            .count()
    }
}

fn compile(tag: &str, with_nop: bool, sites: Option<&[u32]>) -> Compiled {
    static SEQ: AtomicU32 = AtomicU32::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d: PathBuf =
        std::env::temp_dir().join(format!("proven_safe_raw_pc_nop-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mk tempdir");
    let module = wat(with_nop);
    let input = d.join(format!("{tag}.wasm"));
    std::fs::write(&input, &module).expect("write wasm");
    let elf = artifact_guard::unique_artifact(&format!("psnop_{tag}"), "elf");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_synth"));
    cmd.args([
        "compile",
        input.to_str().unwrap(),
        "-o",
        elf.to_str().unwrap(),
        "-b",
        "arm",
        "--target",
        "cortex-m4",
        "--all-exports",
        "--safety-bounds",
        "software",
    ]);
    if let Some(pcs) = sites {
        let json = d.join(format!("{tag}.safe-accesses.json"));
        std::fs::write(&json, doc(&hex_sha256(&module), pcs)).expect("write verdicts");
        cmd.args(["--proven-safe", json.to_str().unwrap()]);
    }
    cmd.env_remove("SYNTH_FACT_SPEC");
    cmd.env_remove("SYNTH_FACT_SPEC_FORCE_ADMIT");

    let (bytes, out) = artifact_guard::compile_artifact_with_output(&mut cmd, &elf)
        .unwrap_or_else(|e| panic!("compile '{tag}' failed: {e}"));
    let obj = object::File::parse(&*bytes).expect("parse elf");
    let sec = obj.section_by_name(".text").expect(".text");
    let text = sec.data().expect("read .text").to_vec();
    let base = sec.address();
    let end = base + text.len() as u64;
    let mut syms: Vec<(String, u64)> = obj
        .symbols()
        .filter(|s| {
            let a = s.address() & !1;
            !s.name().unwrap_or("").is_empty() && a >= base && a < end
        })
        .map(|s| (s.name().unwrap().to_string(), (s.address() & !1) - base))
        .collect();
    syms.sort_by_key(|&(_, a)| a);
    let mut probe = Vec::new();
    for (i, (name, start)) in syms.iter().enumerate() {
        if name == "probe" {
            let stop = syms
                .get(i + 1)
                .map(|&(_, a)| a as usize)
                .unwrap_or(text.len())
                .min(text.len());
            probe = text[*start as usize..stop].to_vec();
        }
    }
    assert!(!probe.is_empty(), "symbol 'probe' missing from symtab");
    let att_path = synth_core::proven_safe::ElisionAttestation::sidecar_path(&elf);
    let attestation = std::fs::read_to_string(&att_path)
        .ok()
        .map(|s| serde_json::from_str(&s).expect("attestation is valid JSON"));
    let _ = std::fs::remove_file(&elf);
    let _ = std::fs::remove_file(&att_path);
    let _ = std::fs::remove_dir_all(&d);
    Compiled {
        probe,
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        attestation,
    }
}

/// THE defect: the entry names load A by its RAW pc (2). The guard that goes
/// must be A's — byte-identical to the no-`nop` build eliding A by its own pc
/// (1) — and NOT B's.
#[test]
fn raw_pc_after_nop_elides_the_named_access_not_the_next_one() {
    // Ground truth, from the nop-free twin (decoded == raw there).
    let twin_a = compile("twin_a", false, Some(&[1]));
    let twin_b = compile("twin_b", false, Some(&[2]));
    let twin_guarded = compile("twin_guarded", false, None);
    assert_eq!(twin_guarded.guard_count(), 2, "one guard per load");
    assert_eq!(twin_a.guard_count(), 1, "{}", twin_a.stderr);
    assert_eq!(twin_b.guard_count(), 1, "{}", twin_b.stderr);
    assert_ne!(
        twin_a.probe, twin_b.probe,
        "the oracle must distinguish WHICH guard was elided, or it proves nothing"
    );

    // The `nop` costs no bytes: the guarded builds are identical.
    let guarded = compile("guarded", true, None);
    assert_eq!(guarded.probe, twin_guarded.probe);

    let named_a = compile("named_a", true, Some(&[2]));
    assert_eq!(
        named_a.probe, twin_a.probe,
        "raw pc 2 names load A; the elided guard must be A's, not B's.\nstderr:\n{}",
        named_a.stderr
    );
    assert_ne!(named_a.probe, twin_b.probe);
    // The attestation records the pc the PRODUCER named (raw), not the decoded index.
    let att = named_a.attestation.expect("attestation sidecar");
    let elided = att["elisions"].as_array().expect("elisions array");
    assert_eq!(elided.len(), 1, "{att}");
    assert_eq!(elided[0]["pc"], 2, "{att}");

    // And raw pc 3 names B.
    let named_b = compile("named_b", true, Some(&[3]));
    assert_eq!(
        named_b.probe, twin_b.probe,
        "raw pc 3 names load B.\nstderr:\n{}",
        named_b.stderr
    );
}

/// A pc naming the `nop` itself names no decoded operator: DROPPED loudly,
/// every guard retained.
#[test]
fn raw_pc_naming_the_nop_is_dropped_and_every_guard_kept() {
    let guarded = compile("nop_guarded", true, None);
    let at_nop = compile("at_nop", true, Some(&[0]));
    assert_eq!(at_nop.probe, guarded.probe, "{}", at_nop.stderr);
    assert_eq!(at_nop.guard_count(), 2);
    assert!(
        at_nop.stderr.contains("proven-safe: DROP func 0 pc 0")
            && at_nop.stderr.contains("decoder drops (nop)"),
        "{}",
        at_nop.stderr
    );
}
