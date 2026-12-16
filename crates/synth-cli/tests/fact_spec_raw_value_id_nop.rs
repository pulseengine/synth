//! #494 fact-spec — a `wsc.facts` `value_id` is the RAW wasmparser operator
//! index (loom counts `nop`; loom-core `facts.rs`), and a `nop` must not
//! skew it onto a different value.
//!
//! Requires the `verify` feature (the pass needs the ordeal-backed solver):
//! `cargo test -p synth-cli --features verify --test fact_spec_raw_value_id_nop`.
//!
//! The decoder drops `nop`, so the decoded stream is one shorter per `nop`
//! before a value. Before the fix the pass indexed `ops[value_id]` directly:
//! a fact naming a value after a `nop` attached to the NEXT decoded operator.
//! In this fixture that is the load ADDRESS, so a range fact about an
//! unrelated value bounded the address and stripped a guard nothing proved:
//!
//! ```text
//!   raw   decoded   op
//!   0     -         nop          (dropped by the decoder)
//!   1     0         local.get 1  ← the fact names THIS value
//!   2     1         local.get 0  (the load address — unconstrained)
//!   3     2         i32.load     (software bounds guard)
//!   4     3         i32.add
//!   5     4         end
//! ```

use object::{Object, ObjectSection, ObjectSymbol};
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

mod artifact_guard;

const UDF0: u16 = 0xDE00;

fn module(with_nop: bool) -> Vec<u8> {
    let nop = if with_nop { "nop" } else { "" };
    wat::parse_str(format!(
        r#"(module
  (memory 1)
  (func (export "probe") (param i32 i32) (result i32)
    {nop}
    local.get 1
    local.get 0
    i32.load
    i32.add))"#
    ))
    .expect("fixture wat must parse")
}

fn leb_u32(mut v: u32, out: &mut Vec<u8>) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            return;
        }
    }
}

fn leb_s64(mut v: i64, out: &mut Vec<u8>) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && b & 0x40 == 0) || (v == -1 && b & 0x40 != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            return;
        }
    }
}

/// Append one schema-v1 value-range fact `[lo, hi]` on func 0, `value_id`.
fn with_range_fact(mut wasm: Vec<u8>, value_id: u32, lo: i64, hi: i64) -> Vec<u8> {
    let mut payload = vec![0x01];
    leb_u32(1, &mut payload);
    let mut body = Vec::new();
    leb_s64(lo, &mut body);
    leb_s64(hi, &mut body);
    payload.push(0x01);
    leb_u32(0, &mut payload);
    leb_u32(value_id, &mut payload);
    leb_u32(body.len() as u32, &mut payload);
    payload.extend_from_slice(&body);
    let name = b"wsc.facts";
    let mut content = Vec::new();
    leb_u32(name.len() as u32, &mut content);
    content.extend_from_slice(name);
    content.extend_from_slice(&payload);
    wasm.push(0x00);
    leb_u32(content.len() as u32, &mut wasm);
    wasm.extend_from_slice(&content);
    wasm
}

struct Compiled {
    probe: Vec<u8>,
    stderr: String,
}

impl Compiled {
    fn udf_count(&self) -> usize {
        self.probe
            .as_chunks::<2>()
            .0
            .iter()
            .filter(|&&c| u16::from_le_bytes(c) == UDF0)
            .count()
    }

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

fn compile(wasm: &[u8], tag: &str) -> Compiled {
    static SEQ: AtomicU32 = AtomicU32::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "fact_spec_raw_value_id_nop-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mk tempdir");
    let input = dir.join(format!("{tag}.wasm"));
    std::fs::write(&input, wasm).expect("write wasm");
    let elf = artifact_guard::unique_artifact(&format!("fsnop_{tag}"), "elf");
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
    cmd.env("SYNTH_FACT_SPEC", "1");
    cmd.env_remove("SYNTH_FACT_SPEC_FORCE_ADMIT");
    let (bytes, out) = artifact_guard::compile_artifact_with_output(&mut cmd, &elf)
        .unwrap_or_else(|e| panic!("compile of '{tag}' failed: {e}"));
    let _ = std::fs::remove_file(&elf);
    let _ = std::fs::remove_dir_all(&dir);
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
    Compiled {
        probe,
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// THE defect: the fact names `local.get 1` (raw 1), which says nothing about
/// the load address. The guard must STAY — byte-identical to the build with
/// no fact at all.
#[test]
fn fact_after_nop_attaches_to_the_named_value_not_the_next_one() {
    let baseline = compile(&module(true), "nofact");
    assert_eq!(baseline.guard_count(), 1, "one guard, on the load");
    let named = compile(&with_range_fact(module(true), 1, 0, 63), "named_lg1");
    assert_eq!(
        named.probe, baseline.probe,
        "raw value_id 1 is `local.get 1`, not the load address; the guard must stay.\n\
         stderr:\n{}",
        named.stderr
    );
    assert_eq!(named.guard_count(), 1);
}

/// The positive leg: raw 2 IS the address, so the bound fact elides the
/// guard — byte-identical to the nop-free twin naming the address by its own
/// index (1 there).
#[test]
fn fact_naming_the_address_by_raw_index_elides_the_guard() {
    let twin = compile(&with_range_fact(module(false), 1, 0, 63), "twin_addr");
    assert_eq!(twin.guard_count(), 0, "{}", twin.stderr);
    assert_eq!(twin.udf_count(), 0, "no guard, so no trap: {}", twin.stderr);
    let named = compile(&with_range_fact(module(true), 2, 0, 63), "named_addr");
    assert_eq!(named.probe, twin.probe, "{}", named.stderr);
}

/// A fact naming the `nop` names no value: DROPPED loudly, never applied.
#[test]
fn fact_naming_the_nop_is_dropped() {
    let baseline = compile(&module(true), "nofact2");
    let at_nop = compile(&with_range_fact(module(true), 0, 0, 63), "at_nop");
    assert_eq!(at_nop.probe, baseline.probe, "{}", at_nop.stderr);
    assert!(
        at_nop.stderr.contains("value_id 0") && at_nop.stderr.contains("DROPPED"),
        "{}",
        at_nop.stderr
    );
}
