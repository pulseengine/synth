// rivet: verifies RQ-92-UDIVFAST
//! The 32-bit fast path of the Thumb-2 `i64.div_u` / `i64.rem_u` expansions.
//!
//! The expansion is a 64-iteration shift-subtract loop (about 1,100 executed
//! instructions per division). Rust code divides u64 timestamps by small
//! constants, where both operands fit 32 bits; measured on the wohl monitors
//! benchmark (one temperature reading, `--safety-bounds software`,
//! cortex-m4f `--relocatable`): two such divisions were 2,176 of 18,241
//! executed instructions. When both HIGH words are zero the expansion now
//! runs `UDIV` (and `MLS` for the remainder) instead; every other operand
//! pair takes the unchanged loop.
//!
//! Two tests:
//!
//! * `div_u_and_rem_u_agree_with_kiln`: kiln is the reference. Every pair of
//!   a 25-value edge list (both words zero, the 2^32 boundary on either
//!   operand, all-ones, a zero divisor that must trap) through `divu`,
//!   `remu`, two constant-divisor shapes and a shape with both ops live at
//!   once, on five legs.
//! * `high_words_zero_takes_the_short_path`: RED on the pre-change
//!   expansion. With an instruction budget of 200 a division whose operands
//!   both fit 32 bits must return a value; the control, one operand over
//!   32 bits, must exhaust the same budget (so the budget is a real limit
//!   and the loop is still what runs there).
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::{EmuOutcome, RefOutcome};
use synth_oracle::emulate::{Cpu, EmuConfig};
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompiledObject, compile};
use synth_oracle::value::WasmValue;
use synth_oracle::{Case, run_case};

const FUEL: u64 = 1_000_000;

const WAT: &str = r#"(module
  (func (export "divu") (param i64 i64) (result i64)
    local.get 0 local.get 1 i64.div_u)
  (func (export "remu") (param i64 i64) (result i64)
    local.get 0 local.get 1 i64.rem_u)
  (func (export "divu60") (param i64) (result i64)
    local.get 0 i64.const 60 i64.div_u)
  (func (export "remu11") (param i64) (result i64)
    local.get 0 i64.const 11 i64.rem_u)
  (func (export "both") (param i64 i32) (result i64)
    local.get 1 i64.extend_i32_u
    local.get 0 i64.const 60 i64.div_u
    i64.add
    local.get 0
    local.get 1 i64.extend_i32_u i64.const 1 i64.or
    i64.rem_u
    i64.xor))"#;

/// Both words zero, each side of 2^32 on either operand, the sign bit, and
/// all-ones. 0 is in the list: as a divisor it must trap.
const EDGE: &[u64] = &[
    0,
    1,
    2,
    3,
    10,
    11,
    59,
    60,
    61,
    79_140,
    0x7FFF_FFFF,
    0x8000_0000,
    0xFFFF_FFC4,
    0xFFFF_FFFF,
    0x1_0000_0000,
    0x1_0000_0001,
    0x1_FFFF_FFFF,
    0x2_0000_0005,
    0x0123_4567_89AB_CDEF,
    0x8000_0000_0000_0000,
    0xFEDC_BA98_7654_3210,
    0xFFFF_FFFF_0000_0000,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
    0x0000_0001_0000_003C,
];

struct Leg {
    name: &'static str,
    cpu: Cpu,
    flags: &'static [&'static str],
}

const LEGS: &[Leg] = &[
    Leg {
        name: "m4-relocatable",
        cpu: Cpu::CortexM4,
        flags: &["--target", "cortex-m4", "--relocatable", "--all-exports"],
    },
    Leg {
        name: "m3-relocatable",
        cpu: Cpu::CortexM3,
        flags: &["--target", "cortex-m3", "--relocatable", "--all-exports"],
    },
    Leg {
        name: "m7-relocatable",
        cpu: Cpu::CortexM7,
        flags: &["--target", "cortex-m7", "--relocatable", "--all-exports"],
    },
    Leg {
        name: "m4-default",
        cpu: Cpu::CortexM4,
        flags: &["--target", "cortex-m4", "--all-exports", "--optimize"],
    },
    Leg {
        name: "m4-no-optimize",
        cpu: Cpu::CortexM4,
        flags: &["--target", "cortex-m4", "--all-exports", "--no-optimize"],
    },
];

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("i64-udiv-fast-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn build(wasm: &[u8], flags: &[&str]) -> CompiledObject {
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, wasm).unwrap();
    let run = compile(&input, flags, &dir.join("m.o")).expect("synth runs");
    assert!(run.status.success(), "synth refused: {}", run.stderr);
    run.object.expect("object parsed")
}

fn i64s(v: &[u64]) -> Vec<WasmValue> {
    v.iter().map(|&x| WasmValue::I64(x)).collect()
}

#[test]
fn div_u_and_rem_u_agree_with_kiln() {
    let wasm = wat::parse_str(WAT).expect("WAT");
    let imports = Imports::new();
    let mut total = 0usize;
    let mut traps = 0usize;
    let mut short = 0usize;
    for leg in LEGS {
        let obj = build(&wasm, leg.flags);
        let cfg = EmuConfig::new(leg.cpu);
        let mut cases: Vec<Case> = Vec::new();
        let mut run = |name: &str, args: Vec<WasmValue>| {
            let c = run_case(&wasm, &obj, name, &args, FUEL, &imports, &cfg)
                .unwrap_or_else(|e| panic!("{} {name}: harness error {e:?}", leg.name));
            cases.push(c);
        };
        for &a in EDGE {
            for &b in EDGE {
                run("divu", i64s(&[a, b]));
                run("remu", i64s(&[a, b]));
                if b != 0 && a >> 32 == 0 && b >> 32 == 0 {
                    short += 2;
                }
            }
            run("divu60", i64s(&[a]));
            run("remu11", i64s(&[a]));
            for c in [0u32, 7, 0xFFFF_FFFF] {
                run("both", vec![WasmValue::I64(a), WasmValue::I32(c)]);
            }
        }
        for c in &cases {
            assert!(
                c.verdict.is_agree(),
                "{} {}({:?}): emulator {:?}, reference {:?}",
                leg.name,
                c.export,
                c.args,
                c.emulator,
                c.reference
            );
            match (&c.reference, &c.emulator) {
                (RefOutcome::Values(_), EmuOutcome::Values(_)) => {}
                (RefOutcome::Trap { .. }, EmuOutcome::Trap { .. }) => traps += 1,
                (r, m) => panic!(
                    "{} {}: agreed on neither a value nor a trap: {r:?} / {m:?}",
                    leg.name, c.export
                ),
            }
        }
        total += cases.len();
    }
    // EXACT literals: shrinking the edge list, the shapes or the legs reds.
    // Per leg: 25*25*2 + 25*2 + 25*3 = 1375; divide-by-zero: 25*2 per leg.
    assert_eq!(total, 6875, "case count moved");
    assert_eq!(traps, 250, "divide-by-zero trap count moved");
    // 14 of the 25 values fit 32 bits, 13 of them are a non-zero divisor.
    assert_eq!(short, 5 * 14 * 13 * 2, "32-bit operand pair count moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE i64-udiv-fastpath: {total} cases agree across {} legs, {traps} divide-by-zero traps, {short} with both high words zero",
        LEGS.len()
    ));
}

#[test]
fn high_words_zero_takes_the_short_path() {
    let wasm = wat::parse_str(WAT).expect("WAT");
    let imports = Imports::new();
    let leg = &LEGS[0];
    let obj = build(&wasm, leg.flags);
    let mut cfg = EmuConfig::new(leg.cpu);
    // The loop alone is 64 iterations of 15 to 17 instructions.
    cfg.budget = 200;
    let mut fast = 0usize;
    let mut slow = 0usize;
    for name in ["divu", "remu"] {
        for (a, b) in [
            (79_140u64, 60u64),
            (0xFFFF_FFFF, 1),
            (0xFFFF_FFFF, 0xFFFF_FFFF),
            (0, 11),
            (7, 0x8000_0000),
        ] {
            let c = run_case(&wasm, &obj, name, &i64s(&[a, b]), FUEL, &imports, &cfg)
                .unwrap_or_else(|e| panic!("{name}: harness error {e:?}"));
            assert!(
                matches!(c.emulator, EmuOutcome::Values(_)) && c.verdict.is_agree(),
                "{name}({a:#x}, {b:#x}) with both high words zero did not return the reference value within {} instructions: {:?}",
                cfg.budget,
                c.emulator
            );
            fast += 1;
        }
        // The control: one operand past 32 bits still runs the loop.
        for (a, b) in [(0x1_0000_0000u64, 60u64), (79_140, 0x1_0000_0001)] {
            let c = run_case(&wasm, &obj, name, &i64s(&[a, b]), FUEL, &imports, &cfg)
                .unwrap_or_else(|e| panic!("{name}: harness error {e:?}"));
            assert!(
                matches!(c.emulator, EmuOutcome::Budget),
                "{name}({a:#x}, {b:#x}) finished inside the budget: the control is not a control ({:?})",
                c.emulator
            );
            slow += 1;
        }
    }
    synth_oracle::oracle_line(&format!(
        "ORACLE i64-udiv-fastpath budget: {fast} of {fast} 32-bit pairs return within 200 instructions, {slow} of {slow} wide pairs exhaust it"
    ));
}
