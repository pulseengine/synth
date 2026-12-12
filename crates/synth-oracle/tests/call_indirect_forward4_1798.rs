// rivet: verifies RQ-92-CALLIND4ARG
//! Refs #1798: on ARM Thumb-2, a function that forwards its four i32
//! parameters to a 4-argument `call_indirect` compiles and runs equal to
//! kiln.
//!
//! Before the fix the selector refused it: `register exhaustion: no free
//! callee-saved register to hold a call result while reloading a preserved
//! param`. The four argument sources sat in R4-R7 and the table index in R8.
//! To keep the index out of the R0-R3 argument moves, the selector relocates
//! it to a free callee-saved register, and `free_callee_saved` read each of
//! R4-R7 as a possible i64 low half, so R7 "covered" R8 and no register
//! looked free. The fix keeps that conservative pick and, only when it
//! fails, picks from the exact live set; the index already in R8 then stays
//! there.
//!
//! The module: slot 0 of the table holds `$loc`, an order-sensitive fold of
//! its four arguments (a swapped or dropped argument changes the result);
//! slot 1 holds a decoy of the same type. `fwd4` is the issue's shape
//! (constant index 0). `fwd4_idx` computes the index at run time from its
//! fourth parameter (`d & 3`), so it sits in a register while the arguments
//! are moved: 0 is the fold, 1 the decoy (a wrong slot shows), and 2 or 3
//! are out of bounds and must trap.
//!
//! Legs: cortex-m4, cortex-m3 and cortex-m7 `--relocatable`, with the hosted
//! harness writing the funcref table at R11 as the embedder ABI says, and
//! the self-contained `--cortex-m` image on cortex-m4, which dispatches
//! through its own flash table (#275).
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary; with a
//! pre-fix one every leg reds at compile time (a refusal is a failure here).

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::{Verdict, verdict};
use synth_oracle::emulate::Cpu;
use synth_oracle::hosted::HostConfig;
use synth_oracle::image::BootedImage;
use synth_oracle::reference::{self, Imports};
use synth_oracle::run_hosted;
use synth_oracle::synth::compile;
use synth_oracle::value::{WasmValue, export_signature};

const FUEL: u64 = 1_000_000;
const LINMEM: u32 = 0x2001_0000;

const WAT: &str = r#"
(module
  (type $t4 (func (param i32 i32 i32 i32) (result i32)))
  (table 2 funcref)
  (elem (i32.const 0) $loc $decoy)
  (func $loc (type $t4)
    local.get 0 i32.const 31 i32.mul local.get 1 i32.add
    i32.const 31 i32.mul local.get 2 i32.add
    i32.const 31 i32.mul local.get 3 i32.add
    i32.const 8 i32.rotl)
  (func $decoy (type $t4) i32.const 0x5EED)
  (func (export "fwd4") (param i32 i32 i32 i32) (result i32)
    (call_indirect (type $t4) (local.get 0) (local.get 1) (local.get 2)
      (local.get 3) (i32.const 0)))
  (func (export "fwd4_idx") (param i32 i32 i32 i32) (result i32)
    (call_indirect (type $t4) (local.get 0) (local.get 1) (local.get 2)
      (local.get 3) (i32.and (local.get 3) (i32.const 3)))))
"#;

fn i(v: u32) -> WasmValue {
    WasmValue::I32(v)
}

/// Distinct words, all-ones, zeros, sign boundaries. The last word's low
/// two bits are `fwd4_idx`'s slot: 0 (three vectors), 1, 2 and 3.
fn vectors() -> Vec<[WasmValue; 4]> {
    vec![
        [
            i(0x1122_3344),
            i(0x5566_7788),
            i(0x99AA_BBCC),
            i(0xDDEE_FF00),
        ],
        [i(1), i(2), i(3), i(4)],
        [i(u32::MAX), i(0), i(u32::MAX), i(0)],
        [i(7), i(0xCAFE_BABE), i(0x0BAD_F00D), i(5)],
        [i(0x8000_0000), i(0x7FFF_FFFF), i(0xFFFF_FFFE), i(42)],
        [i(0x8000_0001), i(1), i(0), i(u32::MAX)],
    ]
}

/// Both exports on every vector.
fn steps() -> Vec<(&'static str, Vec<WasmValue>)> {
    let mut s = Vec::new();
    for v in vectors() {
        s.push(("fwd4", v.to_vec()));
        s.push(("fwd4_idx", v.to_vec()));
    }
    s
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-fwd4-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Compile the module with `flags`; Err is the compiler's refusal (red).
fn build(flags: &[&str]) -> Result<(Vec<u8>, PathBuf), String> {
    let wasm = wat::parse_str(WAT).map_err(|e| format!("WAT: {e}"))?;
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, &wasm).unwrap();
    let out = dir.join("m.out");
    let mut f = flags.to_vec();
    f.push("--all-exports");
    let run = compile(&input, &f, &out)?;
    if !run.status.success() {
        let why = run
            .stderr
            .lines()
            .find(|l| l.contains("skipping") || l.contains("Error"))
            .unwrap_or("synth failed")
            .to_string();
        return Err(format!("{flags:?} REFUSED: {why}"));
    }
    Ok((wasm, out))
}

const HOSTED: &[(&str, &[&str], Cpu)] = &[
    (
        "cortex-m4 --relocatable",
        &["--target", "cortex-m4", "--relocatable"],
        Cpu::CortexM4,
    ),
    (
        "cortex-m3 --relocatable",
        &["--target", "cortex-m3", "--relocatable"],
        Cpu::CortexM3,
    ),
    (
        "cortex-m7 --relocatable",
        &["--target", "cortex-m7", "--relocatable"],
        Cpu::CortexM7,
    ),
];

#[test]
fn call_indirect_forward4_hosted_1798() {
    let (mut agree, mut red) = (0usize, Vec::new());
    for (leg, flags, cpu) in HOSTED {
        let (wasm, out) = match build(flags) {
            Ok(b) => b,
            Err(e) => {
                red.push(format!("{leg}: {e}"));
                continue;
            }
        };
        let obj = synth_oracle::synth::CompiledObject::parse(&out).expect("object parses");
        let cfg = HostConfig::new(*cpu, LINMEM).funcref_tables();
        for (e, a) in steps() {
            match run_hosted(&wasm, &obj, &[(e, &a[..])], FUEL, &Imports::new(), &cfg) {
                Ok(c) if c.len() == 1 && c[0].verdict.is_agree() => agree += 1,
                Ok(c) => red.extend(c.iter().map(|c| {
                    format!(
                        "{leg}: {}{:?}: kiln {:?} | machine code {:?} | {:?}",
                        c.export, c.args, c.reference, c.emulator, c.verdict
                    )
                })),
                Err(err) => red.push(format!("{leg}: {e}{a:?}: harness error {err:?}")),
            }
        }
    }
    assert!(red.is_empty(), "\n{}", red.join("\n"));
    synth_oracle::oracle_line(&format!(
        "ORACLE call-indirect-forward4-1798 hosted: {agree} steps agree across {} legs",
        HOSTED.len()
    ));
    assert_eq!(agree, HOSTED.len() * steps().len());
}

#[test]
fn call_indirect_forward4_self_contained_1798() {
    let what = "cortex-m4 --cortex-m";
    let (wasm, out) =
        build(&["--target", "cortex-m4", "--cortex-m"]).unwrap_or_else(|e| panic!("{what}: {e}"));
    let mut img = BootedImage::boot(&out, Cpu::CortexM4, false)
        .unwrap_or_else(|e| panic!("{what}: boot {e:?}"));
    let (mut agree, mut red) = (0usize, Vec::new());
    for (e, a) in steps() {
        let r = reference::run(&wasm, e, &a, FUEL, &Imports::new()).expect("kiln runs");
        let sigt = export_signature(&wasm, e).unwrap();
        match img.call(e, &sigt, &a, 1_000_000) {
            Ok(run) => match verdict(&r.outcome, &run.outcome) {
                Verdict::Agree => agree += 1,
                v => red.push(format!(
                    "{what}: {e}{a:?}: kiln {:?} | machine code {:?} | {v:?}",
                    r.outcome, run.outcome
                )),
            },
            Err(err) => red.push(format!("{what}: {e}{a:?}: {err:?}")),
        }
    }
    assert!(red.is_empty(), "\n{}", red.join("\n"));
    synth_oracle::oracle_line(&format!(
        "ORACLE call-indirect-forward4-1798 self-contained: {agree} steps agree"
    ));
    assert_eq!(agree, steps().len());
}
