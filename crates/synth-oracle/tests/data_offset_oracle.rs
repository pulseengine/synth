// rivet: verifies RQ-93-SEGOFFSET
//! A data segment whose address is computed is loaded where wasm puts it. The
//! self-contained ARM image is booted through its own startup code and its
//! answers are compared with kiln's.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::{Verdict, verdict};
use synth_oracle::emulate::Cpu;
use synth_oracle::image::BootedImage;
use synth_oracle::reference::{self, Imports};
use synth_oracle::synth::compile;
use synth_oracle::value::{WasmValue, export_signature};

const WAT: &str = r#"(module
  (global $b i32 (i32.const 32))
  (memory 1)
  (data (offset (i32.add (i32.const 8) (i32.const 8))) "\11\22\33\44")
  (data (offset (global.get $b)) "\55\66\77\88")
  (data (offset (i32.sub (i32.mul (global.get $b) (i32.const 3)) (i32.const 32))) "\99")
  (func (export "load") (param i32) (result i32) (i32.load (local.get 0))))"#;

#[test]
fn a_computed_data_address_loads_like_wasm() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let (src, out) = (dir.join("data_offset.wat"), dir.join("data_offset.elf"));
    std::fs::write(&src, WAT).unwrap();
    let wasm = wat::parse_str(WAT).unwrap();
    let flags = ["--target", "cortex-m4", "--cortex-m", "--all-exports"];
    let run = compile(&src, &flags, &out).unwrap();
    assert!(run.status.success(), "{}", run.stderr);
    let sig = export_signature(&wasm, "load").unwrap();
    let mut img = BootedImage::boot(&out, Cpu::CortexM4, false).expect("image boots");
    let mut loaded = Vec::new();
    let first = reference::run(
        &wasm,
        "load",
        &[WasmValue::I32(0)],
        100_000,
        &Imports::new(),
    );
    let zero = format!("{:?}", first.unwrap().outcome);
    for addr in (0..=80).step_by(4) {
        let args = [WasmValue::I32(addr)];
        let want = reference::run(&wasm, "load", &args, 100_000, &Imports::new()).unwrap();
        let got = img.call("load", &sig, &args, 100_000).unwrap();
        let v = verdict(&want.outcome, &got.outcome);
        assert!(matches!(v, Verdict::Agree), "address {addr}: {v:?}");
        if format!("{:?}", want.outcome) != zero {
            loaded.push(addr);
        }
    }
    assert_eq!(loaded, [16, 32, 64], "the three segments were read");
}
