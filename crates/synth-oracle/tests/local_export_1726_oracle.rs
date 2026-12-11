//! `--local-export`, executed (Refs #1726).
//!
//! The flag binds a wasm export's symbol `STB_LOCAL` in the relocatable
//! object so two objects that both export `cabi_realloc` co-link. The name
//! leaves cross-object resolution; the FUNCTION must not leave the object:
//! a GLOBAL export that calls it internally has to keep returning what the
//! wasm says. This oracle plays the embedder (`synth_oracle::hosted`) on the
//! localized object and compares a call sequence through the GLOBAL export
//! with kiln. The sequence goes through linear memory (the allocator's bump
//! pointer), so each call's result depends on the previous call reaching the
//! LOCAL function.
//!
//! Also checked: the localized object's `.text` is byte-identical to the
//! object without the flag (the edit is a symbol binding, not code).
//! POTENCY: the same comparison over an object whose `cabi_realloc` body
//! differs (a different bump base) disagrees with kiln.
//!
//! Needs `--features exec` (kiln + unicorn). `SYNTH` may name a prebuilt
//! binary; otherwise the test builds `synth-cli`.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::Verdict;
use synth_oracle::emulate::Cpu;
use synth_oracle::hosted::HostConfig;
use synth_oracle::reference::Imports;
use synth_oracle::run_hosted;
use synth_oracle::synth::{CompiledObject, compile};
use synth_oracle::value::WasmValue;

const FUEL: u64 = 1_000_000;
const LINMEM: u32 = 0x2001_0000;

/// A wit-bindgen-shaped core: a bump-allocating `cabi_realloc` and an entry
/// that calls it twice. `{base}` is the allocator's heap base.
fn wat(base: u32) -> String {
    format!(
        r#"(module
  (memory 1)
  (func $realloc (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
    (local $p i32)
    (local.set $p (i32.load (i32.const 0)))
    (i32.store (i32.const 0) (i32.add (local.get $p) (local.get 3)))
    (i32.add (i32.add (local.get $p) (i32.const {base})) (local.get 2)))
  (func (export "a_entry") (param i32) (result i32)
    (i32.add
      (call $realloc (i32.const 0) (i32.const 0) (i32.const 4) (local.get 0))
      (i32.mul (call $realloc (i32.const 0) (i32.const 0) (i32.const 8) (i32.const 16))
               (i32.const 3)))))"#
    )
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-localexport-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn build(wat: &str, flags: &[&str]) -> (Vec<u8>, CompiledObject) {
    let wasm = wat::parse_str(wat).expect("WAT parses");
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, &wasm).unwrap();
    let out = dir.join("m.o");
    let run = compile(&input, flags, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "{flags:?}: synth compile failed: {}",
        run.stderr
    );
    let obj = run.object.expect("object parsed");
    assert!(obj.relocatable, "{flags:?}: expected an ET_REL object");
    (wasm, obj)
}

fn steps() -> Vec<(&'static str, Vec<WasmValue>)> {
    [5u32, 100, 0, 0xFFFF_FFFF, 7]
        .into_iter()
        .map(|v| ("a_entry", vec![WasmValue::I32(v)]))
        .collect()
}

fn verdicts(wasm: &[u8], obj: &CompiledObject, cpu: Cpu) -> Vec<(String, Verdict)> {
    let s = steps();
    let borrowed: Vec<(&str, &[WasmValue])> = s.iter().map(|(e, a)| (*e, &a[..])).collect();
    run_hosted(
        wasm,
        obj,
        &borrowed,
        FUEL,
        &Imports::new(),
        &HostConfig::new(cpu, LINMEM),
    )
    .unwrap_or_else(|e| panic!("harness: {e:?}"))
    .into_iter()
    .map(|c| {
        (
            format!(
                "{}{:?}: kiln {:?} | machine code {:?}",
                c.export, c.args, c.reference, c.emulator
            ),
            c.verdict,
        )
    })
    .collect()
}

const LEGS: &[(&str, Cpu)] = &[("cortex-m4", Cpu::CortexM4), ("cortex-m3", Cpu::CortexM3)];

#[test]
fn global_export_calling_local_export_agrees_with_kiln() {
    let mut agreed = 0;
    for (target, cpu) in LEGS {
        let base = ["--target", target, "--all-exports", "--relocatable"];
        let flags = [&base[..], &["--local-export", "cabi_realloc"]].concat();
        let (wasm, obj) = build(&wat(1024), &flags);
        let realloc = obj
            .func("cabi_realloc")
            .expect("cabi_realloc still defined");
        assert!(!realloc.global, "{target}: cabi_realloc must be LOCAL");
        assert!(
            obj.func("a_entry").is_some_and(|f| f.global),
            "{target}: a_entry must stay GLOBAL"
        );
        assert!(
            obj.relocs_in("a_entry") >= 2,
            "{target}: a_entry must reach cabi_realloc through in-object calls"
        );
        let (_, plain) = build(&wat(1024), &base);
        assert!(plain.func("cabi_realloc").is_some_and(|f| f.global));
        assert_eq!(
            obj.text, plain.text,
            "{target}: --local-export must not change a byte of .text"
        );

        let vs = verdicts(&wasm, &obj, *cpu);
        let bad: Vec<&String> = vs
            .iter()
            .filter(|(_, v)| !v.is_agree())
            .map(|(d, _)| d)
            .collect();
        assert!(bad.is_empty(), "{target}: {bad:#?}");
        assert_eq!(
            vs.len(),
            steps().len(),
            "{target}: the sequence ended early"
        );
        agreed += vs.len();
    }
    synth_oracle::oracle_line(&format!(
        "ORACLE local-export: {agreed} steps agree with kiln across 2 targets"
    ));
    assert_eq!(agreed, 2 * 5);
}

/// POTENCY: an object whose LOCAL `cabi_realloc` computes something else
/// (heap base 2048) disagrees with kiln running the base-1024 wasm — so the
/// agreement above is evidence that the LOCAL body is the one reached.
#[test]
fn potency_wrong_local_body_disagrees() {
    let flags = [
        "--target",
        "cortex-m4",
        "--all-exports",
        "--relocatable",
        "--local-export",
        "cabi_realloc",
    ];
    let (wasm, _) = build(&wat(1024), &flags);
    let (_, wrong) = build(&wat(2048), &flags);
    let vs = verdicts(&wasm, &wrong, Cpu::CortexM4);
    assert!(
        vs.iter().all(|(_, v)| matches!(v, Verdict::Disagree(_))),
        "every step must disagree: {vs:#?}"
    );
}
