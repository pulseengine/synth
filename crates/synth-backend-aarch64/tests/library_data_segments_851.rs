//! v0.92 plan B step 2 (#851): memory 0's active data segments through the
//! published `Backend` API (`compile_module`) on AArch64 — the same
//! `__synth_init_memory` entry `synth compile` emits, and the same refusals.

use synth_backend_aarch64::AArch64Backend;
use synth_backend_aarch64::data_init::{INIT_MEMORY_SYMBOL, read_back_records};
use synth_core::backend::{Backend, CompileConfig, SafetyBounds};
use synth_core::target::TargetSpec;
use synth_core::wasm_decoder::{DecodedModule, decode_wasm_module};

fn module(wat: &str) -> DecodedModule {
    decode_wasm_module(&wat::parse_str(wat).expect("wat")).expect("decode")
}

fn cfg(m: &DecodedModule) -> CompileConfig {
    CompileConfig {
        target: TargetSpec::cortex_a53(),
        relocatable: true,
        safety_bounds: SafetyBounds::Software,
        linear_memory_bytes: m.memory0().map(|m| m.initial_bytes()).unwrap_or(0),
        ..CompileConfig::default()
    }
}

fn compile(wat: &str) -> Result<Vec<u8>, String> {
    let m = module(wat);
    AArch64Backend::new()
        .compile_module(&m, &cfg(&m))
        .map(|r| r.elf.expect("an object"))
        .map_err(|e| e.to_string())
}

#[test]
fn compile_module_ships_the_initializer() {
    let obj = compile(
        r#"(module (memory 1)
  (data (i32.const 8) "abc") (data (i32.const 9) "Z")
  (func (export "ld") (param i32) (result i32) local.get 0 i32.load8_u))"#,
    )
    .unwrap();
    assert!(
        obj.windows(INIT_MEMORY_SYMBOL.len())
            .any(|w| w == INIT_MEMORY_SYMBOL.as_bytes())
    );
    // Find the initializer by its first word and read its records back.
    let at = obj
        .windows(4)
        .position(|w| w == 0x1000_0301u32.to_le_bytes())
        .expect("the initializer's adr");
    let len = u32::from_le_bytes(obj[at + 96..at + 100].try_into().unwrap()) as usize;
    let records = read_back_records(&obj[at..at + 100 + len]).expect("records");
    assert_eq!(
        records,
        &[
            8, 0, 0, 0, 3, 0, 0, 0, b'a', b'b', b'c', 0, 9, 0, 0, 0, 1, 0, 0, 0, b'Z', 0, 0, 0
        ][..]
    );
}

#[test]
fn compile_module_without_data_is_unchanged() {
    let obj = compile(
        r#"(module (memory 1)
  (func (export "ld") (param i32) (result i32) local.get 0 i32.load8_u))"#,
    )
    .unwrap();
    assert!(
        !obj.windows(INIT_MEMORY_SYMBOL.len())
            .any(|w| w == INIT_MEMORY_SYMBOL.as_bytes())
    );
}

#[test]
fn compile_module_refuses_what_it_cannot_place() {
    let e = compile(
        r#"(module (memory 1) (data (i32.const 65535) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    )
    .unwrap_err();
    assert!(e.contains("past memory 0's initial size"), "{e}");
    let e = compile(
        r#"(module (import "m" "g" (global i32)) (memory 1) (data (global.get 0) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    )
    .unwrap_err();
    assert!(e.contains("non-constant offset"), "{e}");
    let e = compile(
        r#"(module (memory 1) (data (i32.const 0) "ab")
  (func (export "__synth_init_memory") (result i32) i32.const 0))"#,
    )
    .unwrap_err();
    assert!(e.contains("spelled `__synth_init_memory`"), "{e}");
}

/// A computed offset is placed at the value of the whole expression.
#[test]
fn compile_module_places_computed_offsets() {
    for (module, address) in [
        (
            r#"(module (memory 1) (data (i32.add (i32.const 1) (i32.const 2)) "abcd")
  (func (export "f") (result i32) i32.const 0))"#,
            3u8,
        ),
        (
            r#"(module (global i32 (i32.const 4)) (memory 1) (data (global.get 0) "abcd")
  (func (export "f") (result i32) i32.const 0))"#,
            4,
        ),
    ] {
        let obj = compile(module).unwrap();
        let record = [address, 0, 0, 0, 4, 0, 0, 0, b'a', b'b', b'c', b'd'];
        assert!(obj.windows(record.len()).any(|w| w == record), "{module}");
    }
}
