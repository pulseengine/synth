//! #707 (VCR-MEM-001): `--shadow-stack-size` moves every mutable global that
//! starts at the old stack top, and nothing else.
//!
//! RQ-93-MULTISP: `--native-pointer-abi` converts exactly ONE stack-pointer
//! global between a wasm address and a native pointer. Up to v0.92.0 a module
//! whose code used a second one compiled without an error, and accesses through
//! it went to the plain wasm address. Such a module is refused now, with and
//! without `--shadow-stack-size`. That the accepted code reaches the reservation
//! is executed by `scripts/repro/multi_sp_707_differential.py`.

use std::path::PathBuf;
use std::process::Command;

// #977 RQ-59-FRESHNESS: nothing here parses an artifact until the artifact is
// proven to be THIS invocation's output — see `artifact_guard`. The readers
// below take BYTES, not a path, so no read can outlive its compile.
mod artifact_guard;

use object::{Object, ObjectSection};

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

fn fixture() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("scripts/repro/mem707_multi_sp.wat")
}

fn compile(extra: &[&str], tag: &str) -> Vec<u8> {
    let fx = fixture();
    // #977: unique per call + remove-first + status/exists/non-empty guards.
    let out = artifact_guard::unique_artifact(tag, "o");
    let mut args = vec![
        "compile",
        fx.to_str().unwrap(),
        "--target",
        "cortex-m3",
        "--native-pointer-abi",
        "--all-exports",
        "--relocatable",
        "-o",
        out.to_str().unwrap(),
    ];
    args.extend_from_slice(extra);
    let mut cmd = Command::new(synth());
    cmd.args(&args);
    artifact_guard::compile_bytes_or_panic(&mut cmd, &out, tag)
}

fn bss_size(data: &[u8]) -> u64 {
    let obj = object::File::parse(data).expect("parse ELF");
    obj.sections()
        .find(|s| s.name() == Ok(".bss"))
        .expect(".bss present")
        .size()
}

/// The materialized global slots in `.data`, decoded as little-endian i32 words.
/// The fixture has three mutable SP globals + one immutable constant ⇒ four
/// 4-byte slots (slots 0..2 = sp0/sp1/sp2, slot 3 = the immutable `$konst`).
fn global_slots(bytes: &[u8]) -> Vec<i32> {
    let obj = object::File::parse(bytes).expect("parse ELF");
    let data = obj
        .section_by_name(".data")
        .expect(".data present")
        .data()
        .expect(".data bytes");
    data.as_chunks::<4>()
        .0
        .iter()
        .map(|&w| i32::from_le_bytes(w))
        .collect()
}

/// Three globals start at 4096, only the third is named by code: all three
/// slots move to the budget and the reservation shrinks.
#[test]
fn all_aliased_sp_globals_rebase_707() {
    let bytes = compile(&["--shadow-stack-size", "512"], "mem707_test");
    // Every MUTABLE global whose init == sp_init (the three SP globals) re-bases
    // to 512; the immutable `$konst` (slot 3) — which merely COINCIDES with
    // sp_init — must stay 4096. Re-basing it would corrupt a program constant.
    assert_eq!(
        global_slots(&bytes),
        vec![512, 512, 512, 4096],
        "the three mutable SP globals co-rebase; the immutable constant is untouched"
    );
    // Reservation shrinks 4096 → budget 512 (no static tail above sp_init).
    assert_eq!(bss_size(&bytes), 512);
}

/// Opt-in / frozen-safe: WITHOUT the flag the same node keeps all three SP slots
/// at their declared top and the full reservation (byte-identical to pre-#707).
#[test]
fn no_flag_leaves_multi_sp_full_707() {
    let bytes = compile(&[], "mem707_noflag_test");
    assert_eq!(
        global_slots(&bytes),
        vec![4096, 4096, 4096, 4096],
        "no flag must leave every slot at its declared value"
    );
    assert_eq!(bss_size(&bytes), 4096);
}

/// One roundtrip per global through a 16-byte frame below it.
fn roundtrips(globals: &[&str]) -> String {
    let mut wat = String::from("(module (memory (export \"memory\") 1)");
    for (i, g) in globals.iter().enumerate() {
        wat += &format!("(global $g{i} {g})");
    }
    for i in 0..globals.len() {
        wat += &format!(
            "(func (export \"f{i}\") (param i32) (result i32)
               (i32.store (i32.sub (global.get $g{i}) (i32.const 16)) (local.get 0))
               (i32.load (i32.sub (global.get $g{i}) (i32.const 16))))"
        );
    }
    wat + ")"
}

/// Compile `wat`; `Ok` with the object written, or the error text with none.
fn try_compile(wat: &str, extra: &[&str], tag: &str) -> Result<(), String> {
    let src = artifact_guard::unique_artifact(tag, "wat");
    let out = artifact_guard::unique_artifact(tag, "o");
    std::fs::write(&src, wat).unwrap();
    let run = Command::new(synth())
        .arg("compile")
        .arg(&src)
        .args(["--target", "cortex-m3", "--all-exports", "--relocatable"])
        .args(extra)
        .arg("-o")
        .arg(&out)
        .output()
        .expect("synth runs");
    assert_eq!(run.status.success(), out.exists(), "{tag}: object written?");
    if run.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&run.stderr).into_owned())
    }
}

const SP: &str = "(mut i32) (i32.const 4096)";
const SP_HIGH: &str = "(mut i32) (i32.const 8192)";
const NPA: &str = "--native-pointer-abi";

// rivet: verifies RQ-93-MULTISP
#[test]
fn a_second_global_that_starts_with_an_address_is_refused() {
    // (the globals, the one the message must name)
    let cases: [(&str, &[&str], u32); 5] = [
        // Equal starts: the LAST one is converted, so the first is named.
        ("equal", &[SP, SP], 0),
        ("different", &[SP, SP_HIGH], 0),
        ("different, other order", &[SP_HIGH, SP], 1),
        ("a constant address", &[SP, "i32 (i32.const 1024)"], 1),
        ("a constant address alone", &["i32 (i32.const 1024)"], 0),
    ];
    for (what, globals, named) in cases {
        let wat = roundtrips(globals);
        for extra in [&[NPA][..], &[NPA, "--shadow-stack-size", "512"][..]] {
            let err = try_compile(&wat, extra, "multisp_refused")
                .expect_err(&format!("{what} {extra:?}: accepted"));
            assert!(
                err.contains("npa-second-stack-pointer")
                    && err.contains(&format!("Global {named} is")),
                "{what} {extra:?}: {err}"
            );
        }
    }
    // A variable used as a plain number has the same shape: synth can't tell.
    let counter = format!(
        "(module (memory 1) (global $sp {SP}) (global $n (mut i32) (i32.const 7))
           (func (export \"f\") (result i32)
             (global.set $n (i32.add (global.get $n) (i32.const 1)))
             (i32.load (i32.sub (global.get $sp) (i32.const 16)))))"
    );
    let err = try_compile(&counter, &[NPA], "multisp_counter").expect_err("counter: accepted");
    assert!(err.contains("Global 1 is a variable"), "{err}");
    assert!(err.contains("start it at 0"), "no way out named: {err}");
}

// rivet: verifies RQ-93-MULTISP
#[test]
fn modules_with_one_stack_pointer_still_compile() {
    let one = roundtrips(&[SP]);
    try_compile(&one, &[NPA], "multisp_one").expect("one stack pointer");
    // Without the mode every global is a plain wasm address, so two are fine.
    let host = ["--embedder-data-init", "--embedder-global-init"];
    try_compile(&roundtrips(&[SP, SP_HIGH]), &host, "multisp_plain").expect("normal mode");
    let device = roundtrips(&[SP, "i32 (i32.const 0x40000000)"]);
    try_compile(&device, &[NPA], "multisp_device").expect("a device address");
    let counter = format!(
        "(module (memory 1) (global $sp {SP}) (global $n (mut i32) (i32.const 0))
           (func (export \"f\") (result i32)
             (global.set $n (i32.add (global.get $n) (i32.const 1)))
             (i32.load (i32.sub (global.get $sp) (i32.const 16)))))"
    );
    try_compile(&counter, &[NPA], "multisp_counter0").expect("a counter that starts at 0");
    let constant = format!(
        "(module (memory 1) (global $sp {SP}) (global $k i32 (i32.const 1024))
           (func (export \"k\") (result i32) (global.get $k))
           (func (export \"f\") (result i32)
             (i32.load (i32.sub (global.get $sp) (i32.const 16)))))"
    );
    try_compile(&constant, &[NPA], "multisp_constant").expect("a constant used as a number");
}

/// Three stack pointers, one used: the highest start value is converted, the
/// last one among equals, and a module that uses another one is refused.
// rivet: verifies RQ-93-MULTISP
#[test]
fn a_used_stack_pointer_that_is_not_the_converted_one_is_refused() {
    for (starts, converted) in [([4096; 3], 2), ([4096, 12288, 8192], 1)] {
        for used in 0..3 {
            let globals: String = (0..3)
                .map(|i| format!("(global $g{i} (mut i32) (i32.const {}))", starts[i]))
                .collect();
            let wat = format!(
                "(module (memory (export \"memory\") 1) {globals}
                   (func (export \"f\") (param i32) (result i32) (local $s i32)
                     (global.set $g{used}
                       (local.tee $s (i32.sub (global.get $g{used}) (i32.const 16))))
                     (i32.store (local.get $s) (local.get 0))
                     (global.set $g{used} (i32.add (local.get $s) (i32.const 16)))
                     (i32.load (local.get $s))))"
            );
            let result = try_compile(&wat, &[NPA], "multisp_used");
            if used == converted {
                result.expect("the converted one");
            } else {
                let err = result.expect_err("another one");
                assert!(err.contains(&format!("(global {converted} here)")), "{err}");
            }
        }
    }
}

/// A used counter beside a stack pointer no code uses must not be converted in
/// its place: the function would return the counter plus `__synth_wasm_data`.
/// The module is refused instead, also when the counter is an index, steps down
/// or starts higher.
// rivet: verifies RQ-93-MULTISP
#[test]
fn a_counter_is_not_converted_in_place_of_an_unused_stack_pointer() {
    let get = "(global.get $n)";
    for (what, start, step, result) in [
        ("counter", 7, 1, get),
        ("countdown", 64, -1, get),
        ("index", 4, 4, "(i32.load offset=8192 (global.get $n))"),
        (
            "countdown index",
            64,
            -4,
            "(i32.load offset=8192 (global.get $n))",
        ),
        ("aligned steps, no memory", 64, -16, get),
        (
            "index of 16-byte records",
            64,
            -16,
            "(i32.load offset=8192 (global.get $n))",
        ),
        (
            "the same with the stack pointer's start",
            4096,
            -16,
            "(i32.load offset=8192 (global.get $n))",
        ),
        ("higher start", 8000, 1, get),
    ] {
        let wat = format!(
            "(module (memory 1) (data (i32.const 8192) \"abcdefghijklmnop\")
               (global $n (mut i32) (i32.const {start}))
               (global $sp (mut i32) (i32.const 4096))
               (func (export \"f\") (result i32)
                 (global.set $n (i32.add (global.get $n) (i32.const {step})))
                 {result}))"
        );
        if start <= 4096 {
            let err = try_compile(&wat, &[NPA], "multisp_unused_sp").expect_err(what);
            assert!(err.contains("npa-second-stack-pointer"), "{what}: {err}");
            assert!(err.contains("(global 1 here)"), "{what}: {err}");
        } else {
            // The highest start value: v0.92.0 converted it too (documented).
            try_compile(&wat, &[NPA], "multisp_highest").expect(what);
        }
    }
}

/// Constants from the stack pointer's start value upward become addresses, so a
/// computed start value must not set that limit: v0.92.0 misread it and returned
/// 10000 here, evaluating it would return an address. Refused instead.
// rivet: verifies RQ-93-MULTISP
#[test]
fn a_computed_start_value_of_a_variable_is_refused() {
    let f = "(func (export \"f\") (result i32) (i32.const 10000))";
    for start in [
        "(i32.add (i32.const 0) (i32.const 8192))",
        "(i32.sub (i32.const 9000) (i32.const 808))",
        "(global.get $base)",
    ] {
        for memories in ["(memory 1)", "(memory 1) (memory 1)"] {
            let globals =
                format!("(global $base i32 (i32.const 8192)) (global $c (mut i32) {start})");
            let wat = format!("(module {memories} {globals} {f})");
            let err = try_compile(&wat, &[NPA], "multisp_computed").expect_err(start);
            assert!(err.contains("npa-computed-global"), "{start}: {err}");
            assert!(err.contains("global 1 "), "{start}: {err}");
        }
    }
    // Calling an import makes the output relocatable without `--relocatable`.
    let start = "(i32.add (i32.const 0) (i32.const 8192))";
    let wat = format!(
        "(module (import \"e\" \"h\" (func $h)) (memory 1) (global $c (mut i32) {start})
           {f} (func (export \"g\") (call $h)))"
    );
    let src = artifact_guard::unique_artifact("multisp_auto_reloc", "wat");
    let out = artifact_guard::unique_artifact("multisp_auto_reloc", "o");
    std::fs::write(&src, wat).unwrap();
    for image in [&[][..], &["--cortex-m"]] {
        let run = Command::new(synth())
            .arg("compile")
            .arg(&src)
            .args(["--target", "cortex-m3", "--all-exports", NPA])
            .args(image)
            .arg("-o")
            .arg(&out)
            .output()
            .expect("synth runs");
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(err.contains("npa-computed-global"), "{image:?}: {err}");
        assert!(!run.status.success() && !out.exists(), "{image:?}");
    }
    // A constant global may be computed: synth never converts it.
    let wat = format!(
        "(module (memory 1) (global $sp (mut i32) (i32.const 4096))
           (global $k i32 (i32.add (i32.const 70000) (i32.const 8))) {f})"
    );
    try_compile(&wat, &[NPA], "multisp_computed_constant").expect("constant global");
}

/// The module of #707 whose three stack pointers are all used. v0.92.0 compiles
/// it to code that faults in `multi_sp_707_differential.py`.
// rivet: verifies RQ-93-MULTISP
#[test]
fn the_module_with_three_used_stack_pointers_is_refused() {
    let wat =
        std::fs::read_to_string(fixture().with_file_name("mem707_three_used_sp.wat")).unwrap();
    for extra in [&[NPA][..], &[NPA, "--shadow-stack-size", "512"]] {
        let err = try_compile(&wat, extra, "mem707_three_used").expect_err("refused");
        assert!(err.contains("npa-second-stack-pointer"), "{err}");
    }
}
