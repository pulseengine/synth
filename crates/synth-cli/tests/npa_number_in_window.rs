//! RQ-93-NPANUMBER: under `--native-pointer-abi` every `i32.const` from the
//! stack pointer's start value up to the size of memory 0 becomes an address.
//! A constant that is used as a number must refuse the module; one that is used
//! as an address must keep compiling.

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Compiles one function `f` (stack pointer 512, memory 65536, data at 556).
fn compile(body: &str) -> (bool, String) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let case = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("synth-npanum-{}-{case}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (wat, out) = (dir.join("m.wat"), dir.join("m.o"));
    let module = format!(
        r#"(module (import "e" "h" (func $h (param i32)))
          (memory (export "memory") 1)
          (global $sp (mut i32) (i32.const 512))
          (export "__stack_pointer" (global $sp))
          (data (i32.const 556) "0123456789abcdef")
          (func (export "d") (result i32) (i32.load8_u (i32.const 556)))
          ;; Nothing calls this one, so it isn't in the object and never refuses.
          (func (param i32) (result i32) (i32.gt_u (local.get 0) (i32.const 1024)))
          (func (export "f") (param i32) (result i32) (local i32) {body}))"#
    );
    std::fs::write(&wat, module).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_synth"))
        .args(["compile", "--target", "cortex-m3", "--all-exports"])
        .args(["--relocatable", "--native-pointer-abi", "-o"])
        .args([&out, &wat])
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&run.stderr).into_owned();
    assert_eq!(run.status.success(), out.exists(), "{body}: {err}");
    let _ = std::fs::remove_dir_all(&dir);
    (run.status.success(), err)
}

// rivet: verifies RQ-93-NPANUMBER
#[test]
fn a_number_in_the_window_is_refused() {
    let binary = |op: &str| format!("(i32.{op} (local.get 0) (i32.const 1024))");
    let mut bodies: Vec<String> = [
        "eq", "ne", "lt_s", "lt_u", "le_s", "le_u", "gt_s", "gt_u", "ge_s", "ge_u", "mul", "div_u",
        "rem_u", "and", "or", "xor", "shl", "shr_u", "rotl",
    ]
    .iter()
    .map(|op| binary(op))
    .collect();
    bodies.extend(
        [
            "(local.set 1 (i32.const 1024)) (i32.gt_u (local.get 0) (local.get 1))",
            "(loop (br_if 0 (i32.lt_u (local.tee 1 (i32.add (local.get 1) (i32.const 1))) \
             (i32.const 1024)))) (local.get 1)",
            "(memory.grow (i32.const 1024))",
            "(memory.fill (local.get 0) (i32.const 0) (i32.const 1024)) (i32.const 0)",
            "(memory.copy (local.get 0) (local.get 0) (i32.const 1024)) (i32.const 0)",
            // Shifted like an address stored byte by byte, but not stored.
            "(i32.shr_u (i32.const 1024) (i32.const 8))",
            "(local.set 1 (i32.const 1024)) \
             (i32.store8 (local.get 0) (i32.shr_u (local.get 1) (i32.const 8))) (i32.const 0)",
            // The length is also used to compute an address.
            "(if (i32.gt_u (local.get 0) (i32.const 1024)) (then (return (i32.const 0)))) \
             (i32.load8_u (i32.add (local.get 0) (i32.const 556)))",
            // One local holds a size, then an address, as compilers write it:
            // a parameter, a local after a join, and inside a loop.
            "(if (i32.gt_u (local.get 0) (i32.const 1024)) (then (return (i32.const 0)))) \
             (local.set 0 (i32.add (local.get 0) (i32.const 556))) (i32.load8_u (local.get 0))",
            "(block (br_if 0 (i32.eqz (local.get 0))) \
             (br_if 0 (i32.gt_u (local.tee 1 (i32.and (local.get 0) (i32.const 28))) \
             (i32.const 1024))) (local.set 1 (i32.add (local.get 1) (i32.const 556))) \
             (drop (i32.load8_u (local.get 1)))) (i32.const 0)",
            "(loop (local.set 1 (i32.and (local.get 0) (i32.const 28))) \
             (if (i32.lt_u (local.get 1) (i32.const 1024)) (then \
             (local.set 1 (i32.add (local.get 1) (i32.const 556))))) \
             (br_if 0 (i32.load8_u (local.get 1)))) (i32.const 0)",
        ]
        .map(String::from),
    );
    for body in &bodies {
        let (ok, err) = compile(body);
        assert!(!ok && err.contains("npa-number-in-window"), "{body}: {err}");
        // The control: the same use of a number below the window.
        let (ok, err) = compile(&body.replace("i32.const 1024", "i32.const 100"));
        assert!(ok, "{body} with 100: {err}");
    }
}

// rivet: verifies RQ-93-NPANUMBER
#[test]
fn an_address_in_the_window_still_compiles() {
    for body in [
        "(i32.load8_u (i32.const 1024))",
        "(i32.load8_u (i32.add (i32.const 1024) (local.get 0)))",
        "(call $h (i32.const 1024)) (i32.const 0)",
        // An address stored byte by byte.
        "(i32.store8 (local.get 0) (i32.shr_u (i32.const 1024) (i32.const 24))) \
         (i32.store16 (local.get 0) (i32.shr_u (i32.const 1024) (i32.const 8))) (i32.const 0)",
        // A walk to an end address.
        "(local.set 1 (i32.const 1024)) (loop (i32.store8 (local.get 1) (i32.const 0)) \
         (br_if 0 (i32.ne (local.tee 1 (i32.add (local.get 1) (i32.const 1))) \
         (i32.const 1056)))) (i32.const 0)",
        // One local holds a number, then an address that is compared.
        "(local.set 1 (i32.and (local.get 0) (i32.const 28))) \
         (local.set 1 (i32.add (local.get 1) (i32.const 1024))) \
         (i32.lt_u (local.get 1) (i32.const 1056))",
        // The compared local is an address on one of two paths.
        "(local.set 1 (i32.const 1024)) (if (local.get 0) (then (local.set 1 (i32.const 1040)))) \
         (i32.ne (local.get 1) (i32.const 1056))",
    ] {
        let (ok, err) = compile(body);
        assert!(ok, "{body}: {err}");
    }
}
