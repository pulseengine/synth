// rivet: verifies RQ-93-JOINSTATE
// rivet: verifies RQ-93-ENDRESULT
// rivet: verifies RQ-93-RESULTVREG
// rivet: verifies RQ-93-FIXEDREGS
// rivet: verifies RQ-93-VALUEHOME
// rivet: verifies RQ-93-PAIRMOVE
// rivet: verifies RQ-93-RESULTLOW
// rivet: verifies RQ-93-UNSETLOCAL
// rivet: verifies RQ-93-CONSTEVICT
// rivet: verifies RQ-93-LOOPLOCAL
// rivet: verifies RQ-93-LOCAL255
// rivet: verifies RQ-93-ENDRELOAD
// rivet: verifies RQ-93-PARAMIF
// rivet: verifies RQ-93-PAIRHOME
// rivet: verifies RQ-93-CALLRESULT
// rivet: verifies RQ-93-BACKEDGE
//! A value stays where the generated code will look for it. Every function
//! below runs on kiln and, as the machine code synth emitted, under unicorn:
//! in self-contained images (both code generators) and in linked objects.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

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

const FUEL: u64 = 100_000;

#[derive(Clone, Copy)]
struct Leg {
    name: &'static str,
    flags: &'static [&'static str],
    cpu: Cpu,
    image: bool,
}

const LEGS: &[Leg] = &[
    Leg {
        name: "image",
        flags: &["--target", "cortex-m4", "--cortex-m", "--optimize"],
        cpu: Cpu::CortexM4,
        image: true,
    },
    Leg {
        name: "image-software",
        flags: &[
            "--target",
            "cortex-m4",
            "--cortex-m",
            "--safety-bounds",
            "software",
            "--optimize",
        ],
        cpu: Cpu::CortexM4,
        image: true,
    },
    Leg {
        name: "image-no-optimize",
        flags: &["--target", "cortex-m4", "--cortex-m", "--no-optimize"],
        cpu: Cpu::CortexM4,
        image: true,
    },
    Leg {
        name: "object-m4",
        flags: &["--target", "cortex-m4", "--relocatable"],
        cpu: Cpu::CortexM4,
        image: false,
    },
    Leg {
        name: "object-m3",
        flags: &["--target", "cortex-m3", "--relocatable"],
        cpu: Cpu::CortexM3,
        image: false,
    },
];

const VECTORS: &[[u32; 2]] = &[
    [0, 0],
    [1000, 5],
    [7, 1],
    [u32::MAX, 0],
    [0x8000_0000, 3],
    [64, 60],
];

/// Run every export of `wat` on every vector and leg. Returns the number of
/// cases and the ones that differ from kiln.
fn differences(tag: &str, wat: &str, exports: &[&str], legs: &[Leg]) -> (usize, Vec<String>) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let src = dir.join(format!("value_homes_{tag}.wat"));
    std::fs::write(&src, wat).unwrap();
    let wasm = wat::parse_str(wat).unwrap();
    let (mut cases, mut bad) = (0, Vec::new());
    for leg in legs {
        let out = dir.join(format!("value_homes_{tag}_{}.elf", leg.name));
        let flags: Vec<&str> = leg.flags.iter().copied().chain(["--all-exports"]).collect();
        let run = compile(&src, &flags, &out).unwrap();
        assert!(run.status.success(), "{tag} {}: {}", leg.name, run.stderr);
        let mut image = leg
            .image
            .then(|| BootedImage::boot(&out, leg.cpu, false).expect("image boots"));
        for export in exports {
            let sig = export_signature(&wasm, export).unwrap();
            for v in VECTORS {
                let args = v.map(WasmValue::I32);
                let verdict = match &mut image {
                    Some(img) => {
                        let want =
                            reference::run(&wasm, export, &args, FUEL, &Imports::new()).unwrap();
                        let got = img.call(export, &sig, &args, FUEL as usize).unwrap();
                        verdict(&want.outcome, &got.outcome)
                    }
                    None => {
                        run_hosted(
                            &wasm,
                            run.object.as_ref().unwrap(),
                            &[(export, &args)],
                            FUEL,
                            &Imports::new(),
                            &HostConfig::new(leg.cpu, 0x2000_0000),
                        )
                        .unwrap()
                        .remove(0)
                        .verdict
                    }
                };
                cases += 1;
                if !matches!(verdict, Verdict::Agree) {
                    bad.push(format!("{} {export}{v:?}: {verdict:?}", leg.name));
                }
            }
        }
    }
    (cases, bad)
}

fn check(tag: &str, wat: &str, exports: &[&str], legs: &[Leg]) {
    let (cases, bad) = differences(tag, wat, exports, legs);
    assert_eq!(cases, exports.len() * VECTORS.len() * legs.len());
    assert!(
        bad.is_empty(),
        "{} of {cases} differ:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

/// A value waits on the operand stack while an `if`, `block` or `loop` runs.
/// Whichever way control takes, it is found again at the end.
#[test]
fn a_waiting_value_survives_a_block() {
    let work = |n: i32| {
        (0..n).fold("(local.get 1)".to_string(), |e, k| {
            format!(
                "(i64.add (i64.mul {e} (i64.const {})) (i64.xor (local.get 1) (local.get 2)))",
                k + 3
            )
        })
    };
    let heavy = work(3);
    let wat = format!(
        r#"(module (memory 1)
  (func $then (param i32 i64 i64) (result i64)
    (i64.sub (i64.add (local.get 1) (local.get 2))
      (if (result i64) (local.get 0) (then {heavy}) (else (i64.const 1)))))
  (func $fold (param i64) (result i32)
    (i32.xor (i32.wrap_i64 (local.get 0)) (i32.wrap_i64 (i64.shr_u (local.get 0) (i64.const 32)))))
  (func (export "then") (param i32 i32) (result i32)
    (call $fold (call $then (local.get 1) (i64.extend_i32_s (local.get 0)) (i64.const 0x123456789)))))"#
    );
    check("waiting", &wat, &["then"], LEGS);
}

/// A load is the last operation of a block, and a parameter is read after it.
#[test]
fn a_load_at_the_end_of_a_block_keeps_the_parameters() {
    let loads = [
        ("w", "i32.load"),
        ("bu", "i32.load8_u"),
        ("bs", "i32.load8_s"),
        ("hu", "i32.load16_u"),
        ("hs", "i32.load16_s"),
    ];
    let funcs: String = loads
        .iter()
        .map(|(n, op)| {
            format!(
                r#"
  (func (export "{n}_block") (param i32 i32) (result i32)
    (i32.sub (block (result i32) ({op} (i32.const 16))) (local.get 0)))
  (func (export "{n}_else") (param i32 i32) (result i32)
    (i32.sub (if (result i32) (local.get 1) (then (i32.const 7)) (else ({op} (i32.const 16))))
      (local.get 0)))"#
            )
        })
        .collect();
    let wat = format!(r#"(module (memory 1) {funcs})"#);
    let names: Vec<String> = loads
        .iter()
        .flat_map(|(n, _)| [format!("{n}_block"), format!("{n}_else")])
        .collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    check("end", &wat, &names, LEGS);
}

/// The function's result is read once more at its end, after other values were
/// produced.
#[test]
fn the_result_is_the_top_of_the_stack() {
    let wat = r#"(module (memory 1) (global $g (mut i32) (i32.const 77))
  (func (export "global") (param i32 i32) (result i32)
    (global.set $g (i32.sub (local.get 0) (i32.const 7))) (local.get 0))
  (func (export "store") (param i32 i32) (result i32)
    (i32.store (i32.const 16) (i32.sub (local.get 0) (i32.const 7))) (local.get 0))
  (func (export "const") (param i32 i32) (result i32)
    (i32.store (i32.const 16) (local.get 0)) (i32.store (i32.const 20) (i32.const 65535))
    (local.get 0))
  (func (export "second") (param i32 i32) (result i32)
    (i32.store (i32.const 12) (i32.add (local.get 0) (local.get 1)))
    (i32.store (i32.const 16) (i32.const 65535)) (local.get 1)))"#;
    // The images only: an object's global needs the embedder's table.
    check(
        "result",
        wat,
        &["global", "store", "const", "second"],
        &LEGS[..3],
    );
}

/// Several constants are live, and a store lies outside linear memory.
#[test]
fn a_bounds_check_keeps_its_memory_size() {
    let wat = r#"(module (memory 1 1)
  (func (export "inside") (param i32 i32) (result i32)
    (i32.store (i32.const 0) (i32.const 0)) (i32.store (i32.const 4) (i32.const 0))
    (i32.store (i32.const 8) (i32.const 0)) (i32.store (i32.const 12) (i32.const 0))
    (i32.load (i32.const 12)))
  (func (export "outside") (param i32 i32) (result i32)
    (drop (i32.const 5)) (i32.store (i32.const 0) (i32.const 0))
    (i32.store (i32.const 4) (i32.const 0)) (i32.store (i32.const 8) (i32.const 0x7fffffff))
    (i32.store (i32.const 65536) (i32.const 7)) (i32.const 1)))"#;
    check("size", wat, &["inside", "outside"], &LEGS[1..2]);
}

/// A local is assigned while another value waits, and a function has more
/// locals than registers set aside for them.
#[test]
fn assigning_a_local_keeps_other_values() {
    let wat = r#"(module (memory 1)
  (func (export "waits") (param i32 i32) (result i32) (local i32)
    (i32.sub (i32.const 100) (local.tee 2 (local.get 0))))
  (func (export "product") (param i32 i32) (result i32) (local i32 i32)
    (i32.sub (i32.mul (local.get 0) (i32.const 3)) (local.tee 3 (local.get 1))))
  (func (export "five") (param i32 i32) (result i32) (local i32 i32 i32 i32 i32)
    (local.set 2 (local.get 0)) (local.set 6 (i32.const 9))
    (i32.add (local.get 2) (local.get 6)))
  (func (export "address") (param i32 i32) (result i32) (local i32)
    (i32.store (i32.const 16) (local.tee 2 (i32.const 64)))
    (i32.add (i32.load (i32.const 16)) (local.get 2))))"#;
    check(
        "locals",
        wat,
        &["waits", "product", "five", "address"],
        LEGS,
    );
}

/// The halves of an `if`'s i64 result move between overlapping register pairs.
/// How many values come before the `if` decides which registers are used, so
/// every number up to eight is tried.
#[test]
fn the_halves_of_a_result_move_together() {
    const THEN: [&str; 3] = [
        "(local.get 2)",
        "(i64.const 0x500000006)",
        "(i64.extend_i32_u (local.get 1))",
    ];
    let mut funcs = String::new();
    let mut exports = Vec::new();
    for before in 1..=8 {
        for (k, then) in THEN.iter().enumerate() {
            let stores: String = (0..before)
                .map(|i| format!("(i32.store (i32.const {}) (local.get 1))", 4 * i))
                .collect();
            let name = format!("p{before}_{k}");
            funcs += &format!(
                "(func $w{name} (param i32 i32) (result i64) (local i64) {stores}
                   (if (result i64) (local.get 0) (then {then})
                     (else (call $nine (i64.const 1)))))
                 (func (export \"{name}\") (param i32 i32) (result i32) (local i64)
                   (local.set 2 (call $w{name} (local.get 0) (local.get 1)))
                   (i32.add (i32.wrap_i64 (local.get 2))
                     (i32.mul (i32.const 1000)
                       (i32.wrap_i64 (i64.shr_u (local.get 2) (i64.const 32))))))\n"
            );
            exports.push(name);
        }
    }
    let wat =
        format!("(module (memory 1) (func $nine (param i64) (result i64) (i64.const 9))\n{funcs})");
    let exports: Vec<&str> = exports.iter().map(String::as_str).collect();
    check("halves", &wat, &exports, LEGS);
}

/// An i64 result waits while a `br_if` takes its condition off the stack.
#[test]
fn both_halves_of_a_result_are_returned() {
    let wat = r#"(module
  (func $wide (param i32) (result i64)
    (i64.const 0x1122334455667788) (block (br_if 0 (local.get 0))))
  (func (export "low") (param i32 i32) (result i32) (i32.wrap_i64 (call $wide (local.get 1))))
  (func (export "high") (param i32 i32) (result i32)
    (i32.wrap_i64 (i64.shr_u (call $wide (local.get 1)) (i64.const 32)))))"#;
    check("low", wat, &["low", "high"], LEGS);
}

/// A branch jumps over the only assignment of a local.
#[test]
fn a_local_set_on_one_path_is_zero_on_the_other() {
    let wat = r#"(module (memory 1)
  (func (export "skipped") (param i32 i32) (result i32) (local i32)
    (block (br_if 0 (local.get 0)) (br_if 0 (local.get 0)) (local.set 2 (i32.const 7)))
    (local.get 2))
  (func (export "arm") (param i32 i32) (result i32) (local i32)
    (i32.store (i32.const 16) (i32.mul (local.get 0) (i32.const 3)))
    (if (local.get 1) (then (local.set 2 (i32.const 9))))
    (i32.add (local.get 2) (local.get 0)))
  (func $one (param i32) (result i32) (local i32)
    (block (br_if 0 (local.get 0)) (br_if 0 (local.get 0)) (local.set 1 (i32.const 7)))
    (local.get 1))
  (func (export "one") (param i32 i32) (result i32) (call $one (local.get 0))))"#;
    check("unset", wat, &["skipped", "arm", "one"], LEGS);
}

/// More constants are live than registers are free, and the value pushed out is
/// read by an operation that needs no register of its own.
#[test]
fn a_constant_does_not_push_a_value_out() {
    let fill = "(i32.store (i32.const 4) (i32.const 1)) \
        (i32.store (i32.const 8) (i32.const 2)) \
        (i32.store (i32.const 12) (i32.const 3)) \
        (i32.store (i32.const 16) (i32.const 4)) \
        (i32.store (i32.const 20) (i32.const 5))";
    let wat = format!(
        r#"(module (memory 1) (global $g (mut i32) (i32.const 0))
  (func (export "global") (param i32 i32) (result i32)
    (call $set) (global.get $g))
  (func $set (i32.const 1234) {fill} global.set $g)
  (func (export "address") (param i32 i32) (result i32)
    (i32.store (i32.const 100) (i32.const 0)) (call $store) (i32.load (i32.const 100)))
  (func $store (i32.const 100) {fill} (i32.const 7) i32.store)
  (func (export "branch") (param i32 i32) (result i32)
    (i32.store (i32.const 200) (i32.const 0)) (call $skip) (i32.load (i32.const 200)))
  (func $skip (block (i32.const 0) (global.set $g (i32.const 1)) {fill} br_if 0
    (i32.store (i32.const 200) (i32.const 55))))
  (func $result (param i32) (result i32)
    (i32.const 1234) {fill} (block (br_if 0 (local.get 0))))
  (func (export "result") (param i32 i32) (result i32) (call $result (local.get 1))))"#
    );
    // The images only: an object's global needs the embedder's table.
    check(
        "evict",
        &wat,
        &["global", "address", "branch", "result"],
        &LEGS[..3],
    );
}

/// The second round of a loop reads a local assigned further down in the first.
/// Such a local can be read unassigned too, so the rule of the test
/// `a_local_set_on_one_path_is_zero_on_the_other` covers it as well: this test
/// is red only with both rules taken out.
#[test]
fn a_local_keeps_its_value_around_a_loop() {
    let wat = r#"(module (memory 1) (global $h (mut i32) (i32.const 0))
  (func $f (param i32) (local $x i32) (drop (local.get 0))
    (loop $l (drop (i32.const 99))
      (block (br_if 0 (global.get $h)) (local.set $x (local.get 0)))
      (i32.store (i32.const 68) (local.get $x))
      (i32.eqz (global.get $h)) (global.set $h (i32.const 1)) (br_if $l)))
  (func (export "round") (param i32 i32) (result i32)
    (global.set $h (i32.const 0)) (call $f (local.get 0)) (i32.load (i32.const 68))))"#;
    // The images only: an object's global needs the embedder's table.
    check("loop", wat, &["round"], &LEGS[..3]);
}

/// The optimizing path keeps a condition in a local 255 of its own.
#[test]
fn a_function_with_256_locals_keeps_them_apart() {
    let many = "i32 ".repeat(255);
    let wat = format!(
        r#"(module (memory 1)
  (func $base (param i32) (local {many}) (local.set 255 (local.get 0))
    (i32.store (i32.const 4) (i32.const 1)) (i32.store (i32.const 8) (i32.const 2)))
  (func (export "base") (param i32 i32) (result i32)
    (i32.store (i32.const 8) (i32.const 0)) (call $base (i32.const 512))
    (i32.load (i32.const 8))))"#
    );
    check("many", &wat, &["base"], LEGS);
}

/// A float was saved to the stack before an `if`, and is on top again at its end.
#[test]
fn a_float_saved_before_an_if_stays_saved() {
    // One value more than the double registers hold.
    let legs = [Leg {
        name: "object-m7dp",
        flags: &["--target", "cortex-m7dp", "--relocatable"],
        cpu: Cpu::CortexM7F,
        image: false,
    }];
    let wat = r#"(module (func (export "sum") (param i32 i32) (result i32)
  (f64.convert_i32_s (local.get 0)) (f64.convert_i32_s (local.get 0)) (block)
  (f64.convert_i32_s (local.get 0))
  (f64.gt (f64.convert_i32_s (local.get 1)) (f64.add (f64.convert_i32_s (local.get 1))
    (f64.add (f64.convert_i32_s (local.get 1)) (f64.add (f64.convert_i32_s (local.get 1))
      (f64.add (f64.convert_i32_s (local.get 1)) (f64.convert_i32_s (local.get 1)))))))
  (if (then nop)) f64.add f64.add i32.trunc_sat_f64_s))"#;
    check("reload", wat, &["sum"], &legs);
}

/// An `if` with parameters and no `else` needs registers at its own end.
#[test]
fn an_if_without_else_keeps_what_waits() {
    let wat = r#"(module (memory 1) (func (export "f") (param i32 i32) (result i32) (local i32)
  (local.set 2 (i32.add (local.get 0) (i32.const 5)))
  (i32.mul (local.get 0) (i32.const 3)) (i32.mul (local.get 0) (i32.const 4))
  (i32.mul (local.get 0) (i32.const 5)) (i32.mul (local.get 0) (i32.const 6))
  (i32.mul (local.get 0) (i32.const 7)) (call $g (local.get 0) (local.get 1) (local.get 2))
  i32.sub i32.sub i32.sub i32.sub i32.sub)
 (func $g (param i32 i32 i32) (result i32)
  (i32.mul (local.get 0) (i32.const 3)) (i32.mul (local.get 0) (i32.const 4))
  (i32.mul (local.get 0) (i32.const 5)) (i32.mul (local.get 0) (i32.const 6))
  (i32.mul (local.get 0) (i32.const 7)) (local.get 0) (local.get 0)
  (if (param i32 i32) (result i32 i32) (local.get 1) (then drop (local.get 2)))
  i32.sub i32.sub i32.sub i32.sub i32.sub i32.sub
  (i32.add (i32.add (local.get 0) (local.get 1))) (i32.add (local.get 2))))"#;
    // Objects only: a block with parameters needs the direct selector.
    check("paramif", wat, &["f"], &LEGS[3..]);
}

/// A 64-bit parameter is assigned while a value waits in one of its registers.
#[test]
fn assigning_a_wide_parameter_keeps_other_values() {
    let wat = r#"(module
  (func $f (param i64 i32) (result i32)
    (i32.mul (local.get 1) (i32.const 3)) (i32.mul (local.get 1) (i32.const 4))
    (i32.mul (local.get 1) (i32.const 5)) (i32.mul (local.get 1) (i32.const 6))
    (local.set 0 (i64.const 0x1111111122222222)) i32.sub i32.sub i32.sub)
  (func (export "set") (param i32 i32) (result i32)
    (call $f (i64.extend_i32_u (local.get 1)) (local.get 0)))
  (func $t (param i64) (result i32) (local i32)
    (local.set 1 (i32.wrap_i64 (local.get 0)))
    (i32.mul (local.get 1) (i32.const 3)) (i32.mul (local.get 1) (i32.const 4))
    (i32.mul (local.get 1) (i32.const 5)) (i32.mul (local.get 1) (i32.const 6))
    (i32.wrap_i64 (local.tee 0 (i64.const 0x1111111122222222))) i32.sub i32.sub i32.sub i32.sub)
  (func (export "tee") (param i32 i32) (result i32)
    (call $t (i64.extend_i32_u (local.get 0)))))"#;
    check("pair", wat, &["set", "tee"], LEGS);
}

/// A call's result waits while a branch out of the block writes the block's result.
#[test]
fn a_call_result_stays_out_of_a_blocks_register() {
    let wat = r#"(module (func $h (param i32) (result i32) (i32.add (local.get 0) (i32.const 1000)))
  (func (export "f") (param i32 i32) (result i32) (drop (i32.const 7))
    (block (result i32)
      (drop (br_if 0 (i32.mul (local.get 0) (i32.const 3)) (i32.eq (local.get 1) (i32.const 99))))
      (call $h (local.get 1))
      (block (br_if 1 (i32.const 1234) (i32.eq (local.get 1) (i32.const 98))) drop))))"#;
    check("call", wat, &["f"], LEGS);
}

/// An i32 waits across an `if` that makes an i64, and is then assigned to a
/// parameter. The parameter is still 32 bits wide, so the next one is free.
#[test]
fn a_parameter_keeps_its_declared_width() {
    let wat = r#"(module
  (func (export "early") (param i32 i32) (result i32) (call $g (local.get 0) (local.get 1)) i32.wrap_i64)
  (func $g (param i32 i32) (result i64) (i32.add (local.get 1) (i32.const 3))
    (if (i32.eqz (local.get 0)) (then (return (i64.const 5))))
    (local.set 0) (local.set 1 (i32.const 4))
    (i64.extend_i32_u (i32.sub (local.get 0) (local.get 1))))
  (func (export "arms") (param i32 i32) (result i32) (local i64) (local.get 1)
    (local.set 2 (if (result i64) (local.get 0) (then (i64.const 1)) (else (i64.const 2))))
    (local.set 0) (local.set 1 (local.get 0))
    (i32.add (i32.sub (local.get 0) (i32.mul (local.get 1) (i32.const 5))) (i32.wrap_i64 (local.get 2)))))"#;
    check("width", wat, &["early", "arms"], LEGS);
}

/// A `br_if` back to a loop with a parameter is not taken, and the parameter
/// still waits.
#[test]
fn a_back_edge_not_taken_changes_nothing() {
    let wat = r#"(module (func (export "f") (param i32 i32) (result i32) (local.get 0)
  (loop (param i32) (result i32) (drop (br_if 0 (i32.const 1234) (i32.const 0))))))"#;
    // Objects only: a loop with a parameter needs the direct selector.
    check("back", wat, &["f"], &LEGS[3..]);
}

/// Register pairs can run out in a function that names no i64 operation: here
/// the pairs come from an i64 global and from a `select` of doubles. The values
/// stored then stay off the parameters' places in the frame.
// rivet: verifies RQ-93-SPILLAREA
#[test]
fn values_stored_for_want_of_registers_stay_in_their_area() {
    let global = r#"(module (memory 1) (global $q (mut i64) (i64.const 0x1234567890))
  (func $sum (param i64 i64 i64 i64 i64 i64) (result i32)
    (i32.wrap_i64 (i64.add (i64.add (i64.add (local.get 0) (local.get 1))
      (i64.add (local.get 2) (local.get 3))) (i64.add (local.get 4) (local.get 5)))))
  (func (export "global") (param i32 i32) (result i32)
    (i32.add
      (call $sum (global.get $q) (global.get $q) (global.get $q) (global.get $q)
        (global.get $q) (global.get $q))
      (i32.sub (local.get 0) (local.get 1)))))"#;
    // Images only: an object refuses a global with a start value, and the
    // object harness runs no module that has a global.
    let images = LEGS.iter().filter(|l| l.image).copied().collect::<Vec<_>>();
    check("area_global", global, &["global"], &images);
    // The smallest one: five waiting values, then one i64 global.
    let small = r#"(module (memory 1) (global $q (mut i64) (i64.const 0))
  (func $low (param i64) (result i32) (i32.wrap_i64 (local.get 0)))
  (func (export "small") (param i32 i32) (result i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (i32.load (i32.const 8))
    (i32.load (i32.const 12)) (i32.load (i32.const 16))
    (call $low (global.get $q))
    i32.add i32.add i32.add i32.add i32.add (i32.sub (local.get 0))))"#;
    check("area_small", small, &["small"], &images);
    let double = r#"(module (memory 1)
  (func $id (param i32) (result i32) (local.get 0))
  (func $mix (param i32 i32 i32) (result i32)
    (i32.add (call $id (local.get 0)) (i32.const 1))
    (i32.add (local.get 1) (i32.const 2))
    (i32.xor (local.get 1) (local.get 2))
    (i32.xor (local.get 0) (local.get 2))
    (i32.add (local.get 0) (i32.const 9))
    (i32.trunc_sat_f64_s (select (f64.convert_i32_s (local.get 0))
      (f64.convert_i32_s (local.get 1)) (local.get 2)))
    i32.add i32.add i32.add i32.add i32.add (i32.sub (local.get 0)))
  (func (export "double") (param i32 i32) (result i32)
    (call $mix (local.get 0) (local.get 1) (i32.const 2147483647))))"#;
    let legs = [Leg {
        name: "object-m7dp",
        flags: &["--target", "cortex-m7dp", "--relocatable"],
        cpu: Cpu::CortexM7F,
        image: false,
    }];
    check("area_double", double, &["double"], &legs);
}
