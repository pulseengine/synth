// rivet: verifies RQ-93-SEGOFFSET
// rivet: verifies RQ-93-TABLEINIT
//! Start values of memories and tables that are not single constants: a data
//! segment's address is evaluated whole or the module is refused, a table with
//! a start value for all entries is refused, and so is an element segment that
//! does not fit its table (wasm traps at instantiation).

use object::{Object, ObjectSection};
use std::path::PathBuf;
use std::process::{Command, Output};

const SYNTH: &str = env!("CARGO_BIN_EXE_synth");

const SELF_ARM: &[&str] = &["--target", "cortex-m4f", "--cortex-m", "--all-exports"];
const RELOC: &[&str] = &["--target", "cortex-m4f", "--relocatable", "--all-exports"];
const EMBEDDER: &[&str] = &[
    "--target",
    "cortex-m4f",
    "--relocatable",
    "--all-exports",
    "--embedder-data-init",
];
const A64: &[&str] = &["-b", "aarch64", "--relocatable", "--all-exports"];
const RV32: &[&str] = &[
    "-b",
    "riscv",
    "--target",
    "rv32imac",
    "--relocatable",
    "--all-exports",
];

fn compile(tag: &str, wat: &str, flags: &[&str]) -> (Output, PathBuf) {
    compile_as("m.wat", tag, wat, flags)
}

fn compile_as(file: &str, tag: &str, wat: &str, flags: &[&str]) -> (Output, PathBuf) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("segment-start-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (src, out) = (dir.join(file), dir.join("m.o"));
    std::fs::write(&src, wat).unwrap();
    let _ = std::fs::remove_file(&out);
    let o = Command::new(SYNTH)
        .arg("compile")
        .arg(&src)
        .arg("-o")
        .arg(&out)
        .args(flags)
        .output()
        .expect("run synth");
    (o, out)
}

fn text(o: &Output) -> String {
    let all = [&o.stdout[..], &o.stderr[..]].concat();
    String::from_utf8_lossy(&all).into_owned()
}

fn accepted(tag: &str, wat: &str, flags: &[&str]) -> (String, Vec<u8>) {
    let (o, out) = compile(tag, wat, flags);
    assert!(o.status.success(), "{tag}: {}", text(&o));
    (text(&o), std::fs::read(out).unwrap())
}

fn refused(tag: &str, wat: &str, flags: &[&str], why: &str) {
    let (o, out) = compile(tag, wat, flags);
    assert!(!o.status.success(), "{tag}: compiled, expected a refusal");
    assert!(text(&o).contains(why), "{tag}: {}", text(&o));
    assert!(!out.exists(), "{tag}: an object was written");
}

/// A module that loads the byte at address 16; `pre` goes before the segment.
fn data(pre: &str, offset: &str) -> String {
    format!(
        r#"(module {pre} (memory 1) (data (offset {offset}) "\2a")
          (func (export "run") (result i32) (i32.load8_u (i32.const 16))))"#
    )
}

const LOCAL_GLOBAL: &str = "(global $b i32 (i32.const 16))";
const IMPORTED_GLOBAL: &str = r#"(import "env" "b" (global $b i32))"#;
const ADD: &str = "(i32.add (i32.const 8) (i32.const 8))";

/// The offsets that all mean address 16.
fn sixteen() -> [(&'static str, String); 3] {
    [
        ("sum", data("", ADD)),
        ("global", data(LOCAL_GLOBAL, "(global.get $b)")),
        (
            "global-sum",
            data(
                "(global $b i32 (i32.const 12))",
                "(i32.add (global.get $b) (i32.const 4))",
            ),
        ),
    ]
}

/// A computed address gives the same file as the constant 16. The self-contained
/// ARM image and the RV32 object placed `sum` at 8 before, and dropped the
/// segment of `global`.
#[test]
fn a_computed_data_address_is_the_same_as_its_value() {
    for (leg, flags) in [("arm", SELF_ARM), ("rv32", RV32), ("a64", A64)] {
        let tag = |t: &str| format!("same-{leg}-{t}");
        let (_, want) = accepted(&tag("const"), &data("", "(i32.const 16)"), flags);
        for (name, wat) in sixteen() {
            let (_, got) = accepted(&tag(name), &wat, flags);
            if name == "sum" {
                assert!(got == want, "{leg} {name}: differs from the constant");
            }
            let (_, wrong) = accepted(&tag("eight"), &data("", "(i32.const 8)"), flags);
            assert!(got != wrong, "{leg} {name}: placed at 8");
        }
    }
}

/// The RV32 records are [offset, length, bytes].
#[test]
fn rv32_records_carry_the_computed_address() {
    for (name, wat) in sixteen() {
        let (_, obj) = accepted(&format!("rec-{name}"), &wat, RV32);
        let f = object::File::parse(&*obj).unwrap();
        let sec = f.section_by_name(".wasm_data").expect(".wasm_data");
        let want = [16, 0, 0, 0, 1, 0, 0, 0, 0x2a];
        assert_eq!(&sec.data().unwrap()[..want.len()], want, "{name}");
    }
}

/// Only the embedder knows an imported global, so nothing here can place the
/// segment.
#[test]
fn an_address_from_an_imported_global_is_refused() {
    let wat = data(IMPORTED_GLOBAL, "(global.get $b)");
    for (leg, flags) in [
        ("arm", SELF_ARM),
        ("reloc", RELOC),
        ("rv32", RV32),
        ("a64", A64),
    ] {
        refused(
            &format!("import-{leg}"),
            &wat,
            flags,
            "non-constant offset expression",
        );
    }
}

/// `--embedder-data-init` leaves the segments to the embedder, who has to
/// evaluate the address; the warning names the segment.
#[test]
fn embedder_data_init_warns_about_a_computed_address() {
    let warn = "has a computed offset";
    let (log, _) = accepted("warn-sum", &data("", ADD), EMBEDDER);
    assert!(
        log.contains("data segment 0 of memory 0") && log.contains(warn),
        "{log}"
    );
    assert!(log.contains("Its value is 16."), "{log}");
    let wat = data(IMPORTED_GLOBAL, "(global.get $b)");
    let (log, _) = accepted("warn-import", &wat, EMBEDDER);
    assert!(log.contains("only the embedder knows it"), "{log}");
    let (log, _) = accepted("warn-const", &data("", "(i32.const 16)"), EMBEDDER);
    assert!(!log.contains(warn), "{log}");
}

fn table(decl: &str) -> String {
    format!(
        "(module (type $t (func (result i32))) (func $f (result i32) i32.const 42) {decl}
          (func (export \"run\") (result i32) (call_indirect (type $t) (i32.const 1))))"
    )
}

const LEGS: [(&str, &[&str]); 4] = [
    ("arm", SELF_ARM),
    ("reloc", EMBEDDER),
    ("rv32", RV32),
    ("a64", A64),
];

#[test]
fn a_table_start_value_is_refused() {
    let wat = table("(table 2 funcref (ref.func $f))");
    for (leg, flags) in LEGS {
        refused(
            &format!("init-{leg}"),
            &wat,
            flags,
            "table 0 has a start value",
        );
    }
    // A null start value is what the table holds anyway.
    let wat = table("(table 2 funcref (ref.null func)) (elem (i32.const 0) func $f $f)");
    accepted("init-null", &wat, SELF_ARM);
}

#[test]
fn an_element_segment_outside_its_table_is_refused() {
    for (name, elem) in [
        ("over", "(elem (i32.const 1) func $f $f)"),
        ("behind", "(elem (i32.const 2) func $f)"),
        ("empty", "(elem (i32.const 3) func)"),
        ("negative", "(elem (i32.const -1) func $f)"),
        (
            "sum",
            "(elem (offset (i32.add (i32.const 1) (i32.const 1))) func $f)",
        ),
        ("exprs", "(elem (i32.const 2) funcref (ref.func $f))"),
    ] {
        let wat = table(&format!("(table 2 funcref) {elem}"));
        for (leg, flags) in LEGS {
            refused(
                &format!("elem-{name}-{leg}"),
                &wat,
                flags,
                "element segment 0",
            );
        }
    }
    for (name, elem) in [
        ("full", "(elem (i32.const 0) func $f $f)"),
        ("last", "(elem (i32.const 1) func $f)"),
        (
            "empty-end",
            "(elem (i32.const 1) func $f) (elem (i32.const 2) func)",
        ),
    ] {
        let wat = table(&format!("(table 2 funcref) {elem}"));
        accepted(&format!("elem-{name}"), &wat, SELF_ARM);
    }
}

/// An element segment at a global the module defines is placed like a constant.
#[test]
fn an_element_segment_at_a_defined_global_is_placed() {
    let wat = |g: &str, at: &str| table(&format!("{g} (table 2 funcref) (elem {at} func $f)"));
    let one = "(global $one i32 (i32.const 1))";
    let (_, want) = accepted("elem-global-const", &wat(one, "(i32.const 1)"), SELF_ARM);
    let (_, got) = accepted("elem-global", &wat(one, "(global.get $one)"), SELF_ARM);
    assert!(got == want, "differs from the constant");
    refused(
        "elem-global-over",
        &wat("(global $two i32 (i32.const 2))", "(global.get $two)"),
        SELF_ARM,
        "element segment 0",
    );
}

/// The limit of a 64-bit table counts too.
#[test]
fn an_element_segment_outside_a_64_bit_table_is_refused() {
    let wat = |at: &str| {
        format!(
            "(module (func $f) (table i64 2 funcref) (elem (i64.const {at}) func $f)
              (func (export \"run\") (result i32) (i32.const 7)))"
        )
    };
    for (leg, flags) in LEGS {
        accepted(&format!("t64-in-{leg}"), &wat("1"), flags);
        for (name, at) in [("over", "2"), ("negative", "-1")] {
            refused(
                &format!("t64-{name}-{leg}"),
                &wat(at),
                flags,
                "element segment 0",
            );
        }
    }
}

/// In a `.wast` with several modules, a module synth cannot place refuses the
/// whole file. Passing over it would leave its functions out with exit 0.
#[test]
fn a_module_of_a_wast_is_never_passed_over() {
    let first = "(module (func (export \"a\") (result i32) (i32.const 1)))";
    let all: Vec<_> = LEGS.into_iter().chain([("plain-reloc", RELOC)]).collect();
    for (name, second, why) in [
        (
            "init",
            table("(table 2 funcref (ref.func $f))"),
            "module 1 of the .wast",
        ),
        (
            "elem",
            table("(table 2 funcref) (elem (i32.const 5) func $f)"),
            "module 1 of the .wast",
        ),
        (
            "import",
            data(IMPORTED_GLOBAL, "(global.get $b)"),
            "non-constant offset expression",
        ),
    ] {
        for (leg, flags) in &all {
            let tag = format!("wast-{name}-{leg}");
            let (o, out) = compile_as("m.wast", &tag, &format!("{first}\n{second}"), flags);
            assert!(!o.status.success(), "{tag}: compiled, expected a refusal");
            assert!(text(&o).contains(why), "{tag}: {}", text(&o));
            assert!(!out.exists(), "{tag}: an object was written");
        }
    }
    // --func-name picks one module; it must not skip to a later one.
    let wat = format!(
        "{}\n(module (func (export \"run\") (result i32) (i32.const 22)))",
        table("(table 2 funcref (ref.func $f))")
    );
    for backend in ["aarch64", "riscv"] {
        let flags = ["-b", backend, "--func-name", "run"];
        let tag = format!("wast-pick-{backend}");
        let (o, out) = compile_as("m.wast", &tag, &wat, &flags);
        assert!(!o.status.success(), "{tag}: compiled, expected a refusal");
        assert!(text(&o).contains("module 0 of the .wast"), "{}", text(&o));
        assert!(!out.exists(), "{tag}: an object was written");
    }
}

/// Where the object carries the segment, the embedder has nothing to evaluate.
#[test]
fn no_embedder_warning_where_the_object_carries_the_segment() {
    let memory1 = r#"(module (memory 1) (memory 1)
        (data (memory 1) (offset (i32.add (i32.const 8) (i32.const 8))) "\2a")
        (func (export "run") (result i32) (i32.load8_u 1 (i32.const 16))))"#;
    let single = data("", ADD);
    let native = [EMBEDDER, &["--native-pointer-abi"]].concat();
    for (leg, wat, flags) in [
        ("arm", &single[..], SELF_ARM),
        ("rv32", &single, RV32),
        ("a64", &single, A64),
        ("memory1", memory1, EMBEDDER),
        ("native", &single, &native),
    ] {
        let mut flags = flags.to_vec();
        if !flags.contains(&"--embedder-data-init") {
            flags.push("--embedder-data-init");
        }
        let (log, _) = accepted(&format!("quiet-{leg}"), wat, &flags);
        assert!(!log.contains("has a computed offset"), "{leg}: {log}");
    }
}

/// The single-function and the Mach-O object of AArch64 place it as well.
#[test]
fn a64_func_name_and_mach_o_place_a_computed_address() {
    for (leg, flags) in [
        ("name", &["-b", "aarch64", "--func-name", "run"][..]),
        (
            "macho",
            &["-b", "aarch64", "--all-exports", "--object-format", "macho"],
        ),
    ] {
        let one = |name: &str, at: &str| accepted(&format!("{leg}-{name}"), &data("", at), flags).1;
        let sum = one("sum", ADD);
        assert!(sum == one("16", "(i32.const 16)"), "{leg}: not at 16");
        assert!(sum != one("8", "(i32.const 8)"), "{leg}: at 8");
        let wat = data(IMPORTED_GLOBAL, "(global.get $b)");
        let why = "non-constant offset expression";
        refused(&format!("{leg}-import"), &wat, flags, why);
    }
}
