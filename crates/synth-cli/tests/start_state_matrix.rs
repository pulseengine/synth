// rivet: verifies RQ-93-STARTMATRIX
//! What a wasm module holds before its first call (data segments, table entries,
//! globals, the start function) against every output path of `synth compile`.
//!
//! Each cell compiles two modules that differ only in that start value. When
//! synth accepts both and the two files are the same, the value was lost, and
//! the test fails, whatever the table says. This shows that the output depends
//! on the value. That it is the RIGHT value is shown by the execution oracles
//! (`data_offset_oracle`, `aarch64_data_segments_kiln_oracle`).
//!
//! Not covered: the awsm and wasker backends (external compilers) and `--loom`.

use std::path::Path;
use std::process::Command;

const SYNTH: &str = env!("CARGO_BIN_EXE_synth");

const PATHS: [(&str, &str); 20] = [
    ("Cortex-M image", "-t cortex-m4f --all-exports"),
    ("Cortex-M image, default", "-t cortex-m4f"),
    (
        "Cortex-M image, one function",
        "-t cortex-m4f --cortex-m --func-name run",
    ),
    (
        "ARM relocatable",
        "-t cortex-m4f --relocatable --all-exports",
    ),
    (
        "ARM relocatable, one function",
        "-t cortex-m4f --relocatable --func-name run",
    ),
    (
        "ARM relocatable, embedder",
        "-t cortex-m4f --relocatable --all-exports --embedder-data-init --embedder-global-init",
    ),
    (
        "ARM native pointers",
        "-t cortex-m4f --relocatable --native-pointer-abi --all-exports",
    ),
    ("A32 image", "-t cortex-r5 --all-exports"),
    ("A32 image, one function", "-t cortex-r5 --func-name run"),
    (
        "A32 image, embedder",
        "-t cortex-r5 --all-exports --embedder-data-init --embedder-global-init",
    ),
    (
        "A32 one function, embedder",
        "-t cortex-r5 --func-name run --embedder-data-init --embedder-global-init",
    ),
    (
        "A32 relocatable",
        "-t cortex-r5 --relocatable --all-exports",
    ),
    ("RV32", "-b riscv -t rv32imac --all-exports"),
    ("RV32, one function", "-b riscv -t rv32imac --func-name run"),
    (
        "RV32 one function, embedder",
        "-b riscv -t rv32imac --func-name run --embedder-data-init",
    ),
    ("AArch64", "-b aarch64 --all-exports"),
    ("AArch64, one function", "-b aarch64 --func-name run"),
    (
        "AArch64 Mach-O",
        "-b aarch64 --all-exports --object-format macho",
    ),
    (
        "AArch64 Mach-O, one function",
        "-b aarch64 --func-name run --object-format macho",
    ),
    ("x86-64", "-b x86_64 --all-exports"),
];

/// A start value: its name, the module around `@`, and the two values for `@`.
const STARTS: [(&str, &str, [&str; 2]); 19] = [
    (
        "data, constant address",
        "(memory 1) (data (i32.const 16) \"@\") $LOAD",
        ["*", "+"],
    ),
    (
        "data, computed address",
        "(memory 1) (data (offset (i32.add (i32.const 8) (i32.const @))) \"*\") $LOAD",
        ["8", "7"],
    ),
    (
        "data at own global",
        "(memory 1) (global $b i32 (i32.const @)) (data (global.get $b) \"*\") $LOAD",
        ["16", "15"],
    ),
    (
        "data at imported global",
        "$IMPORT (memory 1) (data (global.get $i) \"@\") $LOAD",
        ["*", "+"],
    ),
    (
        "data in memory 1",
        "(memory 1) (memory 1) (data (memory 1) (i32.const 16) \"@\") (func (export \"run\") (result i32) (i32.load8_u 1 (i32.const 16)))",
        ["*", "+"],
    ),
    (
        "elements, constant",
        "$FUNCS (table 2 funcref) (elem (i32.const 0) @) $CALL",
        ["$f $g", "$g $f"],
    ),
    (
        "elements, expressions",
        "$FUNCS (table 2 funcref) (elem (i32.const 0) funcref @) $CALL",
        ["(ref.func $f) (ref.func $g)", "(ref.func $g) (ref.func $f)"],
    ),
    (
        "elements at own global",
        "$FUNCS (global $b i32 (i32.const 0)) (table 2 funcref) (elem (global.get $b) func @) $CALL",
        ["$f $g", "$g $f"],
    ),
    (
        "elements at imported global",
        "$IMPORT $FUNCS (table 2 funcref) (elem (global.get $i) func @) $CALL",
        ["$f $g", "$g $f"],
    ),
    (
        "elements in table 1",
        "$FUNCS (table 1 funcref) (table $u 2 funcref) (elem (table $u) (i32.const 0) func @) (func (export \"run\") (result i32) (call_indirect $u (type $t) (i32.const 1)))",
        ["$f $g", "$g $f"],
    ),
    (
        "table start value",
        "$FUNCS (table 2 funcref (ref.func @)) $CALL",
        ["$f", "$g"],
    ),
    (
        "global i32",
        "(global $g (mut i32) (i32.const @)) (func (export \"run\") (result i32) (global.get $g))",
        ["5", "6"],
    ),
    (
        "global i64",
        "(global $g (mut i64) (i64.const @)) (func (export \"run\") (result i64) (global.get $g))",
        ["5", "6"],
    ),
    (
        "global i64, high half",
        "(global $g (mut i64) (i64.const @)) (func (export \"run\") (result i64) (global.get $g))",
        ["0x500000000", "0x600000000"],
    ),
    (
        "global f32",
        "(global $g (mut f32) (f32.const @)) (func (export \"run\") (result f32) (global.get $g))",
        ["5", "6"],
    ),
    (
        "global f64",
        "(global $g (mut f64) (f64.const @)) (func (export \"run\") (result f64) (global.get $g))",
        ["5", "6"],
    ),
    (
        "global, computed",
        "(global $g (mut i32) (i32.add (i32.const 5) (i32.const @))) (func (export \"run\") (result i32) (global.get $g))",
        ["5", "6"],
    ),
    (
        "global from imported global",
        "$IMPORT (global $g (mut i32) (i32.add (global.get $i) (i32.const @))) (func (export \"run\") (result i32) (global.get $g))",
        ["5", "6"],
    ),
    (
        "start function",
        "(memory 1) (func $s (i32.store8 (i32.const 16) (i32.const @))) (start $s) $LOAD",
        ["5", "6"],
    ),
];

/// The input as text, as a binary, as a `.wast` with one module, and as a
/// `.wast` with a second module.
const INPUTS: [&str; 4] = ["wat", "wasm", "wast", "wast+1"];

/// One line per start value, one group per output path, one letter per input:
/// `P` placed, `r` refused without an object, `E` left to the embedder, who is
/// told so by a flag of the command or by docs/embedder-abi-relocatable-arm.md.
const EXPECTED: &str = include_str!("start_state_matrix.txt");

fn module(template: &str, value: &str) -> String {
    let body = template
        .replace('@', value)
        .replace("$LOAD", "(func (export \"run\") (result i32) (i32.load8_u (i32.const 16)))")
        .replace("$IMPORT", "(import \"e\" \"g\" (global $i i32))")
        .replace("$CALL", "(func (export \"run\") (result i32) (call_indirect (type $t) (i32.const 1)))")
        .replace("$FUNCS", "(type $t (func (result i32))) (func $f (result i32) (i32.const 42)) (func $g (result i32) (i32.const 43))");
    format!("(module {body})")
}

/// Exit status, the object if one was written, and the log.
fn compile(dir: &Path, wat: &str, input: &str, flags: &str) -> (bool, Option<Vec<u8>>, String) {
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(dir).unwrap();
    const OTHER: &str = "(module (func (export \"a\") (result i32) (i32.const 1)))";
    let (file, bytes) = match input {
        "wasm" => ("m.wasm", wat::parse_str(wat).unwrap()),
        "wat" => ("m.wat", wat.into()),
        "wast" => ("m.wast", wat.into()),
        // With --func-name the first module that has an export is compiled.
        _ if flags.contains("--func-name") => ("m.wast", format!("{wat}\n{OTHER}").into()),
        _ => ("m.wast", format!("{OTHER}\n{wat}").into()),
    };
    std::fs::write(dir.join(file), bytes).unwrap();
    let out = Command::new(SYNTH)
        .current_dir(dir)
        .args(["compile", file, "-o", "m.o"])
        .args(flags.split(' '))
        .output()
        .expect("run synth");
    let log = [&out.stdout[..], &out.stderr[..]].concat();
    let object = std::fs::read(dir.join("m.o")).ok();
    (
        out.status.success(),
        object,
        String::from_utf8_lossy(&log).into_owned(),
    )
}

/// The letter of one cell, or what is wrong with it.
fn cell(dir: &Path, start: usize, path: usize, input: &str) -> Result<char, String> {
    let ((name, template, values), (_, flags)) = (STARTS[start], PATHS[path]);
    let [a, b] = values.map(|v| compile(dir, &module(template, v), input, flags));
    match (a, b) {
        ((false, None, _), (false, None, _)) => Ok('r'),
        ((true, Some(a), _), (true, Some(b), _)) if a != b => Ok('P'),
        ((true, Some(_), _), (true, Some(_), _)) => {
            // Data and globals: an option of the command says it. Table entries:
            // the relocatable ARM contract, section `call_indirect`.
            let told = match name {
                n if n.starts_with("data") => flags.contains("--embedder-data-init"),
                n if n.starts_with("global") => flags.contains("--embedder-global-init"),
                n if n.starts_with("elements") => {
                    flags.contains("--relocatable") && !flags.contains("-b ")
                }
                _ => false,
            };
            if told {
                Ok('E')
            } else {
                Err("exit 0, but the start value is lost".into())
            }
        }
        (a, b) => Err(format!(
            "exit status and object do not fit: {} {} / {} {}\n{}{}",
            a.0,
            a.1.is_some(),
            b.0,
            b.1.is_some(),
            a.2,
            b.2
        )),
    }
}

// rivet: verifies RQ-93-DATADROP
#[test]
fn no_start_value_is_lost_on_any_output_path() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("start-{}", std::process::id()));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let rows = std::sync::Mutex::new(vec![String::new(); STARTS.len()]);
    let wrong = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for worker in 0..4 {
            let (root, next, rows, wrong) = (&root, &next, &rows, &wrong);
            scope.spawn(move || {
                loop {
                    let s = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if s >= STARTS.len() {
                        break;
                    }
                    let mut groups = Vec::new();
                    for (p, (path, _)) in PATHS.iter().enumerate() {
                        let mut group = String::new();
                        for input in INPUTS {
                            let dir = root.join(worker.to_string());
                            group.push(cell(&dir, s, p, input).unwrap_or_else(|why| {
                                let at = format!("{} | {path} | {input}: {why}", STARTS[s].0);
                                wrong.lock().unwrap().push(at);
                                'X'
                            }));
                        }
                        groups.push(group);
                    }
                    let row = format!("{:28}{}", STARTS[s].0, groups.join(" "));
                    rows.lock().unwrap()[s] = row;
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&root);
    let (rows, mut wrong) = (rows.into_inner().unwrap(), wrong.into_inner().unwrap());
    wrong.sort();
    let table = rows.join("\n");
    println!("{table}");
    assert!(
        wrong.is_empty(),
        "{} cells:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
    let expected: Vec<_> = EXPECTED.lines().filter(|l| !l.starts_with('#')).collect();
    assert!(
        rows == expected,
        "the table changed; measured now:\n{table}"
    );
    println!(
        "start-state matrix: {} cells",
        STARTS.len() * PATHS.len() * INPUTS.len()
    );
}

/// Only a function that reads the lost value refuses the image.
// rivet: verifies RQ-93-GLOBALDROP
#[test]
fn a_lost_global_that_nothing_reads_does_not_refuse() {
    let root =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("unread-{}", std::process::id()));
    let known = "(global $g (mut i32) (i32.const 5))";
    let imported = "(import \"e\" \"g\" (global $i i32)) (global $g (mut i32) (global.get $i))";
    let read = "(global.get $g)";
    let write = "(global.set $g (i32.const 1)) (i32.const 7)";
    for (global, flags) in [
        (known, "-t cortex-r5"),
        (imported, "-t cortex-m4f --cortex-m"),
    ] {
        for how in ["--all-exports", "--func-name run"] {
            for (body, accepted) in [(write, true), (read, false)] {
                let wat = format!("(module {global} (func (export \"run\") (result i32) {body}))");
                let (ok, object, log) = compile(&root, &wat, "wat", &format!("{flags} {how}"));
                assert_eq!((ok, object.is_some()), (accepted, accepted), "{wat}\n{log}");
                assert!(
                    accepted || log.contains("reads the start value of global"),
                    "{log}"
                );
            }
        }
    }
    let read_ref = "(drop (global.get $g)) (i32.const 7)";
    // A cleared slot is null, so only a reference to something is lost.
    for (init, accepted) in [("(ref.null func)", true), ("(ref.func $run)", false)] {
        let wat = format!(
            "(module (elem declare func $run) (global $g funcref {init}) \
             (func $run (export \"run\") (result i32) {read_ref}))"
        );
        for target in ["-t cortex-r5", "-t cortex-m4f --cortex-m"] {
            for how in ["--all-exports", "--func-name run"] {
                let (ok, object, log) = compile(&root, &wat, "wat", &format!("{target} {how}"));
                assert_eq!((ok, object.is_some()), (accepted, accepted), "{wat}\n{log}");
            }
        }
    }
    // A function synth skips is not in the image, so what it reads is not lost.
    for (body, accepted) in [("(ref.is_null (global.get $g))", true), (read_ref, false)] {
        let wat = format!(
            "(module (elem declare func $run) (global $g funcref (ref.func $run)) \
             (func $run (export \"run\") (result i32) (i32.const 7)) \
             (func (export \"other\") (result i32) {body}))"
        );
        for target in ["-t cortex-r5", "-t cortex-m4f --cortex-m"] {
            let flags = format!("{target} --all-exports --allow-skipped-exports");
            let (ok, object, log) = compile(&root, &wat, "wat", &flags);
            assert_eq!((ok, object.is_some()), (accepted, accepted), "{wat}\n{log}");
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// Every way to read a lost start value other than an exported function's own
/// `global.get`. All are refused, whoever the reader is.
// rivet: verifies RQ-93-GLOBALDROP
#[test]
fn a_lost_global_is_refused_whoever_reads_it() {
    let root =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("readers-{}", std::process::id()));
    const LOST: &str = "(import \"e\" \"g\" (global $i i32)) (global $g (mut i32) (global.get $i))";
    const COPY: &str = "(import \"e\" \"g\" (global $i i32)) (global $g i32 (global.get $i))";
    const RUN: &str = "(func (export \"run\") (result i32) (i32.const 7))";
    let readers = [
        (
            "a function that is not exported",
            format!(
                "{LOST} (func $h (result i32) (global.get $g)) \
                 (func (export \"run\") (result i32) (call $h))"
            ),
        ),
        (
            "a function called through a table",
            format!(
                "{LOST} (type $t (func (result i32))) (table 1 funcref) (elem (i32.const 0) $h) \
                 (func $h (type $t) (global.get $g)) \
                 (func (export \"run\") (result i32) (call_indirect (type $t) (i32.const 0)))"
            ),
        ),
        (
            "another global",
            format!(
                "{COPY} (global $k i32 (global.get $g)) \
                 (func (export \"run\") (result i32) (global.get $k))"
            ),
        ),
        (
            "the address of a data segment",
            format!("{COPY} (memory 1) (data (global.get $g) \"Q\") {RUN}"),
        ),
        (
            "the address of an element segment",
            format!(
                "{COPY} (type $t (func (result i32))) (table 4 funcref) (elem (global.get $g) $h) \
                 (func $h (type $t) (i32.const 1)) \
                 (func (export \"run\") (result i32) (call_indirect (type $t) (i32.const 0)))"
            ),
        ),
        (
            "the start function",
            format!(
                "{LOST} (memory 1) (func $s (i32.store (i32.const 0) (global.get $g))) \
                 (start $s) {RUN}"
            ),
        ),
        (
            "the host",
            format!("{LOST} (export \"g\" (global $g)) {RUN}"),
        ),
    ];
    for (reader, fields) in &readers {
        for flags in ["-t cortex-r5", "-t cortex-m4f --cortex-m"] {
            let wat = format!("(module {fields})");
            let (ok, object, log) = compile(&root, &wat, "wat", &format!("{flags} --all-exports"));
            if (*reader, flags) == ("the host", "-t cortex-r5") {
                assert!(
                    ok && log.contains("start value of exported globals: g"),
                    "{log}"
                );
            } else {
                assert!(!ok && object.is_none(), "{reader}, {flags}: {log}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// The control: without a start value every path compiles every input but four,
/// so a refusal in the table is about the start value.
#[test]
fn every_output_path_compiles_a_module_without_start_values() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("none-{}", std::process::id()));
    for (path, flags) in PATHS {
        for input in INPUTS {
            let wat = "(module (func (export \"run\") (result i32) (i32.const 7)))";
            let (ok, object, log) = compile(&root, wat, input, flags);
            // Refused whatever the modules hold.
            let refusal = match (path, input) {
                ("ARM relocatable, one function", "wast+1") => Some("(#1565)"),
                ("ARM native pointers", "wast+1") => Some("npa-provenance (#739)"),
                ("x86-64", "wast" | "wast+1") => Some("does not compile .wast scripts"),
                _ => None,
            };
            if let Some(reason) = refusal {
                assert!(!ok && object.is_none() && log.contains(reason), "{log}");
            } else {
                assert!(ok && object.is_some(), "{path} | {input}: {log}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}
