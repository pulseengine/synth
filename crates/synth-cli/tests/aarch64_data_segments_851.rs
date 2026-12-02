//! v0.92 plan B step 2 (#851): `-b aarch64` SHIPS memory 0's active data
//! segments as a `__synth_init_memory` entry the embedder calls once before
//! any export (base in x0). The execution evidence is the kiln oracle
//! (`crates/synth-oracle/tests/aarch64_data_segments_kiln_oracle.rs`); this
//! file pins the CLI surface around it:
//!
//! - what is REFUSED, with the reason: a segment past memory 0's initial size
//!   (under every `--safety-bounds` mode and on the single-function path), an
//!   extended-const offset, and a non-constant offset (unchanged);
//! - that every driver ships the same initializer: `--all-exports` ELF,
//!   Mach-O, and the single-function wrapper carry byte-identical bodies;
//! - that `--embedder-data-init` changes no byte on this backend, and that a
//!   data-free module carries no initializer at all.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

fn dir() -> PathBuf {
    let d = std::env::temp_dir().join(format!("synth_a64_data_851_{}", std::process::id()));
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn wat_file(name: &str, wat: &str) -> PathBuf {
    let p = dir().join(format!("{name}.wat"));
    std::fs::write(&p, wat).expect("write wat");
    p
}

fn compile(input: &Path, tag: &str, extra: &[&str]) -> (Output, PathBuf) {
    let out = dir().join(format!(
        "{}_{tag}.o",
        input.file_stem().unwrap().to_str().unwrap()
    ));
    let mut args = vec!["compile", input.to_str().unwrap(), "-b", "aarch64"];
    args.extend_from_slice(extra);
    args.extend_from_slice(&["-o", out.to_str().unwrap()]);
    let o = Command::new(synth())
        .args(&args)
        .output()
        .expect("run synth");
    (o, out)
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn assert_refused(o: &Output, needles: &[&str], ctx: &str) {
    assert!(!o.status.success(), "{ctx}: expected a refusal, got exit 0");
    let e = stderr(o);
    for n in needles {
        assert!(e.contains(n), "{ctx}: stderr does not mention {n:?}:\n{e}");
    }
}

fn assert_ok(o: &Output, ctx: &str) {
    assert!(o.status.success(), "{ctx}: compile failed:\n{}", stderr(o));
}

const DATA: &str = r#"(module
  (memory 1)
  (data (i32.const 16) "hello world")
  (data (i32.const 18) "XY")
  (data (i32.const 65532) "\01\02\03\04")
  (func (export "ld") (param i32) (result i32) local.get 0 i32.load))"#;

/// The 24-word walker's first word, `adr x1, .+96` (see `data_init.rs`).
const ADR_X1_96: [u8; 4] = 0x1000_0301u32.to_le_bytes();

/// The initializer body (walker + length + records) inside an object: from
/// the `adr` word to the end of the records the length word describes.
fn init_body(obj: &[u8]) -> Vec<u8> {
    let at = obj
        .windows(4)
        .position(|w| w == ADR_X1_96)
        .expect("the object carries the initializer's adr");
    let len_at = at + 96;
    let len = u32::from_le_bytes(obj[len_at..len_at + 4].try_into().unwrap()) as usize;
    obj[at..len_at + 4 + len].to_vec()
}

#[test]
fn every_driver_ships_the_same_initializer() {
    let w = wat_file("data", DATA);
    let (o, elf) = compile(&w, "elf", &["--all-exports"]);
    assert_ok(&o, "elf");
    let (o, macho) = compile(&w, "macho", &["--all-exports", "--object-format", "macho"]);
    assert_ok(&o, "macho");
    let (o, single) = compile(&w, "single", &["--func-name", "ld"]);
    assert_ok(&o, "single-function");
    let elf = std::fs::read(elf).unwrap();
    let body = init_body(&elf);
    // The records: three segments, declaration order.
    let mut records = Vec::new();
    for (off, bytes) in [
        (16u32, &b"hello world"[..]),
        (18, b"XY"),
        (65532, b"\x01\x02\x03\x04"),
    ] {
        records.extend_from_slice(&off.to_le_bytes());
        records.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        records.extend_from_slice(bytes);
        while records.len() % 4 != 0 {
            records.push(0);
        }
    }
    assert_eq!(&body[100..], &records[..], "records in declaration order");
    assert_eq!(init_body(&std::fs::read(macho).unwrap()), body, "Mach-O");
    assert_eq!(init_body(&std::fs::read(single).unwrap()), body, "single");
    // The entry point is GLOBAL under its C name (`_`-prefixed in Mach-O,
    // which also contains the ELF spelling as a substring).
    assert!(elf.windows(19).any(|x| x == b"__synth_init_memory"));
}

#[test]
fn embedder_data_init_changes_no_byte() {
    let w = wat_file("data_edi", DATA);
    let (o, a) = compile(&w, "plain", &["--all-exports"]);
    assert_ok(&o, "plain");
    let (o, b) = compile(&w, "edi", &["--all-exports", "--embedder-data-init"]);
    assert_ok(&o, "--embedder-data-init");
    assert_eq!(std::fs::read(a).unwrap(), std::fs::read(b).unwrap());
}

#[test]
fn a_data_free_module_carries_no_initializer() {
    let w = wat_file(
        "nodata",
        r#"(module (memory 1)
  (func (export "ld") (param i32) (result i32) local.get 0 i32.load))"#,
    );
    let (o, out) = compile(&w, "plain", &["--all-exports"]);
    assert_ok(&o, "data-free");
    let obj = std::fs::read(out).unwrap();
    assert!(!obj.windows(19).any(|x| x == b"__synth_init_memory"));
    assert!(!obj.windows(4).any(|x| x == ADR_X1_96));
}

#[test]
fn a_segment_past_memory_is_refused_on_every_path() {
    let w = wat_file(
        "oob",
        r#"(module (memory 1) (data (i32.const 65535) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    );
    let needles = [
        "active data segment 0",
        "past memory 0's initial size",
        "#851",
    ];
    for (tag, extra) in [
        ("all", &["--all-exports"][..]),
        ("none", &["--all-exports", "--safety-bounds", "none"][..]),
        ("single", &["--func-name", "f"][..]),
        ("macho", &["--all-exports", "--object-format", "macho"][..]),
    ] {
        let (o, _) = compile(&w, tag, extra);
        assert_refused(&o, &needles, tag);
    }
    // A zero-length segment past the end is out of bounds too (wasm checks
    // `offset + 0 > size`); one exactly AT the end is not.
    let w = wat_file(
        "oob0",
        r#"(module (memory 1) (data (i32.const 65537) "")
  (func (export "f") (result i32) i32.const 0))"#,
    );
    let (o, _) = compile(&w, "all", &["--all-exports"]);
    assert_refused(&o, &needles, "zero-length past the end");
    let w = wat_file(
        "fit",
        r#"(module (memory 1) (data (i32.const 65536) "") (data (i32.const 65534) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    );
    let (o, _) = compile(&w, "all", &["--all-exports"]);
    assert_ok(&o, "segments ending exactly at the end");
    // A pinned imported memory is memory 0 and sizes the check.
    let w = wat_file(
        "imported",
        r#"(module (import "env" "mem" (memory 1 1)) (data (i32.const 65534) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    );
    let (o, _) = compile(&w, "all", &["--all-exports"]);
    assert_ok(&o, "pinned imported memory");
}

#[test]
fn offsets_it_cannot_place_are_refused() {
    let w = wat_file(
        "extconst",
        r#"(module (memory 1) (data (i32.add (i32.const 1) (i32.const 2)) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    );
    for (tag, extra) in [
        ("all", &["--all-exports"][..]),
        ("single", &["--func-name", "f"][..]),
    ] {
        let (o, _) = compile(&w, tag, extra);
        assert_refused(
            &o,
            &["not a single `i32.const`", "refusing to place the segment"],
            tag,
        );
    }
    let w = wat_file(
        "nonconst",
        r#"(module (global i32 (i32.const 4)) (memory 1) (data (global.get 0) "ab")
  (func (export "f") (result i32) i32.const 0))"#,
    );
    let (o, _) = compile(&w, "all", &["--all-exports"]);
    assert_refused(
        &o,
        &[
            "non-constant offset",
            "refusing to ship the region uninitialized",
        ],
        "non-const offset",
    );
}
