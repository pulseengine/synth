// rivet: verifies RQ-92-P3ASYNC
//! P3-BUILTINS I4 (Refs #1786): meld's `pulseengine:async-edges` section on
//! the ARM relocatable object.
//!
//! Until this increment synth ignored the section: the object was
//! byte-identical with or without it, so the edges a runtime needs to route a
//! fused `[async-lower]` call were dropped silently. Now the ARM relocatable
//! writer carries it (docs/embedder-abi-relocatable-arm.md):
//!
//! - `.rodata.pulseengine.async_edges` (ALLOC, read-only): the payload byte
//!   for byte, with GLOBAL `__synth_async_edges` at its start and SHN_ABS
//!   `__synth_async_edges_size` = its length;
//! - `.rodata.pulseengine.async_edge_fns` (ALLOC, read-only): per edge, in
//!   section order, `[start, callback, return]` as `R_ARM_ABS32` against the
//!   export symbols, with GLOBAL `__synth_async_edge_fns` at its start.
//!
//! The section is read strictly (versions 1, 2, 3) and every import and export
//! it names is checked against the module; anything else refuses, naming the
//! field. Every output that cannot carry it refuses by name.
//!
//! # Fixtures (`tests/fixtures/meld_async_edges/`)
//!
//! Real meld output, not hand-assembled. The two input components are the
//! `ASYNC_CALLER` and `CALLEE` constants of meld's
//! `meld-core/tests/async_edges_548.rs` (meld 4e9a5b0f, wasm-tools 1.243
//! `parse`; the callee's `(callback (core func ...))` written
//! `(callback (func ...))`, the spelling wasm-tools 1.243 accepts), fused with
//! `meld fuse --memory multi --no-attestation --reproducible caller.wasm
//! callee.wasm`:
//!
//! | file | meld | section version |
//! |---|---|---|
//! | `edge_v1.wasm` | v0.73.0 (057853c7) | 1 |
//! | `edge_v2.wasm` | c50f0147 (#742) | 2 |
//! | `edge_v3.wasm` | 4e9a5b0f (main, after #747) | 3 |
//!
//! `stream_types_v3.wasm` is meld's #662 component
//! (`meld-core/tests/fixtures/issue_662/stream_write_via_shim_wt1263.wat`,
//! parsed to the `f8db34d9…` input of #692) fused by meld 4e9a5b0f the same
//! way: a v3 section with no edge and one `stream<u32>` type entry (4/4,
//! memory 0, two built-in imports). It declares `(start 3)`, so it compiles
//! with `--embedder-runs-start`.

mod artifact_guard;

use std::path::{Path, PathBuf};
use std::process::Command;

use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionKind};
use sha2::{Digest, Sha256};

const SECTION: &str = "pulseengine:async-edges";
const EDGES_SEC: &str = ".rodata.pulseengine.async_edges";
const FNS_SEC: &str = ".rodata.pulseengine.async_edge_fns";

fn synth_binary() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_synth"))
}

fn fixture(name: &str) -> Vec<u8> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/meld_async_edges")
        .join(name);
    let bytes = std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let want = match name {
        "edge_v1.wasm" => "6558a072880fba266e765186a620f7c9a760fc3b8d12aae8a9d205a1c7829033",
        "edge_v2.wasm" => "aac53f627bd93d1255923f656d760ff5ebbc1ecbdc91f41db96ceec0b1a8bbf7",
        "edge_v3.wasm" => "7765a21260f8b2ff426d0f8929accffec6fc8723a781a5095e9217388aa79630",
        "stream_types_v3.wasm" => {
            "6683731be375c34f5a167367efc4df5e14226dda6349127497f96957f35e5a12"
        }
        other => panic!("unpinned fixture {other}"),
    };
    let got: String = Sha256::digest(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(got, want, "{name}: fixture bytes moved");
    bytes
}

/// The payload of the module's (single) async-edges section.
fn payload(wasm: &[u8]) -> Option<Vec<u8>> {
    wasmparser::Parser::new(0)
        .parse_all(wasm)
        .filter_map(|p| match p.expect("module parses") {
            wasmparser::Payload::CustomSection(c) if c.name() == SECTION => Some(c.data().to_vec()),
            _ => None,
        })
        .next()
}

fn uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

fn name(out: &mut Vec<u8>, s: &str) {
    uleb(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

/// `wasm` without its async-edges section(s), with `extra` custom sections
/// (name, payload) appended at the end.
fn with_sections(wasm: &[u8], extra: &[(&str, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    for p in wasmparser::Parser::new(0).parse_all(wasm) {
        let p = p.expect("module parses");
        if let Some((id, range)) = p.as_section() {
            if let wasmparser::Payload::CustomSection(c) = &p
                && c.name() == SECTION
            {
                continue;
            }
            // `range` is the section body; re-emit id + size + body.
            let range = range.start as usize..range.end as usize;
            out.push(id);
            uleb(&mut out, range.len() as u32);
            out.extend_from_slice(&wasm[range]);
        } else if let wasmparser::Payload::Version { range, .. } = p {
            out.extend_from_slice(&wasm[range.start as usize..range.end as usize]);
        }
    }
    for (n, data) in extra {
        let mut body = Vec::new();
        name(&mut body, n);
        body.extend_from_slice(data);
        out.push(0);
        uleb(&mut out, body.len() as u32);
        out.extend_from_slice(&body);
    }
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&out)
        .expect("rebuilt module validates");
    out
}

fn with_payload(wasm: &[u8], data: &[u8]) -> Vec<u8> {
    with_sections(wasm, &[(SECTION, data)])
}

/// One edge of a section under construction.
#[derive(Clone)]
struct Edge {
    module: String,
    field: String,
    start: String,
    callback: String,
    ret: String,
}

/// One type entry of a v3 section under construction.
#[derive(Clone)]
struct Ty {
    elem_size: u32,
    elem_align: u32,
    memory: Option<u32>,
    adapter: String,
    imports: Vec<(String, String)>,
}

/// A section laid out the way meld's writer lays it out at `version`.
struct Sec {
    version: u32,
    flags: u32,
    max_edges: Option<u32>,
    edges: Vec<Edge>,
    types: Vec<Ty>,
}

impl Sec {
    fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        uleb(&mut out, self.version);
        if self.version >= 2 {
            uleb(&mut out, self.flags);
        }
        uleb(&mut out, self.max_edges.unwrap_or(self.edges.len() as u32));
        for b in [8, 4, 16] {
            uleb(&mut out, b);
        }
        uleb(&mut out, self.edges.len() as u32);
        for e in &self.edges {
            uleb(&mut out, 0);
            name(&mut out, &e.module);
            name(&mut out, &e.field);
            uleb(&mut out, 1);
            name(&mut out, &e.start);
            name(&mut out, &e.callback);
            name(&mut out, &e.ret);
            out.push(0); // param_kind: flat
            uleb(&mut out, 0); // param_count
            out.push(0); // retptr: none
            uleb(&mut out, 0); // result_count (meld's edge is `async func()`)
        }
        uleb(&mut out, self.types.len() as u32);
        for t in &self.types {
            out.push(0);
            uleb(&mut out, 0);
            uleb(&mut out, t.elem_size);
            uleb(&mut out, t.elem_align);
            match t.memory {
                Some(m) => {
                    out.push(1);
                    uleb(&mut out, m);
                }
                None => out.push(0),
            }
            name(&mut out, &t.adapter);
            uleb(&mut out, t.imports.len() as u32);
            for (m, f) in &t.imports {
                name(&mut out, m);
                name(&mut out, f);
            }
        }
        out
    }
}

/// The edge `edge_v*.wasm` carries.
fn meld_edge() -> Edge {
    Edge {
        module: "local:t/i".into(),
        field: "[async-lower]f".into(),
        start: "pulseengine:async-edge/0/start".into(),
        callback: "pulseengine:async-edge/0/callback".into(),
        ret: "pulseengine:async-edge/0/return".into(),
    }
}

fn v3(edges: Vec<Edge>, types: Vec<Ty>) -> Sec {
    Sec {
        version: 3,
        flags: 0,
        max_edges: None,
        edges,
        types,
    }
}

/// The type entry `stream_types_v3.wasm` carries, with `imports`.
fn stream_u32(imports: &[&str]) -> Ty {
    Ty {
        elem_size: 4,
        elem_align: 4,
        memory: Some(0),
        adapter: String::new(),
        imports: imports
            .iter()
            .map(|f| ("[export]test:x/api".to_string(), f.to_string()))
            .collect(),
    }
}

fn write_wasm(tag: &str, bytes: &[u8]) -> PathBuf {
    let p = artifact_guard::unique_artifact(tag, "wasm");
    std::fs::write(&p, bytes).expect("write wasm");
    p
}

const M4: &[&str] = &["-t", "cortex-m4", "--relocatable"];
/// `stream_types_v3.wasm` declares a start function.
const M4_START: &[&str] = &["-t", "cortex-m4", "--relocatable", "--embedder-runs-start"];

fn compile_ok(wasm: &[u8], flags: &[&str], tag: &str) -> Vec<u8> {
    let input = write_wasm(tag, wasm);
    let out = artifact_guard::unique_artifact(tag, "o");
    let mut cmd = Command::new(synth_binary());
    cmd.arg("compile")
        .arg(&input)
        .args(flags)
        .arg("-o")
        .arg(&out);
    let bytes = artifact_guard::compile_bytes_or_panic(&mut cmd, &out, &format!("{tag} {flags:?}"));
    let _ = std::fs::remove_file(&input);
    bytes
}

/// Refused: non-zero exit, no object written, every needle in stderr.
fn assert_refused_path(input: &Path, flags: &[&str], needles: &[&str], tag: &str) {
    let out = artifact_guard::unique_artifact(tag, "o");
    let o = Command::new(synth_binary())
        .arg("compile")
        .arg(input)
        .args(flags)
        .arg("-o")
        .arg(&out)
        .output()
        .expect("run synth");
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(
        !o.status.success(),
        "{tag} {flags:?}: expected a refusal, got exit 0\nstderr: {err}"
    );
    assert!(!out.exists(), "{tag}: a refusal must not write an object");
    for n in needles {
        assert!(err.contains(n), "{tag}: stderr lacks {n:?}\nstderr: {err}");
    }
}

fn assert_refused(wasm: &[u8], flags: &[&str], needles: &[&str], tag: &str) {
    let input = write_wasm(tag, wasm);
    assert_refused_path(&input, flags, needles, tag);
    let _ = std::fs::remove_file(&input);
}

/// What the object carries for the section: its two sections' bytes and
/// flags, its three symbols, and the pointer table's relocations as
/// `(offset, r_type, target symbol name)`.
struct Carried {
    edges_data: Vec<u8>,
    edges_flags: u64,
    fns_data: Vec<u8>,
    fns_flags: u64,
    edges_sym: (u64, u64, bool),
    size_sym: (u64, bool),
    fns_sym: (u64, u64, bool),
    relocs: Vec<(u64, u32, String)>,
}

fn elf_flags(s: &object::Section<'_, '_>) -> u64 {
    match s.flags() {
        object::SectionFlags::Elf { sh_flags, .. } => sh_flags.0,
        other => panic!("not ELF section flags: {other:?}"),
    }
}

fn carried(obj: &[u8]) -> Option<Carried> {
    let f = object::File::parse(obj).expect("object parses");
    let edges = f.section_by_name(EDGES_SEC)?;
    let fns = f
        .section_by_name(FNS_SEC)
        .expect("pointer table beside the section");
    let sym = |n: &str| {
        f.symbols()
            .find(|s| s.name() == Ok(n))
            .unwrap_or_else(|| panic!("symbol {n} missing"))
    };
    let in_section = |n: &str, idx| {
        let s = sym(n);
        assert_eq!(s.section_index(), Some(idx), "{n} is in its section");
        assert_eq!(s.kind(), object::SymbolKind::Data, "{n} is STT_OBJECT");
        (s.address(), s.size(), s.is_global())
    };
    let size = sym("__synth_async_edges_size");
    assert_eq!(
        size.section(),
        object::SymbolSection::Absolute,
        "__synth_async_edges_size is SHN_ABS"
    );
    let relocs = fns
        .relocations()
        .map(|(off, r)| {
            let RelocationFlags::Elf { r_type } = r.flags() else {
                panic!("not an ELF relocation")
            };
            let RelocationTarget::Symbol(i) = r.target() else {
                panic!("relocation targets a symbol")
            };
            let s = f.symbol_by_index(i).expect("reloc symbol");
            assert_eq!(s.kind(), object::SymbolKind::Text, "target is STT_FUNC");
            assert_eq!(
                f.section_by_index(s.section_index().expect("defined"))
                    .unwrap()
                    .name(),
                Ok(".text"),
                "target is defined in .text"
            );
            (off, r_type.0, s.name().unwrap().to_string())
        })
        .collect();
    Some(Carried {
        edges_data: edges.data().unwrap().to_vec(),
        edges_flags: elf_flags(&edges),
        fns_data: fns.data().unwrap().to_vec(),
        fns_flags: elf_flags(&fns),
        edges_sym: in_section("__synth_async_edges", edges.index()),
        size_sym: (size.address(), size.is_global()),
        fns_sym: in_section("__synth_async_edge_fns", fns.index()),
        relocs,
    })
}

const SHF_ALLOC: u64 = 0x2;
const R_ARM_ABS32: u32 = 2;

/// The red half: on main (c0bd12a3) none of this exists in the object.
/// The section is copied byte for byte, both sections are ALLOC and
/// read-only, the symbols say where and how long, and each pointer word is an
/// R_ARM_ABS32 against the right export — for each of meld's three versions.
#[test]
fn meld_edge_fixtures_v1_v2_v3_are_carried_byte_for_byte() {
    for (file, version) in [
        ("edge_v1.wasm", 1u8),
        ("edge_v2.wasm", 2),
        ("edge_v3.wasm", 3),
    ] {
        let wasm = fixture(file);
        let want = payload(&wasm).expect("the fixture carries the section");
        assert_eq!(want[0], version, "{file}: section version");
        let obj = compile_ok(&wasm, M4, file);
        let c = carried(&obj).unwrap_or_else(|| panic!("{file}: {EDGES_SEC} absent"));
        assert_eq!(c.edges_data, want, "{file}: payload byte for byte");
        assert_eq!(c.edges_flags, SHF_ALLOC, "{file}: ALLOC, not WRITE/EXEC");
        assert_eq!(c.fns_flags, SHF_ALLOC, "{file}: ALLOC, not WRITE/EXEC");
        assert_eq!(c.edges_sym, (0, want.len() as u64, true), "{file}");
        assert_eq!(c.size_sym, (want.len() as u64, true), "{file}");
        assert_eq!(c.fns_sym, (0, 12, true), "{file}");
        assert_eq!(c.fns_data, vec![0; 12], "{file}: REL addends are 0");
        let e = meld_edge();
        assert_eq!(
            c.relocs,
            vec![
                (0, R_ARM_ABS32, e.start),
                (4, R_ARM_ABS32, e.callback),
                (8, R_ARM_ABS32, e.ret),
            ],
            "{file}: [start, callback, return]"
        );
    }
}

/// A v3 section with a type entry and no edge: carried, with an empty
/// pointer table and no relocation.
#[test]
fn meld_v3_type_entries_without_edges_are_carried() {
    let wasm = fixture("stream_types_v3.wasm");
    let want = payload(&wasm).unwrap();
    let obj = compile_ok(&wasm, M4_START, "types_v3");
    let c = carried(&obj).expect("section carried");
    assert_eq!(c.edges_data, want);
    assert_eq!(c.fns_sym, (0, 0, true));
    assert!(c.fns_data.is_empty() && c.relocs.is_empty());
}

/// Without the section, none of the new sections or symbols appear.
#[test]
fn without_the_section_nothing_is_added() {
    for (file, flags) in [("edge_v3.wasm", M4), ("stream_types_v3.wasm", M4_START)] {
        let wasm = with_sections(&fixture(file), &[]);
        assert!(payload(&wasm).is_none());
        let obj = compile_ok(&wasm, flags, "no_section");
        let f = object::File::parse(&*obj).unwrap();
        assert!(f.section_by_name(EDGES_SEC).is_none(), "{file}");
        assert!(f.section_by_name(FNS_SEC).is_none(), "{file}");
        assert!(
            !f.symbols()
                .any(|s| s.name().is_ok_and(|n| n.starts_with("__synth_async_edge"))),
            "{file}"
        );
    }
}

/// The A32 (Cortex-R5) relocatable object goes through the same writer.
#[test]
fn a32_object_carries_the_section_too() {
    let wasm = fixture("edge_v3.wasm");
    let obj = compile_ok(&wasm, &["-t", "cortex-r5", "--relocatable"], "a32");
    let c = carried(&obj).expect("section carried on A32");
    assert_eq!(c.edges_data, payload(&wasm).unwrap());
    assert_eq!(c.relocs.len(), 3);
}

/// A hand-written module shaped like meld's output that CALLS its
/// `[async-lower]` import, so linking it needs a definition of the import.
const CALLING_EDGE_WAT: &str = r#"(module
  (import "local:t/i" "[async-lower]f" (func $f (result i32)))
  (func (export "run") (result i32) call $f)
  (func (export "pulseengine:async-edge/0/start") (result i32) i32.const 7)
  (func (export "pulseengine:async-edge/0/callback") (param i32 i32 i32) (result i32) i32.const 0)
  (func (export "pulseengine:async-edge/0/return") (param i32)))"#;

/// The "tiny object defining the import symbols": synth's own relocatable
/// object of a module exporting `[async-lower]f`.
const IMPORT_PROVIDER_WAT: &str =
    r#"(module (func (export "[async-lower]f") (result i32) i32.const 1))"#;

fn rust_lld() -> PathBuf {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let out = |args: &[&str]| {
        let o = Command::new(&rustc).args(args).output().expect("run rustc");
        assert!(o.status.success(), "rustc {args:?} failed");
        String::from_utf8(o.stdout).unwrap()
    };
    let sysroot = out(&["--print", "sysroot"]).trim().to_string();
    let host = out(&["-vV"])
        .lines()
        .find_map(|l| l.strip_prefix("host: "))
        .expect("rustc -vV names the host")
        .to_string();
    let lld = Path::new(&sysroot)
        .join("lib/rustlib")
        .join(host)
        .join("bin/rust-lld");
    assert!(
        lld.exists(),
        "rust-lld not found at {} — the link check needs the toolchain's own linker \
         and is never skipped",
        lld.display()
    );
    lld
}

/// Link `objs` with rust-lld (`-flavor gnu`, every symbol must resolve) and
/// return each edge pointer word next to the linked address of the export it
/// names.
fn linked_pointers(objs: &[Vec<u8>], tag: &str) -> Vec<(u32, u64, String)> {
    let mut paths = Vec::new();
    for (i, o) in objs.iter().enumerate() {
        let p = artifact_guard::unique_artifact(&format!("{tag}_{i}"), "o");
        std::fs::write(&p, o).unwrap();
        paths.push(p);
    }
    let elf = artifact_guard::unique_artifact(tag, "elf");
    let o = Command::new(rust_lld())
        .args(["-flavor", "gnu", "--no-undefined", "-e", "run", "-o"])
        .arg(&elf)
        .args(&paths)
        .output()
        .expect("run rust-lld");
    assert!(
        o.status.success(),
        "{tag}: rust-lld failed\n{}",
        String::from_utf8_lossy(&o.stderr)
    );
    let bytes = std::fs::read(&elf).unwrap();
    for p in paths.iter().chain([&elf]) {
        let _ = std::fs::remove_file(p);
    }
    let f = object::File::parse(&*bytes).unwrap();
    let sym = |n: &str| {
        f.symbols()
            .find(|s| s.name() == Ok(n))
            .unwrap_or_else(|| panic!("{tag}: linked symbol {n} missing"))
    };
    let table = sym("__synth_async_edge_fns");
    let sec = f.section_by_index(table.section_index().unwrap()).unwrap();
    assert_eq!(
        sec.kind(),
        SectionKind::ReadOnlyData,
        "{tag}: linked into rodata"
    );
    let words = sec
        .data_range(table.address(), table.size())
        .unwrap()
        .expect("table inside its section");
    let e = meld_edge();
    [e.start, e.callback, e.ret]
        .into_iter()
        .enumerate()
        .map(|(k, n)| {
            let w = u32::from_le_bytes(words[4 * k..4 * k + 4].try_into().unwrap());
            (w, sym(&n).address(), n)
        })
        .collect()
}

/// Each linked pointer word equals its export's address with the Thumb bit
/// set, for meld's three fixtures and for a module whose import call is
/// resolved by a second object.
#[test]
fn linked_edge_pointers_are_the_exports_with_the_thumb_bit() {
    let provider = compile_ok(
        &wat::parse_str(IMPORT_PROVIDER_WAT).unwrap(),
        M4,
        "provider",
    );
    let calling = with_payload(
        &wat::parse_str(CALLING_EDGE_WAT).unwrap(),
        &v3(vec![meld_edge()], vec![]).bytes(),
    );
    let inputs = [
        ("edge_v1", fixture("edge_v1.wasm")),
        ("edge_v2", fixture("edge_v2.wasm")),
        ("edge_v3", fixture("edge_v3.wasm")),
        ("calling", calling),
    ];
    for (tag, wasm) in inputs {
        let obj = compile_ok(&wasm, M4, tag);
        let pointers = linked_pointers(&[obj, provider.clone()], tag);
        assert_eq!(pointers.len(), 3);
        for (word, addr, n) in pointers {
            // ld.lld keeps a Thumb STT_FUNC's bit 0 in st_value.
            assert_eq!(addr & 1, 1, "{tag}: {n} is a Thumb function");
            assert_eq!(u64::from(word), addr, "{tag}: pointer to {n}");
            assert_eq!(word & 1, 1, "{tag}: {n} pointer has the Thumb bit");
        }
    }
}

/// An untyped stream (elem_size 0, elem_align 1) is valid, and so is a stream
/// built-in import with no type entry (meld skips non-copyable types).
#[test]
fn untyped_streams_and_builtins_without_a_type_entry_are_valid() {
    let base = fixture("stream_types_v3.wasm");
    let untyped = Ty {
        elem_size: 0,
        elem_align: 1,
        memory: None,
        ..stream_u32(&["[stream-new-0]get"])
    };
    for (tag, sec) in [
        ("untyped", v3(vec![], vec![untyped])),
        // `[async-lower][stream-write-0]get` has no entry.
        (
            "partial",
            v3(vec![], vec![stream_u32(&["[stream-new-0]get"])]),
        ),
        ("no_types", v3(vec![], vec![])),
    ] {
        let bytes = sec.bytes();
        let obj = compile_ok(&with_payload(&base, &bytes), M4_START, tag);
        assert_eq!(carried(&obj).expect(tag).edges_data, bytes, "{tag}");
    }
}

/// One negative control per refusal: each names the field, exits non-zero
/// and writes no object.
#[test]
fn every_malformed_or_dangling_section_is_refused_by_field() {
    let edge = fixture("edge_v3.wasm");
    let good = v3(vec![meld_edge()], vec![]).bytes();
    assert_eq!(
        payload(&edge).unwrap(),
        good,
        "the builder writes meld's bytes"
    );
    // Byte offsets in `good` (every field before edge[0].caller is 1 byte):
    // version 0, flags 1, max_edges 2, bounds 3..6, edge_count 6, caller 7.
    let patched = |at: usize, with: &[u8]| {
        let mut b = good.clone();
        b.splice(at..at + 1, with.iter().copied());
        b
    };
    let mut trailing = good.clone();
    trailing.push(0);
    let edge_with = |f: &dyn Fn(&mut Edge)| {
        let mut e = meld_edge();
        f(&mut e);
        v3(vec![e], vec![]).bytes()
    };
    let cases: Vec<(&str, Vec<u8>, Vec<&str>)> = vec![
        ("version 4", patched(0, &[4]), vec!["unknown `version` 4"]),
        ("version 0", patched(0, &[0]), vec!["unknown `version` 0"]),
        ("trailing", trailing, vec!["1 trailing byte"]),
        (
            "truncated",
            good[..good.len() - 1].to_vec(),
            vec!["truncated", "type_count"],
        ),
        (
            "non-minimal uleb",
            patched(0, &[0x83, 0x00]),
            vec!["`version`", "not minimally encoded"],
        ),
        (
            "overflowing uleb",
            patched(7, &[0xff, 0xff, 0xff, 0xff, 0x1f]),
            vec!["`edge[0].caller`", "overflows 32 bits"],
        ),
        (
            "reserved flags",
            patched(1, &[2]),
            vec!["`flags` is 0x2", "reserved bits"],
        ),
        (
            "max_edges",
            patched(2, &[2]),
            vec!["`max_edges` is 2 but `edge_count` is 1"],
        ),
        (
            "edge import",
            edge_with(&|e| e.field = "[async-lower]g".into()),
            vec!["edge[0] names the import `local:t/i`::`[async-lower]g`"],
        ),
        (
            "edge start",
            edge_with(&|e| e.start = "nope".into()),
            vec!["edge[0].start names the export `nope`"],
        ),
        (
            "edge callback",
            edge_with(&|e| e.callback = "[async-lower]f".into()),
            vec!["edge[0].callback names the export `[async-lower]f`"],
        ),
        (
            "edge return",
            edge_with(&|e| e.ret = "pulseengine:async-edge/0/retur".into()),
            vec!["edge[0].return names the export"],
        ),
    ];
    for (tag, bytes, needles) in &cases {
        let mut needles = needles.clone();
        needles.push(SECTION);
        assert_refused(&with_payload(&edge, bytes), M4, &needles, tag);
    }

    // Type entries, on the module that has stream built-ins and one memory.
    let stream = fixture("stream_types_v3.wasm");
    let mut adapter = stream_u32(&["[stream-new-0]get"]);
    adapter.adapter = "copy".into();
    let mut mem = stream_u32(&["[stream-new-0]get"]);
    mem.memory = Some(1);
    let type_cases: Vec<(&str, Ty, Vec<&str>)> = vec![
        (
            "type import",
            stream_u32(&["[stream-new-1]get"]),
            vec!["type[0].import[0] names `[export]test:x/api`::`[stream-new-1]get`"],
        ),
        (
            "memory index",
            mem,
            vec!["type[0].memory is 1, but the module has 1 memory"],
        ),
        (
            "adapter",
            adapter,
            vec!["`type[0].adapter` is `copy`", "later format"],
        ),
    ];
    for (tag, ty, mut needles) in type_cases {
        needles.push(SECTION);
        let bytes = v3(vec![], vec![ty]).bytes();
        assert_refused(&with_payload(&stream, &bytes), M4_START, &needles, tag);
    }
    // A type entry naming a memory on a module with none.
    let mut mem0 = stream_u32(&[]);
    mem0.memory = Some(0);
    assert_refused(
        &with_payload(&edge, &v3(vec![meld_edge()], vec![mem0]).bytes()),
        M4,
        &["type[0].memory is 0, but the module has 0 memories"],
        "memory none",
    );
    // Two sections: which one a runtime reads would be its own choice.
    assert_refused(
        &with_sections(&edge, &[(SECTION, &good), (SECTION, &good)]),
        M4,
        &["the module carries the section twice"],
        "duplicate",
    );
}

/// An edge export the compile declined is not carryable: refused whether or
/// not `--allow-skipped-exports` is given (without it #952 refuses first).
#[test]
fn a_declined_edge_export_is_refused_even_with_allow_skipped_exports() {
    // CALLING_EDGE_WAT with a SIMD load (declined, #680) in the start adapter.
    let wat = r#"(module
  (import "local:t/i" "[async-lower]f" (func $f (result i32)))
  (memory 1)
  (func (export "run") (result i32) call $f)
  (func (export "pulseengine:async-edge/0/start") (result i32)
    (drop (v128.load (i32.const 0))) i32.const 7)
  (func (export "pulseengine:async-edge/0/callback") (param i32 i32 i32) (result i32) i32.const 0)
  (func (export "pulseengine:async-edge/0/return") (param i32)))"#;
    let wasm = with_payload(
        &wat::parse_str(wat).unwrap(),
        &v3(vec![meld_edge()], vec![]).bytes(),
    );
    assert_refused(&wasm, M4, &["pulseengine:async-edge/0/start"], "declined");
    let mut flags = M4.to_vec();
    flags.push("--allow-skipped-exports");
    assert_refused(
        &wasm,
        &flags,
        &[
            "edge[0].start names the export `pulseengine:async-edge/0/start`, which this \
             object does not define",
            "not carryable",
        ],
        "declined_allowed",
    );
}

/// Every output that cannot carry the section refuses it by name rather than
/// dropping it.
#[test]
fn outputs_that_cannot_carry_the_section_refuse_it() {
    let wasm = fixture("edge_v3.wasm");
    for (tag, flags, needle) in [
        (
            "aarch64",
            &["-b", "aarch64", "--relocatable"][..],
            "'aarch64' backend",
        ),
        (
            "riscv",
            &["-b", "riscv", "--relocatable"][..],
            "'riscv' backend",
        ),
        ("x86_64", &["-b", "x86_64"][..], "the x86_64 object"),
        (
            "self-contained",
            &["-t", "cortex-m4", "--cortex-m"][..],
            "self-contained image",
        ),
        (
            "single-function",
            &["-t", "cortex-m4", "--func-index", "1"][..],
            "the single-function path",
        ),
        (
            "single-function relocatable",
            &["-t", "cortex-m4", "--relocatable", "--func-index", "1"][..],
            "the single-function path",
        ),
    ] {
        assert_refused(&wasm, flags, &[SECTION, needle], tag);
    }
    // A multi-module .wast: the merge has no single module the section names.
    let wast = artifact_guard::unique_artifact("multi_wast", "wast");
    std::fs::write(
        &wast,
        r#"(module (@custom "pulseengine:async-edges" "\03") (func (export "a")))
(module (func (export "b")))"#,
    )
    .unwrap();
    assert_refused_path(
        &wast,
        &["-t", "cortex-m4", "--relocatable"],
        &[SECTION, "multi-module .wast"],
        "multi_wast",
    );
    let _ = std::fs::remove_file(&wast);
}
