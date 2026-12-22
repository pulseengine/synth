// rivet: verifies RQ-93-NPACALLIND
//! RQ-93-NPACALLIND — on the ARM backend (Thumb-2 and A32), `call_indirect`
//! is not supported with `--native-pointer-abi` on the host-linked
//! (`--relocatable`) path yet: under this ABI the funcref table has no native
//! placement, so a function containing one is refused with a diagnostic.
//!
//! Legs:
//! (a) `--relocatable --native-pointer-abi` refuses the dispatching function
//!     (Thumb-2 `cortex-m4` and A32 `cortex-r5`), and the object carries no
//!     symbol and no `blx` for it;
//! (b) the same module without `--native-pointer-abi` still compiles the
//!     dispatch as before;
//! (c) a module without `call_indirect` still compiles under
//!     `--relocatable --native-pointer-abi`;
//! (d) a `call_indirect` that no export can reach does not block its module:
//!     gale's modules carry such calls in unused formatting code.

use object::{Object, ObjectSection, ObjectSymbol};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SYNTH: &str = env!("CARGO_BIN_EXE_synth");
const DIAG: &str = "RQ-93-NPACALLIND";

const CI_WAT: &str = r#"(module
  (type $t (func (param i32) (result i32)))
  (memory 1)
  (table 2 funcref)
  (elem (i32.const 0) $a $b)
  (func $a (type $t) local.get 0 i32.const 1 i32.add)
  (func $b (type $t) local.get 0 i32.const 2 i32.mul)
  (func (export "plain") (param i32) (result i32) local.get 0 i32.const 7 i32.add)
  (func (export "disp") (param i32 i32) (result i32)
    local.get 0 local.get 1 call_indirect (type $t)))"#;

const PLAIN_WAT: &str = r#"(module
  (memory 1)
  (func (export "plain") (param i32) (result i32) local.get 0 i32.const 7 i32.add)
  (func (export "ld") (param i32) (result i32) local.get 0 i32.load offset=16))"#;

fn scratch(tag: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-npacallind-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn compile(dir: &Path, wat: &str, flags: &[&str]) -> (Output, PathBuf) {
    let src = dir.join("m.wat");
    std::fs::write(&src, wat).unwrap();
    let out = dir.join("m.o");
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

/// The bytes of function symbol `name` in `.text`, if the object defines it.
fn func_bytes(obj: &[u8], name: &str) -> Option<Vec<u8>> {
    let f = object::File::parse(obj).unwrap();
    let text = f.section_by_name(".text")?;
    let data = text.data().unwrap();
    let sym = f
        .symbols()
        .find(|s| s.name() == Ok(name) && s.kind() == object::SymbolKind::Text)?;
    let start = (sym.address() - text.address()) as usize & !1;
    Some(data[start..start + sym.size() as usize].to_vec())
}

/// Thumb `BLX Rm` (16-bit `0100 0111 1xxx x000`) or A32 `BLX Rm`
/// (`cond 0001 0010 1111 1111 1111 0011 Rm`).
fn has_blx(bytes: &[u8], thumb: bool) -> bool {
    if thumb {
        bytes
            .as_chunks::<2>()
            .0
            .iter()
            .map(|c| u16::from_le_bytes(*c))
            .any(|h| h & 0xFF87 == 0x4780)
    } else {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .any(|w| w & 0x0FFF_FFF0 == 0x012F_FF30)
    }
}

fn refused_leg(tag: &str, target: &str, thumb: bool) {
    let dir = scratch(tag);
    let (o, out) = compile(
        &dir,
        CI_WAT,
        &[
            "-t",
            target,
            "--relocatable",
            "--native-pointer-abi",
            "--all-exports",
            "--allow-skipped-exports",
        ],
    );
    let stderr = String::from_utf8_lossy(&o.stderr);
    assert!(
        stderr.contains("skipping function 'disp'") && stderr.contains(DIAG),
        "{tag}: `disp` must be refused with the {DIAG} diagnostic; stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("call_indirect is not supported with --native-pointer-abi"),
        "{tag}: diagnostic wording; stderr:\n{stderr}"
    );
    assert!(
        o.status.success(),
        "{tag}: partial object accepted; stderr:\n{stderr}"
    );
    let obj = std::fs::read(&out).unwrap();
    assert!(
        func_bytes(&obj, "disp").is_none(),
        "{tag}: the refused function must not be in the object"
    );
    let plain = func_bytes(&obj, "plain").expect("`plain` still compiles");
    assert!(!has_blx(&plain, thumb), "{tag}: no blx in `plain`");
    let f = object::File::parse(&*obj).unwrap();
    let text = f.section_by_name(".text").unwrap().data().unwrap().to_vec();
    assert!(!has_blx(&text, thumb), "{tag}: no blx anywhere in .text");

    // Without --allow-skipped-exports the refusal of an export fails the compile.
    let (o, _) = compile(
        &dir,
        CI_WAT,
        &[
            "-t",
            target,
            "--relocatable",
            "--native-pointer-abi",
            "--all-exports",
        ],
    );
    assert!(
        !o.status.success(),
        "{tag}: a refused export without --allow-skipped-exports must fail"
    );
}

#[test]
fn thumb_relocatable_npa_refuses_call_indirect() {
    refused_leg("thumb-a", "cortex-m4", true);
}

#[test]
fn a32_relocatable_npa_refuses_call_indirect() {
    refused_leg("a32-a", "cortex-r5", false);
}

#[test]
fn relocatable_without_npa_still_dispatches() {
    for (tag, target, thumb) in [
        ("thumb-b", "cortex-m4", true),
        ("a32-b", "cortex-r5", false),
    ] {
        let dir = scratch(tag);
        let (o, out) = compile(
            &dir,
            CI_WAT,
            &["-t", target, "--relocatable", "--all-exports"],
        );
        let stderr = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.success(), "{tag}: compiles; stderr:\n{stderr}");
        assert!(
            !stderr.contains(DIAG),
            "{tag}: no {DIAG} refusal; stderr:\n{stderr}"
        );
        let obj = std::fs::read(&out).unwrap();
        let disp = func_bytes(&obj, "disp").expect("`disp` is in the object");
        assert!(
            has_blx(&disp, thumb),
            "{tag}: `disp` dispatches through blx"
        );
    }
}

#[test]
fn relocatable_npa_without_call_indirect_still_compiles() {
    for (tag, target) in [("thumb-c", "cortex-m4"), ("a32-c", "cortex-r5")] {
        let dir = scratch(tag);
        let (o, out) = compile(
            &dir,
            PLAIN_WAT,
            &[
                "-t",
                target,
                "--relocatable",
                "--native-pointer-abi",
                "--all-exports",
            ],
        );
        let stderr = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.success(), "{tag}: compiles; stderr:\n{stderr}");
        assert!(
            !stderr.contains("skipping function"),
            "{tag}: stderr:\n{stderr}"
        );
        let obj = std::fs::read(&out).unwrap();
        assert!(func_bytes(&obj, "plain").is_some(), "{tag}: `plain`");
        assert!(func_bytes(&obj, "ld").is_some(), "{tag}: `ld`");
    }
}

#[test]
fn an_unreachable_call_indirect_does_not_block_gales_modules() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/repro");
    for (tag, file, calls) in [
        ("gustos", "wcet_fill_1846/gustos.loom.wasm", 8),
        ("osnode", "mem757_gale/loom.wasm", 1),
    ] {
        let src = root.join(file);
        let module =
            synth_core::wasm_decoder::decode_wasm_module(&std::fs::read(&src).unwrap()).unwrap();
        let found = module.functions.iter().flat_map(|f| &f.ops);
        assert_eq!(
            found
                .filter(|op| matches!(op, synth_core::WasmOp::CallIndirect { .. }))
                .count(),
            calls,
            "{tag}: the fixture no longer contains the calls this test is about"
        );
        let out = scratch(tag).join("m.o");
        let o = Command::new(SYNTH)
            .arg("compile")
            .arg(&src)
            .arg("-o")
            .arg(&out)
            .args(["--target", "cortex-m3", "--all-exports", "--relocatable"])
            .arg("--native-pointer-abi")
            .output()
            .expect("run synth");
        let stderr = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.success(), "{tag}: compiles; stderr:\n{stderr}");
        assert!(!stderr.contains("skipping function"), "{tag}:\n{stderr}");
        let obj = std::fs::read(&out).unwrap();
        let f = object::File::parse(&*obj).unwrap();
        let text = f.section_by_name(".text").unwrap().data().unwrap().to_vec();
        assert!(
            !text.is_empty() && !has_blx(&text, true),
            "{tag}: no dispatch"
        );
    }
}
