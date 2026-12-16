//! The R10 floor, end to end: the obligation synth RECORDS for an ARM
//! `--relocatable --safety-bounds software` object, and `synth
//! verify-embedder --safety-manifest` CHECKING a boot shim against it.
//!
//! Such an object's bounds guards assume R10 (memory 0's size in bytes) is at
//! least the module's declared initial size: the guard of an access no larger
//! than that has no "memory smaller than the access" arm. A boot shim that
//! sets R10 lower turns out-of-bounds accesses into silent reads and writes,
//! so the manifest states the floor (`embedder_r10_min_bytes`) and
//! verify-embedder refuses a shim below it.
//!
//! Two halves:
//!
//! * the MANIFEST half runs everywhere (it only compiles): the key is present
//!   with the declared size exactly when the assumption was compiled in;
//! * the SHIM half assembles one boot shim at a time out of
//!   `tests/fixtures/embedder_r10_floor_shims.s` and runs the real CLI over
//!   it, so it needs ARM binutils (`arm-none-eabi-as`, and an ARM-capable
//!   objdump for the subcommand). Without them it reports that it did not
//!   run; with `SYNTH_REQUIRE_ARM_BINUTILS=1` (set by the CI job that
//!   installs them) their absence is a failure, so the negative control
//!   cannot go quietly unexecuted there. The same judgement is unit-tested
//!   toolchain-free in `verify_embedder.rs`, on both objdump renderings of
//!   the assembled fixture.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "synth_verify_embedder_r10_floor_{}_{tag}",
        std::process::id()
    ));
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn synth(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_synth"))
        .args(args)
        .env("RUST_LOG", "error")
        .output()
        .expect("run synth")
}

/// Compile `wat` with `flags`; return the manifest synth wrote beside the
/// object, or `None` when it wrote none.
fn manifest_of(tag: &str, wat: &str, flags: &[&str]) -> Option<String> {
    let d = dir(tag);
    let src = d.join("m.wat");
    std::fs::write(&src, wat).expect("write wat");
    let out = d.join("m.o");
    let manifest = d.join("m.safety-manifest.json");
    let _ = std::fs::remove_file(&manifest);
    let mut args = vec![
        "compile",
        src.to_str().unwrap(),
        "-o",
        out.to_str().unwrap(),
    ];
    args.extend_from_slice(flags);
    let o = synth(&args);
    assert!(
        o.status.success(),
        "compile {flags:?} failed: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    std::fs::read_to_string(&manifest).ok()
}

const LOAD_1PAGE: &str = r#"(module (memory 1)
  (func (export "f") (param i32) (result i32) (i32.load (local.get 0))))"#;
const LOAD_3PAGES: &str = r#"(module (memory 3)
  (func (export "f") (param i32) (result i32) (i32.load (local.get 0))))"#;
const LOAD_IMPORTED: &str = r#"(module (import "env" "memory" (memory 1))
  (func (export "f") (param i32) (result i32) (i32.load (local.get 0))))"#;

const RELOC: &[&str] = &[
    "--target",
    "cortex-m4",
    "--relocatable",
    "--all-exports",
    "--embedder-data-init",
    "--embedder-global-init",
];

fn with(base: &[&'static str], extra: &[&'static str]) -> Vec<&'static str> {
    let mut v = base.to_vec();
    v.extend_from_slice(extra);
    v
}

/// The manifest records the floor — the DECLARED initial size, in bytes —
/// exactly when the object's guards were compiled under it.
#[test]
fn manifest_records_the_r10_floor_exactly_when_assumed() {
    let sw = with(RELOC, &["--safety-bounds", "software"]);
    let m = manifest_of("one", LOAD_1PAGE, &sw).expect("software writes a manifest");
    assert!(m.contains("\"embedder_r10_min_bytes\": 65536"), "{m}");
    let m = manifest_of("three", LOAD_3PAGES, &sw).expect("manifest");
    assert!(m.contains("\"embedder_r10_min_bytes\": 196608"), "{m}");

    // An imported memory 0: the embedder sizes it and the ARM backend is
    // told 0 bytes, so no floor is assumed and none is recorded.
    let m = manifest_of("imported", LOAD_IMPORTED, &sw).expect("manifest");
    assert!(!m.contains("embedder_r10_min_bytes"), "{m}");

    // Not `software`: no guard, no assumption.
    let mask = with(RELOC, &["--safety-bounds", "mask"]);
    let m = manifest_of("mask", LOAD_1PAGE, &mask).expect("mask writes a manifest");
    assert!(!m.contains("embedder_r10_min_bytes"), "{m}");
    assert!(manifest_of("none", LOAD_1PAGE, RELOC).is_none());

    // A self-contained image: R10 is set by synth's own startup, the guards
    // keep the full form, and there is no embedder obligation to record.
    let image = [
        "--target",
        "cortex-m4",
        "--cortex-m",
        "--all-exports",
        "--safety-bounds",
        "software",
    ];
    let m = manifest_of("image", LOAD_1PAGE, &image).expect("manifest");
    assert!(!m.contains("embedder_r10_min_bytes"), "{m}");
}

struct Verdict {
    ok: bool,
    stdout: String,
    stderr: String,
}

/// The fixture source, cut down to ONE boot shim (plus `run` and the data it
/// may name). The register scan refuses every unacknowledged writer, so each
/// case needs an image whose only writer is the shim under test.
fn shim_source(symbol: &str) -> String {
    let all = include_str!("fixtures/embedder_r10_floor_shims.s");
    let mut chunks = all.split("\n\t.global ");
    let header = chunks.next().expect("header");
    let block = |name: &str| {
        all.split("\n\t.global ")
            .skip(1)
            .find(|c| c.starts_with(&format!("{name}\n")))
            .unwrap_or_else(|| panic!("no `.global {name}` block in the fixture"))
    };
    format!(
        "{header}\n\t.global {}\n\t.global {}\n",
        block(symbol),
        block("run")
    )
}

/// Assemble one shim. `None` when there is no ARM assembler here.
fn assemble(symbol: &str) -> Option<PathBuf> {
    let d = dir(&format!("shim_{symbol}"));
    let src = d.join("shim.s");
    std::fs::write(&src, shim_source(symbol)).expect("write shim");
    let obj = d.join("shim.o");
    let tool = std::env::var("ARM_AS").unwrap_or_else(|_| "arm-none-eabi-as".to_string());
    let o = Command::new(&tool)
        .arg("-o")
        .arg(&obj)
        .arg(&src)
        .output()
        .ok()?;
    assert!(
        o.status.success(),
        "{tool} failed on the {symbol} shim: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    Some(obj)
}

fn verify(writer: &str, manifests: &[&Path]) -> Option<Verdict> {
    let obj = assemble(writer)?;
    let mut args = vec![
        "verify-embedder",
        obj.to_str().unwrap(),
        "--allow-writer",
        writer,
    ];
    for m in manifests {
        args.push("--safety-manifest");
        args.push(m.to_str().unwrap());
    }
    let o = synth(&args);
    let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
    if stderr.contains("no ARM-capable objdump found") {
        return None;
    }
    Some(Verdict {
        ok: o.status.success(),
        stdout: String::from_utf8_lossy(&o.stdout).into_owned(),
        stderr,
    })
}

/// Whether the shim half can run here. Missing ARM binutils are a FAILURE
/// under `SYNTH_REQUIRE_ARM_BINUTILS`.
fn binutils_available() -> bool {
    let present = verify("boot_ok", &[]).is_some();
    if !present && std::env::var_os("SYNTH_REQUIRE_ARM_BINUTILS").is_some() {
        panic!(
            "SYNTH_REQUIRE_ARM_BINUTILS is set but arm-none-eabi-as or an ARM-capable \
             objdump is missing"
        );
    }
    if !present {
        eprintln!(
            "verify_embedder_r10_floor: SHIM HALF NOT RUN — no ARM binutils on this host \
             (set SYNTH_REQUIRE_ARM_BINUTILS=1 to make that a failure)"
        );
    }
    present
}

/// THE NEGATIVE CONTROL, through the real CLI and a real objdump: with the
/// manifest of a one-page module, a shim that sets R10 below 65536 is
/// REFUSED and one that sets it equal or larger is accepted.
#[test]
fn verify_embedder_refuses_a_shim_below_the_declared_initial_size() {
    if !binutils_available() {
        return;
    }
    let verify = |writer: &str, manifests: &[&Path]| {
        verify(writer, manifests).expect("binutils were present a moment ago")
    };
    // The floor comes from a manifest synth itself wrote: 65536.
    let sw = with(RELOC, &["--safety-bounds", "software"]);
    let text = manifest_of("ve", LOAD_1PAGE, &sw).expect("manifest");
    let d = dir("ve_manifests");
    let one_page = d.join("one.safety-manifest.json");
    std::fs::write(&one_page, &text).unwrap();
    let three_pages = d.join("three.safety-manifest.json");
    std::fs::write(
        &three_pages,
        manifest_of("ve3", LOAD_3PAGES, &sw).expect("manifest"),
    )
    .unwrap();
    let no_floor = d.join("nofloor.safety-manifest.json");
    std::fs::write(
        &no_floor,
        manifest_of("venf", LOAD_IMPORTED, &sw).expect("manifest"),
    )
    .unwrap();

    // Equal (65536), larger from a literal (200000), larger by a shift (131072).
    for writer in ["boot_ok", "boot_lit", "boot_shift"] {
        let v = verify(writer, &[&one_page]);
        assert!(v.ok, "{writer} must be accepted: {}", v.stderr);
        assert!(
            v.stdout.contains("R10 floor: 1 acknowledged write(s)")
                && v.stdout.contains(">= 65536 bytes"),
            "{writer}: {}",
            v.stdout
        );
    }

    // Smaller: 0x8000.
    let v = verify("boot_small", &[&one_page]);
    assert!(!v.ok, "boot_small must be refused: {}", v.stdout);
    assert!(
        v.stderr.contains("R10 = 32768") && v.stderr.contains("BELOW"),
        "{}",
        v.stderr
    );
    assert!(!v.stdout.contains("verify-embedder OK"), "{}", v.stdout);
    // 65536 first, 256 after a call.
    let v = verify("boot_two", &[&one_page]);
    assert!(!v.ok && v.stderr.contains("R10 = 256"), "{}", v.stderr);
    // Not link-time constants: refused as unchecked, by name.
    for writer in ["boot_runtime", "boot_branchy"] {
        let v = verify(writer, &[&one_page]);
        assert!(
            !v.ok && v.stderr.contains("cannot be checked"),
            "{writer}: {}",
            v.stderr
        );
    }

    // The floor is the LARGEST any given manifest records: 200000 clears
    // three pages (196608), 131072 does not.
    assert!(verify("boot_lit", &[&one_page, &three_pages]).ok);
    let v = verify("boot_shift", &[&one_page, &three_pages]);
    assert!(!v.ok && v.stderr.contains("196608"), "{}", v.stderr);

    // No manifest: the register scan alone, and the output SAYS the floor was
    // not checked. A manifest recording no floor: nothing to check.
    let v = verify("boot_small", &[]);
    assert!(
        v.ok && v.stdout.contains("R10 floor: NOT CHECKED"),
        "{}",
        v.stdout
    );
    let v = verify("boot_small", &[&no_floor]);
    assert!(v.ok && v.stdout.contains("record none"), "{}", v.stdout);
}
