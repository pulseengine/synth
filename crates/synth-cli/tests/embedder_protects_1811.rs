//! RQ-92-EMBEDPROT (#1811) — `--embedder-protects` on `-b aarch64`.
//!
//! The EMBEDDER protects linear memory with host page protection, so synth
//! emits no per-access bounds check, and every safety record says who holds
//! the obligation instead of reading as unprotected. The contract:
//!
//! | shape                                                  | verdict                                   |
//! |--------------------------------------------------------|-------------------------------------------|
//! | `-b aarch64 --embedder-protects` (module path)         | accept; loads/stores == `--safety-bounds none` bytes |
//! | its safety manifest / `--sbom` / `--emit-provenance`   | `embedder-protects` + the window, never `none` |
//! | `-b aarch64` without the flag                          | unchanged: `software`, guards emitted     |
//! | `-b arm` / `riscv` / `x86_64` + the flag               | refuse, by name                           |
//! | the flag + `--safety-bounds X` / `--bounds-check`      | refuse                                    |
//! | the flag + `--proven-safe`                             | refuse                                    |
//! | the flag on `--func-index` / `--func-name`             | refuse                                    |
//! | memory 0 of 65536 pages (4 GiB, #1826)                 | accept; manifest records 4294967296 bytes |
//! | two memories                                           | refuse (the #406 multi-memory gate)       |
//! | the flag + `--local-export NAME` (#1726)               | accept; both records side by side         |
//!
//! The execution evidence (in-window accesses against kiln, the fault
//! address of an out-of-bounds access, and the object diff against the
//! default) is `crates/synth-oracle/tests/aarch64_embedder_protects_kiln_oracle.rs`.

use std::path::{Path, PathBuf};
use std::process::Command;

mod artifact_guard;

/// Loads and stores only — no memory.size/grow and no bulk op, the three
/// lowerings that differ from `--safety-bounds none` (which declines the
/// first two and carries no bulk-range check).
const ACCESSES: &str = r#"(module (memory 1)
  (func (export "ld") (param i32) (result i32) (i32.load offset=4 (local.get 0)))
  (func (export "ld8s") (param i32) (result i32) (i32.load8_s offset=70000 (local.get 0)))
  (func (export "st64") (param i32 i64) (i64.store offset=0xFFFFFFFF (local.get 0) (local.get 1)))
  (func (export "ldf") (param i32) (result f64) (f64.load offset=8 (local.get 0))))"#;

const WINDOW: &str = "8589934598";

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

/// One fixture file PER call: tests run in parallel threads.
fn fixture(tag: &str, wat: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("synth_embedder_protects_1811");
    std::fs::create_dir_all(&dir).expect("mkdir");
    let p = dir.join(format!("{tag}.wat"));
    std::fs::write(&p, wat).expect("write wat");
    p
}

fn run(input: &Path, out: &Path, extra: &[&str]) -> (bool, String) {
    let o = Command::new(synth())
        .arg("compile")
        .arg(input)
        .arg("-o")
        .arg(out)
        .args(extra)
        .output()
        .expect("run synth");
    (
        o.status.success(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

fn assert_refused(tag: &str, wat: &str, extra: &[&str], needles: &[&str]) {
    let input = fixture(tag, wat);
    let out = artifact_guard::unique_artifact(&format!("ep1811_{tag}"), "o");
    let (ok, err) = run(&input, &out, extra);
    assert!(!ok, "{tag}: expected a refusal, got success. stderr: {err}");
    for n in needles {
        assert!(
            err.contains(n),
            "{tag}: refusal does not mention {n:?}: {err}"
        );
    }
    assert!(
        !out.exists(),
        "{tag}: a refused compile left an object behind"
    );
}

/// Compile, returning (object bytes, output path).
fn bytes(tag: &str, wat: &str, extra: &[&str]) -> (Vec<u8>, PathBuf) {
    let input = fixture(tag, wat);
    let out = artifact_guard::unique_artifact(&format!("ep1811_{tag}"), "o");
    let mut cmd = Command::new(synth());
    cmd.arg("compile")
        .arg(&input)
        .arg("-o")
        .arg(&out)
        .args(extra);
    (
        artifact_guard::compile_bytes_or_panic(&mut cmd, &out, tag),
        out,
    )
}

fn sidecar(out: &Path, suffix: &str) -> PathBuf {
    let stem = out.file_stem().unwrap().to_string_lossy().into_owned();
    out.with_file_name(format!("{stem}{suffix}"))
}

#[test]
fn accesses_are_the_unguarded_lowering_1811() {
    // Per-access, the flag emits exactly what the explicit unchecked opt-out
    // emits: byte-identical objects for a loads-and-stores module.
    let (ep, _) = bytes(
        "acc_ep",
        ACCESSES,
        &["-b", "aarch64", "--embedder-protects"],
    );
    let (none, _) = bytes(
        "acc_none",
        ACCESSES,
        &["-b", "aarch64", "--safety-bounds", "none"],
    );
    let (default, _) = bytes("acc_default", ACCESSES, &["-b", "aarch64"]);
    assert_eq!(
        ep, none,
        "--embedder-protects must emit no per-access guard"
    );
    assert_ne!(
        ep, default,
        "the default must still guard (otherwise this test proves nothing)"
    );
}

#[test]
fn manifest_records_the_embedder_obligation_1811() {
    let (_, out) = bytes(
        "man_ep",
        ACCESSES,
        &["-b", "aarch64", "--embedder-protects"],
    );
    let m = std::fs::read_to_string(sidecar(&out, ".safety-manifest.json"))
        .expect("an --embedder-protects object always gets a manifest");
    assert!(
        m.contains("\"safety_bounds\": \"embedder-protects\""),
        "{m}"
    );
    assert!(
        m.contains("\"memory_protection\": \"embedder-page-protection\""),
        "{m}"
    );
    assert!(
        m.contains(&format!("\"embedder_window_bytes\": {WINDOW}")),
        "{m}"
    );
    assert!(m.contains("\"linear_memory_bytes\": 65536"), "{m}");
    assert!(
        !m.contains("\"none\""),
        "the manifest reads as unprotected: {m}"
    );

    // Without the flag nothing moved: `software`, and none of the new keys.
    let (_, out) = bytes("man_default", ACCESSES, &["-b", "aarch64"]);
    let m = std::fs::read_to_string(sidecar(&out, ".safety-manifest.json")).unwrap();
    assert!(m.contains("\"safety_bounds\": \"software\""), "{m}");
    assert!(!m.contains("embedder"), "{m}");
}

#[test]
fn sbom_and_provenance_record_it_too_1811() {
    let (_, out) = bytes(
        "rec_ep",
        ACCESSES,
        &[
            "-b",
            "aarch64",
            "--embedder-protects",
            "--sbom",
            "--emit-provenance",
        ],
    );
    let sbom = std::fs::read_to_string(sidecar(&out, ".cdx.json")).expect("sbom");
    for needle in [
        "\"synth:safety-bounds\"",
        "\"embedder-protects\"",
        "\"synth:memory-protection\"",
        "\"embedder-page-protection\"",
        "\"synth:embedder-window-bytes\"",
        &format!("\"{WINDOW}\""),
    ] {
        assert!(sbom.contains(needle), "SBOM lacks {needle}: {sbom}");
    }
    let mut prov = out.clone().into_os_string();
    prov.push(".provenance.json");
    let prov = std::fs::read_to_string(PathBuf::from(prov)).expect("provenance");
    assert!(
        prov.contains("\"memory_protection\": \"embedder-page-protection\""),
        "{prov}"
    );

    // The default build's records are untouched.
    let (_, out) = bytes(
        "rec_default",
        ACCESSES,
        &["-b", "aarch64", "--sbom", "--emit-provenance"],
    );
    let sbom = std::fs::read_to_string(sidecar(&out, ".cdx.json")).unwrap();
    assert!(!sbom.contains("embedder"), "{sbom}");
    let mut prov = out.into_os_string();
    prov.push(".provenance.json");
    let prov = std::fs::read_to_string(PathBuf::from(prov)).unwrap();
    assert!(!prov.contains("memory_protection"), "{prov}");
}

#[test]
fn refused_on_every_other_backend_1811() {
    for (tag, backend) in [("arm", "arm"), ("riscv", "riscv"), ("x86", "x86_64")] {
        assert_refused(
            &format!("backend_{tag}"),
            ACCESSES,
            &["-b", backend, "--embedder-protects"],
            &[
                "--embedder-protects is only available with -b aarch64",
                backend,
                "#1811",
            ],
        );
    }
    // ARM is pointed at its own mechanism.
    assert_refused(
        "backend_arm_hint",
        ACCESSES,
        &["-b", "arm", "--relocatable", "--embedder-protects"],
        &["--embedder-mpu"],
    );
}

#[test]
fn refused_beside_an_explicit_bounds_mode_1811() {
    for mode in ["software", "none", "mask", "mpu"] {
        assert_refused(
            &format!("mode_{mode}"),
            ACCESSES,
            &[
                "-b",
                "aarch64",
                "--embedder-protects",
                "--safety-bounds",
                mode,
            ],
            &["selects the bounds mode itself", mode],
        );
    }
    assert_refused(
        "mode_legacy",
        ACCESSES,
        &["-b", "aarch64", "--embedder-protects", "--bounds-check"],
        &["--bounds-check"],
    );
}

#[test]
fn refused_with_proven_safe_and_on_the_single_function_path_1811() {
    assert_refused(
        "proven_safe",
        ACCESSES,
        &[
            "-b",
            "aarch64",
            "--embedder-protects",
            "--proven-safe",
            "/nonexistent/safe-accesses.json",
        ],
        &["--proven-safe", "nothing to elide"],
    );
    for (tag, extra) in [
        ("func_index", ["--func-index", "0"]),
        ("func_name", ["--func-name", "ld"]),
    ] {
        let mut args = vec!["-b", "aarch64", "--embedder-protects"];
        args.extend(extra);
        assert_refused(
            tag,
            ACCESSES,
            &args,
            &["single-function path", "--embedder-protects"],
        );
    }
}

#[test]
fn the_window_rule_at_the_4_gib_edge_1811() {
    // #1826: 65536 pages (4 GiB) is 2^32 bytes, a whole number of pages,
    // and synth now carries it exactly, so the flag accepts it and the
    // manifest records the exact size. (It was refused while the size
    // arrived saturated to 4294967295.) Its execution evidence is
    // `crates/synth-oracle/tests/aarch64_memory_4gib_1826_oracle.rs`.
    let (_, out) = bytes(
        "four_gib",
        r#"(module (memory 65536)
          (func (export "ld") (param i32) (result i32) (i32.load (local.get 0))))"#,
        &["-b", "aarch64", "--embedder-protects"],
    );
    let m = std::fs::read_to_string(sidecar(&out, ".safety-manifest.json")).unwrap();
    assert!(m.contains("\"linear_memory_bytes\": 4294967296"), "{m}");
    // One page less is accepted too, as before.
    let (_, out) = bytes(
        "max_pages",
        r#"(module (memory 65535)
          (func (export "ld") (param i32) (result i32) (i32.load (local.get 0))))"#,
        &["-b", "aarch64", "--embedder-protects"],
    );
    let m = std::fs::read_to_string(sidecar(&out, ".safety-manifest.json")).unwrap();
    assert!(m.contains("\"linear_memory_bytes\": 4294901760"), "{m}");

    // Two memories: refused by the multi-memory gate, flag or no flag.
    assert_refused(
        "two_memories",
        r#"(module (memory 1) (memory 1)
          (func (export "ld") (param i32) (result i32) (i32.load (local.get 0))))"#,
        &["-b", "aarch64", "--embedder-protects"],
        &["multi-memory", "aarch64"],
    );
}

#[test]
fn a_localized_export_keeps_the_embedder_record_1811() {
    // `--local-export` (#1726) only rebinds a symbol; the code and the
    // embedder's obligation are the same for a localized export. Both records
    // sit side by side.
    let flags = [
        "-b",
        "aarch64",
        "--relocatable",
        "--embedder-protects",
        "--sbom",
        "--emit-provenance",
    ];
    let (with_local, out) = bytes(
        "local_ep",
        ACCESSES,
        &[&flags[..], &["--local-export", "ld"]].concat(),
    );
    let (without, _) = bytes("local_ep_plain", ACCESSES, &flags);
    assert_ne!(with_local, without, "the symbol binding must differ");
    let m = std::fs::read_to_string(sidecar(&out, ".safety-manifest.json")).unwrap();
    assert!(
        m.contains("\"safety_bounds\": \"embedder-protects\""),
        "{m}"
    );
    let sbom = std::fs::read_to_string(sidecar(&out, ".cdx.json")).unwrap();
    assert!(sbom.contains("\"synth:local-export\""), "{sbom}");
    assert!(sbom.contains("\"synth:embedder-window-bytes\""), "{sbom}");
    let mut prov = out.into_os_string();
    prov.push(".provenance.json");
    let prov = std::fs::read_to_string(PathBuf::from(prov)).unwrap();
    assert!(prov.contains("\"local_exports\""), "{prov}");
    assert!(
        prov.contains("\"memory_protection\": \"embedder-page-protection\""),
        "{prov}"
    );
}
