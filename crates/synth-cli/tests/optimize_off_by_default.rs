//! RQ-93-OPTOFF: the optimizing code path runs only when `--optimize` asks for it.
// rivet: verifies RQ-93-OPTOFF

use std::path::PathBuf;
use std::process::{Command, Output};

mod artifact_guard;

const WAT: &str = r#"(module
  (func (export "f") (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.add i32.const 7 i32.mul))"#;

fn command(tag: &str, flags: &[&str]) -> (Command, PathBuf) {
    let src = artifact_guard::unique_artifact(&format!("optoff_src_{tag}"), "wat");
    let elf = artifact_guard::unique_artifact(&format!("optoff_{tag}"), "elf");
    std::fs::write(&src, WAT).expect("write the program");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_synth"));
    let target: &[&str] = match flags.contains(&"--target") {
        true => &[],
        false => &["--target", "cortex-m4"],
    };
    cmd.arg("compile")
        .arg(&src)
        .arg("-o")
        .arg(&elf)
        .arg("--all-exports")
        .args(target)
        .args(flags)
        .env("SYNTH_PATH_DEBUG", "1");
    (cmd, elf)
}

fn compile(tag: &str, flags: &[&str]) -> (Vec<u8>, String) {
    let (mut cmd, elf) = command(tag, flags);
    let (bytes, out): (Vec<u8>, Output) =
        artifact_guard::compile_artifact_with_output(&mut cmd, &elf)
            .unwrap_or_else(|e| panic!("{tag}: {e}"));
    (bytes, String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn an_image_uses_the_direct_path_unless_asked() {
    let (default, log) = compile("default", &[]);
    assert!(log.contains("[path-debug] direct"), "{log}");
    assert!(!log.contains("[path-debug] optimized"), "{log}");
    let (direct, _) = compile("direct", &["--no-optimize"]);
    assert_eq!(default, direct, "the default is --no-optimize");
}

#[test]
fn asking_for_the_optimizing_path_warns() {
    let (_, log) = compile("optimize", &["--optimize"]);
    assert!(log.contains("[path-debug] optimized"), "{log}");
    assert!(log.contains("not trusted yet"), "{log}");
}

/// Two functions of one A32 image share one start of linear memory.
/// The optimizing path used a fixed address and the direct path R11.
#[test]
fn an_a32_image_refuses_the_optimizing_path() {
    let (mut cmd, elf) = command("a32", &["--optimize", "--target", "cortex-r5"]);
    let out = cmd.output().expect("run synth");
    let log = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{log}");
    assert!(log.contains("Leave --optimize out"), "{log}");
    assert!(!elf.exists());
    // The way out, and an object, where the option does nothing.
    let (_, log) = compile("a32_default", &["--target", "cortex-r5"]);
    assert!(log.contains("[path-debug] direct"), "{log}");
    compile(
        "a32_object",
        &["--optimize", "--target", "cortex-r5", "--relocatable"],
    );
}

#[test]
fn both_options_together_are_refused() {
    let (mut cmd, elf) = command("both", &["--optimize", "--no-optimize"]);
    let out = cmd.output().expect("run synth");
    assert!(!out.status.success());
    assert!(!elf.exists());
}
