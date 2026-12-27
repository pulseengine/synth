//! RQ-93-RAMSIZE: a self-contained Cortex-M image clears all of its declared
//! memory at the start, so on a chip with less RAM it stops with a fault there.
//! synth says how much RAM an image needs, and with `--ram-size` it refuses an
//! image that needs more than the chip has.
//!
//! rivet: verifies RQ-93-RAMSIZE

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

const LOW: &[&str] = &["--stack-layout", "low", "--stack-size", "1024"];
const ONE_PAGE: &str = r#"(module (memory 1)
  (func (export "f") (param i32) (result i32)
    (i32.store (i32.const 8) (local.get 0)) (i32.load (i32.const 8))))"#;
const WITH_GLOBALS: &str = r#"(module (memory 2)
  (global $a (mut i32) (i32.const 7)) (global $b (mut i64) (i64.const 9))
  (func (export "f") (result i32)
    (global.set $a (i32.add (global.get $a) (i32.const 1))) (global.get $a)))"#;
const NO_MEMORY: &str = r#"(module (func (export "f") (param i32) (result i32)
    (i32.add (local.get 0) (i32.const 1))))"#;
/// The STM32F100 pass-through image of pulseengine/jess
/// (hardware/renode/gust-m3/passthrough_mem.wat); that chip has 8 KiB of RAM.
const JESS_PASSTHROUGH: &str = r#"(module
  (memory (export "memory") 1)
  (func (export "entry")
    (i32.store (i32.const 16) (i32.load (i32.const 0)))
    (i32.store (i32.const 20) (i32.load (i32.const 4)))
    (i32.store (i32.const 24) (i32.load (i32.const 8)))
    (i32.store (i32.const 28) (i32.load (i32.const 12)))))"#;

struct Case {
    dir: PathBuf,
}

impl Case {
    fn new(wat: &str) -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "ram_size_93_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).expect("temp dir");
        std::fs::write(dir.join("m.wat"), wat).expect("write module");
        Case { dir }
    }

    fn out(&self) -> PathBuf {
        self.dir.join("m.elf")
    }

    fn compile(&self, args: &[&str]) -> Output {
        let _ = std::fs::remove_file(self.out());
        Command::new(env!("CARGO_BIN_EXE_synth"))
            .arg("compile")
            .arg(self.dir.join("m.wat"))
            .arg("-o")
            .arg(self.out())
            .args(args)
            .output()
            .expect("run synth")
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn assert_refused(output: &Output, elf: &Path, what: &str) {
    assert!(!output.status.success(), "{what}: not refused");
    assert!(!elf.exists(), "{what}: refused, but wrote an image");
}

/// Exactly enough RAM compiles; one byte less is refused and names the need.
#[test]
fn the_exact_need_is_the_limit() {
    let image: &[&str] = &["--cortex-m", "-t", "cortex-m3"];
    let one: &[&str] = &["--func-name", "f"];
    // Low: stack + 256 + memory + globals. High: the stack starts at the top of
    // RAM, which synth places at a multiple of 64 KiB, at least 128 KiB up.
    let cases: &[(&str, &str, &[&[&str]], u32)] = &[
        ("one page, low", ONE_PAGE, &[LOW], 1024 + 256 + 65536),
        ("one page, high", ONE_PAGE, &[], 128 * 1024),
        (
            "one function, low",
            ONE_PAGE,
            &[LOW, one],
            1024 + 256 + 65536,
        ),
        ("one function, high", ONE_PAGE, &[one], 128 * 1024),
        (
            "globals, low",
            WITH_GLOBALS,
            &[LOW],
            1024 + 256 + 131072 + 12,
        ),
        ("globals, high", WITH_GLOBALS, &[], 192 * 1024),
        ("no memory, low", NO_MEMORY, &[LOW], 1024),
        (
            "jess passthrough",
            JESS_PASSTHROUGH,
            &[LOW],
            1024 + 256 + 65536,
        ),
    ];
    for (name, wat, extra, need) in cases {
        let case = Case::new(wat);
        let mut args = image.to_vec();
        args.extend(extra.iter().flat_map(|part| part.iter()));
        let plain = case.compile(&args);
        assert!(plain.status.success(), "{name}: {}", stderr(&plain));
        let unchecked = std::fs::read(case.out()).expect("image");

        let (enough, short) = (need.to_string(), (need - 1).to_string());
        let ok = case.compile(&[&args[..], &["--ram-size", &enough]].concat());
        assert!(ok.status.success(), "{name}, {need}: {}", stderr(&ok));
        assert_eq!(
            unchecked,
            std::fs::read(case.out()).expect("image"),
            "{name}: --ram-size must not change the image"
        );

        let refused = case.compile(&[&args[..], &["--ram-size", &short]].concat());
        assert_refused(&refused, &case.out(), name);
        assert!(
            stderr(&refused).contains(&format!("the image needs {need} bytes")),
            "{name}: {}",
            stderr(&refused)
        );
    }
}

/// The STM32F100 has 8 KiB; the image that ran there before is refused now.
#[test]
fn the_jess_image_is_refused_for_its_chip() {
    let case = Case::new(JESS_PASSTHROUGH);
    let args = [
        &["--cortex-m", "-t", "cortex-m3", "--ram-size", "8192"],
        LOW,
    ]
    .concat();
    assert_refused(&case.compile(&args), &case.out(), "8 KiB");
}

/// Without the option there is one line for an image with a memory, none else.
#[test]
fn the_need_is_said_without_the_option() {
    let note = "note: the image needs 66 KiB of RAM from 0x20000000";
    let args = [&["--cortex-m", "-t", "cortex-m3"], LOW].concat();
    let said = |wat: &str, args: &[&str]| {
        let output = Case::new(wat).compile(args);
        assert!(output.status.success(), "{}", stderr(&output));
        stderr(&output).matches("KiB of RAM from").count()
    };
    assert!(stderr(&Case::new(ONE_PAGE).compile(&args)).contains(note));
    assert_eq!(said(ONE_PAGE, &args), 1);
    assert_eq!(said(NO_MEMORY, &args), 0);
    assert_eq!(said(ONE_PAGE, &["-t", "cortex-m3", "--relocatable"]), 0);
}

/// Where synth does not choose the memory layout, the option is refused.
#[test]
fn the_option_is_refused_where_it_checks_nothing() {
    let import = r#"(module (import "env" "g" (func $g)) (memory 1)
      (func (export "f") (call $g)))"#;
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "relocatable",
            ONE_PAGE,
            &["-t", "cortex-m3", "--relocatable"],
        ),
        ("import", import, &["--cortex-m", "-t", "cortex-m3"]),
        ("riscv", ONE_PAGE, &["-b", "riscv", "-t", "rv32imac"]),
        ("aarch64", ONE_PAGE, &["-b", "aarch64"]),
        ("cortex-r5", NO_MEMORY, &["-t", "cortex-r5"]),
    ];
    for (name, wat, args) in cases {
        let case = Case::new(wat);
        let output = case.compile(&[args, &["--ram-size", "1000000"][..]].concat());
        assert_refused(&output, &case.out(), name);
        assert!(
            stderr(&output).contains("--ram-size"),
            "{name}: {}",
            stderr(&output)
        );
    }
}
