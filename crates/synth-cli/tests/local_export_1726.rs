//! #1726 — `--local-export NAME` keeps a wasm export out of cross-object
//! symbol resolution, so two relocatable objects that both export
//! `cabi_realloc` (every wit-bindgen core does) link into one image.
//!
//! Red half (today's behaviour, and still the behaviour WITHOUT the flag): a
//! real linker refuses the pair with a duplicate-symbol error. Green half:
//! with `--local-export cabi_realloc` on both, the same linker accepts them,
//! `cabi_realloc` is `STB_LOCAL` in each object (locals-first, `sh_info` =
//! first non-local), and every other export stays `STB_GLOBAL`. Run on the
//! ARM Thumb-2 (`cortex-m3`), A32 (`cortex-r5`) and AArch64 writers.
//!
//! The link legs use the Rust toolchain's own `rust-lld` (GNU flavor, found
//! via `rustc --print sysroot`) for every configuration and NEVER skip: a
//! missing `rust-lld` fails the test, so CI cannot pass it vacuously.
//! `arm-none-eabi-ld` / `ld.lld` on PATH add optional extra legs. The symtab
//! legs, including the duplicate rule in miniature (the GLOBAL defined names
//! the two objects share), run as well. Also pinned: every refusal the
//! flag has, and the provenance / SBOM record of the edit.

use std::path::{Path, PathBuf};
use std::process::Command;

use object::elf;
use object::read::elf::{FileHeader, SectionHeader, Sym};
use object::{Endianness, FileKind};

mod artifact_guard;

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

fn scratch(tag: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-1726-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// A wit-bindgen-shaped core: `cabi_realloc` (a bump allocator over linear
/// memory) plus one distinct export that calls it internally. `base`
/// differentiates the two objects' bodies.
fn module(entry: &str, base: u32) -> String {
    format!(
        r#"(module
  (memory 1)
  (func $realloc (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
    (local $p i32)
    (local.set $p (i32.load (i32.const 0)))
    (i32.store (i32.const 0) (i32.add (local.get $p) (local.get 3)))
    (i32.add (i32.add (local.get $p) (i32.const {base})) (local.get 2)))
  (func (export "{entry}") (param i32) (result i32)
    (i32.add
      (call $realloc (i32.const 0) (i32.const 0) (i32.const 4) (local.get 0))
      (i32.mul (call $realloc (i32.const 0) (i32.const 0) (i32.const 8) (i32.const 16))
               (i32.const 3)))))"#
    )
}

/// Compile `wat` with `flags`; the object must be THIS invocation's output.
fn compile(dir: &Path, name: &str, wat: &str, flags: &[&str]) -> PathBuf {
    let src = dir.join(format!("{name}.wat"));
    std::fs::write(&src, wat).unwrap();
    let out = dir.join(format!("{name}.o"));
    let mut cmd = Command::new(synth());
    cmd.arg("compile").arg(&src).args(flags).arg("-o").arg(&out);
    artifact_guard::compile_artifact_or_panic(&mut cmd, &out, name);
    out
}

/// Run a compile that must be REFUSED; return its stderr.
fn refused(dir: &Path, name: &str, wat: &str, flags: &[&str]) -> String {
    let src = dir.join(format!("{name}.wat"));
    std::fs::write(&src, wat).unwrap();
    let out = dir.join(format!("{name}.o"));
    let _ = std::fs::remove_file(&out);
    let o = Command::new(synth())
        .arg("compile")
        .arg(&src)
        .args(flags)
        .arg("-o")
        .arg(&out)
        .output()
        .expect("run synth");
    let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
    assert!(
        !o.status.success(),
        "{name} {flags:?}: expected a refusal, got exit 0\n{stderr}"
    );
    assert!(!out.exists(), "{name}: a refused compile wrote an object");
    stderr
}

/// (name, binding, defined) per symbol, and `.symtab`'s `sh_info`.
struct SymTab {
    syms: Vec<(String, elf::SymbolBind, bool)>,
    sh_info: u32,
}

fn symtab_of<H: FileHeader<Endian = Endianness>>(bytes: &[u8]) -> SymTab {
    let header = H::parse(bytes).expect("valid ELF");
    let endian = header.endian().unwrap();
    let sections = header.sections(endian, bytes).unwrap();
    let (idx, sec) = sections
        .iter()
        .enumerate()
        .find(|(_, s)| s.sh_type(endian) == elf::SHT_SYMTAB)
        .expect("symtab present");
    let sh_info = sec.sh_info(endian);
    let table = sections
        .symbol_table_by_index(endian, bytes, object::SectionIndex(idx))
        .expect("parse symtab");
    let strings = table.strings();
    let syms = table
        .iter()
        .map(|s| {
            (
                String::from_utf8_lossy(s.name(endian, strings).unwrap_or(b"")).into_owned(),
                s.st_bind(),
                s.st_shndx(endian) != elf::SHN_UNDEF,
            )
        })
        .collect();
    SymTab { syms, sh_info }
}

fn symtab(path: &Path) -> SymTab {
    let bytes = std::fs::read(path).unwrap();
    match FileKind::parse(&*bytes).expect("object kind") {
        FileKind::Elf32 => symtab_of::<elf::FileHeader32<Endianness>>(&bytes),
        FileKind::Elf64 => symtab_of::<elf::FileHeader64<Endianness>>(&bytes),
        k => panic!("{}: not ELF ({k:?})", path.display()),
    }
}

impl SymTab {
    fn bindings(&self, name: &str) -> Vec<elf::SymbolBind> {
        self.syms
            .iter()
            .filter(|s| s.0 == name)
            .map(|s| s.1)
            .collect()
    }
    fn global_defined(&self) -> Vec<String> {
        self.syms
            .iter()
            .filter(|s| s.1 == elf::STB_GLOBAL && s.2)
            .map(|s| s.0.clone())
            .collect()
    }
    /// ELF: every LOCAL precedes every non-local; `sh_info` = first non-local.
    fn assert_locals_first(&self, what: &str) {
        let first = self
            .syms
            .iter()
            .position(|s| s.1 != elf::STB_LOCAL)
            .unwrap_or(self.syms.len());
        assert!(
            self.syms[first..].iter().all(|s| s.1 != elf::STB_LOCAL),
            "{what}: a LOCAL symbol follows a non-local one: {:?}",
            self.syms
        );
        assert_eq!(
            self.sh_info, first as u32,
            "{what}: `.symtab` sh_info must index the first non-local symbol"
        );
    }
}

/// A linker invocation: the program and the arguments that put it in its GNU
/// (`ld`) flavor.
struct Linker {
    name: String,
    program: PathBuf,
    prefix: Vec<&'static str>,
}

/// The toolchain's own `rust-lld`, in its GNU flavor. Every job that runs
/// `cargo test` has the Rust toolchain, so this leg NEVER skips: a missing
/// `rust-lld` FAILS the test rather than turning the link evidence vacuous.
fn rust_lld() -> Linker {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let out = |args: &[&str]| -> String {
        let o = Command::new(&rustc)
            .args(args)
            .output()
            .unwrap_or_else(|e| panic!("#1726: cannot run `{rustc} {args:?}`: {e}"));
        assert!(o.status.success(), "#1726: `{rustc} {args:?}` failed");
        String::from_utf8(o.stdout).unwrap()
    };
    let sysroot = PathBuf::from(out(&["--print", "sysroot"]).trim());
    let host = out(&["-vV"])
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
        .expect("#1726: `rustc -vV` names no host triple");
    let bin = sysroot.join("lib").join("rustlib").join(&host).join("bin");
    let exe = if cfg!(windows) { ".exe" } else { "" };
    let lld = bin.join(format!("rust-lld{exe}"));
    assert!(
        lld.is_file(),
        "#1726: rust-lld not found at {} — the link legs of this test REQUIRE \
         the toolchain's rust-lld (it ships in the rustc component); refusing to \
         skip them",
        lld.display()
    );
    Linker {
        name: format!("rust-lld ({})", lld.display()),
        program: lld,
        prefix: vec!["-flavor", "gnu"],
    }
}

/// Optional extra linkers on PATH (each that runs is an additional leg).
fn path_linkers(candidates: &[&'static str]) -> Vec<Linker> {
    candidates
        .iter()
        .filter(|t| {
            Command::new(t)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        })
        .map(|t| Linker {
            name: t.to_string(),
            program: PathBuf::from(t),
            prefix: Vec::new(),
        })
        .collect()
}

/// A FINAL link of the two objects into one image (`-e` names an export).
fn link(ld: &Linker, img: &Path, a: &Path, b: &Path, entry: &str) -> (bool, String) {
    let _ = std::fs::remove_file(img);
    let o = Command::new(&ld.program)
        .args(&ld.prefix)
        .args(["-e", entry, "-o"])
        .arg(img)
        .arg(a)
        .arg(b)
        .output()
        .unwrap_or_else(|e| panic!("run {}: {e}", ld.name));
    let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
    (o.status.success() && img.exists(), stderr)
}

/// The red half then the green half with one linker.
fn link_red_green(tag: &str, ld: &Linker, dir: &Path, objs: [&Path; 4]) {
    let [a, b, al, bl] = objs;
    let slug: String = ld
        .name
        .chars()
        .take_while(|c| !c.is_whitespace())
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let (ok, err) = link(ld, &dir.join(format!("{slug}_global.elf")), a, b, "a_entry");
    assert!(
        !ok,
        "{tag}: RED half — {} must refuse two objects that both define \
         cabi_realloc GLOBAL",
        ld.name
    );
    assert!(
        err.contains("cabi_realloc")
            && (err.contains("duplicate symbol") || err.contains("multiple definition")),
        "{tag}: the {} refusal must be the duplicate-symbol error on cabi_realloc: {err}",
        ld.name
    );
    let img_path = dir.join(format!("{slug}_local.elf"));
    let (ok, err) = link(ld, &img_path, al, bl, "a_entry");
    assert!(
        ok,
        "{tag}: GREEN half — {} must link the --local-export objects: {err}",
        ld.name
    );
    let img = symtab(&img_path);
    for e in ["a_entry", "b_entry"] {
        assert_eq!(
            img.bindings(e),
            vec![elf::STB_GLOBAL],
            "{tag} {}: {e} in image",
            ld.name
        );
    }
    assert_eq!(
        img.bindings("cabi_realloc"),
        vec![elf::STB_LOCAL, elf::STB_LOCAL],
        "{tag} {}: the image keeps each object's own LOCAL cabi_realloc",
        ld.name
    );
    println!("#1726 {tag}: {} red + green link legs ran", ld.name);
}

/// The whole red/green leg for one backend configuration: symtab checks,
/// the MANDATORY rust-lld link, then any optional PATH linkers.
fn colink_leg(tag: &str, flags: &[&str], extra_linkers: &[&'static str]) {
    let dir = scratch(tag);
    let (wa, wb) = (module("a_entry", 1024), module("b_entry", 2048));
    let a = compile(&dir, "a", &wa, flags);
    let b = compile(&dir, "b", &wb, flags);
    let mut lflags = flags.to_vec();
    lflags.extend(["--local-export", "cabi_realloc"]);
    let al = compile(&dir, "a_local", &wa, &lflags);
    let bl = compile(&dir, "b_local", &wb, &lflags);

    // Symtab: without the flag both objects define `cabi_realloc` GLOBAL —
    // the duplicate rule in miniature, which is what the linker refuses.
    let (sa, sb) = (symtab(&a), symtab(&b));
    let shared: Vec<String> = sa
        .global_defined()
        .into_iter()
        .filter(|n| sb.global_defined().contains(n))
        .collect();
    assert_eq!(
        shared,
        vec!["cabi_realloc".to_string()],
        "{tag}: without --local-export the two objects must collide on cabi_realloc only"
    );

    // With the flag: `cabi_realloc` is LOCAL (and still defined), the entry
    // stays GLOBAL, ordering and sh_info hold, and nothing is shared.
    for (path, entry) in [(&al, "a_entry"), (&bl, "b_entry")] {
        let st = symtab(path);
        let what = format!("{tag} {}", path.display());
        assert_eq!(
            st.bindings("cabi_realloc"),
            vec![elf::STB_LOCAL],
            "{what}: cabi_realloc must be exactly one LOCAL symbol"
        );
        assert!(
            st.syms.iter().any(|s| s.0 == "cabi_realloc" && s.2),
            "{what}: cabi_realloc must still be defined (internal calls reach it)"
        );
        assert_eq!(
            st.bindings(entry),
            vec![elf::STB_GLOBAL],
            "{what}: {entry} must stay GLOBAL"
        );
        st.assert_locals_first(&what);
    }
    let (sal, sbl) = (symtab(&al), symtab(&bl));
    assert!(
        sal.global_defined()
            .iter()
            .all(|n| !sbl.global_defined().contains(n)),
        "{tag}: with --local-export the objects must share no GLOBAL definition"
    );

    // The real linkers: rust-lld always (never skipped), then PATH extras.
    let objs = [a.as_path(), b.as_path(), al.as_path(), bl.as_path()];
    link_red_green(tag, &rust_lld(), &dir, objs);
    for ld in path_linkers(extra_linkers) {
        link_red_green(tag, &ld, &dir, objs);
    }
}

// rivet: verifies RQ-92-CLOSE1726
#[test]
fn colink_thumb2_cortex_m3_1726() {
    colink_leg(
        "m3",
        &["-t", "cortex-m3", "--relocatable"],
        &["arm-none-eabi-ld", "ld.lld"],
    );
}

#[test]
fn colink_a32_cortex_r5_1726() {
    colink_leg(
        "r5",
        &["-t", "cortex-r5", "--relocatable"],
        &["arm-none-eabi-ld", "ld.lld"],
    );
}

#[test]
fn colink_aarch64_1726() {
    colink_leg("a64", &["-b", "aarch64"], &["ld.lld"]);
}

/// Per NAME: a second export name of the same function stays GLOBAL.
#[test]
fn local_export_is_per_name_1726() {
    let dir = scratch("alias");
    let wat = r#"(module
  (func $r (export "cabi_realloc") (export "cabi_realloc_wit_bindgen_0_52_0")
    (param i32 i32 i32 i32) (result i32) (local.get 3))
  (func (export "go") (result i32)
    (call $r (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 7))))"#;
    for (tag, flags) in [
        ("m3", &["-t", "cortex-m3", "--relocatable"][..]),
        ("a64", &["-b", "aarch64"][..]),
    ] {
        let mut f = flags.to_vec();
        f.extend(["--local-export", "cabi_realloc"]);
        let st = symtab(&compile(&dir, &format!("alias_{tag}"), wat, &f));
        assert_eq!(st.bindings("cabi_realloc"), vec![elf::STB_LOCAL], "{tag}");
        assert_eq!(
            st.bindings("cabi_realloc_wit_bindgen_0_52_0"),
            vec![elf::STB_GLOBAL],
            "{tag}: the other export name of the same function stays GLOBAL"
        );
        st.assert_locals_first(tag);
        // Both names, as gale's objcopy invocation localizes them.
        f.extend(["--local-export", "cabi_realloc_wit_bindgen_0_52_0"]);
        let st = symtab(&compile(&dir, &format!("alias2_{tag}"), wat, &f));
        assert_eq!(
            st.bindings("cabi_realloc_wit_bindgen_0_52_0"),
            vec![elf::STB_LOCAL],
            "{tag}"
        );
        assert_eq!(st.bindings("go"), vec![elf::STB_GLOBAL], "{tag}");
        st.assert_locals_first(tag);
    }
}

/// Every refusal names the flag and the name, and exits non-zero.
#[test]
fn local_export_refusals_1726() {
    let dir = scratch("refuse");
    let wat = module("a_entry", 1024);
    let lx = ["--local-export", "cabi_realloc"];
    let cases: Vec<(&str, Vec<&str>, &str, &str)> = vec![
        (
            "not_an_export",
            vec!["-t", "cortex-m3", "--relocatable", "--local-export", "nope"],
            "nope",
            "no function this object places is exported",
        ),
        (
            "synth_start",
            vec![
                "-t",
                "cortex-m3",
                "--relocatable",
                "--local-export",
                "__synth_start",
            ],
            "__synth_start",
            "start-function entry",
        ),
        (
            "every_export",
            vec![
                "-t",
                "cortex-m3",
                "--relocatable",
                "--local-export",
                "cabi_realloc",
                "--local-export",
                "a_entry",
            ],
            "cabi_realloc",
            "nothing a host can link against",
        ),
        (
            "single_root_itself",
            vec![
                "-t",
                "cortex-m3",
                "--relocatable",
                "-n",
                "a_entry",
                "--local-export",
                "a_entry",
            ],
            "a_entry",
            "nothing a host can link against",
        ),
        (
            "cortex_m_image",
            [&["-t", "cortex-m3"][..], &lx].concat(),
            "cabi_realloc",
            "self-contained Cortex-M image",
        ),
        (
            "a32_image",
            [&["-t", "cortex-r5"][..], &lx].concat(),
            "cabi_realloc",
            "self-contained A32 image",
        ),
        (
            "riscv",
            [&["-b", "riscv"][..], &lx].concat(),
            "cabi_realloc",
            "'riscv' backend",
        ),
        (
            "x86_64",
            [&["-b", "x86_64"][..], &lx].concat(),
            "--local-export",
            "-b x86_64 does not support",
        ),
        (
            "aarch64_single_function",
            [&["-b", "aarch64", "-n", "a_entry"][..], &lx].concat(),
            "cabi_realloc",
            "single-function path",
        ),
    ];
    for (name, flags, needle_name, needle_why) in cases {
        let err = refused(&dir, name, &wat, &flags);
        assert!(
            err.contains("--local-export") && err.contains(needle_name) && err.contains(needle_why),
            "{name}: the refusal must name the flag, {needle_name:?} and {needle_why:?}: {err}"
        );
    }
}

/// The edit is recorded: `local_exports` in the provenance sidecar and a
/// `synth:local-export` property in the SBOM — and absent without the flag.
#[test]
fn local_export_recorded_in_provenance_and_sbom_1726() {
    let dir = scratch("record");
    let wat = module("a_entry", 1024);
    let base = [
        "-t",
        "cortex-m3",
        "--relocatable",
        "--emit-provenance",
        "--sbom",
    ];
    let with = compile(
        &dir,
        "rec",
        &wat,
        &[&base[..], &["--local-export", "cabi_realloc"]].concat(),
    );
    let prov: serde_json::Value = serde_json::from_slice(
        &std::fs::read(format!("{}.provenance.json", with.display())).unwrap(),
    )
    .unwrap();
    assert_eq!(prov["local_exports"], serde_json::json!(["cabi_realloc"]));
    let sbom: serde_json::Value =
        serde_json::from_slice(&std::fs::read(dir.join("rec.cdx.json")).unwrap()).unwrap();
    let props = sbom["metadata"]["properties"].as_array().unwrap();
    assert!(
        props
            .iter()
            .any(|p| p["name"] == "synth:local-export" && p["value"] == "cabi_realloc"),
        "SBOM must record the localized export: {props:?}"
    );

    let without = compile(&dir, "norec", &wat, &base);
    let prov: serde_json::Value = serde_json::from_slice(
        &std::fs::read(format!("{}.provenance.json", without.display())).unwrap(),
    )
    .unwrap();
    assert!(
        prov.get("local_exports").is_none(),
        "absent without the flag"
    );
    let sbom = std::fs::read_to_string(dir.join("norec.cdx.json")).unwrap();
    assert!(!sbom.contains("synth:local-export"));
}
