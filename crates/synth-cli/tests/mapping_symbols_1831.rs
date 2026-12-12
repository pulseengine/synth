// rivet: verifies RQ-92-CLOSE1831
//! #1831 — AAELF32 mapping symbols (`$t` Thumb, `$a` A32, `$d` data) on every
//! ARM ELF synth writes, checked on a LINKED image.
//!
//! Without them a disassembler cannot tell synth's code from its literal
//! pools. Linked beside another object whose `.text` ends in a `$d` run (every
//! GNU/LLVM-assembled object with a literal pool does), synth's whole `.text`
//! inherits that `$d` and `llvm-objdump` prints every synth function as
//! `.word` data — the downstream report: a checker saw 8 of 42 functions and
//! passed vacuously.
//!
//! Each leg compiles a module, links it with the toolchain's own `rust-lld`
//! (GNU flavor, from `rustc --print sysroot`; NEVER skipped — a missing
//! `rust-lld` fails the test) AFTER a small foreign object that ends in a `$d`
//! run, and checks the linked image two ways:
//!
//! * STRUCTURAL (always runs): the expected code/data split is derived
//!   INDEPENDENTLY of the mapping symbols — by walking each function's
//!   instructions with the repo's own Thumb length decoder
//!   (`synth_backend::armv6m::is_wide_prefix`) and collecting the target of
//!   every PC-relative literal load (`LDR.W rt,[pc,#imm12]`, `LDR rt,[pc,#imm8]`),
//!   which is exactly the set of pool words. In the relocatable legs that set
//!   must also EQUAL the object's `R_ARM_ABS32` offsets. Then every byte of
//!   every function must sit in a mapping run of the right class: code bytes
//!   in `$t`/`$a`, pool words in `$d`, and every function start must carry its
//!   own code mark.
//! * `llvm-objdump -d` (when one is installed — the sysroot's `llvm-tools`,
//!   Homebrew's LLVM, or PATH): every line inside a function is an
//!   instruction except the pool words, which print as `.word`.
//!
//! The NEGATIVE CONTROL is the same image built from the same object with its
//! mapping symbols renamed out of the AAELF namespace (`$t` -> `_t`), i.e. the
//! object main produced: both checks must FAIL on it (functions read as data).
//!
//! Legs: a Thumb-2 relocatable object with end-of-function pools and a
//! `br_table`; the #345 literal-ISLAND fixture (a pool mid-function, branched
//! over); an A32 (cortex-r5) relocatable object; and the two self-contained
//! images (Cortex-M with vector table, startup literal, funcref table and data
//! ROM image inside `.text`; A32 at 0x8000), which need no link.

use object::read::elf::SectionHeader as _;
use object::{Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use synth_backend::{
    ElfBuilder, ElfSectionType, ElfType, MappingKind, Section, SectionFlags, Symbol, SymbolBinding,
    SymbolType,
};

const SYNTH: &str = env!("CARGO_BIN_EXE_synth");

fn scratch(tag: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-1831-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn repo_file(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

fn compile(dir: &Path, name: &str, wat: &Path, flags: &[&str]) -> PathBuf {
    let out = dir.join(name);
    let o = Command::new(SYNTH)
        .arg("compile")
        .arg(wat)
        .arg("-o")
        .arg(&out)
        .args(flags)
        .output()
        .expect("run synth");
    assert!(
        o.status.success(),
        "#1831: synth compile {flags:?} {} failed: {}",
        wat.display(),
        String::from_utf8_lossy(&o.stderr)
    );
    out
}

fn write_wat(dir: &Path, name: &str, text: &str) -> PathBuf {
    let p = dir.join(name);
    std::fs::write(&p, text).unwrap();
    p
}

/// The host toolchain's `lib/rustlib/<host>/bin`.
fn rustlib_bin() -> PathBuf {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let out = |args: &[&str]| -> String {
        let o = Command::new(&rustc)
            .args(args)
            .output()
            .unwrap_or_else(|e| panic!("#1831: cannot run `{rustc} {args:?}`: {e}"));
        assert!(o.status.success(), "#1831: `{rustc} {args:?}` failed");
        String::from_utf8(o.stdout).unwrap()
    };
    let sysroot = PathBuf::from(out(&["--print", "sysroot"]).trim());
    let host = out(&["-vV"])
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
        .expect("#1831: `rustc -vV` names no host triple");
    sysroot.join("lib").join("rustlib").join(host).join("bin")
}

fn exe(name: &str) -> String {
    format!("{name}{}", if cfg!(windows) { ".exe" } else { "" })
}

/// The toolchain's `rust-lld`. Never skipped: it ships in the rustc component,
/// so a missing one FAILS the test rather than making the link evidence vacuous.
fn rust_lld() -> PathBuf {
    let lld = rustlib_bin().join(exe("rust-lld"));
    assert!(
        lld.is_file(),
        "#1831: rust-lld not found at {} — this test REQUIRES the toolchain's \
         rust-lld to link the image it checks; refusing to skip",
        lld.display()
    );
    lld
}

/// An `llvm-objdump`, if one is installed. Optional: the structural check
/// runs either way, and says which legs ran.
fn llvm_objdump() -> Option<PathBuf> {
    let mut candidates = vec![
        rustlib_bin().join(exe("llvm-objdump")),
        PathBuf::from("/opt/homebrew/opt/llvm/bin/llvm-objdump"),
        PathBuf::from("/usr/local/opt/llvm/bin/llvm-objdump"),
    ];
    candidates.push(PathBuf::from("llvm-objdump"));
    candidates.into_iter().find(|p| {
        Command::new(p)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    })
}

/// A foreign object shaped like any assembled one with a literal pool: one
/// function, then a data word, with its own `$t`/`$a` and `$d`. Linked FIRST,
/// so synth's `.text` follows a `$d` run — the downstream situation.
fn foreign_object(dir: &Path, thumb: bool) -> PathBuf {
    let mut code: Vec<u8> = if thumb {
        vec![0x70, 0x47, 0x00, 0xbf] // bx lr ; nop
    } else {
        vec![0x1e, 0xff, 0x2f, 0xe1] // bx lr
    };
    code.extend_from_slice(&0xdead_beef_u32.to_le_bytes());
    let mut b = ElfBuilder::new_arm32()
        .with_thumb_funcs(thumb)
        .with_type(ElfType::Rel);
    b.add_section(
        Section::new(".text", ElfSectionType::ProgBits)
            .with_flags(SectionFlags::ALLOC | SectionFlags::EXEC)
            .with_align(4)
            .with_data(code),
    );
    b.add_symbol(
        Symbol::new("foreign_fn")
            .with_value(0)
            .with_size(4)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::Func)
            .with_section(4),
    );
    b.add_mapping_symbols(4, &[(0, MappingKind::code(thumb)), (4, MappingKind::Data)]);
    let p = dir.join(if thumb { "foreign_t.o" } else { "foreign_a.o" });
    std::fs::write(&p, b.build().unwrap()).unwrap();
    p
}

/// The negative control: the same object with every AAELF mapping-symbol name
/// moved out of the `$` namespace in `.strtab` (`$t` -> `_t`), which is what
/// main's object amounted to — labels, but no code/data marking.
fn without_mapping_symbols(obj: &Path, dir: &Path) -> PathBuf {
    let mut bytes = std::fs::read(obj).unwrap();
    let range = {
        let f = object::File::parse(&*bytes).unwrap();
        let s = f.section_by_name(".strtab").expect("object has a .strtab");
        let (off, len) = s.file_range().unwrap();
        off as usize..(off + len) as usize
    };
    let mut renamed = 0;
    for i in range.start + 1..range.end.saturating_sub(2) {
        if bytes[i - 1] == 0
            && bytes[i] == b'$'
            && matches!(bytes[i + 1], b't' | b'a' | b'd')
            && bytes[i + 2] == 0
        {
            bytes[i] = b'_';
            renamed += 1;
        }
    }
    assert!(
        renamed > 0,
        "#1831 control: the object carried no mapping symbol to rename"
    );
    let p = dir.join(format!(
        "control_{}",
        obj.file_name().unwrap().to_string_lossy()
    ));
    std::fs::write(&p, bytes).unwrap();
    p
}

fn link(dir: &Path, name: &str, objs: &[&Path], entry: &str) -> PathBuf {
    let img = dir.join(name);
    let _ = std::fs::remove_file(&img);
    let o = Command::new(rust_lld())
        .args(["-flavor", "gnu", "-e", entry, "-o"])
        .arg(&img)
        .args(objs)
        .output()
        .expect("run rust-lld");
    assert!(
        o.status.success(),
        "#1831: rust-lld failed to link {objs:?}: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    img
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Thumb,
    Arm,
    Data,
}

/// A function of the image, its `[start, end)` and its expected code class.
#[derive(Debug, Clone)]
struct Func {
    name: String,
    start: u64,
    end: u64,
}

/// The image's executable section: base address, bytes, and its mapping
/// marks sorted by address.
struct Text {
    base: u64,
    data: Vec<u8>,
    marks: Vec<(u64, Kind)>,
}

impl Text {
    fn read(elf: &[u8], func_addr: u64) -> Text {
        let f = object::File::parse(elf).unwrap();
        let sec = f
            .sections()
            .find(|s| {
                s.kind() == SectionKind::Text
                    && s.address() <= func_addr
                    && func_addr < s.address() + s.size()
            })
            .expect("an executable section holds the function");
        let mut marks: Vec<(u64, Kind)> = f
            .symbols()
            .filter(|s| s.section_index() == Some(sec.index()))
            .filter_map(|s| {
                let n = s.name().ok()?;
                let is = |p: &str| n == p || n.starts_with(&format!("{p}."));
                let k = if is("$t") {
                    Kind::Thumb
                } else if is("$a") {
                    Kind::Arm
                } else if is("$d") {
                    Kind::Data
                } else {
                    return None;
                };
                Some((s.address(), k))
            })
            .collect();
        marks.sort_by_key(|m| m.0);
        Text {
            base: sec.address(),
            data: sec.data().unwrap().to_vec(),
            marks,
        }
    }

    fn kind_at(&self, addr: u64) -> Option<Kind> {
        self.marks
            .iter()
            .rev()
            .find(|(a, _)| *a <= addr)
            .map(|(_, k)| *k)
    }

    fn u16_at(&self, addr: u64) -> u16 {
        let i = (addr - self.base) as usize;
        u16::from_le_bytes([self.data[i], self.data[i + 1]])
    }
}

/// The image's functions: every `STT_FUNC` in the executable section whose
/// name `keep` accepts, with the Thumb bit cleared.
fn functions(elf: &[u8], keep: &dyn Fn(&str) -> bool) -> Vec<Func> {
    let f = object::File::parse(elf).unwrap();
    let mut v: Vec<Func> = f
        .symbols()
        .filter(|s| s.kind() == SymbolKind::Text && s.size() > 0)
        .filter_map(|s| {
            let n = s.name().ok()?;
            keep(n).then(|| Func {
                name: n.to_string(),
                start: s.address() & !1,
                end: (s.address() & !1) + s.size(),
            })
        })
        .collect();
    v.sort_by_key(|f| f.start);
    v.dedup_by_key(|f| f.start);
    v
}

/// Walk `func` instruction by instruction with the repo's own Thumb length
/// decoder (A32: 4 bytes), WITHOUT reading any mapping symbol. Every
/// PC-relative literal load's target is a pool word; the walk steps over a
/// pool word when it reaches one (a pool never precedes the load it serves).
/// Returns the pool words, or an error when the instructions do not tile the
/// function exactly.
fn walk(text: &Text, func: &Func, thumb: bool) -> Result<BTreeSet<u64>, String> {
    let mut pool: BTreeSet<u64> = BTreeSet::new();
    let mut pc = func.start;
    while pc < func.end {
        if pool.contains(&pc) {
            pc += 4;
            continue;
        }
        if !thumb {
            pc += 4;
            continue;
        }
        let hw = text.u16_at(pc);
        if synth_backend::armv6m::is_wide_prefix(hw) {
            // LDR.W rt, [pc, #imm12] with U=1 (T2): hw1 = 0xF8DF.
            if hw == 0xF8DF {
                let imm12 = (text.u16_at(pc + 2) & 0x0FFF) as u64;
                pool.insert(((pc + 4) & !3) + imm12);
            }
            pc += 4;
        } else {
            // LDR rt, [pc, #imm8*4] (T1): 01001 Rt imm8.
            if hw >> 11 == 0b01001 {
                pool.insert(((pc + 4) & !3) + ((hw & 0xFF) as u64) * 4);
            }
            pc += 2;
        }
    }
    if pc != func.end {
        return Err(format!(
            "{}: the instruction walk overran the function end (0x{pc:x} vs 0x{:x})",
            func.name, func.end
        ));
    }
    if let Some(w) = pool.iter().find(|&&w| w < func.start || w + 4 > func.end) {
        return Err(format!(
            "{}: a literal load targets 0x{w:x}, outside the function",
            func.name
        ));
    }
    Ok(pool)
}

/// THE STRUCTURAL CHECK: every function starts with its own code mark, every
/// byte of its pool words sits in `$d`, every other byte in the code class.
/// Returns the pool words it checked.
fn structural(elf: &[u8], funcs: &[Func], thumb: bool) -> Result<BTreeSet<u64>, String> {
    let code = if thumb { Kind::Thumb } else { Kind::Arm };
    let mut all_pool = BTreeSet::new();
    for func in funcs {
        let text = Text::read(elf, func.start);
        let pool = walk(&text, func, thumb)?;
        if !text.marks.contains(&(func.start, code)) {
            return Err(format!(
                "{} at 0x{:x}: no {code:?} mapping symbol at the function start \
                 (the class in force there is {:?})",
                func.name,
                func.start,
                text.kind_at(func.start)
            ));
        }
        for addr in func.start..func.end {
            let in_pool = pool.iter().any(|&w| w <= addr && addr < w + 4);
            let want = if in_pool { Kind::Data } else { code };
            let got = text.kind_at(addr);
            if got != Some(want) {
                return Err(format!(
                    "{}+0x{:x} (0x{addr:x}): mapping class {got:?}, expected {want:?}",
                    func.name,
                    addr - func.start
                ));
            }
        }
        all_pool.extend(pool);
    }
    Ok(all_pool)
}

/// THE DISASSEMBLER CHECK: in `llvm-objdump -d -z` output, every line inside
/// a function is an instruction except a pool word, which is a `.word`.
fn objdump_check(
    objdump: &Path,
    image: &Path,
    funcs: &[Func],
    pool: &BTreeSet<u64>,
) -> Result<(usize, usize), String> {
    let o = Command::new(objdump)
        .args(["-d", "-z"])
        .arg(image)
        .output()
        .expect("run llvm-objdump");
    if !o.status.success() {
        return Err(format!(
            "llvm-objdump failed: {}",
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    let text = String::from_utf8_lossy(&o.stdout);
    let (mut insns, mut words) = (0usize, 0usize);
    let mut seen_words = BTreeSet::new();
    for line in text.lines() {
        let t = line.trim_start();
        let Some((addr, rest)) = t.split_once(':') else {
            continue;
        };
        let Ok(addr) = u64::from_str_radix(addr, 16) else {
            continue;
        };
        let Some(func) = funcs.iter().find(|f| f.start <= addr && addr < f.end) else {
            continue;
        };
        let is_data = [".word", ".short", ".byte"]
            .iter()
            .any(|d| rest.split_whitespace().any(|w| w == *d));
        let want_data = pool.contains(&addr);
        if is_data != want_data {
            return Err(format!(
                "llvm-objdump: {}+0x{:x} prints as {} but is {}: `{}`",
                func.name,
                addr - func.start,
                if is_data { "data" } else { "an instruction" },
                if want_data { "a pool word" } else { "code" },
                t
            ));
        }
        if is_data {
            if !rest.split_whitespace().any(|w| w == ".word") {
                return Err(format!(
                    "llvm-objdump: pool word 0x{addr:x} is not one `.word`: `{t}`"
                ));
            }
            seen_words.insert(addr);
            words += 1;
        } else {
            insns += 1;
        }
    }
    if seen_words != *pool {
        return Err(format!(
            "llvm-objdump printed pool words {seen_words:x?}, expected {pool:x?}"
        ));
    }
    for f in funcs {
        if !text.lines().any(|l| {
            l.trim_start()
                .split_once(':')
                .and_then(|(a, _)| u64::from_str_radix(a, 16).ok())
                == Some(f.start)
        }) {
            return Err(format!(
                "llvm-objdump printed no line at {} (0x{:x})",
                f.name, f.start
            ));
        }
    }
    Ok((insns, words))
}

/// The `R_ARM_ABS32` offsets in the object's `.text` — the pool words as the
/// relocation table records them.
fn abs32_offsets(obj: &[u8]) -> BTreeSet<u64> {
    let f = object::File::parse(obj).unwrap();
    let text = f.section_by_name(".text").unwrap();
    text.relocations()
        .filter(
            |(_, r)| matches!(r.flags(), object::RelocationFlags::Elf { r_type } if r_type.0 == 2),
        )
        .map(|(off, _)| off)
        .collect()
}

/// What a leg's fixture must contain, so a codegen change cannot quietly turn
/// the leg into one that checks no pool at all.
struct Needs {
    /// At least this many pool words.
    pool_words: usize,
    /// A pool word followed by code in the same function (an island).
    island: bool,
}

/// One linked leg: green on the object as built, red on the control.
fn linked_leg(tag: &str, wat: &Path, flags: &[&str], thumb: bool, entry: &str, needs: Needs) {
    let dir = scratch(tag);
    let obj = compile(&dir, "synth.o", wat, flags);
    let control = without_mapping_symbols(&obj, &dir);
    let foreign = foreign_object(&dir, thumb);
    let objdump = llvm_objdump();

    // The object itself: its pool words (by instruction walk) ARE its
    // R_ARM_ABS32 sites — the two independent records of the pool agree.
    let obj_bytes = std::fs::read(&obj).unwrap();
    let obj_funcs = functions(&obj_bytes, &|n| !n.starts_with("func_"));
    assert!(!obj_funcs.is_empty(), "{tag}: object has functions");
    let obj_pool =
        structural(&obj_bytes, &obj_funcs, thumb).unwrap_or_else(|e| panic!("{tag}: object: {e}"));
    assert_eq!(
        obj_pool,
        abs32_offsets(&obj_bytes),
        "{tag}: the literal-load targets must be exactly the R_ARM_ABS32 pool words"
    );
    assert!(
        obj_pool.len() >= needs.pool_words,
        "{tag}: fixture must carry at least {} pool word(s), has {}",
        needs.pool_words,
        obj_pool.len()
    );
    if needs.island {
        let resumes = obj_funcs.iter().any(|f| {
            obj_pool
                .iter()
                .any(|&w| w + 4 < f.end && w >= f.start && !obj_pool.contains(&(w + 4)))
        });
        assert!(resumes, "{tag}: fixture must carry a mid-function island");
    }

    let names: BTreeSet<String> = obj_funcs.iter().map(|f| f.name.clone()).collect();
    let keep = |n: &str| names.contains(n);

    // GREEN: the image linked from the object as built.
    let img = link(&dir, "image.elf", &[&foreign, &obj], entry);
    let img_bytes = std::fs::read(&img).unwrap();
    let funcs = functions(&img_bytes, &keep);
    assert_eq!(
        funcs.len(),
        names.len(),
        "{tag}: every synth function is in the image"
    );
    let pool = structural(&img_bytes, &funcs, thumb)
        .unwrap_or_else(|e| panic!("{tag}: linked image: {e}"));
    assert_eq!(
        pool.len(),
        obj_pool.len(),
        "{tag}: every pool word survives the link"
    );
    let mut legs = format!(
        "{tag}: structural green ({} functions, {} pool words)",
        funcs.len(),
        pool.len()
    );
    if let Some(od) = &objdump {
        let (i, w) = objdump_check(od, &img, &funcs, &pool)
            .unwrap_or_else(|e| panic!("{tag}: linked image: {e}"));
        legs += &format!(", llvm-objdump green ({i} instruction lines, {w} .word)");
    }

    // RED: the same check on the control (main's object shape) must fail.
    let cimg = link(&dir, "control.elf", &[&foreign, &control], entry);
    let cbytes = std::fs::read(&cimg).unwrap();
    let cfuncs = functions(&cbytes, &keep);
    let err = structural(&cbytes, &cfuncs, thumb)
        .expect_err("control: the structural check must FAIL without mapping symbols");
    legs += &format!("; control structural red ({err})");
    if let Some(od) = &objdump {
        let err = objdump_check(od, &cimg, &cfuncs, &pool)
            .expect_err("control: llvm-objdump must read synth's code as data");
        legs += &format!(", control llvm-objdump red ({err})");
    } else {
        legs += "; llvm-objdump not installed: disassembler legs skipped";
    }
    println!("#1831 {legs}");
}

const POOLS_WAT: &str = r#"(module
  (memory 1)
  (data (i32.const 16) "mapping-1831")
  (global $g (mut i32) (i32.const 5))
  (func $leaf (export "leaf") (param i32) (result i32)
    local.get 0 i32.const 3 i32.add)
  (func (export "tab") (param i32) (result i32)
    (block (block (block (local.get 0) (br_table 0 1 2))
      (return (i32.const 10))) (return (i32.const 20)))
    i32.const 30)
  (func (export "ld") (param i32) (result i32)
    local.get 0 i32.load offset=16
    global.get $g i32.add
    local.get 0 call $leaf i32.add))"#;

/// Thumb-2 relocatable: end-of-function pools (`--native-pointer-abi` routes
/// every static address through `LdrSym`), a `br_table`, a direct call.
#[test]
fn thumb_relocatable_pools_and_br_table_decode_as_code_1831() {
    let dir = scratch("wat");
    let wat = write_wat(&dir, "pools.wat", POOLS_WAT);
    linked_leg(
        "thumb-pools",
        &wat,
        &[
            "-t",
            "cortex-m7",
            "--relocatable",
            "--native-pointer-abi",
            "--all-exports",
        ],
        true,
        "leaf",
        Needs {
            pool_words: 4,
            island: false,
        },
    );
}

/// The #345 literal ISLAND: a pool flushed mid-function behind a branch-over,
/// after which Thumb code resumes — the resume `$t` is what this leg needs.
#[test]
fn thumb_relocatable_literal_island_resumes_code_1831() {
    linked_leg(
        "thumb-island",
        &repo_file("scripts/repro/litpool_islands_345.wat"),
        &[
            "-t",
            "cortex-m7",
            "--relocatable",
            "--native-pointer-abi",
            "--all-exports",
        ],
        true,
        "big",
        Needs {
            pool_words: 1,
            island: true,
        },
    );
}

const A32_WAT: &str = r#"(module
  (func $leaf (export "leaf") (param i32) (result i32) local.get 0 i32.const 3 i32.add)
  (func (export "tab") (param i32) (result i32)
    (block (block (block (local.get 0) (br_table 0 1 2))
      (return (i32.const 10))) (return (i32.const 20)))
    i32.const 30)
  (func (export "c") (param i32) (result i32)
    local.get 0 call $leaf i32.const 0x12345 i32.add))"#;

/// A32 (cortex-r5) relocatable: `$a`, not `$t`.
#[test]
fn a32_relocatable_carries_dollar_a_1831() {
    let dir = scratch("wat-a32");
    let wat = write_wat(&dir, "a32.wat", A32_WAT);
    linked_leg(
        "a32",
        &wat,
        &["-t", "cortex-r5", "--relocatable", "--all-exports"],
        false,
        "leaf",
        Needs {
            pool_words: 0,
            island: false,
        },
    );
    // And no `$t` anywhere: an A32 object marked Thumb would be decoded as
    // Thumb, the #598 class one layer up.
    let obj = std::fs::read(scratch("a32").join("synth.o")).unwrap();
    let f = object::File::parse(&*obj).unwrap();
    assert!(
        f.symbols().all(|s| s.name() != Ok("$t")),
        "an A32 object must carry no `$t`"
    );
}

const IMAGE_WAT: &str = r#"(module
  (type $t (func (param i32) (result i32)))
  (memory 1)
  (data (i32.const 8) "abc")
  (table 2 funcref)
  (elem (i32.const 0) $a $b)
  (func $a (type $t) local.get 0 i32.const 1 i32.add)
  (func $b (type $t) local.get 0 i32.const 2 i32.mul)
  (func (export "disp") (param i32 i32) (result i32)
    local.get 0 local.get 1 call_indirect (type $t)))"#;

/// Self-contained Cortex-M image: the vector table, the startup's literal
/// word, the `call_indirect` literal pool, the funcref table and the data ROM
/// image all sit inside `.text`.
#[test]
fn cortex_m_self_contained_image_marks_every_region_1831() {
    let dir = scratch("cm-image");
    let wat = write_wat(&dir, "img.wat", IMAGE_WAT);
    let img = compile(
        &dir,
        "image.elf",
        &wat,
        &["-t", "cortex-m4", "--all-exports"],
    );
    let bytes = std::fs::read(&img).unwrap();
    let funcs = functions(&bytes, &|_| true);
    let names: Vec<&str> = funcs.iter().map(|f| f.name.as_str()).collect();
    for want in ["Reset_Handler", "Default_Handler", "Trap_Handler", "disp"] {
        assert!(names.contains(&want), "image defines {want}: {names:?}");
    }
    let pool = structural(&bytes, &funcs, true).unwrap_or_else(|e| panic!("cm-image: {e}"));
    // The startup's entry-address word, and the dispatch's funcref-table word.
    assert!(
        pool.len() >= 2,
        "cm-image: startup + dispatch pool words, got {pool:x?}"
    );
    let text = Text::read(&bytes, funcs[0].start);
    assert_eq!(
        text.kind_at(text.base),
        Some(Kind::Data),
        "vector table is `$d`"
    );
    let last_end = funcs.iter().map(|f| f.end).max().unwrap();
    let tail = last_end.next_multiple_of(4);
    assert!(
        tail < text.base + text.data.len() as u64,
        "cm-image: the funcref table / data ROM image follow the functions"
    );
    assert_eq!(
        text.kind_at(tail),
        Some(Kind::Data),
        "funcref table and data ROM image are `$d`"
    );
    if let Some(od) = llvm_objdump() {
        objdump_check(&od, &img, &funcs, &pool).unwrap_or_else(|e| panic!("cm-image: {e}"));
    }
}

/// Self-contained A32 image (cortex-r5 without `--relocatable`): `$a` at
/// every function.
#[test]
fn a32_self_contained_image_carries_dollar_a_1831() {
    let dir = scratch("a32-image");
    let wat = write_wat(&dir, "a32.wat", A32_WAT);
    let img = compile(
        &dir,
        "image.elf",
        &wat,
        &["-t", "cortex-r5", "--all-exports"],
    );
    let bytes = std::fs::read(&img).unwrap();
    let funcs = functions(&bytes, &|_| true);
    assert_eq!(funcs.len(), 3, "three functions: {funcs:?}");
    structural(&bytes, &funcs, false).unwrap_or_else(|e| panic!("a32-image: {e}"));
    if let Some(od) = llvm_objdump() {
        objdump_check(&od, &img, &funcs, &BTreeSet::new())
            .unwrap_or_else(|e| panic!("a32-image: {e}"));
    }
}

/// The symbol-table contract AAELF and ELF put on the marks: `STB_LOCAL`,
/// `STT_NOTYPE`, size 0, even value, in `.text`; every local before the first
/// global with `sh_info` = that index (#656, kept by #1726's `--local-export`).
#[test]
fn mapping_symbols_are_local_notype_and_precede_globals_1831() {
    let dir = scratch("symtab");
    let wat = write_wat(&dir, "pools.wat", POOLS_WAT);
    for (name, flags) in [
        (
            "plain.o",
            vec![
                "-t",
                "cortex-m7",
                "--relocatable",
                "--native-pointer-abi",
                "--all-exports",
            ],
        ),
        (
            "local_export.o",
            vec![
                "-t",
                "cortex-m7",
                "--relocatable",
                "--native-pointer-abi",
                "--all-exports",
                "--local-export",
                "tab",
            ],
        ),
    ] {
        let obj = compile(&dir, name, &wat, &flags);
        let bytes = std::fs::read(&obj).unwrap();
        let f = object::File::parse(&*bytes).unwrap();
        let text = f.section_by_name(".text").unwrap().index();
        let mut count = 0;
        let mut first_global = None;
        let mut last_local = 0;
        for s in f.symbols() {
            if s.is_local() {
                last_local = s.index().0;
            } else if first_global.is_none() {
                first_global = Some(s.index().0);
            }
            let n = s.name().unwrap();
            if matches!(n, "$t" | "$a" | "$d") {
                count += 1;
                assert!(s.is_local(), "{name}: {n} must be STB_LOCAL");
                assert_eq!(
                    s.kind(),
                    SymbolKind::Unknown,
                    "{name}: {n} must be STT_NOTYPE"
                );
                assert_eq!(s.size(), 0, "{name}: {n} size 0");
                assert_eq!(s.address() & 1, 0, "{name}: {n} carries no Thumb bit");
                assert_eq!(s.section_index(), Some(text), "{name}: {n} in .text");
            }
        }
        assert!(count >= 5, "{name}: mapping symbols present, got {count}");
        let first_global = first_global.expect("globals present");
        assert!(last_local < first_global, "{name}: locals precede globals");
        // `.symtab` sh_info = index of the first non-local symbol.
        let elf = object::read::elf::ElfFile32::<object::LittleEndian>::parse(&*bytes).unwrap();
        let symtab = elf
            .elf_section_table()
            .iter()
            .find(|s| s.sh_type(object::LittleEndian) == object::elf::SHT_SYMTAB)
            .unwrap();
        assert_eq!(
            symtab.sh_info(object::LittleEndian) as usize,
            first_global,
            "{name}: .symtab sh_info names the first global"
        );
    }
}
