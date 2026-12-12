// rivet: verifies RQ-92-EMBEDPROT
//! RQ-92-EMBEDPROT (#1811): `-b aarch64 --embedder-protects` — no per-access
//! bounds check, the embedder's page protection is the enforcement — executed
//! against kiln on unicorn AArch64 (cortex-a53).
//!
//! What is checked, each against the object synth emitted:
//!
//! 1. `in_bounds_accesses_agree_with_kiln`: a sequence of in-bounds loads and
//!    stores of every width (including the last bytes of memory, folded and
//!    materialized memarg offsets), `memory.size`, `memory.grow` and an
//!    out-of-bounds `memory.fill` agree with kiln — values, trap, and the
//!    whole 64 KiB memory after every step — on the flag object AND on the
//!    default object.
//! 2. `out_of_bounds_faults_at_the_computed_address`: with exactly the 64 KiB
//!    memory mapped (the embedder's accessible region) and nothing above it,
//!    each out-of-bounds access kiln traps on FAULTS in the emulator, at
//!    exactly `x28 + zext(addr) + offset`, and writes nothing. The cases are
//!    chosen to discriminate: a sign-extended address would fault BELOW x28,
//!    and a 32-bit-wrapped sum would land inside the mapped memory and
//!    return a value. The same cases on the DEFAULT object trap at `brk`,
//!    agreeing with kiln (negative control: nothing changed without the flag).
//! 3. `the_window_top_is_where_the_selector_says`: with pages mapped at the
//!    top of the window, `i64.load/store offset=0xFFFFFFFF` at address
//!    0xFFFFFFFF reach exactly `x28 + 2^33 - 2 ..= x28 + 2^33 + 5`, the last
//!    byte of `EMBEDDER_WINDOW_BYTES` — the window the manifest states is the
//!    one the code reaches. (kiln traps these: they are out of bounds in
//!    wasm; in production the embedder leaves these pages inaccessible.)
//! 4. `only_the_guards_differ_from_the_default_object`: the default object's
//!    straight-line functions, with every per-access guard removed by
//!    pattern (`movz`/`movk` K, `cmp w_addr, w_K`, `b.ls +8`, `brk #0`, or the
//!    lone `brk #0` of an offset past the limit), equal the flag object's
//!    word for word; the bulk-op range check is kept in both.
//!
//! POTENCY (`a_wrapping_or_sign_extending_address_is_caught`): the flag
//! object with its 64-bit offset add patched to a 32-bit one, and with its
//! zero-extending base add patched to sign-extend, each fails check 2.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_backend_aarch64::selector::EMBEDDER_WINDOW_BYTES;
use synth_oracle::compare::{EmuOutcome, RefOutcome, TrapClass};
use synth_oracle::emulate::{Cpu, EmuConfig, EmuEnv, MEM_BASE, run_a64_regions};
use synth_oracle::reference::{self, Imports};
use synth_oracle::synth::{CompiledObject, Machine, compile};
use synth_oracle::value::{WasmValue, export_signature};
use synth_oracle::{run_case_env, run_sequence_env};

const FUEL: u64 = 10_000_000;
const SIZE: u64 = 65536;
const DEFAULT: &[&str] = &["-b", "aarch64", "--all-exports"];
const PROTECTS: &[&str] = &["-b", "aarch64", "--all-exports", "--embedder-protects"];

const WAT: &str = r#"(module
  (memory 1)
  (func (export "seed") (param $base i32) (param $len i32) (local $i i32)
    block
      loop
        local.get $i local.get $len i32.ge_u br_if 1
        local.get $base local.get $i i32.add
        local.get $i i32.const 7 i32.mul i32.const 3 i32.add
        local.get $base i32.xor
        i32.store8
        local.get $i i32.const 1 i32.add local.set $i
        br 0
      end
    end)
  (func (export "ld32") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "ld32_hi") (param i32) (result i32) (i32.load offset=0xFFFF0000 (local.get 0)))
  (func (export "ld8s") (param i32) (result i32) (i32.load8_s offset=3 (local.get 0)))
  (func (export "ld16u") (param i32) (result i32) (i32.load16_u offset=4097 (local.get 0)))
  (func (export "ld64_top") (param i32) (result i64) (i64.load offset=0xFFFFFFFF (local.get 0)))
  (func (export "ldf64") (param i32) (result f64) (f64.load offset=8 (local.get 0)))
  (func (export "st32") (param i32 i32) (i32.store offset=12 (local.get 0) (local.get 1)))
  (func (export "st8") (param i32 i32) (i32.store8 offset=65535 (local.get 0) (local.get 1)))
  (func (export "st64_top") (param i32 i64) (i64.store offset=0xFFFFFFFF (local.get 0) (local.get 1)))
  (func (export "stf32") (param i32 f32) (f32.store offset=2 (local.get 0) (local.get 1)))
  (func (export "sz") (result i32) (memory.size))
  (func (export "grow") (param i32) (result i32) (memory.grow (local.get 0)))
  (func (export "fill") (param i32 i32 i32)
    (memory.fill (local.get 0) (local.get 1) (local.get 2)))
)"#;

/// Straight-line exports (no branch crosses a guard), and their memarg
/// offset and access width, where they access memory.
const ACCESS: &[(&str, u32, u64)] = &[
    ("ld32", 0, 4),
    ("ld32_hi", 0xFFFF_0000, 4),
    ("ld8s", 3, 1),
    ("ld16u", 4097, 2),
    ("ld64_top", 0xFFFF_FFFF, 8),
    ("ldf64", 8, 8),
    ("st32", 12, 4),
    ("st8", 65535, 1),
    ("st64_top", 0xFFFF_FFFF, 8),
    ("stf32", 2, 4),
];
const NO_ACCESS: &[&str] = &["sz", "grow", "fill"];

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-oracle-a64-ep-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn wasm() -> Vec<u8> {
    wat::parse_str(WAT).expect("probe WAT parses")
}

fn compile_a64(flags: &[&str]) -> CompiledObject {
    let dir = scratch();
    let input = dir.join("ep.wasm");
    std::fs::write(&input, wasm()).unwrap();
    let out = dir.join("ep.o");
    let run = compile(&input, flags, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "{flags:?}: synth compile failed: {}",
        run.stderr
    );
    assert!(
        !run.stderr.contains("skipping function"),
        "{flags:?}: synth skipped a probe function:\n{}",
        run.stderr
    );
    let obj = run.object.expect("object parsed");
    assert_eq!(obj.machine, Machine::AArch64);
    assert!(
        obj.relocs.is_empty(),
        "the probe object carries relocations"
    );
    obj
}

fn cfg() -> EmuConfig {
    EmuConfig::new(Cpu::CortexA53)
}

fn i32v(v: u32) -> WasmValue {
    WasmValue::I32(v)
}

fn is_oob_trap(r: &RefOutcome) -> bool {
    matches!(
        r,
        RefOutcome::Trap {
            class: TrapClass::MemoryOutOfBounds,
            ..
        }
    )
}

/// The in-bounds sequence: every access width at both ends of memory.
fn in_bounds_steps() -> Vec<(&'static str, Vec<WasmValue>)> {
    let end = SIZE as u32;
    vec![
        ("seed", vec![i32v(0), i32v(512)]),
        ("seed", vec![i32v(end - 512), i32v(512)]),
        ("ld32", vec![i32v(100)]),
        ("ld32", vec![i32v(end - 4)]),
        ("ld8s", vec![i32v(0x7C)]),
        ("ld8s", vec![i32v(end - 4)]),
        ("ld16u", vec![i32v(0)]),
        ("ld16u", vec![i32v(end - 4097 - 2)]),
        ("ldf64", vec![i32v(end - 16)]),
        ("st32", vec![i32v(end - 16), i32v(0xDEAD_BEEF)]),
        ("ld32", vec![i32v(end - 4)]),
        ("st8", vec![i32v(0), i32v(0x80)]),
        ("ld8s", vec![i32v(end - 4)]),
        ("stf32", vec![i32v(100), WasmValue::F32(1.5f32.to_bits())]),
        ("ld32", vec![i32v(100)]),
        (
            "stf32",
            vec![i32v(end - 6), WasmValue::F32((-0.0f32).to_bits())],
        ),
        ("ld32", vec![i32v(end - 4)]),
        ("sz", vec![]),
        // grow(0) only: synth's grow(n > 0) is the spec-permitted -1 on a
        // fixed buffer, where kiln grows (both are legal wasm).
        ("grow", vec![i32v(0)]),
        ("fill", vec![i32v(10), i32v(0x41), i32v(20)]),
        ("ld32", vec![i32v(12)]),
        // Last: out of bounds by one byte. The bulk check is kept under the
        // flag, so this traps at `brk` with NOTHING written (memory compared).
        ("fill", vec![i32v(end - 6), i32v(1), i32v(7)]),
    ]
}

#[test]
fn in_bounds_accesses_agree_with_kiln() {
    let w = wasm();
    let steps = in_bounds_steps();
    let seq: Vec<(&str, &[WasmValue])> = steps.iter().map(|(e, a)| (*e, a.as_slice())).collect();
    for (label, flags) in [("embedder-protects", PROTECTS), ("default", DEFAULT)] {
        let obj = compile_a64(flags);
        let cases = run_sequence_env(&w, &obj, &seq, FUEL, &Imports::new(), &cfg())
            .unwrap_or_else(|e| panic!("{flags:?}: harness error {e:?}"));
        assert_eq!(cases.len(), steps.len(), "{flags:?}: a step did not run");
        for c in &cases {
            assert!(
                c.verdict.is_agree(),
                "{flags:?} {}{:x?}: {:?} (ref {:?}, emu {:?})",
                c.export,
                c.args,
                c.verdict,
                c.reference,
                c.emulator
            );
        }
        let last = cases.last().unwrap();
        assert!(
            matches!(last.emulator, EmuOutcome::Trap { .. }) && is_oob_trap(&last.reference),
            "{flags:?}: the out-of-bounds fill must trap in both engines: {last:?}"
        );
        synth_oracle::oracle_line(&format!(
            "ORACLE aarch64-kiln embedder-protects: {} in-bounds steps agree on the {label} \
             object, memory compared after each",
            cases.len()
        ));
    }
}

/// One out-of-bounds case: the export, its arguments, and the address of
/// the first byte the access touches, relative to x28.
struct Oob {
    export: &'static str,
    args: Vec<WasmValue>,
    ea: u64,
}

fn oob_cases() -> Vec<Oob> {
    let at = |export: &'static str, args: Vec<WasmValue>, addr: u32| {
        let (_, off, _) = ACCESS.iter().find(|(e, _, _)| *e == export).unwrap();
        Oob {
            export,
            args,
            ea: u64::from(addr) + u64::from(*off),
        }
    };
    vec![
        // The first byte past the memory.
        at("ld32", vec![i32v(65536)], 65536),
        at("st8", vec![i32v(1), i32v(7)], 1),
        // Bit 31 set: sign extension would put this 2 GiB BELOW x28.
        at("ld32", vec![i32v(0x8000_0000)], 0x8000_0000),
        at("ld32", vec![i32v(0xFFFF_FFFC)], 0xFFFF_FFFC),
        // address + offset > 2^32: a 32-bit sum would wrap to x28 + 0, which
        // is mapped, and return a value.
        at("ld32_hi", vec![i32v(0x0001_0000)], 0x0001_0000),
        at("ld32_hi", vec![i32v(0xFFFF_FFFF)], 0xFFFF_FFFF),
        at("ld16u", vec![i32v(0xFFFF_FFFF)], 0xFFFF_FFFF),
        at(
            "stf32",
            vec![i32v(0xFFFF_FFFF), WasmValue::F32(1.0f32.to_bits())],
            0xFFFF_FFFF,
        ),
        // The top of the window.
        at("ld64_top", vec![i32v(0xFFFF_FFFF)], 0xFFFF_FFFF),
        at(
            "st64_top",
            vec![i32v(0xFFFF_FFFF), WasmValue::I64(0x1122_3344_5566_7788)],
            0xFFFF_FFFF,
        ),
    ]
}

/// Run `c` on `obj` with exactly the memory mapped; return the failures.
fn check_fault(w: &[u8], obj: &CompiledObject, c: &Oob, memory: &[u8]) -> Vec<String> {
    let mut f = Vec::new();
    let sig = export_signature(w, c.export).unwrap();
    let r = reference::run(w, c.export, &c.args, FUEL, &Imports::new()).unwrap();
    if !is_oob_trap(&r.outcome) {
        f.push(format!(
            "{}{:x?}: kiln did not trap OOB: {:?}",
            c.export, c.args, r.outcome
        ));
    }
    let e = run_a64_regions(obj, c.export, &sig, &c.args, &cfg(), Some(memory), &[])
        .unwrap_or_else(|e| panic!("{}: harness error {e:?}", c.export));
    let want = MEM_BASE + c.ea;
    if !matches!(e.run.outcome, EmuOutcome::Illegal { .. }) {
        f.push(format!(
            "{}{:x?}: expected a fault at {want:#x}, got {:?}",
            c.export, c.args, e.run.outcome
        ));
    }
    if e.fault_addr != Some(want) {
        f.push(format!(
            "{}{:x?}: faulted at {:x?}, x28 + zext(addr) + offset = {want:#x}",
            c.export, c.args, e.fault_addr
        ));
    }
    if e.run.memory.as_deref() != Some(memory) {
        f.push(format!("{}{:x?}: wrote linear memory", c.export, c.args));
    }
    f
}

fn seeded_memory() -> Vec<u8> {
    (0..SIZE).map(|i| (i * 31 + 7) as u8).collect()
}

#[test]
fn out_of_bounds_faults_at_the_computed_address() {
    let w = wasm();
    let memory = seeded_memory();
    let ep = compile_a64(PROTECTS);
    let mut failures = Vec::new();
    let cases = oob_cases();
    for c in &cases {
        failures.extend(check_fault(&w, &ep, c, &memory));
    }
    // Negative control: without the flag the same accesses trap at `brk`,
    // agreeing with kiln, memory included (kiln's fresh instance is zeroed,
    // so the emulator's image is too).
    let default = compile_a64(DEFAULT);
    let env = EmuEnv {
        memory: Some(vec![0u8; SIZE as usize]),
        imports: Vec::new(),
    };
    for c in &cases {
        let case = run_case_env(
            &w,
            &default,
            c.export,
            &c.args,
            FUEL,
            &Imports::new(),
            &cfg(),
            &env,
        )
        .unwrap_or_else(|e| panic!("{}: harness error {e:?}", c.export));
        if !case.verdict.is_agree() || !matches!(case.emulator, EmuOutcome::Trap { .. }) {
            failures.push(format!(
                "default {}{:x?}: expected the brk trap kiln agrees with, got {:?} / {:?}",
                c.export, c.args, case.emulator, case.verdict
            ));
        }
    }
    for f in &failures {
        eprintln!("aarch64 embedder-protects: {f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
    assert_eq!(cases.len(), 10, "case count moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64 embedder-protects: {} OOB accesses fault at x28 + zext(addr) + offset \
         with nothing written; the default object traps on all {} (kiln agrees)",
        cases.len(),
        cases.len()
    ));
}

#[test]
fn the_window_top_is_where_the_selector_says() {
    let w = wasm();
    let memory = seeded_memory();
    let ep = compile_a64(PROTECTS);
    // x28 + 0xFFFFFFFF + 0xFFFFFFFF = x28 + 2^33 - 2: the first byte of the
    // widest access at the highest address and offset.
    let first = MEM_BASE + 2 * u64::from(u32::MAX);
    let last = first + 7;
    assert_eq!(
        last,
        MEM_BASE + EMBEDDER_WINDOW_BYTES - 1,
        "the access's last byte is the last byte of the stated window"
    );
    let page = first & !0xFFF;
    let pattern: Vec<u8> = (0..0x2000u32).map(|i| (i * 13 + 5) as u8).collect();
    let at = (first - page) as usize;
    let regions = vec![(page, pattern.clone())];

    // The load returns exactly those 8 bytes.
    let sig = export_signature(&w, "ld64_top").unwrap();
    let r = run_a64_regions(
        &ep,
        "ld64_top",
        &sig,
        &[i32v(u32::MAX)],
        &cfg(),
        Some(&memory),
        &regions,
    )
    .unwrap();
    let want = u64::from_le_bytes(pattern[at..at + 8].try_into().unwrap());
    assert_eq!(
        r.run.outcome,
        EmuOutcome::Values(vec![WasmValue::I64(want)]),
        "ld64_top(0xFFFFFFFF) did not read x28 + 2^33 - 2 ..= + 2^33 + 5"
    );
    assert_eq!(r.fault_addr, None);

    // The store writes exactly those 8 bytes and nothing else.
    let v: u64 = 0x1122_3344_5566_7788;
    let sig = export_signature(&w, "st64_top").unwrap();
    let r = run_a64_regions(
        &ep,
        "st64_top",
        &sig,
        &[i32v(u32::MAX), WasmValue::I64(v)],
        &cfg(),
        Some(&memory),
        &regions,
    )
    .unwrap();
    assert_eq!(r.run.outcome, EmuOutcome::Values(vec![]));
    let mut expect = pattern.clone();
    expect[at..at + 8].copy_from_slice(&v.to_le_bytes());
    assert_eq!(r.regions[0], expect, "the store touched other window bytes");
    assert_eq!(
        r.run.memory.as_deref(),
        Some(&memory[..]),
        "linear memory written"
    );

    // address + offset past 4 GiB lands past 4 GiB (64-bit add).
    let ea = MEM_BASE + 0x1_0000_0000;
    let sig = export_signature(&w, "ld32_hi").unwrap();
    let r = run_a64_regions(
        &ep,
        "ld32_hi",
        &sig,
        &[i32v(0x0001_0000)],
        &cfg(),
        Some(&memory),
        &[(ea, pattern[..0x1000].to_vec())],
    )
    .unwrap();
    let want = u32::from_le_bytes(pattern[..4].try_into().unwrap());
    assert_eq!(
        r.run.outcome,
        EmuOutcome::Values(vec![WasmValue::I32(want)])
    );

    // kiln traps all three: they are out of bounds in wasm. The value above
    // is the window's, which the embedder keeps inaccessible.
    for (e, a) in [
        ("ld64_top", vec![i32v(u32::MAX)]),
        ("st64_top", vec![i32v(u32::MAX), WasmValue::I64(v)]),
        ("ld32_hi", vec![i32v(0x0001_0000)]),
    ] {
        let r = reference::run(&w, e, &a, FUEL, &Imports::new()).unwrap();
        assert!(is_oob_trap(&r.outcome), "{e}: kiln {:?}", r.outcome);
    }
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64 embedder-protects: the widest access at the highest address and \
         offset spans x28+{:#x}..=x28+{:#x}, the last byte of the {EMBEDDER_WINDOW_BYTES}-byte window",
        first - MEM_BASE,
        last - MEM_BASE
    ));
}

fn words(b: &[u8]) -> Vec<u32> {
    b.as_chunks::<4>()
        .0
        .iter()
        .map(|c| u32::from_le_bytes(*c))
        .collect()
}

const BRK0: u32 = 0xD420_0000;
const BLS_PLUS_8: u32 = 0x5400_0049;

fn is_cmp_w(w: u32) -> bool {
    // SUBS wzr, wn, wm (shifted register, no shift).
    w & 0xFFE0_FC1F == 0x6B00_001F
}

fn is_movz_w(w: u32, rd: u32) -> bool {
    w & 0xFFE0_0000 == 0x5280_0000 && w & 0x1F == rd
}

fn is_movk_w_lsl16(w: u32, rd: u32) -> bool {
    w & 0xFFE0_0000 == 0x72A0_0000 && w & 0x1F == rd
}

/// Remove every per-access guard from `ws`; return the rest and how many
/// guards of each shape (`mov K; cmp; b.ls +8; brk`, lone `brk`) were removed.
fn strip_guards(ws: &[u32]) -> (Vec<u32>, usize, usize) {
    let mut out: Vec<u32> = Vec::new();
    let (mut full, mut lone) = (0, 0);
    for &w in ws {
        out.push(w);
        if w != BRK0 {
            continue;
        }
        let n = out.len();
        if n >= 3 && out[n - 2] == BLS_PLUS_8 && is_cmp_w(out[n - 3]) {
            let rm = (out[n - 3] >> 16) & 0x1F;
            let mut start = n - 3;
            if start >= 1 && is_movk_w_lsl16(out[start - 1], rm) {
                start -= 1;
            }
            assert!(
                start >= 1 && is_movz_w(out[start - 1], rm),
                "a cmp/b.ls/brk guard without its movz K at word {n}: {out:08x?}"
            );
            out.truncate(start - 1);
            full += 1;
        } else {
            out.pop();
            lone += 1;
        }
    }
    (out, full, lone)
}

#[test]
fn only_the_guards_differ_from_the_default_object() {
    let default = compile_a64(DEFAULT);
    let ep = compile_a64(PROTECTS);
    let (mut full, mut lone) = (0, 0);
    for (export, off, width) in ACCESS {
        let d = words(default.function_bytes(export).unwrap());
        let e = words(ep.function_bytes(export).unwrap());
        let (stripped, f, l) = strip_guards(&d);
        assert_eq!(
            stripped, e,
            "{export}: the default object minus its guards is not the flag object"
        );
        assert_eq!(
            f + l,
            1,
            "{export}: expected exactly one guard, found {f}+{l}"
        );
        // The lone `brk` is software's always-trap for offset + width > size.
        assert_eq!(
            l == 1,
            u64::from(*off) + width > SIZE,
            "{export}: guard shape"
        );
        full += f;
        lone += l;
        let (_, f2, l2) = strip_guards(&e);
        assert_eq!(
            f2 + l2,
            0,
            "{export}: the flag object still carries a guard"
        );
    }
    for export in NO_ACCESS {
        assert_eq!(
            default.function_bytes(export),
            ep.function_bytes(export),
            "{export}: no per-access guard to remove, so the bytes are identical"
        );
    }
    // The bulk range check survives in `fill`: one `brk` in both objects.
    let fill = words(ep.function_bytes("fill").unwrap());
    assert_eq!(fill.iter().filter(|w| **w == BRK0).count(), 1);
    assert_eq!((full, lone), (7, 3), "guard census moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64 embedder-protects: {} straight-line functions = default minus \
         {full} cmp guards and {lone} always-trap brk; {} more byte-identical",
        ACCESS.len(),
        NO_ACCESS.len()
    ));
}

/// Overwrite the first word of `func` matching `pred` with `f(word)`.
fn patch(obj: &mut CompiledObject, func: &str, pred: impl Fn(u32) -> bool, f: impl Fn(u32) -> u32) {
    let s = obj.funcs[func].clone();
    let at = (s.offset..s.offset + s.size)
        .step_by(4)
        .map(|o| o as usize)
        .find(|&o| pred(u32::from_le_bytes(obj.text[o..o + 4].try_into().unwrap())))
        .unwrap_or_else(|| panic!("{func}: no word to patch"));
    let w = u32::from_le_bytes(obj.text[at..at + 4].try_into().unwrap());
    obj.text[at..at + 4].copy_from_slice(&f(w).to_le_bytes());
}

/// `add xd, xn, wm, uxtw` (ADD extended register, 64-bit, option UXTW).
fn is_add_uxtw(w: u32) -> bool {
    w & 0xFFE0_FC00 == 0x8B20_4000
}

#[test]
fn a_wrapping_or_sign_extending_address_is_caught() {
    let w = wasm();
    let memory = seeded_memory();
    let cases = oob_cases();

    // 32-bit offset add: `add x9, x9, w10, uxtw` -> `add w9, w9, w10`.
    let mut wrap = compile_a64(PROTECTS);
    let s = &wrap.funcs["ld32_hi"];
    let body = words(&wrap.text[s.offset as usize..(s.offset + s.size) as usize]);
    assert_eq!(body.iter().filter(|w| is_add_uxtw(**w)).count(), 2);
    let second = body.iter().rposition(|w| is_add_uxtw(*w)).unwrap();
    let off = s.offset as usize + 4 * second;
    let orig = u32::from_le_bytes(wrap.text[off..off + 4].try_into().unwrap());
    let rd = orig & 0x1F;
    let rn = (orig >> 5) & 0x1F;
    let rm = (orig >> 16) & 0x1F;
    let add32 = 0x0B00_0000 | (rm << 16) | (rn << 5) | rd;
    wrap.text[off..off + 4].copy_from_slice(&add32.to_le_bytes());
    let caught: Vec<String> = cases
        .iter()
        .filter(|c| c.export == "ld32_hi")
        .flat_map(|c| check_fault(&w, &wrap, c, &memory))
        .collect();
    assert!(!caught.is_empty(), "a 32-bit address sum went unnoticed");

    // Sign-extending base add: option UXTW (010) -> SXTW (110).
    let mut sext = compile_a64(PROTECTS);
    patch(&mut sext, "ld32", is_add_uxtw, |w| w | (1 << 15));
    let caught: Vec<String> = cases
        .iter()
        .filter(|c| c.export == "ld32" && c.ea >= 0x8000_0000)
        .flat_map(|c| check_fault(&w, &sext, c, &memory))
        .collect();
    assert!(!caught.is_empty(), "a sign-extended address went unnoticed");
}
