// rivet: verifies RQ-92-GUARDSHAPE
//! The ARM `--safety-bounds software` bounds guard, executed.
//!
//! The guard traps iff `addr + offset + width > R10` in exact arithmetic. It
//! has two forms (`InstructionSelector::software_bounds_guard`):
//!
//! - the FULL form, `ADDS R12, addr, #k; BCS trap; CMP R12, R10; BHI trap`,
//!   for any memory size;
//! - the FLOOR form, `SUB R12, R10, #k; CMP addr, R12; BHI trap`, taken on a
//!   `--relocatable` object when `k = offset + width` is no larger than the
//!   module's declared initial size — sound under the embedder obligation
//!   `R10 >= declared initial size`.
//!
//! Both branch to ONE `UDF` behind the function's epilogue. synth-verify
//! proves the trap condition of the shipped op lists in QF_BV; this oracle
//! runs the shipped BYTES under unicorn, as an embedder would
//! (`synth_oracle::hosted`), for every access width, memarg offsets that are
//! zero, small, past the imm12 reach and near 2^32, addresses on both sides
//! of the bound and at the top of the address space, and memory sizes equal
//! to, above and (for the full form) below the access size.
//!
//! THE REFERENCE is the definition itself: an exact (u64) evaluation of
//! `addr + offset + width > size`, and a byte model of the memory for the
//! value read and the image left by the stores. Where R10 equals the declared
//! size the same calls also run on kiln, so the model is not the only judge.
//!
//! Needs `--features exec` (kiln + unicorn). `SYNTH` may name a prebuilt
//! binary; otherwise the test builds `synth-cli`.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::Cpu;
use synth_oracle::hosted::{HostConfig, Hosted};
use synth_oracle::reference::Imports;
use synth_oracle::run_hosted;
use synth_oracle::synth::{CompiledObject, compile};
use synth_oracle::value::WasmValue;

const LINMEM: u32 = 0x2000_0000;
const PAGE: u32 = 65536;

/// One guarded access kind.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Kind {
    name: &'static str,
    /// The wasm instruction, without its memarg.
    op: &'static str,
    width: u32,
    store: bool,
    /// The value type on the wasm stack (i32 or i64).
    wide: bool,
    /// Loads: sign-extend the `width` bytes read.
    signed: bool,
    /// The access goes through an f32 reinterpret (needs the FPU).
    float: bool,
}

const fn kind(name: &'static str, op: &'static str, width: u32, store: bool, wide: bool) -> Kind {
    Kind {
        name,
        op,
        width,
        store,
        wide,
        signed: false,
        float: false,
    }
}

const fn signed(k: Kind) -> Kind {
    Kind { signed: true, ..k }
}

const INT_KINDS: &[Kind] = &[
    kind("l32", "i32.load", 4, false, false),
    signed(kind("l8s", "i32.load8_s", 1, false, false)),
    kind("l8u", "i32.load8_u", 1, false, false),
    signed(kind("l16s", "i32.load16_s", 2, false, false)),
    kind("l16u", "i32.load16_u", 2, false, false),
    kind("l64", "i64.load", 8, false, true),
    signed(kind("l64_8s", "i64.load8_s", 1, false, true)),
    kind("l64_16u", "i64.load16_u", 2, false, true),
    signed(kind("l64_32s", "i64.load32_s", 4, false, true)),
    kind("l64_32u", "i64.load32_u", 4, false, true),
    kind("s32", "i32.store", 4, true, false),
    kind("s8", "i32.store8", 1, true, false),
    kind("s16", "i32.store16", 2, true, false),
    kind("s64", "i64.store", 8, true, true),
    kind("s64_8", "i64.store8", 1, true, true),
    kind("s64_16", "i64.store16", 2, true, true),
    kind("s64_32", "i64.store32", 4, true, true),
];

const FLOAT_KINDS: &[Kind] = &[
    Kind {
        float: true,
        ..kind("lf32", "f32.load", 4, false, false)
    },
    Kind {
        float: true,
        ..kind("sf32", "f32.store", 4, true, false)
    },
];

/// Memarg offsets: zero, small, `k` at and past the SUBW imm12 reach, a
/// materialized `k`, one that only fits 32 bits, and two that overflow u32
/// with every width (the always-trap UDF).
const OFFSETS: &[u32] = &[0, 4, 0xFF8, 0xFFC, 0x1_0000, 0xFFFF_FFF0, 0xFFFF_FFFF];

fn export(k: &Kind, offset: u32) -> String {
    format!("{}_{offset:x}", k.name)
}

/// A module with one export per (kind, offset), memory 0 declared as `pages`.
fn module(pages: u32, kinds: &[Kind]) -> String {
    let mut out = format!("(module\n  (memory {pages})\n");
    for k in kinds {
        for &offset in OFFSETS {
            let name = export(k, offset);
            let ty = if k.wide { "i64" } else { "i32" };
            let body = match (k.store, k.float) {
                (false, false) => format!(
                    "(param i32) (result {ty}) ({} offset={offset} (local.get 0))",
                    k.op
                ),
                (false, true) => format!(
                    "(param i32) (result i32) (i32.reinterpret_f32 ({} offset={offset} (local.get 0)))",
                    k.op
                ),
                (true, false) => format!(
                    "(param i32 {ty}) ({} offset={offset} (local.get 0) (local.get 1))",
                    k.op
                ),
                (true, true) => format!(
                    "(param i32 i32) ({} offset={offset} (local.get 0) (f32.reinterpret_i32 (local.get 1)))",
                    k.op
                ),
            };
            out.push_str(&format!("  (func (export \"{name}\") {body})\n"));
        }
    }
    out.push_str(")\n");
    out
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-arm-bounds-guard-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn build(wat: &str, target: &str, bounds: &str) -> (Vec<u8>, CompiledObject) {
    let wasm = wat::parse_str(wat).expect("WAT parses");
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, &wasm).unwrap();
    let out = dir.join("m.o");
    let flags = [
        "--target",
        target,
        "--relocatable",
        "--all-exports",
        "--embedder-data-init",
        "--embedder-global-init",
        "--safety-bounds",
        bounds,
    ];
    let run = compile(&input, &flags, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "{target} {bounds}: synth compile failed: {}",
        run.stderr
    );
    let obj = run.object.expect("object parsed");
    assert!(obj.relocatable, "expected an ET_REL object");
    (wasm, obj)
}

/// Addresses on both sides of the bound for an access of `k` bytes in a
/// memory of `size`, and at the top of the address space, including the ones
/// whose 32-bit sums wrap.
fn addresses(size: u32, offset: u32, width: u32) -> Vec<u32> {
    let k = u64::from(offset) + u64::from(width);
    let size = i128::from(size);
    let mut v: Vec<i128> = vec![
        0,
        1,
        size - 1,
        size,
        size + 1,
        0x7FFF_FFFF,
        0x8000_0000,
        0xFFFF_FFFC,
        0xFFFF_FFFF,
    ];
    let k = i128::from(k);
    let top = 1i128 << 32;
    // The last address in bounds and its neighbours.
    v.extend([size - k - 1, size - k, size - k + 1]);
    // `addr + k` wraps to 0, to just under and just over it.
    v.extend([top - k - 1, top - k, top - k + 1]);
    // `addr + offset` alone wraps to a small in-memory address.
    let off = i128::from(offset);
    v.extend([top - off, top - off + 8]);
    let mut out: Vec<u32> = v
        .into_iter()
        .filter(|a| (0..top).contains(a))
        .map(|a| a as u32)
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// A value that differs per call and exercises every byte.
fn pattern(n: u64) -> u64 {
    let mut x = n.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_C3C3_3C3C;
    x ^= x >> 29;
    x.wrapping_mul(0xBF58_476D_1CE4_E5B9) | 0x8000_0000_8000_0080
}

/// What the definition says one call does.
#[derive(Debug, PartialEq)]
enum Expect {
    Trap,
    Value(Option<WasmValue>),
}

/// The exact-arithmetic reference: `size` bytes of memory, of which the model
/// tracks every byte the emulator has mapped.
struct Model {
    size: u32,
    bytes: Vec<u8>,
}

impl Model {
    fn step(&mut self, k: &Kind, offset: u32, addr: u32, value: u64) -> Expect {
        let ea = u64::from(addr) + u64::from(offset);
        if ea + u64::from(k.width) > u64::from(self.size) {
            return Expect::Trap;
        }
        let (ea, w) = (ea as usize, k.width as usize);
        if k.store {
            self.bytes[ea..ea + w].copy_from_slice(&value.to_le_bytes()[..w]);
            return Expect::Value(None);
        }
        let mut raw = [0u8; 8];
        raw[..w].copy_from_slice(&self.bytes[ea..ea + w]);
        let mut v = u64::from_le_bytes(raw);
        if k.signed {
            let shift = 64 - 8 * k.width;
            v = (((v << shift) as i64) >> shift) as u64;
        }
        Expect::Value(Some(if k.wide {
            WasmValue::I64(v)
        } else {
            WasmValue::I32(v as u32)
        }))
    }
}

fn args(k: &Kind, addr: u32, value: u64) -> Vec<WasmValue> {
    match (k.store, k.wide) {
        (false, _) => vec![WasmValue::I32(addr)],
        (true, false) => vec![WasmValue::I32(addr), WasmValue::I32(value as u32)],
        (true, true) => vec![WasmValue::I32(addr), WasmValue::I64(value)],
    }
}

/// How one image did against the model.
#[derive(Default, Debug)]
struct Tally {
    in_bounds: usize,
    traps: usize,
    disagreements: Vec<String>,
}

/// Run every (kind, offset, address) of `kinds` on ONE image of `obj` with
/// R10 = `size`, stores first so the loads read what they left, and compare
/// each outcome and the final memory image with the model.
fn sweep(wasm: &[u8], obj: &CompiledObject, cpu: Cpu, kinds: &[Kind], size: u32) -> Tally {
    // Map well past what R10 states: an access that escapes its guard near
    // the bound then reads or writes mapped memory and returns a value.
    let mapped = size.max(4 * PAGE) + 2 * PAGE;
    let cfg = HostConfig::new(cpu, LINMEM).reserve(size, mapped);
    let mut image = Hosted::link(obj, wasm, &Imports::new(), &cfg)
        .unwrap_or_else(|e| panic!("link (R10 = {size}): {e:?}"));
    let mut model = Model {
        size,
        bytes: vec![0; mapped as usize],
    };
    let mut tally = Tally::default();
    let mut n = 0u64;
    for pass_stores in [true, false] {
        for k in kinds.iter().filter(|k| k.store == pass_stores) {
            for &offset in OFFSETS {
                for addr in addresses(size, offset, k.width) {
                    n += 1;
                    let value = pattern(n);
                    let want = model.step(k, offset, addr, value);
                    let run = image
                        .call(&export(k, offset), &args(k, addr, value))
                        .unwrap_or_else(|e| panic!("{} addr {addr:#x}: {e:?}", export(k, offset)));
                    let got = match &run.outcome {
                        EmuOutcome::Trap { .. } => Some(Expect::Trap),
                        EmuOutcome::Values(v) => Some(Expect::Value(v.first().copied())),
                        _ => None,
                    };
                    if got.as_ref() == Some(&want) {
                        match want {
                            Expect::Trap => tally.traps += 1,
                            Expect::Value(_) => tally.in_bounds += 1,
                        }
                    } else {
                        tally.disagreements.push(format!(
                            "R10={size:#x} {}({addr:#x}): want {want:?}, machine code {:?}",
                            export(k, offset),
                            run.outcome
                        ));
                    }
                }
            }
        }
    }
    let left = image
        .read_linmem(0, mapped as usize)
        .expect("read the image back");
    if left != model.bytes {
        let at = left.iter().zip(&model.bytes).position(|(a, b)| a != b);
        tally.disagreements.push(format!(
            "R10={size:#x}: the memory image differs from the model, first at {at:?}"
        ));
    }
    tally
}

fn assert_clean(what: &str, tallies: &[Tally]) -> (usize, usize) {
    let bad: Vec<&String> = tallies.iter().flat_map(|t| &t.disagreements).collect();
    assert!(
        bad.is_empty(),
        "{what}: {} disagreement(s), first: {:#?}",
        bad.len(),
        &bad[..bad.len().min(8)]
    );
    let in_bounds: usize = tallies.iter().map(|t| t.in_bounds).sum();
    let traps: usize = tallies.iter().map(|t| t.traps).sum();
    // Non-vacuity: both sides of the bound were exercised.
    assert!(in_bounds > 0 && traps > 0, "{what}: {in_bounds} / {traps}");
    (in_bounds, traps)
}

/// The number of `UDF #0` halfwords in a function's bytes, and whether the
/// last halfword is one.
fn udfs(obj: &CompiledObject, name: &str) -> (usize, bool) {
    let bytes = obj.function_bytes(name).expect("function bytes");
    let n = bytes
        .as_chunks::<2>()
        .0
        .iter()
        .filter(|c| **c == [0x00, 0xDE])
        .count();
    (n, bytes.ends_with(&[0x00, 0xDE]))
}

/// FLOOR FORM. Memory 0 declares one page, so the accesses with
/// `k <= 65536` take the three-instruction form (all but a `k` only ADDS has
/// an immediate for): R10 equal to the declared size, and larger. (The
/// offsets near 2^32 exceed the floor and take the full form in the same
/// object.)
#[test]
fn floor_form_matches_exact_arithmetic_at_and_above_the_declared_size() {
    let (wasm, obj) = build(&module(1, INT_KINDS), "cortex-m4", "software");
    let tallies: Vec<Tally> = [PAGE, 2 * PAGE, 3 * PAGE]
        .into_iter()
        .map(|size| sweep(&wasm, &obj, Cpu::CortexM4, INT_KINDS, size))
        .collect();
    let (in_bounds, traps) = assert_clean("floor form", &tallies);
    synth_oracle::oracle_line(&format!(
        "ORACLE arm-bounds-guard floor: {in_bounds} in-bounds agree, {traps} trap/trap, \
         R10 = declared and above"
    ));
}

/// FULL FORM. Memory 0 declares ZERO pages, so no access is within the floor
/// and every guard is the four-instruction form. R10 then ranges over sizes
/// smaller than the access (0, 1, 3, 4, 5, 8 bytes), where the arm the floor
/// form drops is the one that traps.
#[test]
fn full_form_matches_exact_arithmetic_down_to_memories_smaller_than_the_access() {
    let (wasm, obj) = build(&module(0, INT_KINDS), "cortex-m4", "software");
    let tallies: Vec<Tally> = [0, 1, 3, 4, 5, 8, 4096, PAGE, 2 * PAGE]
        .into_iter()
        .map(|size| sweep(&wasm, &obj, Cpu::CortexM4, INT_KINDS, size))
        .collect();
    let (in_bounds, traps) = assert_clean("full form", &tallies);
    synth_oracle::oracle_line(&format!(
        "ORACLE arm-bounds-guard full: {in_bounds} in-bounds agree, {traps} trap/trap, \
         R10 from 0 bytes up"
    ));
}

/// The f32 accesses (the integer access plus a VMOV) on a core with an FPU,
/// both forms.
#[test]
fn f32_accesses_match_exact_arithmetic_on_cortex_m4f() {
    let mut tallies = Vec::new();
    for (pages, sizes) in [(1, vec![PAGE, 2 * PAGE]), (0, vec![0, 3, 4, PAGE])] {
        let (wasm, obj) = build(&module(pages, FLOAT_KINDS), "cortex-m4f", "software");
        for size in sizes {
            tallies.push(sweep(&wasm, &obj, Cpu::CortexM4F, FLOAT_KINDS, size));
        }
    }
    let (in_bounds, traps) = assert_clean("f32", &tallies);
    synth_oracle::oracle_line(&format!(
        "ORACLE arm-bounds-guard f32: {in_bounds} in-bounds agree, {traps} trap/trap"
    ));
}

/// kiln as the judge: with R10 at the declared size the same calls run on the
/// reference interpreter, one fresh instance per call (a trap ends a kiln
/// sequence), so the exact-arithmetic model above is not the only reference.
#[test]
fn kiln_agrees_at_the_declared_size() {
    let (wasm, obj) = build(&module(1, INT_KINDS), "cortex-m4", "software");
    let cfg = HostConfig::new(Cpu::CortexM4, LINMEM);
    let (mut agree, mut traps) = (0usize, 0usize);
    for k in INT_KINDS {
        for &offset in OFFSETS {
            for (i, addr) in addresses(PAGE, offset, k.width).into_iter().enumerate() {
                let name = export(k, offset);
                let a = args(k, addr, pattern(i as u64));
                let step = [(name.as_str(), a.as_slice())];
                let cases = run_hosted(&wasm, &obj, &step, 1_000_000, &Imports::new(), &cfg)
                    .unwrap_or_else(|e| panic!("{name}({addr:#x}): {e:?}"));
                assert_eq!(cases.len(), 1);
                assert!(
                    cases[0].verdict.is_agree(),
                    "{name}({addr:#x}): kiln {:?} | machine code {:?}",
                    cases[0].reference,
                    cases[0].emulator
                );
                agree += 1;
                traps += usize::from(matches!(cases[0].emulator, EmuOutcome::Trap { .. }));
            }
        }
    }
    assert!(traps > 0 && traps < agree);
    synth_oracle::oracle_line(&format!(
        "ORACLE arm-bounds-guard kiln: {agree} calls agree with kiln, {traps} of them traps"
    ));
}

/// ONE trap per function, behind its epilogue, in both forms — and reached
/// from a guard more than 256 bytes away, where the branch to it is the
/// 32-bit `B<cond>.W`.
#[test]
fn one_shared_trap_per_function_reached_across_a_long_function() {
    for pages in [1, 0] {
        let (_, obj) = build(&module(pages, INT_KINDS), "cortex-m4", "software");
        for k in INT_KINDS {
            // Offset 0xFFFF_FFFF overflows with every width: the always-trap
            // UDF is inline and there is no guard branch, hence no pad.
            for &offset in OFFSETS.iter().filter(|o| **o != 0xFFFF_FFFF) {
                let name = export(k, offset);
                if u64::from(offset) + u64::from(k.width) > u64::from(u32::MAX) {
                    continue;
                }
                assert_eq!(udfs(&obj, &name), (1, true), "{pages} page(s): {name}");
            }
        }
    }

    // A load, then enough arithmetic to put the epilogue past the 16-bit
    // branch range, then a second load.
    let mut body = String::from("(local.set 1 (i32.load (local.get 0)))\n");
    for i in 0..120 {
        body.push_str(&format!(
            "(local.set 1 (i32.xor (i32.mul (local.get 1) (i32.const {})) (i32.const {})))\n",
            0x0101_0101u32.wrapping_mul(i + 3),
            0x1234_5678u32.wrapping_add(i * 977)
        ));
    }
    body.push_str("(i32.add (local.get 1) (i32.load offset=8 (local.get 0)))");
    let wat = format!(
        "(module (memory 1)\n  (func (export \"long\") (param i32) (result i32) (local i32)\n{body}))"
    );
    {
        let (wasm, obj) = build(&wat, "cortex-m4", "software");
        let size = obj.funcs["long"].size;
        assert!(
            size > 600,
            "the function must exceed the B<cond>.N range: {size} B"
        );
        assert_eq!(udfs(&obj, "long"), (1, true));
        let none = build(&wat, "cortex-m4", "none").1;
        let cfg = HostConfig::new(Cpu::CortexM4, LINMEM).reserve(PAGE, 4 * PAGE);
        let mut image = Hosted::link(&obj, &wasm, &Imports::new(), &cfg).unwrap();
        let mut unguarded = Hosted::link(&none, &wasm, &Imports::new(), &cfg).unwrap();
        for addr in [0u32, 16, PAGE - 12, PAGE - 4] {
            // In bounds for both loads: the guarded code returns what the
            // unguarded code returns.
            let a = [WasmValue::I32(addr)];
            let got = image.call("long", &a).unwrap().outcome;
            let want = unguarded.call("long", &a).unwrap().outcome;
            if addr <= PAGE - 12 {
                assert!(matches!(got, EmuOutcome::Values(_)), "{addr:#x}: {got:?}");
                assert_eq!(format!("{got:?}"), format!("{want:?}"), "{addr:#x}");
            } else {
                // The SECOND load is out of bounds (offset 8).
                assert!(matches!(got, EmuOutcome::Trap { .. }), "{addr:#x}: {got:?}");
            }
        }
        // The FIRST load out of bounds: the far branch reaches the trap.
        for addr in [PAGE - 3, PAGE, 0x8000_0000, 0xFFFF_FFFF] {
            let got = image.call("long", &[WasmValue::I32(addr)]).unwrap().outcome;
            assert!(matches!(got, EmuOutcome::Trap { .. }), "{addr:#x}: {got:?}");
        }
    }
    synth_oracle::oracle_line(
        "ORACLE arm-bounds-guard pad: one trailing UDF per function, reached by a far branch",
    );
}

/// POTENCY. The same sweep over an object compiled with no guard disagrees
/// with the model on out-of-bounds accesses: the oracle can tell a guard
/// that does not trap.
#[test]
fn the_sweep_catches_an_object_with_no_guard() {
    let (wasm, obj) = build(&module(1, INT_KINDS), "cortex-m4", "none");
    let t = sweep(&wasm, &obj, Cpu::CortexM4, INT_KINDS, PAGE);
    assert_eq!(t.traps, 0, "an unguarded object never stops on a UDF");
    assert!(
        t.disagreements.len() > 100,
        "expected the missed traps to be reported, got {}",
        t.disagreements.len()
    );
    assert!(
        t.disagreements.iter().any(|d| d.contains("want Trap")),
        "{:?}",
        &t.disagreements[..4]
    );
}

/// THE OBLIGATION IS LOAD-BEARING. The floor form assumes R10 is at least
/// the declared initial size. An embedder that states LESS breaks it: with
/// R10 = 2 in a one-page module, a 4-byte load at address 0 is out of bounds
/// (0 + 4 > 2) and is NOT trapped — `R10 - 4` wraps and the compare passes.
/// This is the execution twin of the SMT counterexample, and the reason
/// `synth verify-embedder --safety-manifest` refuses such a boot shim. The
/// full form, in an object compiled under no floor, traps the same access.
#[test]
fn an_r10_below_the_declared_size_escapes_the_floor_form_only() {
    let (wasm, floored) = build(&module(1, INT_KINDS), "cortex-m4", "software");
    let (wasm0, full) = build(&module(0, INT_KINDS), "cortex-m4", "software");
    let cfg = HostConfig::new(Cpu::CortexM4, LINMEM).reserve(2, 4 * PAGE);
    let load = export(&INT_KINDS[0], 0);
    let at0 = [WasmValue::I32(0)];

    let mut image = Hosted::link(&floored, &wasm, &Imports::new(), &cfg).unwrap();
    let escaped = image.call(&load, &at0).unwrap().outcome;
    assert!(
        matches!(escaped, EmuOutcome::Values(_)),
        "the floor form under a violated obligation was expected to miss this trap \
         (if it now traps, the form changed and this test's premise with it): {escaped:?}"
    );

    let mut image = Hosted::link(&full, &wasm0, &Imports::new(), &cfg).unwrap();
    let trapped = image.call(&load, &at0).unwrap().outcome;
    assert!(matches!(trapped, EmuOutcome::Trap { .. }), "{trapped:?}");
}

/// The floor form is three instructions and the full form four: the object
/// compiled under the declared-size floor is smaller, function by function,
/// by exactly the dropped instruction where `k` is within the floor, and
/// identical where it is not.
#[test]
fn the_floor_saves_one_instruction_per_guard_within_it() {
    let (_, floored) = build(&module(1, INT_KINDS), "cortex-m4", "software");
    let (_, full) = build(&module(0, INT_KINDS), "cortex-m4", "software");
    let (mut shorter, mut same) = (0usize, 0usize);
    for k in INT_KINDS {
        for &offset in OFFSETS {
            let name = export(k, offset);
            let (a, b) = (floored.funcs[&name].size, full.funcs[&name].size);
            let kk = u64::from(offset) + u64::from(k.width);
            if kk <= u64::from(PAGE) {
                // ADDS.W + BCS + CMP + BHI (10 B, 12 with a MOVW) against
                // SUBW + CMP + BHI (8 B, 12 with a MOVW).
                assert!(a <= b, "{name}: floor form {a} B, full form {b} B");
                shorter += usize::from(a < b);
            } else {
                assert_eq!(a, b, "{name}: outside the floor both are the full form");
                same += 1;
            }
        }
    }
    assert!(shorter > 0 && same > 0, "{shorter} / {same}");
    synth_oracle::oracle_line(&format!(
        "ORACLE arm-bounds-guard size: {shorter} functions shorter under the floor, \
         {same} identical outside it"
    ));
}
