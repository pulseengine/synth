//! Refs #1828: `memory.copy` / `memory.fill` on the ARM direct selector move
//! four bytes per iteration. This oracle executes the emitted Thumb-2 code
//! under unicorn and compares the WHOLE linear memory, after every call, with
//! a memmove / memset model written here.
//!
//! The grid (per target and bounds mode):
//!
//! - copy, disjoint: every `dst` and `src` alignment 0..=3, lengths 0..=40;
//! - copy, overlapping: every `dst` alignment, every distance `src - dst` in
//!   -9..=9 (so 1..=3, less than a word, in both directions), lengths 0..=40;
//! - copy, long: 768, 1536 and 4099 bytes, every alignment pair and a set of
//!   overlap distances;
//! - fill: every alignment, lengths 0..=40 and the long ones, with values
//!   whose bits above the low byte are set (only the low byte is stored);
//! - under `--safety-bounds software`: a range ending exactly at the memory
//!   size runs; one byte further, an address-space overflow, or a start past
//!   the end with length 0 must TRAP and leave every byte of memory as it was.
//!
//! Each call goes through four exports per op: operands from parameters, the
//! same with every parameter read again after the op (the #677 shape: the
//! loop may not overwrite a register that is still a live local), a constant
//! length, and a constant length that is not a multiple of four.
//!
//! Targets: cortex-m3, cortex-m4 and cortex-m7dp (Thumb-2) and cortex-r5
//! (A32), `--relocatable`, run the way an embedder does: R11 = memory base,
//! R10 = its size (`synth_oracle::hosted` for Thumb-2, the `A32` runner below
//! for ARM state). Modes: `none`, `software`, `mask` (in-bounds operations only under
//! `none` and `mask`: out of bounds they are not wasm semantics).
//!
//! POTENCY, on the software-bounds cortex-m4 object: with the direction
//! branch of the copy replaced by a `nop` (every copy runs the forward word loop) the
//! overlapping `dst > src` cases disagree; with the two trap instructions of
//! the whole-range pre-check removed, from `copy` and from `fill`, every
//! operation whose destination range (alone) is out of bounds disagrees (the
//! model traps with memory untouched).
//!
//! `bulk_per_byte_cost_1828` runs the issue's `copy768` / `fill768` on a
//! booted self-contained cortex-m4 image and bounds the instructions executed
//! per byte. Run it with `SYNTH` naming a pre-#1828 binary to see it red.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::Cpu;
use synth_oracle::hosted::{HostConfig, Hosted};
use synth_oracle::image::BootedImage;
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompiledObject, compile};
use synth_oracle::value::{Signature, ValType, WasmValue, export_signature};

const LINMEM: u32 = 0x2001_0000;
const SIZE: u32 = 65536;
/// The constant lengths of the `*_c` exports.
const CONST_LEN: u32 = 96;
const CONST_ODD: u32 = 29;

fn wat() -> String {
    format!(
        r#"(module
  (memory 1)
  (func (export "copy") (param i32 i32 i32)
    (memory.copy (local.get 0) (local.get 1) (local.get 2)))
  (func (export "copy_live") (param i32 i32 i32) (result i32)
    (memory.copy (local.get 0) (local.get 1) (local.get 2))
    (i32.add (i32.mul (local.get 0) (i32.const 3))
      (i32.add (i32.mul (local.get 1) (i32.const 5)) (local.get 2))))
  (func (export "copy_c") (param i32 i32)
    (memory.copy (local.get 0) (local.get 1) (i32.const {CONST_LEN})))
  (func (export "copy_odd") (param i32 i32)
    (memory.copy (local.get 0) (local.get 1) (i32.const {CONST_ODD})))
  (func (export "fill") (param i32 i32 i32)
    (memory.fill (local.get 0) (local.get 1) (local.get 2)))
  (func (export "fill_live") (param i32 i32 i32) (result i32)
    (memory.fill (local.get 0) (local.get 1) (local.get 2))
    (i32.add (i32.mul (local.get 0) (i32.const 3))
      (i32.add (i32.mul (local.get 1) (i32.const 5)) (local.get 2))))
  (func (export "fill_c") (param i32 i32)
    (memory.fill (local.get 0) (local.get 1) (i32.const {CONST_LEN})))
  (func (export "fill_odd") (param i32)
    (memory.fill (local.get 0) (i32.const 0x1c3) (i32.const {CONST_ODD}))))"#
    )
}

/// One bulk operation: `(dst, src, len)` or `(dst, val, len)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Op {
    copy: bool,
    dst: u32,
    mid: u32,
    len: u32,
}

/// The wasm semantics of `op` on `mem`: `true` when it traps (and then `mem`
/// is untouched). The bounds test is the specification's, in 64 bits.
fn model(mem: &mut [u8], op: Op) -> bool {
    let size = mem.len() as u64;
    let (d, m, n) = (u64::from(op.dst), u64::from(op.mid), u64::from(op.len));
    if d + n > size || (op.copy && m + n > size) {
        return true;
    }
    let (d, m, n) = (d as usize, m as usize, n as usize);
    if op.copy {
        mem.copy_within(m..m + n, d);
    } else {
        mem[d..d + n].fill(op.mid as u8);
    }
    false
}

fn pattern() -> Vec<u8> {
    (0..SIZE)
        .map(|i| (i.wrapping_mul(31).wrapping_add(7) ^ (i >> 8) ^ (i >> 3)) as u8)
        .collect()
}

const LONG: [u32; 3] = [768, 1536, 4099];

/// Every in-bounds operation of the grid.
fn in_bounds_grid() -> Vec<Op> {
    let mut v = Vec::new();
    let copy = |dst, src, len| Op {
        copy: true,
        dst,
        mid: src,
        len,
    };
    for da in 0..4u32 {
        for sa in 0..4u32 {
            for len in 0..=40 {
                v.push(copy(0x400 + da, 0x800 + sa, len));
                v.push(copy(0x800 + da, 0x400 + sa, len));
            }
            for len in LONG {
                v.push(copy(0x1000 + da, 0x4000 + sa, len));
                v.push(copy(0x4000 + da, 0x1000 + sa, len));
            }
        }
        for dist in -9i32..=9 {
            let dst = 0x600 + da;
            let src = dst.wrapping_add_signed(dist);
            for len in 0..=40 {
                v.push(copy(dst, src, len));
            }
            for len in LONG {
                v.push(copy(
                    0x2000 + da,
                    (0x2000 + da).wrapping_add_signed(dist),
                    len,
                ));
            }
        }
        for val in [0u32, 0xA5, 0x1FF, 0xFFFF_FF80, 0x1234_5601] {
            for len in (0..=40).chain(LONG) {
                v.push(Op {
                    copy: false,
                    dst: 0x700 + da,
                    mid: val,
                    len,
                });
            }
        }
    }
    // Ranges that END exactly at the memory size, and the empty range there.
    for len in [0u32, 1, 3, 4, 5, 8, 40, 768] {
        v.push(copy(SIZE - len, 0x100, len));
        v.push(copy(0x100, SIZE - len, len));
        v.push(copy(SIZE - len, SIZE - len, len));
        v.push(Op {
            copy: false,
            dst: SIZE - len,
            mid: 0x5A,
            len,
        });
    }
    v
}

/// Operations wasm traps on.
fn out_of_bounds_grid() -> Vec<Op> {
    let mut v = Vec::new();
    for len in [0u32, 1, 3, 4, 5, 8, 40, 768] {
        // One byte past the end, on each side.
        v.push(Op {
            copy: true,
            dst: SIZE - len + 1,
            mid: 0x100,
            len,
        });
        v.push(Op {
            copy: true,
            dst: 0x100,
            mid: SIZE - len + 1,
            len,
        });
        v.push(Op {
            copy: false,
            dst: SIZE - len + 1,
            mid: 0x5A,
            len,
        });
    }
    // `start + len` overflows 32 bits; a huge length; a start far outside.
    for (dst, len) in [
        (0xFFFF_FFF0u32, 0x20u32),
        (0x100, 0xFFFF_FFFF),
        (0x100, 0x0001_0000),
        (0x8000_0000, 4),
        (0xFFFF_FFFF, 1),
    ] {
        v.push(Op {
            copy: true,
            dst,
            mid: 0x200,
            len,
        });
        v.push(Op {
            copy: true,
            dst: 0x200,
            mid: dst,
            len,
        });
        v.push(Op {
            copy: false,
            dst,
            mid: 0x77,
            len,
        });
    }
    v
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-bulk1828-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn build(wat: &str, flags: &[&str]) -> (Vec<u8>, PathBuf, Option<CompiledObject>) {
    let wasm = wat::parse_str(wat).expect("WAT parses");
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, &wasm).unwrap();
    let out = dir.join("m.o");
    let run = compile(&input, flags, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "{flags:?}: synth compile failed: {}",
        run.stderr
    );
    (wasm, out, run.object)
}

fn i(v: u32) -> WasmValue {
    WasmValue::I32(v)
}

/// The exports `op` can be called through, with their arguments and the
/// value a result-returning one must return.
fn calls(op: Op) -> Vec<(&'static str, Vec<WasmValue>, Option<u32>)> {
    let live = op
        .dst
        .wrapping_mul(3)
        .wrapping_add(op.mid.wrapping_mul(5))
        .wrapping_add(op.len);
    let all = vec![i(op.dst), i(op.mid), i(op.len)];
    let (plain, with_live, konst, odd) = if op.copy {
        ("copy", "copy_live", "copy_c", "copy_odd")
    } else {
        ("fill", "fill_live", "fill_c", "fill_odd")
    };
    let mut v = vec![(plain, all.clone(), None), (with_live, all, Some(live))];
    if op.len == CONST_LEN {
        v.push((konst, vec![i(op.dst), i(op.mid)], None));
    }
    if op.len == CONST_ODD {
        if op.copy {
            v.push((odd, vec![i(op.dst), i(op.mid)], None));
        } else if op.mid as u8 == 0xC3 {
            v.push((odd, vec![i(op.dst)], None));
        }
    }
    v
}

/// Something that runs one export from a given memory image and returns how
/// the call ended and the memory afterwards.
trait Machine {
    fn run(&mut self, mem: &[u8], export: &str, args: &[WasmValue]) -> (EmuOutcome, Vec<u8>);
}

impl Machine for Hosted {
    fn run(&mut self, mem: &[u8], export: &str, args: &[WasmValue]) -> (EmuOutcome, Vec<u8>) {
        self.write_linmem(0, mem).expect("memory written");
        let run = self.call(export, args).expect("call set up");
        let got = self.read_linmem(0, SIZE as usize).expect("memory read");
        (run.outcome, got)
    }
}

/// The A32 (cortex-r5) leg. `synth_oracle::hosted` runs Thumb code only, so
/// this is the same embedder in ARM state, reduced to what this module needs
/// (no relocations, i32 arguments in R0-R2, at most one i32 result): R11 =
/// memory base, R10 = its size, R4-R8 seeded, and R4-R11 and SP checked on
/// return. A stop is a trap only when the PC is on the `udf #0` synth emits
/// in A32 (`e7f000f0`) inside the called function.
struct A32 {
    emu: unicorn_engine::Unicorn<'static, ()>,
    obj: CompiledObject,
    wasm: Vec<u8>,
}

const A32_TEXT: u64 = 0x0001_0000;
const A32_STACK_TOP: u64 = 0x0030_0000;
const A32_RETURN: u64 = 0x0040_0000;
const A32_UDF: [u8; 4] = [0xF0, 0x00, 0xF0, 0xE7];

impl A32 {
    fn new(wasm: &[u8], obj: &CompiledObject) -> Self {
        use unicorn_engine::{Arch, ArmCpuModel, Mode, Prot, Unicorn};
        assert!(obj.relocs.is_empty(), "the A32 leg links nothing");
        let mut emu = Unicorn::new(Arch::ARM, Mode::ARM).expect("unicorn");
        let model = ArmCpuModel::CORTEX_R5 as i32;
        emu.ctl_set_cpu_model(model).expect("cpu model");
        assert_eq!(emu.ctl_get_cpu_model().expect("cpu model read back"), model);
        let text_len = (obj.text.len() as u64 + 0xFFF) & !0xFFF;
        emu.mem_map(A32_TEXT, text_len.max(0x1000), Prot::ALL)
            .unwrap();
        emu.mem_write(A32_TEXT, &obj.text).unwrap();
        emu.mem_map(A32_STACK_TOP - 0x1_0000, 0x2_0000, Prot::READ | Prot::WRITE)
            .unwrap();
        emu.mem_map(A32_RETURN, 0x1000, Prot::ALL).unwrap();
        emu.mem_map(u64::from(LINMEM), u64::from(SIZE), Prot::READ | Prot::WRITE)
            .unwrap();
        Self {
            emu,
            obj: obj.clone(),
            wasm: wasm.to_vec(),
        }
    }
}

impl Machine for A32 {
    fn run(&mut self, mem: &[u8], export: &str, args: &[WasmValue]) -> (EmuOutcome, Vec<u8>) {
        use unicorn_engine::RegisterARM as R;
        let sig = export_signature(&self.wasm, export).expect("signature");
        let f = self.obj.func(export).expect("function symbol").clone();
        assert!(!f.thumb, "{export}: expected A32 code");
        let emu = &mut self.emu;
        emu.mem_write(u64::from(LINMEM), mem).unwrap();
        let r = |n: i32| R::R0 as i32 + n;
        let mut keep = Vec::new();
        for n in 0..13 {
            let v = match n {
                0..=3 => match args.get(n as usize) {
                    Some(WasmValue::I32(v)) => *v,
                    Some(other) => panic!("{export}: argument {other:?}"),
                    None => 0xFEED_FACE,
                },
                10 => SIZE,
                11 => LINMEM,
                9 => 0x7000_0000,
                12 => 0xFEED_FACE,
                _ => 0xC0DE_0000 | n as u32,
            };
            emu.reg_write(r(n), u64::from(v)).unwrap();
            if (4..12).contains(&n) {
                keep.push((n, v));
            }
        }
        emu.reg_write(R::SP as i32, A32_STACK_TOP).unwrap();
        emu.reg_write(R::LR as i32, A32_RETURN).unwrap();
        let entry = A32_TEXT + f.offset;
        let res = emu.emu_start(entry, A32_RETURN, 0, 200_000);
        let pc = emu.reg_read(R::PC as i32).unwrap();
        let mut got = vec![0u8; SIZE as usize];
        emu.mem_read(u64::from(LINMEM), &mut got).unwrap();
        let outcome = if res.is_err() {
            let mut insn = [0u8; 4];
            let in_func = (entry..entry + f.size).contains(&pc);
            if in_func && emu.mem_read(pc, &mut insn).is_ok() && insn == A32_UDF {
                EmuOutcome::Trap {
                    pc,
                    insn: "udf #0 (A32)".into(),
                }
            } else {
                EmuOutcome::Illegal {
                    pc,
                    reason: format!("{res:?}; insn bytes {insn:02x?}"),
                }
            }
        } else if pc != A32_RETURN {
            EmuOutcome::Budget
        } else {
            let clobbered: Vec<String> = keep
                .iter()
                .filter(|(n, v)| emu.reg_read(r(*n)).unwrap() as u32 != *v)
                .map(|(n, _)| format!("R{n}"))
                .collect();
            if !clobbered.is_empty() || emu.reg_read(R::SP as i32).unwrap() != A32_STACK_TOP {
                EmuOutcome::Illegal {
                    pc,
                    reason: format!("ABI violated: {clobbered:?} clobbered or SP unbalanced"),
                }
            } else if sig.results.is_empty() {
                EmuOutcome::Values(vec![])
            } else {
                EmuOutcome::Values(vec![i(emu.reg_read(r(0)).unwrap() as u32)])
            }
        };
        (outcome, got)
    }
}

/// Run every op of `ops` through every export that carries it. Returns
/// `(calls made, traps seen, disagreements)`.
fn run_grid(
    host: &mut dyn Machine,
    ops: &[Op],
    traps_expected: bool,
) -> (usize, usize, Vec<String>) {
    let init = pattern();
    let (mut n, mut traps, mut red) = (0usize, 0usize, Vec::new());
    for &op in ops {
        let mut want = init.clone();
        let trap = model(&mut want, op);
        assert_eq!(trap, traps_expected, "the grid is mis-sorted: {op:?}");
        for (export, args, result) in calls(op) {
            let (outcome, got) = host.run(&init, export, &args);
            n += 1;
            let outcome_ok = match (&outcome, trap) {
                (EmuOutcome::Trap { .. }, true) => {
                    traps += 1;
                    true
                }
                (EmuOutcome::Values(v), false) => match result {
                    Some(r) => v[..] == [i(r)],
                    None => v.is_empty(),
                },
                _ => false,
            };
            if !outcome_ok {
                red.push(format!(
                    "{export} {op:?}: outcome {outcome:?}, model {}",
                    if trap { "traps" } else { "returns" }
                ));
            } else if got != want {
                let at = got.iter().zip(&want).position(|(a, b)| a != b).unwrap();
                red.push(format!(
                    "{export} {op:?}: memory differs first at {at:#x}: machine code {:#04x}, model {:#04x}",
                    got[at], want[at]
                ));
            }
        }
    }
    (n, traps, red)
}

/// `None`: the A32 leg (see [`A32`]).
const TARGETS: [(&str, Option<Cpu>); 4] = [
    ("cortex-m3", Some(Cpu::CortexM3)),
    ("cortex-m4", Some(Cpu::CortexM4)),
    ("cortex-m7dp", Some(Cpu::CortexM7)),
    ("cortex-r5", None),
];

fn link(target: &str, bounds: &str) -> (Vec<u8>, CompiledObject) {
    let (wasm, _, obj) = build(
        &wat(),
        &[
            "--target",
            target,
            "--relocatable",
            "--all-exports",
            "--safety-bounds",
            bounds,
        ],
    );
    let obj = obj.expect("object parsed");
    assert!(
        obj.relocatable,
        "{target} {bounds}: expected an ET_REL object"
    );
    (wasm, obj)
}

fn host(wasm: &[u8], obj: &CompiledObject, cpu: Cpu) -> Hosted {
    let mut cfg = HostConfig::new(cpu, LINMEM);
    cfg.budget = 200_000;
    Hosted::link(obj, wasm, &Imports::new(), &cfg).expect("object links")
}

// rivet: verifies RQ-92-BULKWORD
#[test]
fn bulk_word_loops_match_memmove_and_memset_1828() {
    let (inb, oob) = (in_bounds_grid(), out_of_bounds_grid());
    let (mut total, mut total_traps) = (0usize, 0usize);
    let mut red = Vec::new();
    for (target, cpu) in TARGETS {
        for bounds in ["none", "software", "mask"] {
            let (wasm, obj) = link(target, bounds);
            let mut h: Box<dyn Machine> = match cpu {
                Some(cpu) => Box::new(host(&wasm, &obj, cpu)),
                None => Box::new(A32::new(&wasm, &obj)),
            };
            let (n, traps, r) = run_grid(h.as_mut(), &inb, false);
            assert_eq!(traps, 0);
            total += n;
            red.extend(r.into_iter().map(|m| format!("{target} {bounds}: {m}")));
            if bounds == "software" {
                let (n, traps, r) = run_grid(h.as_mut(), &oob, true);
                total += n;
                total_traps += traps;
                red.extend(r.into_iter().map(|m| format!("{target} {bounds}: {m}")));
            }
        }
    }
    assert!(
        red.is_empty(),
        "{} of {total} calls disagree with the model:\n  {}",
        red.len(),
        red.iter()
            .take(40)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n  ")
    );
    synth_oracle::oracle_line(&format!(
        "ORACLE arm-bulk-word: {total} calls agree with the memmove/memset model \
         ({} in-bounds and {} trapping operations per leg), {total_traps} traps",
        inb.len(),
        oob.len()
    ));
}

/// The 16-bit Thumb instructions of `func` in `obj`, as `(offset, halfword)`,
/// skipping the second halfword of every 32-bit instruction.
fn halfwords(obj: &CompiledObject, func: &str) -> Vec<(usize, u16)> {
    let f = obj.func(func).expect("function symbol");
    let (start, end) = (f.offset as usize, (f.offset + f.size) as usize);
    let mut v = Vec::new();
    let mut o = start;
    while o + 1 < end {
        let hw = u16::from_le_bytes([obj.text[o], obj.text[o + 1]]);
        let wide = hw >> 11 >= 0x1D;
        if !wide {
            v.push((o, hw));
        }
        o += if wide { 4 } else { 2 };
    }
    v
}

const NOP: [u8; 2] = [0x00, 0xBF];

#[test]
fn potency_a_wrong_copy_goes_red_1828() {
    let (wasm, obj) = link("cortex-m4", "software");
    let (inb, oob) = (in_bounds_grid(), out_of_bounds_grid());

    // Control: the object as compiled agrees.
    let mut h = host(&wasm, &obj, Cpu::CortexM4);
    let (_, _, r) = run_grid(&mut h, &inb, false);
    assert!(r.is_empty(), "control: {:?}", &r[..r.len().min(5)]);

    // Mutant 1: no direction branch, so every copy runs the FORWARD word loop.
    let mut forward_only = obj.clone();
    // The direction branch is the `blo` that follows `subs src, src, dst`
    // (16-bit `subs rd, rn, rm` is 0001 101x xxxx xxxx).
    let hws = halfwords(&obj, "copy");
    let dir: Vec<usize> = hws
        .windows(2)
        .filter(|w| w[0].1 & 0xFE00 == 0x1A00 && w[1].1 >> 8 == 0xD3 && w[1].0 == w[0].0 + 2)
        .map(|w| w[1].0)
        .collect();
    assert_eq!(dir.len(), 1, "exactly one direction branch in `copy`");
    forward_only.text[dir[0]..dir[0] + 2].copy_from_slice(&NOP);
    let mut h = host(&wasm, &forward_only, Cpu::CortexM4);
    let (_, _, r) = run_grid(&mut h, &inb, false);
    let wrong: Vec<Op> = inb
        .iter()
        .copied()
        .filter(|op| r.iter().any(|m| m.starts_with(&format!("copy {op:?}:"))))
        .collect();
    assert!(!wrong.is_empty(), "the forward-only copy must disagree");
    // Every disagreement is an overlapping copy with dst above src ...
    for op in &wrong {
        let d = op.dst.wrapping_sub(op.mid);
        assert!(op.copy && d > 0 && d < op.len, "unexpected red case {op:?}");
    }
    // ... and the distances below one word are among them.
    for d in 1..=3u32 {
        assert!(
            wrong.iter().any(|op| op.dst.wrapping_sub(op.mid) == d),
            "distance {d} must be caught"
        );
    }
    let forward_red = wrong.len();

    // Mutants 2 and 3: the whole-range pre-check of `copy` (its destination
    // side) and of `fill` traps nowhere. Each must be caught on EVERY
    // out-of-bounds operation whose destination range is the bad one: the
    // model says trap with memory untouched, the mutant returns or faults.
    let mut unchecked_red = [0usize; 2];
    for (k, (func, checks)) in [("copy", 2usize), ("fill", 1)].into_iter().enumerate() {
        let mut unchecked = obj.clone();
        let udf: Vec<usize> = halfwords(&obj, func)
            .into_iter()
            .filter(|(_, hw)| *hw == 0xDE00)
            .map(|(o, _)| o)
            .collect();
        assert_eq!(udf.len(), 2 * checks, "{func}: two `udf` per range check");
        for o in &udf[..2] {
            unchecked.text[*o..*o + 2].copy_from_slice(&NOP);
        }
        let mut h = host(&wasm, &unchecked, Cpu::CortexM4);
        let (_, _, r) = run_grid(&mut h, &oob, true);
        let prefix = format!("{func} ");
        let dst_oob: Vec<&Op> = oob
            .iter()
            .filter(|op| op.copy == (func == "copy"))
            .filter(|op| u64::from(op.dst) + u64::from(op.len) > u64::from(SIZE))
            // A copy whose SOURCE range is out of bounds too still traps on
            // the source check, which this mutant keeps.
            .filter(|op| !op.copy || u64::from(op.mid) + u64::from(op.len) <= u64::from(SIZE))
            .collect();
        assert!(!dst_oob.is_empty());
        for op in &dst_oob {
            assert!(
                r.iter().any(|m| m.starts_with(&format!("{prefix}{op:?}:"))),
                "{func} without its pre-check must be caught on {op:?}"
            );
        }
        unchecked_red[k] = dst_oob.len();
    }
    synth_oracle::oracle_line(&format!(
        "POTENCY arm-bulk-word: forward-only copy wrong on {forward_red} overlapping operations, \
         copy and fill without the software pre-check wrong on {} and {} out-of-bounds operations",
        unchecked_red[0], unchecked_red[1]
    ));
}

/// The issue's module.
const ISSUE_WAT: &str = r#"(module
  (memory 1)
  (func (export "copy768") (param i32 i32)
    local.get 0 local.get 1 i32.const 768 memory.copy)
  (func (export "fill768") (param i32)
    local.get 0 i32.const 0 i32.const 768 memory.fill))"#;

#[test]
fn bulk_per_byte_cost_1828() {
    let (mut lines, mut slow) = (Vec::new(), Vec::new());
    for bounds in ["none", "software"] {
        let (_, out, _) = build(
            ISSUE_WAT,
            &[
                "--target",
                "cortex-m4",
                "--all-exports",
                "--safety-bounds",
                bounds,
            ],
        );
        let mut img = BootedImage::boot(&out, Cpu::CortexM4, false).expect("image boots");
        let sig = |n: usize| Signature {
            params: vec![ValType::I32; n],
            results: vec![],
        };
        // Forward (dst < src), backward (dst > src, overlapping), fill.
        for (what, export, args) in [
            ("copy768 forward", "copy768", vec![i(0x1000), i(0x4000)]),
            ("copy768 backward", "copy768", vec![i(0x1010), i(0x1000)]),
            ("fill768", "fill768", vec![i(0x1000)]),
        ] {
            let run = img
                .call(export, &sig(args.len()), &args, 100_000)
                .expect("call set up");
            assert!(
                matches!(run.outcome, EmuOutcome::Values(_)),
                "{what} {bounds}: {:?}",
                run.outcome
            );
            let per_byte = run.instructions as f64 / 768.0;
            lines.push(format!(
                "MEASURE {what} --safety-bounds {bounds}: {} instructions, {per_byte:.3} per byte, \
                 {} Cortex-M4 worst-case cycles",
                run.instructions,
                run.cycles
                    .as_ref()
                    .map_or_else(|e| format!("unpriced ({e})"), u64::to_string)
            ));
            // Four bytes per iteration: at most 5 instructions per word, plus
            // the prologue, the range checks and the set-up.
            if run.instructions > 5 * 768 / 4 + 40 {
                slow.push(format!("{what} {bounds}: {}", run.instructions));
            }
        }
    }
    for l in &lines {
        println!("{l}");
    }
    assert!(
        slow.is_empty(),
        "more than 5 instructions per word (1000 for 768 bytes): {slow:?}"
    );
}
