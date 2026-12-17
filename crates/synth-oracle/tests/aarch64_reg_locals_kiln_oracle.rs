//! RQ-92-A64REGLOCAL: integer locals in REGISTER homes on AArch64, against
//! kiln, with linear memory compared after every step.
//!
//! The probe module is compiled by synth with `-b aarch64 --all-exports` (the
//! default `--safety-bounds software`) and each export is run, as the bytes
//! synth emitted, on unicorn AArch64 (cortex-a53) under the backend's
//! register contract (`x28` = linear-memory base). The emulator poisons every
//! caller-saved register and SEEDS x19-x29 and d8-d15, then checks them
//! preserved and the stack balanced: a home in a callee-saved register that
//! is not saved, or not restored on some exit, is an `Illegal` outcome.
//!
//! Two probe modules. The first is call-free. The second has homes that
//! live ACROSS a call (a loop around a call, recursion, a non-leaf that
//! writes a parameter, a 64-bit home); its `bl` relocations are resolved in
//! place by this test (see `link_internal_calls`).
//!
//! WHAT IS ASKED BEYOND AGREEMENT (`register_homes_carry_the_loop_locals`):
//! the loop functions hold their counters in registers, so their bodies
//! contain no SP-relative load or store and set up no frame. That test is
//! RED on the compiler before this change (every local was a frame slot).
//!
//! A TRAPPING EXIT (`a_trapping_exit_restores_nothing`): a function with nine
//! homes in x19..x27 that stores them to memory and then reaches
//! `unreachable` traps where kiln traps, with the same memory; its `brk`
//! follows a home write with no restore before it. That is the contract the
//! embedder doc states: a trap restores nothing, the embedder that abandons
//! the call restores x19..x27 and SP (the emulator re-seeds them per call).
//!
//! POTENCY, three tests:
//! - `a_dropped_restore_is_caught`: one callee-saved restore in `many` is
//!   overwritten with a `nop`; the run must stop agreeing.
//! - `a_home_lost_across_a_call_is_caught`: the callee-saved SAVE in the
//!   recursive `fact` is overwritten with a `nop`; every run must disagree.
//! - `frame_locals_lever_restores_the_slot_model`: with
//!   `SYNTH_A64_FRAME_LOCALS` set the same functions carry frame traffic
//!   again, and every probe still agrees (the slot model stays covered).
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;
use std::process::Command;

use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::{Cpu, EmuConfig};
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompiledObject, Machine, compile, synth_binary};
use synth_oracle::value::WasmValue;
use synth_oracle::{Case, run_sequence_env};

const FUEL: u64 = 10_000_000;
const FLAGS: &[&str] = &["-b", "aarch64", "--all-exports"];
/// The opt-out lever (`synth_backend_aarch64::backend::FRAME_LOCALS_ENV`).
const LEVER: &str = "SYNTH_A64_FRAME_LOCALS";
/// Non-param locals of `many` / `many_early`: more than the leaf's free
/// argument registers (x1..=x8) plus the callee-saved pool (x19..=x27).
const MANY: u32 = 20;

/// The body shared by `many` and `many_early`: every local is seeded from
/// the parameter, mixed with its neighbour three times, and folded.
fn many_body() -> String {
    let mut s = String::new();
    for k in 1..=MANY {
        s += &format!(
            "    local.get 0 i32.const {} i32.mul local.set {k}\n",
            k * 2 + 1
        );
    }
    for round in 0..3 {
        for k in 1..=MANY {
            let n = (k + round) % MANY + 1;
            s += &format!("    local.get {k} local.get {n} i32.add local.set {k}\n");
        }
    }
    s += "    i32.const 0\n";
    for k in 1..=MANY {
        s += &format!("    i32.const 5 i32.rotl local.get {k} i32.xor\n");
    }
    s
}

fn module_wat() -> String {
    let many = many_body();
    let locals = "i32 ".repeat(MANY as usize);
    format!(
        r#"(module
  (memory 1)
  ;; A counter and an accumulator in non-param locals.
  (func (export "sum") (param $n i32) (result i32) (local $i i32) (local $acc i32)
    block
      loop
        local.get $i local.get $n i32.ge_u br_if 1
        local.get $acc local.get $i i32.const 3 i32.mul i32.add local.set $acc
        local.get $i i32.const 1 i32.add local.set $i
        br 0
      end
    end
    local.get $acc)
  ;; A leaf that WRITES a parameter: its home is its own argument register.
  (func (export "countdown") (param $n i32) (param $k i32) (result i32) (local $acc i32)
    block
      loop
        local.get $n i32.eqz br_if 1
        local.get $acc local.get $n local.get $k i32.xor i32.add local.set $acc
        local.get $n i32.const 1 i32.sub local.set $n
        br 0
      end
    end
    local.get $acc)
  ;; A value read BEFORE a write of the same local must survive the write.
  (func (export "postinc") (param $a i32) (result i32)
    local.get $a
    local.get $a i32.const 1 i32.add local.set $a
    local.get $a i32.mul)
  (func (export "postinc_local") (param $p i32) (result i32) (local $a i32)
    local.get $p local.set $a
    local.get $a
    local.get $a i32.const 5 i32.add local.tee $a
    i32.sub
    local.get $a i32.add)
  (func (export "swap") (param $a i32) (param $b i32) (result i32)
    local.get $a local.get $b local.set $a local.set $b
    local.get $a i32.const 16 i32.shl local.get $b i32.or)
  (func (export "tee") (param $a i32) (result i32) (local $x i32) (local $y i32)
    local.get $a i32.const 3 i32.add local.tee $x local.tee $y
    local.get $x i32.mul local.get $y i32.add)
  ;; {MANY} locals: free argument registers, then callee-saved, then slots.
  (func (export "many") (param $x i32) (result i32) (local {locals})
{many})
  ;; The same with an early `return`: every exit restores the saved homes.
  (func (export "many_early") (param $x i32) (result i32) (local {locals})
    local.get $x i32.const 3 i32.rem_u i32.eqz
    if
      local.get $x i32.const 77 i32.add
      return
    end
{many})
  ;; 64-bit homes, one of them a written i64 parameter.
  (func (export "i64loop") (param $a i64) (param $n i32) (result i64) (local $acc i64) (local $i i32)
    block
      loop
        local.get $i local.get $n i32.ge_u br_if 1
        local.get $acc i64.const 6364136223846793005 i64.mul local.get $a i64.add local.set $acc
        local.get $a i64.const 1 i64.rotl local.set $a
        local.get $i i32.const 1 i32.add local.set $i
        br 0
      end
    end
    local.get $acc)
  ;; A float parameter and a float local (frame slot) beside an integer
  ;; local (register home).
  (func (export "fmix") (param $x f32) (param $n i32) (result f32) (local $f f32) (local $i i32)
    local.get $x local.set $f
    block
      loop
        local.get $i local.get $n i32.ge_u br_if 1
        local.get $f local.get $x f32.mul f32.const 0.5 f32.add local.set $f
        local.get $i i32.const 1 i32.add local.set $i
        br 0
      end
    end
    local.get $f)
  ;; A value below a value-carrying `if` whose arm writes the local it came
  ;; from.
  (func (export "blockres") (param $a i32) (param $b i32) (result i32)
    local.get $a
    local.get $b i32.const 1 i32.and
    if (result i32)
      i32.const 7 local.set $a
      local.get $b
    else
      local.get $a i32.const 2 i32.mul
    end
    i32.add
    local.get $a i32.xor)
  (func (export "brt") (param $k i32) (result i32) (local $r i32)
    i32.const 100 local.set $r
    block
      block
        block
          local.get $k br_table 0 1 2
        end
        local.get $r i32.const 1 i32.add local.set $r
      end
      local.get $r i32.const 10 i32.add local.set $r
    end
    local.get $r)
  ;; `local.set` straight after each single-instruction producer (add,
  ;; compare, one-word constant, load, copy of another home, clz, shift) and
  ;; after a two-word constant.
  (func (export "fwd") (param $a i32) (param $b i32) (result i32)
    (local $t i32) (local $u i32) (local $v i32) (local $w i32) (local $m i32) (local $c i32) (local $z i64)
    local.get $a local.get $b i32.add local.set $t
    local.get $a local.get $b i32.lt_u local.set $u
    i32.const 5 local.set $v
    i32.const 0x12345678 local.set $w
    local.get $t local.set $m
    local.get $a i32.clz local.set $c
    local.get $a i64.extend_i32_u i64.const 33 i64.shl local.set $z
    local.get $a i32.const 255 i32.and i32.load8_u local.set $a
    local.get $t
    local.get $u i32.const 8 i32.shl i32.xor
    local.get $v i32.const 16 i32.shl i32.xor
    local.get $w i32.xor
    local.get $m i32.const 3 i32.mul i32.xor
    local.get $c i32.const 24 i32.shl i32.xor
    local.get $z i64.const 32 i64.shr_u i32.wrap_i64 i32.xor
    local.get $a i32.add)
  ;; A word copy through linear memory that advances both parameters.
  (func (export "copyw") (param $d i32) (param $s i32) (param $n i32) (local $e i32)
    local.get $d local.get $n i32.add local.set $e
    block
      loop
        local.get $d local.get $e i32.ge_u br_if 1
        local.get $d local.get $s i32.load i32.store
        local.get $s i32.const 4 i32.add local.set $s
        local.get $d i32.const 4 i32.add local.set $d
        br 0
      end
    end)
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
  (func (export "load32") (param i32) (result i32) local.get 0 i32.load)
)"#
    )
}

const EXPORTS: &[&str] = &[
    "sum",
    "countdown",
    "postinc",
    "postinc_local",
    "swap",
    "tee",
    "many",
    "many_early",
    "i64loop",
    "fmix",
    "blockres",
    "brt",
    "fwd",
    "copyw",
    "seed",
    "load32",
];

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "synth-oracle-a64-reglocal-{}-{n}",
        std::process::id()
    ));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn wasm() -> Vec<u8> {
    wat::parse_str(module_wat()).expect("probe WAT parses")
}

fn check_object(obj: &CompiledObject, stderr: &str) {
    assert!(
        !stderr.contains("skipping function"),
        "aarch64: synth skipped a probe function:\n{stderr}"
    );
    assert_eq!(obj.machine, Machine::AArch64);
    for e in EXPORTS {
        assert!(
            obj.function_bytes(e).is_some_and(|b| !b.is_empty()),
            "no bytes for `{e}` in the symtab:\n{stderr}"
        );
    }
    assert!(
        obj.relocs.is_empty(),
        "the probe object carries relocations"
    );
}

/// The shipped configuration: register homes.
fn compile_a64() -> CompiledObject {
    let dir = scratch();
    let input = dir.join("reglocal.wasm");
    std::fs::write(&input, wasm()).unwrap();
    let out = dir.join("reglocal-aarch64.o");
    let run = compile(&input, FLAGS, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "aarch64: synth compile failed: {}",
        run.stderr
    );
    let obj = run.object.expect("object parsed");
    check_object(&obj, &run.stderr);
    obj
}

/// The same module with the opt-out lever set: every local in a frame slot.
fn compile_a64_frame_locals() -> CompiledObject {
    let dir = scratch();
    let input = dir.join("reglocal.wasm");
    std::fs::write(&input, wasm()).unwrap();
    let out = dir.join("reglocal-aarch64-frame.o");
    let bin = synth_binary().expect("synth binary");
    let o = Command::new(&bin)
        .arg("compile")
        .arg(&input)
        .args(FLAGS)
        .arg("-o")
        .arg(&out)
        .env("RUST_LOG", "error")
        .env(LEVER, "1")
        .output()
        .expect("synth runs");
    let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
    assert!(
        o.status.success(),
        "aarch64: synth compile failed: {stderr}"
    );
    let obj = CompiledObject::parse(&out).expect("object parses");
    check_object(&obj, &stderr);
    obj
}

fn cfg() -> EmuConfig {
    EmuConfig::new(Cpu::CortexA53)
}

struct Step {
    export: &'static str,
    args: Vec<WasmValue>,
}

struct Probe {
    name: &'static str,
    steps: Vec<Step>,
}

fn i(v: u32) -> WasmValue {
    WasmValue::I32(v)
}

fn one(export: &'static str, args: Vec<WasmValue>) -> Step {
    Step { export, args }
}

/// One probe per argument tuple of a pure function.
fn each(name: &'static str, export: &'static str, tuples: Vec<Vec<WasmValue>>) -> Probe {
    Probe {
        name,
        steps: tuples.into_iter().map(|a| one(export, a)).collect(),
    }
}

fn probes() -> Vec<Probe> {
    let pairs: Vec<Vec<WasmValue>> = [
        (0u32, 0u32),
        (1, 2),
        (2, 1),
        (0xFFFF_FFFF, 1),
        (0x8000_0000, 0x7FFF_FFFF),
        (0x1234, 0xABCD_EF01),
    ]
    .iter()
    .map(|&(a, b)| vec![i(a), i(b)])
    .collect();
    let singles = |vs: &[u32]| -> Vec<Vec<WasmValue>> { vs.iter().map(|&v| vec![i(v)]).collect() };
    vec![
        each("sum", "sum", singles(&[0, 1, 2, 17, 1000])),
        each(
            "countdown",
            "countdown",
            vec![
                vec![i(0), i(5)],
                vec![i(1), i(0)],
                vec![i(33), i(0xFFFF_FFFF)],
                vec![i(500), i(0x55AA)],
            ],
        ),
        each("postinc", "postinc", singles(&[0, 1, 41, 0xFFFF_FFFF])),
        each(
            "postinc-local",
            "postinc_local",
            singles(&[0, 9, 0xFFFF_FFFB, 0x8000_0000]),
        ),
        each("swap", "swap", pairs.clone()),
        each("tee", "tee", singles(&[0, 4, 0xFFFF_FFFD, 0x4000_0000])),
        each("many", "many", singles(&[0, 1, 2, 3, 0xDEAD_BEEF])),
        each(
            "many-early",
            "many_early",
            singles(&[0, 1, 2, 3, 4, 6, 0xDEAD_BEEF]),
        ),
        each(
            "i64loop",
            "i64loop",
            vec![
                vec![WasmValue::I64(0), i(0)],
                vec![WasmValue::I64(1), i(1)],
                vec![WasmValue::I64(0x8000_0000_0000_0001), i(70)],
                vec![WasmValue::I64(0x0123_4567_89AB_CDEF), i(300)],
            ],
        ),
        each(
            "fmix",
            "fmix",
            vec![
                vec![WasmValue::F32(1.5f32.to_bits()), i(0)],
                vec![WasmValue::F32(1.5f32.to_bits()), i(1)],
                vec![WasmValue::F32(0.75f32.to_bits()), i(40)],
                vec![WasmValue::F32((-2.0f32).to_bits()), i(9)],
            ],
        ),
        each("blockres", "blockres", pairs.clone()),
        each("brt", "brt", singles(&[0, 1, 2, 3, 0xFFFF_FFFF])),
        each("fwd", "fwd", pairs),
        Probe {
            name: "copyw",
            steps: vec![
                one("seed", vec![i(0), i(256)]),
                one("copyw", vec![i(1024), i(0), i(128)]),
                one("load32", vec![i(1024)]),
                one("load32", vec![i(1024 + 124)]),
                one("load32", vec![i(1024 + 128)]),
                // n = 0 copies nothing.
                one("copyw", vec![i(2048), i(0), i(0)]),
                one("load32", vec![i(2048)]),
                // Overlapping, destination below source.
                one("copyw", vec![i(4), i(8), i(64)]),
                one("load32", vec![i(4)]),
            ],
        },
    ]
}

fn run_probe(reference_wasm: &[u8], obj: &CompiledObject, p: &Probe) -> Vec<Case> {
    let steps: Vec<(&str, &[WasmValue])> = p
        .steps
        .iter()
        .map(|s| (s.export, s.args.as_slice()))
        .collect();
    run_sequence_env(reference_wasm, obj, &steps, FUEL, &Imports::new(), &cfg())
        .unwrap_or_else(|e| panic!("{}: harness error {e:?}", p.name))
}

/// Run every step of `p` as its OWN one-step sequence. A sequence stops at
/// its first step that does not agree, which would hide the later ones from
/// a potency test that expects every step to disagree.
fn run_each(reference_wasm: &[u8], obj: &CompiledObject, p: Probe) -> Vec<Case> {
    let name = p.name;
    let n = p.steps.len();
    let cases: Vec<Case> = p
        .steps
        .into_iter()
        .flat_map(|s| {
            run_probe(
                reference_wasm,
                obj,
                &Probe {
                    name,
                    steps: vec![s],
                },
            )
        })
        .collect();
    assert_eq!(cases.len(), n, "{name}: a step did not run");
    cases
}

/// Run every probe; return `(steps, failures)`.
fn run_all(obj: &CompiledObject) -> (usize, Vec<String>) {
    let w = wasm();
    let mut failures = Vec::new();
    let mut steps = 0usize;
    for p in &probes() {
        let cases = run_probe(&w, obj, p);
        if cases.len() != p.steps.len() {
            failures.push(format!(
                "{}: ran {} of {} steps",
                p.name,
                cases.len(),
                p.steps.len()
            ));
        }
        for (c, s) in cases.iter().zip(&p.steps) {
            steps += 1;
            if !c.verdict.is_agree() {
                failures.push(format!(
                    "{} {}{:x?}: {:?} (ref {:?}, emu {:?})",
                    p.name, s.export, s.args, c.verdict, c.reference, c.emulator
                ));
            } else if !matches!(c.emulator, EmuOutcome::Values(_)) {
                failures.push(format!(
                    "{} {}{:x?}: no probe traps, the emulator said {:?}",
                    p.name, s.export, s.args, c.emulator
                ));
            }
        }
    }
    (steps, failures)
}

const PROBES: usize = 14;
const STEPS: usize = 73;

#[test]
fn register_homed_locals_agree_with_kiln_on_aarch64() {
    let obj = compile_a64();
    let (steps, failures) = run_all(&obj);
    for f in failures.iter().take(30) {
        eprintln!("aarch64 reg-locals: {f}");
    }
    assert!(
        failures.is_empty(),
        "aarch64 reg-locals: {} failures",
        failures.len()
    );
    // Exact literals: a probe that silently stopped running moves them.
    assert_eq!(probes().len(), PROBES, "probe count moved");
    assert_eq!(steps, STEPS, "step count moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64-kiln reg-locals: {steps} steps agree across {PROBES} probes, register homes"
    ));
}

fn words(obj: &CompiledObject, name: &str) -> Vec<u32> {
    obj.function_bytes(name)
        .unwrap_or_else(|| panic!("no bytes for `{name}`"))
        .as_chunks::<4>()
        .0
        .iter()
        .map(|b| u32::from_le_bytes(*b))
        .collect()
}

/// `ldr xN, [sp, #imm]` or `str xN, [sp, #imm]` (64-bit, unsigned offset).
fn is_sp_slot_access(w: u32) -> bool {
    matches!(w & 0xFFC0_03E0, 0xF940_03E0 | 0xF900_03E0)
}
/// `sub sp, sp, #imm`.
fn is_sub_sp(w: u32) -> bool {
    w & 0xFFC0_03FF == 0xD100_03FF
}
/// `stp xA, xB, [sp, #imm]` with a callee-saved first register.
fn is_callee_stp(w: u32) -> bool {
    w & 0xFFC0_03E0 == 0xA900_03E0 && (19..=27).contains(&(w & 0x1F))
}
/// `ldp xA, xB, [sp, #imm]` with a callee-saved first register.
fn is_callee_ldp(w: u32) -> bool {
    w & 0xFFC0_03E0 == 0xA940_03E0 && (19..=27).contains(&(w & 0x1F))
}
const RET: u32 = 0xD65F_03C0;
const NOP: u32 = 0xD503_201F;

/// The functions whose every integer local fits the leaf's free registers.
const FRAMELESS: &[&str] = &[
    "sum",
    "countdown",
    "i64loop",
    "copyw",
    "seed",
    "postinc",
    "swap",
];

#[test]
fn register_homes_carry_the_loop_locals() {
    let obj = compile_a64();
    for f in FRAMELESS {
        let ws = words(&obj, f);
        let slots = ws.iter().filter(|w| is_sp_slot_access(**w)).count();
        let frames = ws.iter().filter(|w| is_sub_sp(**w)).count();
        assert_eq!(
            (slots, frames),
            (0, 0),
            "`{f}` still moves locals through the frame: {slots} slot accesses, {frames} frames"
        );
    }
    // `many`: 20 locals. 8 take x1..=x8, 9 take x19..=x27 (saved in pairs,
    // the ninth alone), 3 take slots. One frame, one exit.
    let ws = words(&obj, "many");
    assert_eq!(ws.iter().filter(|w| is_sub_sp(**w)).count(), 1);
    assert_eq!(ws.iter().filter(|w| is_callee_stp(**w)).count(), 4);
    assert_eq!(ws.iter().filter(|w| is_callee_ldp(**w)).count(), 4);
    assert_eq!(ws.iter().filter(|w| **w == RET).count(), 1);
    // `many_early` has two exits; each restores every saved pair.
    let ws = words(&obj, "many_early");
    assert_eq!(ws.iter().filter(|w| **w == RET).count(), 2);
    assert_eq!(ws.iter().filter(|w| is_callee_stp(**w)).count(), 4);
    assert_eq!(ws.iter().filter(|w| is_callee_ldp(**w)).count(), 8);
}

#[test]
fn a_dropped_restore_is_caught() {
    let mut obj = compile_a64();
    let f = obj.funcs["many"].clone();
    let (lo, hi) = (f.offset as usize, (f.offset + f.size) as usize);
    let at = (lo..hi)
        .step_by(4)
        .find(|&o| {
            is_callee_ldp(u32::from_le_bytes([
                obj.text[o],
                obj.text[o + 1],
                obj.text[o + 2],
                obj.text[o + 3],
            ]))
        })
        .expect("`many` restores a callee-saved pair");
    obj.text[at..at + 4].copy_from_slice(&NOP.to_le_bytes());
    let w = wasm();
    let p = probes().into_iter().find(|p| p.name == "many").unwrap();
    let cases = run_each(&w, &obj, p);
    for c in &cases {
        assert!(
            !c.verdict.is_agree() && matches!(c.emulator, EmuOutcome::Illegal { .. }),
            "a function that returns with a callee-saved home unrestored must be \
             an Illegal outcome, got {:?} / {:?}",
            c.verdict,
            c.emulator
        );
    }
}

#[test]
fn frame_locals_lever_restores_the_slot_model() {
    let obj = compile_a64_frame_locals();
    // The slot model is back: the loop functions carry frame traffic and no
    // function saves a callee-saved register.
    for f in ["sum", "countdown", "i64loop", "copyw"] {
        let ws = words(&obj, f);
        assert!(
            ws.iter().any(|w| is_sp_slot_access(*w)) && ws.iter().any(|w| is_sub_sp(*w)),
            "`{f}` has no frame traffic with {LEVER} set"
        );
    }
    for f in EXPORTS {
        assert!(
            !words(&obj, f).iter().any(|w| is_callee_stp(*w)),
            "`{f}` saves a callee-saved register with {LEVER} set"
        );
    }
    // And it is still right.
    let (steps, failures) = run_all(&obj);
    for f in failures.iter().take(30) {
        eprintln!("aarch64 reg-locals (frame lever): {f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
    assert_eq!(steps, STEPS, "step count moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64-kiln reg-locals: {steps} steps agree, frame-slot lever"
    ));
}

// ---------------------------------------------------------------------------
// Homes that live across a call.
//
// `emulate` maps the whole `.text` and enters at the export, but refuses an
// object that still carries relocations. The module below has no import, so
// every relocation is an `R_AARCH64_CALL26` against a function defined in
// the same `.text`: [`link_internal_calls`] resolves each one in place (what
// the static linker does) and the object then runs as it is.
// ---------------------------------------------------------------------------

const R_AARCH64_CALL26: u32 = 283;

const CALLS_WAT: &str = r#"(module
  (memory 1)
  ;; A leaf callee whose local lives in a caller-saved register.
  (func $mix (param $a i32) (param $b i32) (result i32) (local $t i32)
    local.get $a local.get $b i32.xor local.set $t
    local.get $t i32.const 7 i32.rotl local.get $a i32.add)
  ;; Loop-carried locals and both parameters live across the call.
  (func $calls_in_loop (export "calls_in_loop") (param $n i32) (param $seed i32) (result i32)
    (local $i i32) (local $acc i32)
    block
      loop
        local.get $i local.get $n i32.ge_u br_if 1
        local.get $i local.get $seed call $mix
        local.get $acc i32.add local.set $acc
        local.get $i i32.const 1 i32.add local.set $i
        br 0
      end
    end
    local.get $acc)
  ;; Recursion: every frame saves and restores the same callee-saved homes.
  (func $fact (export "fact") (param $n i32) (result i32) (local $keep i32)
    local.get $n i32.const 3 i32.mul local.set $keep
    local.get $n i32.const 2 i32.lt_u
    if (result i32)
      i32.const 1
    else
      local.get $n
      local.get $n i32.const 1 i32.sub call $fact
      i32.mul
    end
    local.get $keep i32.add
    local.get $keep i32.xor
    local.get $n i32.add)
  ;; A non-leaf that WRITES a parameter, calls two non-leaf functions, and
  ;; keeps a value below a call's arguments.
  (func (export "nest") (param $a i32) (param $b i32) (result i32) (local $x i32)
    local.get $a i32.const 1 i32.add local.set $a
    local.get $a i32.const 15 i32.and local.get $b call $calls_in_loop local.set $x
    local.get $x local.get $a i32.add
    local.get $b i32.xor
    local.get $x i32.mul
    local.get $a i32.const 7 i32.and call $fact i32.add)
  (func $sq (param $x i64) (result i64)
    local.get $x local.get $x i64.mul i64.const 1 i64.add)
  ;; A 64-bit home (a written i64 parameter) across a call.
  (func (export "scale") (param $a i64) (param $n i32) (result i64) (local $i i32)
    block
      loop
        local.get $i local.get $n i32.ge_u br_if 1
        local.get $a call $sq local.get $n i64.extend_i32_u i64.add local.set $a
        local.get $i i32.const 1 i32.add local.set $i
        br 0
      end
    end
    local.get $a)
)"#;

const CALL_EXPORTS: &[&str] = &["calls_in_loop", "fact", "nest", "scale"];

fn calls_wasm() -> Vec<u8> {
    wat::parse_str(CALLS_WAT).expect("calls WAT parses")
}

/// Resolve every `R_AARCH64_CALL26` against a function defined in `.text`
/// and drop the relocation records. Returns how many were resolved.
fn link_internal_calls(obj: &mut CompiledObject) -> usize {
    let relocs = std::mem::take(&mut obj.relocs);
    for r in &relocs {
        assert_eq!(
            r.r_type, R_AARCH64_CALL26,
            "unexpected relocation type at {:#x} against `{}`",
            r.offset, r.symbol
        );
        let target = r
            .target
            .unwrap_or_else(|| panic!("call to undefined symbol `{}`", r.symbol));
        let at = r.offset as usize;
        let word = u32::from_le_bytes([
            obj.text[at],
            obj.text[at + 1],
            obj.text[at + 2],
            obj.text[at + 3],
        ]);
        assert_eq!(word & 0xFC00_0000, 0x9400_0000, "CALL26 is not on a `bl`");
        let delta = (target as i64 + r.addend - r.offset as i64) / 4;
        let linked = 0x9400_0000 | (delta as u32 & 0x03FF_FFFF);
        obj.text[at..at + 4].copy_from_slice(&linked.to_le_bytes());
    }
    obj.text_relocs.clear();
    relocs.len()
}

fn compile_calls() -> CompiledObject {
    let dir = scratch();
    let input = dir.join("reglocal-calls.wasm");
    std::fs::write(&input, calls_wasm()).unwrap();
    let out = dir.join("reglocal-calls-aarch64.o");
    let run = compile(&input, FLAGS, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "aarch64: synth compile failed: {}",
        run.stderr
    );
    assert!(
        !run.stderr.contains("skipping function"),
        "aarch64: synth skipped a probe function:\n{}",
        run.stderr
    );
    let mut obj = run.object.expect("object parsed");
    assert_eq!(obj.machine, Machine::AArch64);
    for e in CALL_EXPORTS {
        assert!(
            obj.function_bytes(e).is_some_and(|b| !b.is_empty()),
            "no bytes for `{e}`"
        );
    }
    // calls_in_loop->mix, fact->fact, nest->calls_in_loop, nest->fact, scale->sq.
    assert_eq!(link_internal_calls(&mut obj), 5, "call-site count moved");
    obj
}

fn call_probes() -> Vec<Probe> {
    vec![
        each(
            "calls-in-loop",
            "calls_in_loop",
            vec![
                vec![i(0), i(5)],
                vec![i(1), i(7)],
                vec![i(10), i(0xABCD)],
                vec![i(100), i(1)],
            ],
        ),
        each(
            "fact",
            "fact",
            vec![vec![i(0)], vec![i(1)], vec![i(2)], vec![i(5)], vec![i(10)]],
        ),
        each(
            "nest",
            "nest",
            vec![
                vec![i(0), i(0)],
                vec![i(6), i(0x1234_5678)],
                vec![i(0xFFFF_FFFF), i(3)],
            ],
        ),
        each(
            "scale",
            "scale",
            vec![
                vec![WasmValue::I64(0), i(0)],
                vec![WasmValue::I64(3), i(4)],
                vec![WasmValue::I64(0xFFFF_FFFF_0000_0001), i(9)],
            ],
        ),
    ]
}

#[test]
fn register_homes_survive_calls_on_aarch64() {
    let w = calls_wasm();
    let obj = compile_calls();
    let mut failures = Vec::new();
    let mut steps = 0usize;
    let all = call_probes();
    for p in &all {
        let cases = run_probe(&w, &obj, p);
        assert_eq!(cases.len(), p.steps.len(), "{}: a step did not run", p.name);
        for (c, s) in cases.iter().zip(&p.steps) {
            steps += 1;
            if !(c.verdict.is_agree() && matches!(c.emulator, EmuOutcome::Values(_))) {
                failures.push(format!(
                    "{} {}{:x?}: {:?} (ref {:?}, emu {:?})",
                    p.name, s.export, s.args, c.verdict, c.reference, c.emulator
                ));
            }
        }
    }
    for f in &failures {
        eprintln!("aarch64 reg-locals (calls): {f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
    assert_eq!((all.len(), steps), (4, 15), "probe or step count moved");

    // `calls_in_loop`: n, seed, i and acc are each referenced in the loop, so
    // all four take callee-saved homes: two saved pairs, and no other
    // SP-relative access (nothing sits below the call's arguments).
    let ws = words(&obj, "calls_in_loop");
    assert_eq!(ws.iter().filter(|w| is_callee_stp(**w)).count(), 2);
    assert_eq!(ws.iter().filter(|w| is_callee_ldp(**w)).count(), 2);
    assert_eq!(ws.iter().filter(|w| is_sp_slot_access(**w)).count(), 0);
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64-kiln reg-locals: {steps} steps agree across 4 probes, homes across calls"
    ));
}

#[test]
fn a_home_lost_across_a_call_is_caught() {
    // `fact` keeps `n` and `keep` in callee-saved homes and calls itself.
    // With its SAVE of those registers dropped, every epilogue restores them
    // from frame bytes that were never written: the export's own (n < 2, no
    // inner frame) and, for n >= 2, the inner frames' as well.
    let w = calls_wasm();
    let mut obj = compile_calls();
    let f = obj.funcs["fact"].clone();
    let (lo, hi) = (f.offset as usize, (f.offset + f.size) as usize);
    let at = (lo..hi)
        .step_by(4)
        .find(|&o| {
            is_callee_stp(u32::from_le_bytes([
                obj.text[o],
                obj.text[o + 1],
                obj.text[o + 2],
                obj.text[o + 3],
            ]))
        })
        .expect("`fact` saves a callee-saved pair");
    obj.text[at..at + 4].copy_from_slice(&NOP.to_le_bytes());
    let p = call_probes()
        .into_iter()
        .find(|p| p.name == "fact")
        .unwrap();
    let cases = run_each(&w, &obj, p);
    assert!(
        cases.iter().all(|c| !c.verdict.is_agree()),
        "every `fact` run must disagree when the homes are not saved: {:?}",
        cases.iter().map(|c| &c.verdict).collect::<Vec<_>>()
    );
}

// ---------------------------------------------------------------------------
// A trapping exit (docs/embedder-abi-relocatable-aarch64.md, "Integer locals
// live in registers"): the trap stops the function where it stands, so the
// epilogue that restores x19..x27 never runs. The embedder abandons the call
// and must restore x19..x27 and SP itself; the emulator does exactly that
// (it re-seeds every callee-saved register for each call).
// ---------------------------------------------------------------------------

/// `trap_many(p)`: the 20 locals of `many`, so nine of them sit in x19..=x27,
/// each stored to linear memory, then `unreachable` when `p` is odd, after
/// which the fold. `peek(a)` reads a word back.
fn trap_wat() -> String {
    let many = many_body();
    // `many` re-seeds every local, then mixes and folds.
    let locals = "i32 ".repeat(MANY as usize);
    let mut stores = String::new();
    for k in 1..=MANY {
        stores += &format!("    i32.const {} local.get {k} i32.store\n", 4 * k);
    }
    format!(
        r#"(module
  (memory 1)
  (func (export "trap_many") (param i32) (result i32) (local {locals})
{seed}
{stores}
    local.get 0 i32.const 1 i32.and
    if
      unreachable
    end
{many})
  (func (export "peek") (param $a i32) (result i32)
    local.get $a i32.load))"#,
        seed = many_body()
            .lines()
            .take(MANY as usize)
            .collect::<Vec<_>>()
            .join("\n"),
    )
}

/// `brk #0`.
const BRK0: u32 = 0xD420_0000;
/// A data-processing instruction (immediate or register class) whose
/// destination is one of x19..=x27: a write of a callee-saved home.
fn writes_callee_home(w: u32) -> bool {
    let dp_imm = (w >> 26) & 0b111 == 0b100;
    let dp_reg = (w >> 25) & 0b111 == 0b101;
    (dp_imm || dp_reg) && (19..=27).contains(&(w & 0x1F))
}

#[test]
fn a_trapping_exit_restores_nothing() {
    let w = wat::parse_str(trap_wat()).expect("trap WAT parses");
    let dir = scratch();
    let input = dir.join("trap.wasm");
    std::fs::write(&input, &w).unwrap();
    let out = dir.join("trap-aarch64.o");
    let run = compile(&input, FLAGS, &out).expect("synth runs");
    assert!(run.status.success(), "compile failed: {}", run.stderr);
    let obj = run.object.expect("object parsed");

    // Static shape: the prologue saves the callee-saved homes, a home is
    // written, and the `brk` comes after that write with no restore between:
    // the trap path leaves x19..x27 holding the function's locals.
    let ws = words(&obj, "trap_many");
    let save = ws
        .iter()
        .position(|w| is_callee_stp(*w))
        .expect("saves x19..");
    let brk = ws
        .iter()
        .position(|w| *w == BRK0)
        .expect("`unreachable` is a brk");
    let first_restore = ws.iter().position(|w| is_callee_ldp(*w)).expect("restores");
    assert!(
        save < brk && brk < first_restore,
        "save {save}, brk {brk}, restore {first_restore}"
    );
    assert!(
        ws[save + 1..brk].iter().any(|w| writes_callee_home(*w)),
        "no callee-saved home is written before the trap"
    );

    let cfg = cfg();
    let steps_of = |p: u32| -> Vec<Case> {
        let args = [i(p)];
        let steps: Vec<(&str, &[WasmValue])> = vec![("trap_many", &args)];
        run_sequence_env(&w, &obj, &steps, FUEL, &Imports::new(), &cfg).expect("harness")
    };
    let mut traps = 0usize;
    let mut values = 0usize;
    for p in [1u32, 3, 0xFFFF_FFFF, 0x8000_0001, 0, 2, 0x7FFF_FFFE] {
        let c = steps_of(p);
        assert_eq!(c.len(), 1);
        // Trap/trap agrees only when kiln traps too; memory is then compared,
        // so the 20 stores made before the trap are compared with kiln's byte for byte.
        assert!(
            c[0].verdict.is_agree(),
            "trap_many({p:#x}): {:?}",
            c[0].verdict
        );
        match &c[0].emulator {
            EmuOutcome::Trap { .. } if p & 1 == 1 => traps += 1,
            EmuOutcome::Values(_) if p & 1 == 0 => values += 1,
            other => panic!("trap_many({p:#x}): unexpected {other:?}"),
        }
    }
    // The same function on its non-trapping path returns through the
    // epilogue (the emulator checks x19..x29 restored), and the words it
    // stored read back as kiln's.
    let a2 = [i(2)];
    let p4 = [i(4)];
    let p80 = [i(80)];
    let seq: Vec<(&str, &[WasmValue])> = vec![("trap_many", &a2), ("peek", &p4), ("peek", &p80)];
    let c = run_sequence_env(&w, &obj, &seq, FUEL, &Imports::new(), &cfg).expect("harness");
    assert!(
        c.len() == 3 && c.iter().all(|c| c.verdict.is_agree()),
        "{c:?}"
    );
    assert_eq!((traps, values), (4, 3));
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64-kiln reg-locals: {traps} trapping exits agree with kiln, memory compared, no restore on the trap path"
    ));
}
