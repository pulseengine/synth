// rivet: verifies RQ-92-ISLANDGUARD
//! A literal-pool island next to a memory-k bounds guard, executed (Refs #1830).
//!
//! Under `--safety-bounds software` every linear-memory access is guarded by
//! `CMP; BHS +0; UDF; CMP; BLS +0; UDF` — skip branches whose `offset: 0` a
//! producer baked in against the island-free layout. A memory-k access loads
//! `__synth_mem_size_k` / `__synth_wasm_data_k` through `LdrSym` literals, so
//! a function past the 4 KB LDR(literal) window needs an island. Before the
//! fix `island_walk` could flush that island INSIDE a guard (after its `UDF`),
//! the skip then landed on the island's branch-over, and the SC-5 gate
//! refused the function (with `--all-exports`, the whole compile, #952).
//! The walk now never places an island inside the span of a positional
//! branch; the window closing there moves the flush to the last site before
//! the span.
//!
//! What this checks, over a range of filler lengths so the island walks
//! across the guards:
//! - every variant COMPILES (red on the pre-fix compiler: the variants whose
//!   island met a guard are refused);
//! - at least one variant per target puts an island at the boundary a guard
//!   branch has to cross, so the run below is not vacuously about some other
//!   placement. Two guard shapes count: the skip form above, with the island
//!   immediately before a skip branch (the layout the #1830 fix produces),
//!   and the RQ-92-GUARDSHAPE form (`ADDS; BCS trap; CMP; BHI trap`), which
//!   has no positional skip at all — every guard branch goes to the ONE
//!   `UDF` behind the epilogue — with the island inside the span of a guard
//!   branch to that trap (the branch crosses the island);
//! - executed as the embedder runs it (`synth_oracle::hosted`, memory 1
//!   placed in its own RAM and linked through `R_ARM_ABS32`), every call
//!   agrees with kiln: in-bounds loads from memory 1 return wasm's values, a
//!   memory-1 index out of bounds traps at a `UDF`, and a trapping call
//!   writes exactly what wasm wrote before the trap and nothing else
//!   (memory 0 is twice memory 1's size, so a skipped memory-1 guard would
//!   let the in-bounds memory-0 store land, and that is checked).
//!
//! POTENCY is a source mutation, not a fixture: see the PR body (#1830) for
//! the measured red legs.
//!
//! Needs `--features exec` (kiln + unicorn). `SYNTH` may name a prebuilt
//! binary; otherwise the test builds `synth-cli`.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use object::{Object as _, ObjectSymbol as _};
use synth_oracle::compare::{EmuOutcome, RefOutcome, Verdict, verdict};
use synth_oracle::emulate::Cpu;
use synth_oracle::hosted::{HostConfig, Hosted};
use synth_oracle::reference::{Imports, run_sequence};
use synth_oracle::synth::{CompiledObject, R_ARM_ABS32, compile};
use synth_oracle::value::WasmValue;

const FUEL: u64 = 1_000_000;
/// Memory 0 (R11/R10).
const LINMEM: u32 = 0x2001_0000;
/// Memory 1 (one page): where this embedder places `.synth.wasm_mem_1`.
const MEM1: u32 = 0x2010_0000;
const MEM1_BYTES: u32 = 0x1_0000;

/// `put1` seeds memory 1, `get0` reads memory 0 back.
const HELPERS: &str = r#"
  (func (export "put1") (param i32 i32) (i32.store 1 (local.get 0) (local.get 1)))
  (func (export "get0") (param i32) (result i32) (i32.load 0 (local.get 0)))"#;

/// The issue's function, verbatim: a memory-1 load, 22 i64.popcnt fillers,
/// a memory-0 store. Both memories one page.
fn issue_wat() -> String {
    let filler = "    (local.set 1 (i64.popcnt (local.get 1)))\n".repeat(22);
    format!(
        r#"(module
  (memory 1)
  (memory 1){HELPERS}
  (func (export "f") (param i32 i64)
    (drop (i32.load 1 (local.get 0)))
{filler}    (i32.store 0 offset=0 (local.get 0) (i32.wrap_i64 (local.get 1)))))"#
    )
}

/// The same shape with a result and a second memory-1 load AFTER the
/// memory-0 store; `m` small i32 fillers ahead of the popcnt chain walk the
/// guards past the point where the LDR(literal) window closes, two bytes at
/// a time. Memory 0 is TWICE memory 1, so an index out of bounds for memory
/// 1 is in bounds for the memory-0 store: a skipped memory-1 guard would
/// let that store land.
fn walk_wat(m: usize) -> String {
    let fine = "    (local.set $t (i32.add (local.get $t) (local.get 0)))\n".repeat(m);
    let filler = "    (local.set 1 (i64.popcnt (local.get 1)))\n".repeat(21);
    format!(
        r#"(module
  (memory 2)
  (memory 1){HELPERS}
  (func (export "f") (param i32 i64) (result i32)
    (local $v i32) (local $t i32)
    (local.set $v (i32.load 1 (local.get 0)))
{fine}    (local.set 1 (i64.add (local.get 1) (i64.extend_i32_u (local.get $v))))
{filler}    (i32.store 0 (local.get 0) (i32.add (local.get $t) (i32.wrap_i64 (local.get 1))))
    (i32.add (local.get $v) (i32.load 1 offset=4 (local.get 0)))))"#
    )
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-island1830-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

const FLAGS: &[&str] = &[
    "--relocatable",
    "--all-exports",
    "--embedder-data-init",
    "--embedder-global-init",
    "--safety-bounds",
    "software",
];

/// Compile; `Err(stderr)` when synth refuses.
fn build(wasm: &[u8], target: &str) -> Result<(CompiledObject, Vec<u8>), String> {
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, wasm).unwrap();
    let out = dir.join("m.o");
    let flags = [&["--target", target][..], FLAGS].concat();
    let run = compile(&input, &flags, &out).expect("synth runs");
    if !run.status.success() || run.stderr.contains("skipping function") {
        return Err(run.stderr);
    }
    let obj = run.object.expect("object parsed");
    assert!(obj.relocatable, "{target}: expected an ET_REL object");
    Ok((obj, std::fs::read(&out).unwrap()))
}

/// The `SHN_ABS` value the object gives `name` (the region table).
fn abs_symbol(elf: &[u8], name: &str) -> u32 {
    let file = object::File::parse(elf).expect("ELF");
    let sym = file
        .symbols()
        .find(|s| s.name() == Ok(name))
        .unwrap_or_else(|| panic!("no symbol {name}"));
    assert!(
        matches!(sym.section(), object::SymbolSection::Absolute),
        "{name} must be SHN_ABS"
    );
    sym.address() as u32
}

/// `f`'s mid-function islands: where each starts (its first relocated word),
/// where it ends, and the halfword right after it.
fn islands_in_f(obj: &CompiledObject) -> Vec<(u64, u64, u16)> {
    let f = obj.func("f").expect("f defined");
    let end = f.offset + f.size;
    let mut words: Vec<u64> = obj
        .relocs
        .iter()
        .filter(|r| r.r_type == R_ARM_ABS32 && r.offset >= f.offset && r.offset < end)
        .map(|r| r.offset)
        .collect();
    words.sort();
    let mut out = Vec::new();
    let mut i = 0;
    while i < words.len() {
        let mut j = i;
        while j + 1 < words.len() && words[j + 1] == words[j] + 4 {
            j += 1;
        }
        let after = words[j] + 4;
        if after + 2 <= end {
            let o = after as usize;
            out.push((
                words[i],
                after,
                u16::from_le_bytes([obj.text[o], obj.text[o + 1]]),
            ));
        }
        i = j + 1;
    }
    out
}

/// `BHS +0` / `BLS +0`: the guard's skip branches.
fn is_guard_skip(hw: u16) -> bool {
    hw == 0xD200 || hw == 0xD900
}

/// RQ-92-GUARDSHAPE: does a guard branch to `f`'s shared trap cross an
/// island? The trap is the `UDF #0` that ends `f` (`.Lsynth_oob_trap`); a
/// branch to it is a `B<cond>` (T1) or `B<cond>.W` (T3) whose target is that
/// halfword. True when such a branch sits before the island's first literal
/// word, i.e. the island lies inside the branch's span.
fn guard_branch_crosses_island(obj: &CompiledObject, island_start: u64) -> bool {
    let f = obj.func("f").expect("f defined");
    let end = f.offset + f.size;
    let hw = |a: u64| u16::from_le_bytes([obj.text[a as usize], obj.text[a as usize + 1]]);
    let pad = end - 2;
    if hw(pad) != 0xDE00 {
        return false;
    }
    (f.offset..island_start).step_by(2).any(|a| {
        let h = hw(a);
        // T1: 1101 cond imm8, cond not AL/SVC.
        if h & 0xF000 == 0xD000 && (h >> 8) & 0xF < 0xE {
            let imm = i64::from((h & 0xFF) as u8 as i8) * 2;
            return (a as i64 + 4 + imm) as u64 == pad;
        }
        // T3: 11110 S cond imm6 | 10 J1 0 J2 imm11.
        if h & 0xF800 == 0xF000 && (h >> 6) & 0xF < 0xE && a + 4 <= island_start {
            let h2 = hw(a + 2);
            if h2 & 0xD000 != 0x8000 {
                return false;
            }
            let s = u32::from((h >> 10) & 1);
            let j1 = u32::from((h2 >> 13) & 1);
            let j2 = u32::from((h2 >> 11) & 1);
            let raw = (s << 20)
                | (j2 << 19)
                | (j1 << 18)
                | (u32::from(h & 0x3F) << 12)
                | (u32::from(h2 & 0x7FF) << 1);
            let imm = i64::from(((raw << 11) as i32) >> 11);
            return (a as i64 + 4 + imm) as u64 == pad;
        }
        false
    })
}

struct Leg {
    agreed: usize,
    traps: usize,
}

/// One sequence on kiln and on the hosted image; the LAST step may trap,
/// every earlier one must return. After it, memory 0 must equal kiln's and
/// memory 1 must hold exactly what the seeds wrote.
#[allow(clippy::too_many_arguments)]
fn run_seq(
    wasm: &[u8],
    obj: &CompiledObject,
    elf: &[u8],
    cpu: Cpu,
    steps: &[(&str, Vec<WasmValue>)],
    mem1_expect: &[(u32, u32)],
    mem0_bytes: u32,
    what: &str,
    leg: &mut Leg,
) {
    let size1 = abs_symbol(elf, "__synth_mem_size_1");
    assert_eq!(size1, MEM1_BYTES, "{what}: region table size of memory 1");
    let cfg = HostConfig::new(cpu, LINMEM).memory(1, MEM1);
    let borrowed: Vec<(&str, &[WasmValue])> = steps.iter().map(|(e, a)| (*e, &a[..])).collect();
    let refs = run_sequence(wasm, &borrowed, FUEL, &Imports::new())
        .unwrap_or_else(|e| panic!("{what}: kiln: {e:?}"));
    assert_eq!(
        refs.len(),
        steps.len(),
        "{what}: kiln ended the sequence early"
    );
    let mut image = Hosted::link(obj, wasm, &Imports::new(), &cfg)
        .unwrap_or_else(|e| panic!("{what}: link: {e:?}"));
    for (k, ((export, args), r)) in borrowed.iter().zip(&refs).enumerate() {
        let e = image
            .call(export, args)
            .unwrap_or_else(|err| panic!("{what}: emulate: {err:?}"));
        let v = verdict(&r.outcome, &e.outcome);
        assert_eq!(
            v,
            Verdict::Agree,
            "{what}: {export}{args:?}: kiln {:?} | machine code {:?}",
            r.outcome,
            e.outcome
        );
        if k + 1 < steps.len() {
            assert!(
                matches!(e.outcome, EmuOutcome::Values(_)),
                "{what}: only the last step may trap"
            );
        }
        if let EmuOutcome::Trap { insn, .. } = &e.outcome {
            assert!(
                matches!(r.outcome, RefOutcome::Trap { .. }),
                "{what}: trap without a reference trap"
            );
            assert!(insn.contains("udf"), "{what}: trapped on {insn}, not a UDF");
            leg.traps += 1;
        }
        leg.agreed += 1;
    }
    // Memory 0, whole: what kiln holds after the last call.
    let kiln0 = refs
        .last()
        .and_then(|r| r.memory.clone())
        .expect("kiln memory 0");
    assert_eq!(
        kiln0.len(),
        mem0_bytes as usize,
        "{what}: kiln memory 0 size"
    );
    let ours0 = image.read_linmem(0, mem0_bytes as usize).unwrap();
    if let Some(at) = (0..kiln0.len()).find(|&i| kiln0[i] != ours0[i]) {
        panic!(
            "{what}: memory 0 differs from kiln at {at:#x}: kiln {:#x}, machine code {:#x}",
            kiln0[at], ours0[at]
        );
    }
    // Memory 1, whole: only the seeds.
    let mut want1 = vec![0u8; MEM1_BYTES as usize];
    for &(a, v) in mem1_expect {
        want1[a as usize..a as usize + 4].copy_from_slice(&v.to_le_bytes());
    }
    let ours1 = image.read_mem(MEM1, MEM1_BYTES as usize).unwrap();
    assert!(
        ours1 == want1,
        "{what}: memory 1 holds bytes no store wrote"
    );
}

const LEGS: &[(&str, Cpu)] = &[
    ("cortex-m4", Cpu::CortexM4),
    ("cortex-m3", Cpu::CortexM3),
    ("cortex-m7dp", Cpu::CortexM7),
];

/// Fine-filler counts walked. Every one compiles on the fixed compiler; on
/// the pre-fix compiler several of them hit #1830's SC-5 refusal. `m % 5 ==
/// 2` is left out: those lengths hit an UNRELATED decline (#518/#837, the
/// i64-param register-pair-exhaustion retry) on both compilers.
fn walk() -> impl Iterator<Item = usize> {
    (53..=81).filter(|m| m % 5 != 2)
}

#[test]
fn island_beside_memory1_guard_agrees_with_kiln() {
    let i32v = WasmValue::I32;
    let seeds: Vec<(u32, u32)> = vec![
        (0x100, 0x1111_1111),
        (0x104, 0x22),
        (MEM1_BYTES - 8, 7),
        (MEM1_BYTES - 4, 9),
    ];
    let seed_steps: Vec<(&str, Vec<WasmValue>)> = seeds
        .iter()
        .map(|&(a, v)| ("put1", vec![i32v(a), i32v(v)]))
        .collect();
    let f = |a: u32, x: u64| ("f", vec![i32v(a), WasmValue::I64(x)]);
    let get0 = |a: u32| ("get0", vec![i32v(a)]);

    // (name, wat, memory 0 bytes, has the second memory-1 load)
    let mut variants = vec![("issue".to_string(), issue_wat(), MEM1_BYTES, false)];
    variants.extend(walk().map(|m| (format!("m={m}"), walk_wat(m), 2 * MEM1_BYTES, true)));

    let mut boundary = Vec::new();
    let mut leg = Leg {
        agreed: 0,
        traps: 0,
    };
    for (target, cpu) in LEGS {
        for (name, text, mem0, second) in &variants {
            let wasm = wat::parse_str(text).expect("WAT parses");
            let what = format!("{target} {name}");
            let (obj, elf) = build(&wasm, target)
                .unwrap_or_else(|e| panic!("{what}: synth refused the function: {e}"));
            if islands_in_f(&obj).iter().any(|&(start, _, hw)| {
                is_guard_skip(hw) || guard_branch_crosses_island(&obj, start)
            }) {
                boundary.push(what.clone());
            }
            // In bounds: the start of memory 1, then its last two words.
            let mut ok = seed_steps.clone();
            ok.extend([
                f(0x100, 5),
                get0(0x100),
                f(MEM1_BYTES - 8, 3),
                get0(MEM1_BYTES - 8),
            ]);
            run_seq(&wasm, &obj, &elf, *cpu, &ok, &seeds, *mem0, &what, &mut leg);
            // Out of bounds on memory 1 at the FIRST load: traps, writes
            // nothing.
            for oob in [MEM1_BYTES, MEM1_BYTES - 3, 0xFFFF_FFFF] {
                let mut s = seed_steps.clone();
                s.push(f(oob, 1));
                run_seq(&wasm, &obj, &elf, *cpu, &s, &seeds, *mem0, &what, &mut leg);
            }
            if *second {
                // Out of bounds at the SECOND memory-1 load: the memory-0
                // store before it lands, exactly as in wasm, then the trap.
                let mut s = seed_steps.clone();
                s.push(f(MEM1_BYTES - 4, 1));
                run_seq(&wasm, &obj, &elf, *cpu, &s, &seeds, *mem0, &what, &mut leg);
            }
        }
    }
    eprintln!("island-1830 boundary variants: {}", boundary.join(", "));
    synth_oracle::oracle_line(&format!(
        "ORACLE island-1830: {} calls agree across {} legs, {} UDF traps, {} islands a guard branch must cross",
        leg.agreed,
        LEGS.len(),
        leg.traps,
        boundary.len()
    ));
    assert!(
        boundary.len() >= LEGS.len(),
        "fewer than one variant per target put an island where a guard branch \
         must cross it — the walk no longer reaches the #1830 layout"
    );
    assert!(leg.traps > 0);
}
