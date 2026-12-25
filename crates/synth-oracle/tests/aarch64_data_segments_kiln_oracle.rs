// rivet: verifies RQ-92-A64DATASEG
// rivet: verifies RQ-93-SEGOFFSET
//! v0.92 plan B step 2: memory 0's active data segments on AArch64, against
//! kiln, with the whole linear memory compared after EVERY step.
//!
//! Each probe module is compiled by synth with `-b aarch64 --all-exports`
//! (the default `--safety-bounds software`). The emulator side does what an
//! embedder does (`docs/embedder-abi-relocatable-aarch64.md`): it maps memory
//! 0 ZERO-FILLED at `MEM_BASE`, calls the object's `__synth_init_memory` with
//! the base in x0 (unicorn cortex-a53, every caller-saved register poisoned,
//! x19-x29 and d8-d15 checked preserved), and then runs a sequence of loads
//! with x28 = `MEM_BASE`, carrying the memory from call to call
//! (`synth_oracle::run_sequence_env_from`). kiln instantiates the same wasm
//! itself — data segments applied by kiln — and runs the same loads on one
//! instance. A step agrees only when the loaded value agrees AND the whole
//! memory is byte-equal, so the first step already compares synth's
//! initializer against kiln's instantiation, byte for byte.
//!
//! The loads cover every width (i32 8/16 signed and unsigned, i32, i64,
//! i64 8s/16u/32s/32u, f32, f64) at every address within 8 bytes before and
//! 1 byte after each segment's start and end, plus the first and last byte of
//! memory. The probes cover overlapping segments (later wins), a segment fully
//! covered by a later one, zero-length segments (at 0, mid-memory and at the
//! very end of memory), a segment ending on the last byte of a 2-page memory,
//! a segment above 64 KiB, a 5000-byte segment and 40 small segments of every
//! length modulo 4. One probe computes its addresses from constants and from a
//! global the module defines. Probe, step and init counts are exact literals.
//!
//! POTENCY, two tests:
//! - `skipping_the_copy_is_caught`: the same sequences run WITHOUT calling
//!   `__synth_init_memory` (zero-filled memory only); every probe must
//!   DISAGREE.
//! - `first_wins_is_caught`: kiln runs each probe module with its segments in
//!   REVERSED declaration order (so it applies them first-wins relative to
//!   synth's module); exactly the probes whose overlapping segments carry
//!   different bytes must DISAGREE.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::fmt::Write as _;
use std::path::PathBuf;

use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::{self, Cpu, EmuConfig, EmuEnv, MEM_BASE};
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompiledObject, Machine, compile};
use synth_oracle::value::{Signature, ValType, WasmValue};
use synth_oracle::{Case, run_sequence_env_from};

const FUEL: u64 = 10_000_000;
const FLAGS: &[&str] = &["-b", "aarch64", "--all-exports"];
const PAGE: u32 = 65536;
const INIT: &str = "__synth_init_memory";

/// The load exports every probe module carries: name, width, body.
const LOADS: &[(&str, u32, &str, &str)] = &[
    ("l8u", 1, "i32", "i32.load8_u"),
    ("l8s", 1, "i32", "i32.load8_s"),
    ("l16u", 2, "i32", "i32.load16_u"),
    ("l16s", 2, "i32", "i32.load16_s"),
    ("l32", 4, "i32", "i32.load"),
    ("l64", 8, "i64", "i64.load"),
    ("l64_8s", 1, "i64", "i64.load8_s"),
    ("l64_16u", 2, "i64", "i64.load16_u"),
    ("l64_32s", 4, "i64", "i64.load32_s"),
    ("l64_32u", 4, "i64", "i64.load32_u"),
    ("lf32", 4, "f32", "f32.load"),
    ("lf64", 8, "f64", "f64.load"),
];

/// One probe module: memory pages and segments in declaration order.
struct Probe {
    name: &'static str,
    pages: u32,
    segments: Vec<(u32, Vec<u8>)>,
    /// The segments' offset expressions, when they are not plain constants.
    exprs: &'static [&'static str],
}

impl Probe {
    fn size(&self) -> u32 {
        self.pages * PAGE
    }

    /// The probe's WAT, its segments in declaration order or REVERSED.
    fn wat(&self, reversed: bool) -> String {
        let mut w = format!("(module\n  (memory {})\n", self.pages);
        w.push_str("  (global $base i32 (i32.const 2048))\n");
        let mut segs: Vec<(String, &Vec<u8>)> = Vec::new();
        for (k, (off, bytes)) in self.segments.iter().enumerate() {
            let expr = self.exprs.get(k).map(ToString::to_string);
            segs.push((expr.unwrap_or(format!("(i32.const {off})")), bytes));
        }
        if reversed {
            segs.reverse();
        }
        for (off, bytes) in segs {
            let mut lit = String::new();
            for b in bytes {
                write!(lit, "\\{b:02x}").unwrap();
            }
            writeln!(w, "  (data (offset {off}) \"{lit}\")").unwrap();
        }
        for (name, _, ty, op) in LOADS {
            writeln!(
                w,
                "  (func (export \"{name}\") (param i32) (result {ty}) local.get 0 {op})"
            )
            .unwrap();
        }
        w.push(')');
        w
    }

    fn wasm(&self, reversed: bool) -> Vec<u8> {
        wat::parse_str(self.wat(reversed)).expect("probe WAT parses")
    }

    /// Every (export, address) step: each load width at every address in
    /// `b-8..=b+1` for each segment boundary `b` (start and end), plus the
    /// first and last byte, wherever the load fits in memory.
    fn steps(&self) -> Vec<(&'static str, u32)> {
        let size = i64::from(self.size());
        let mut addrs = std::collections::BTreeSet::new();
        addrs.insert(0i64);
        addrs.insert(size - 1);
        for (off, bytes) in &self.segments {
            for b in [i64::from(*off), i64::from(*off) + bytes.len() as i64] {
                for d in -8..=1 {
                    addrs.insert(b + d);
                }
            }
        }
        let mut steps = Vec::new();
        for a in addrs.into_iter().filter(|a| (0..size).contains(a)) {
            for (name, width, _, _) in LOADS {
                if a + i64::from(*width) <= size {
                    steps.push((*name, a as u32));
                }
            }
        }
        steps
    }

    /// Do two segments overlap with a byte that differs? (Then first-wins
    /// and later-wins produce different images.)
    fn overlap_differs(&self) -> bool {
        let mut later = vec![None::<u8>; self.size() as usize];
        let mut first = later.clone();
        for (off, bytes) in &self.segments {
            for (i, b) in bytes.iter().enumerate() {
                let a = *off as usize + i;
                later[a] = Some(*b);
                first[a].get_or_insert(*b);
            }
        }
        later != first
    }
}

fn pattern(len: usize, seed: u32) -> Vec<u8> {
    let mut x = seed.wrapping_mul(2_654_435_761).wrapping_add(1);
    (0..len)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            (x >> 24) as u8 | 1 // never 0, so a dropped byte always shows
        })
        .collect()
}

fn probes() -> Vec<Probe> {
    // 40 small segments of length 1..=7 at a stride of 13: every length
    // modulo 4 (the record padding), no two overlapping.
    let small: Vec<(u32, Vec<u8>)> = (0..40u32)
        .map(|k| (0x3000 + 13 * k, pattern(1 + (k as usize % 7), 100 + k)))
        .collect();
    let mut large = vec![(0x100, pattern(5000, 7))];
    large.extend(small);
    vec![
        Probe {
            name: "basic",
            pages: 1,
            segments: vec![
                (0, (1..=16).collect()),
                (100, b"hello, world!".to_vec()),
                (0x1000, pattern(37, 1)),
            ],
            exprs: &[],
        },
        Probe {
            name: "overlap",
            pages: 1,
            segments: vec![
                (0x200, (0..64).map(|i| 0xA0u8.wrapping_add(i)).collect()),
                (0x210, (0..16).map(|i| 0x30 + i).collect()),
                (0x208, vec![0xC1, 0xC2, 0xC3, 0xC4]),
                // Straddles the first segment's end.
                (0x23C, (0..8).map(|i| 0xD0 + i).collect()),
                // Re-overwrites the first segment's first two bytes.
                (0x200, vec![0xEE, 0xEF]),
                // A segment fully covered by a later, longer one.
                (0x300, vec![0x11; 4]),
                (0x2FE, vec![0x22; 8]),
            ],
            exprs: &[],
        },
        Probe {
            name: "zero-length",
            pages: 1,
            segments: vec![
                (0, vec![]),
                (0x80, vec![]),
                (PAGE, vec![]),
                (0x40, vec![0x7F, 0x80, 0xFF, 0x01, 0x02]),
                (0x80, vec![]),
            ],
            exprs: &[],
        },
        Probe {
            name: "end-of-memory",
            pages: 2,
            segments: vec![
                (2 * PAGE - 8, (1..=8).collect()),
                (2 * PAGE - 1, vec![0x5A]),
                (70_000, pattern(300, 3)),
            ],
            exprs: &[],
        },
        Probe {
            name: "large-and-many",
            pages: 1,
            segments: large,
            exprs: &[],
        },
        Probe {
            name: "computed-address",
            pages: 1,
            segments: vec![
                (3, pattern(5, 21)),
                (2048, pattern(6, 22)),
                (6100, pattern(7, 23)),
                // Overlaps the second segment: the later one wins.
                (2050, pattern(2, 24)),
                (PAGE - 4, pattern(4, 25)),
            ],
            exprs: &[
                "(i32.add (i32.const 1) (i32.const 2))",
                "(global.get $base)",
                "(i32.sub (i32.mul (global.get $base) (i32.const 3)) (i32.const 44))",
                "(i32.add (global.get $base) (i32.const 2))",
                "(i32.sub (i32.mul (i32.const 65536) (i32.const 65537)) (i32.const 4))",
            ],
        },
    ]
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-oracle-a64-data-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn compile_a64(p: &Probe) -> CompiledObject {
    let dir = scratch();
    let input = dir.join(format!("{}.wasm", p.name));
    std::fs::write(&input, p.wasm(false)).unwrap();
    let out = dir.join(format!("{}-aarch64.o", p.name));
    let run = compile(&input, FLAGS, &out).expect("synth runs");
    assert!(
        run.status.success(),
        "{}: synth compile failed: {}",
        p.name,
        run.stderr
    );
    assert!(
        !run.stderr.contains("skipping function"),
        "{}: synth skipped a probe function:\n{}",
        p.name,
        run.stderr
    );
    let obj = run.object.expect("object parsed");
    assert_eq!(obj.machine, Machine::AArch64);
    for (name, ..) in LOADS {
        assert!(
            obj.function_bytes(name).is_some_and(|b| !b.is_empty()),
            "{}: no bytes for `{name}`",
            p.name
        );
    }
    assert!(
        obj.function_bytes(INIT).is_some_and(|b| !b.is_empty()),
        "{}: the object defines no `{INIT}`",
        p.name
    );
    assert!(
        obj.relocs.is_empty(),
        "{}: the probe object carries relocations",
        p.name
    );
    obj
}

fn cfg() -> EmuConfig {
    EmuConfig::new(Cpu::CortexA53)
}

/// The embedder's instantiation step: zero-filled memory 0, then
/// `__synth_init_memory(MEM_BASE)`. Panics unless the call returns cleanly.
fn initialized(p: &Probe, obj: &CompiledObject) -> EmuEnv {
    let zero = EmuEnv {
        memory: Some(vec![0u8; p.size() as usize]),
        imports: Vec::new(),
    };
    let sig = Signature {
        params: vec![ValType::I64],
        results: vec![],
    };
    let run = emulate::run_env(obj, INIT, &sig, &[WasmValue::I64(MEM_BASE)], &cfg(), &zero)
        .unwrap_or_else(|e| panic!("{}: {INIT} harness error {e:?}", p.name));
    assert!(
        matches!(&run.outcome, EmuOutcome::Values(v) if v.is_empty()),
        "{}: {INIT} did not return cleanly: {:?}",
        p.name,
        run.outcome
    );
    EmuEnv {
        memory: run.memory,
        imports: Vec::new(),
    }
}

fn run_probe(reference: &[u8], obj: &CompiledObject, p: &Probe, start: EmuEnv) -> Vec<Case> {
    let steps = p.steps();
    let args: Vec<[WasmValue; 1]> = steps.iter().map(|&(_, a)| [WasmValue::I32(a)]).collect();
    let seq: Vec<(&str, &[WasmValue])> = steps
        .iter()
        .zip(&args)
        .map(|(&(e, _), a)| (e, a.as_slice()))
        .collect();
    run_sequence_env_from(reference, obj, &seq, FUEL, &Imports::new(), &cfg(), start)
        .unwrap_or_else(|e| panic!("{}: harness error {e:?}", p.name))
}

#[test]
fn data_segments_agree_with_kiln_on_aarch64() {
    let all = probes();
    let mut failures = Vec::new();
    let (mut steps, mut inits) = (0usize, 0usize);
    for p in &all {
        let obj = compile_a64(p);
        let start = initialized(p, &obj);
        inits += 1;
        let want = p.steps().len();
        let cases = run_probe(&p.wasm(false), &obj, p, start);
        if cases.len() != want {
            failures.push(format!(
                "{}: ran {} of {want} steps (last: {:?})",
                p.name,
                cases.len(),
                cases.last().map(|c| (&c.reference, &c.emulator))
            ));
        }
        for c in &cases {
            steps += 1;
            if !c.verdict.is_agree() {
                failures.push(format!(
                    "{} {}{:x?}: {:?} (ref {:?}, emu {:?})",
                    p.name, c.export, c.args, c.verdict, c.reference, c.emulator
                ));
            }
        }
    }
    for f in failures.iter().take(30) {
        eprintln!("aarch64 data segments: {f}");
    }
    assert!(
        failures.is_empty(),
        "aarch64 data segments: {} failures",
        failures.len()
    );
    // Exact literals: a probe that silently stopped running moves them.
    assert_eq!(all.len(), 6, "probe count moved");
    assert_eq!(inits, 6, "init count moved");
    assert_eq!(steps, STEPS, "step count moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64-kiln data-segments: {steps} steps agree across {} probes, each after __synth_init_memory on zeroed memory",
        all.len()
    ));
}

/// The exact step total over the six probes (see `Probe::steps`).
const STEPS: usize = 9246;

#[test]
fn skipping_the_copy_is_caught() {
    let mut disagree = Vec::new();
    let all = probes();
    for p in &all {
        let obj = compile_a64(p);
        let zero = EmuEnv {
            memory: Some(vec![0u8; p.size() as usize]),
            imports: Vec::new(),
        };
        let cases = run_probe(&p.wasm(false), &obj, p, zero);
        if cases.iter().any(|c| !c.verdict.is_agree()) {
            disagree.push(p.name);
        }
    }
    let names: Vec<&str> = all.iter().map(|p| p.name).collect();
    assert_eq!(
        disagree, names,
        "every probe must disagree when the initializer is not called"
    );
}

#[test]
fn first_wins_is_caught() {
    let mut disagree = Vec::new();
    let all = probes();
    for p in &all {
        let obj = compile_a64(p);
        let start = initialized(p, &obj);
        let cases = run_probe(&p.wasm(true), &obj, p, start);
        if cases.iter().any(|c| !c.verdict.is_agree()) {
            disagree.push(p.name);
        }
    }
    let expected: Vec<&str> = all
        .iter()
        .filter(|p| p.overlap_differs())
        .map(|p| p.name)
        .collect();
    assert_eq!(expected, ["overlap", "end-of-memory", "computed-address"]);
    assert_eq!(
        disagree, expected,
        "exactly the probes whose overlapping segments differ must disagree \
         with a first-wins reference"
    );
}
