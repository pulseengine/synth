// rivet: verifies RQ-92-PROVENSAFE
//! VCR-MEM-004 (Refs #901): `--proven-safe` guard elision on the RV32 and
//! AArch64 backends, executed against kiln on unicorn (RV32IMAC, cortex-a53).
//!
//! The module is `scripts/repro/proven_safe_bounds_901.wat`: one function,
//! eight guarded accesses under `--safety-bounds software`, five off a base
//! that is in bounds for every argument (the sites a prover lists) and three
//! off an unconstrained parameter `$raw` (never listed).
//!
//! What is checked, per target, each against the object synth emitted:
//!
//! 1. `elided_sites_in_bounds_agree_with_kiln`: a 240-step sequence with
//!    in-bounds `$raw` agrees with kiln on the object with the five proven
//!    guards removed, and on the fully guarded one: the value and the whole
//!    64 KiB memory after every step.
//! 2. `an_unlisted_out_of_bounds_access_still_traps`: with `$raw` out of
//!    bounds the five-site object traps where kiln traps, on the trap
//!    instruction of a guard that was not listed, with memory equal to
//!    kiln's.
//! 3. `a_stale_document_elides_nothing`: a document whose `module_sha256`
//!    is one nibble off leaves `.text` byte-identical to the guarded object
//!    and attests zero elisions. And the five-site document of the fixture,
//!    offered for a MUTATED module in which every key still validates but
//!    the base is no longer bounded, is refused: `.text` equals that
//!    module's own guarded object and the now out-of-bounds base traps as
//!    in kiln.
//! 4. `the_guard_count_drops_by_exactly_the_accepted_marks`: trap
//!    instructions in `probe` are 8 guarded, 3 with the five-site document,
//!    and 8 - 1 for each proven site listed alone; the attestation lists
//!    exactly the stripped sites; the eight-site object is byte-identical
//!    to the `--safety-bounds none` one (an elided access is the unchecked
//!    access, nothing else moved).
//!
//! POTENCY (`a_wrongly_listed_site_is_caught`): the eight-site object, in
//! which the three `$raw` guards are gone too, fails check 2 on every case.
//!
//! RED, measured per target with a mutant `synth` through `SYNTH` (each
//! mutation alone, on RV32 and on AArch64; the unmutated binary passes 5/5):
//! - the backend ignores the marks while the driver still attests them:
//!   check 4 and the potency test fail (8 guards survive);
//! - an elided access loses its memarg offset: check 1 fails (kiln 2,
//!   synth 8) and so does check 4's byte identity with `none`;
//! - any mark removes every guard of the function: check 2 fails on all
//!   33 cases (and check 4, 8 removed for 5 attested);
//! - the `module_sha256` gate is skipped: check 3 fails (a byte moved).
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_core::proven_safe::{ElisionAttestation, hex_sha256};
use synth_oracle::compare::{EmuOutcome, RefOutcome, TrapClass};
use synth_oracle::emulate::{Cpu, EmuConfig};
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompiledObject, compile};
use synth_oracle::value::WasmValue;
use synth_oracle::{env_for, run_case_env, run_sequence_env};

const FUEL: u64 = 1_000_000;
const SIZE: u32 = 65536;

const FIXTURE: &str = include_str!("../../../scripts/repro/proven_safe_bounds_901.wat");

/// The sites a prover lists: `(pc, op, width)`. `pc` is the 0-based operator
/// index within the function body (pinned in the fixture's comments).
const PROVEN: &[(u32, &str, u32)] = &[
    (9, "i32.load8_u", 1),
    (11, "i32.load8_u", 1),
    (14, "i32.load16_u", 2),
    (17, "i32.load", 4),
    (22, "i32.store8", 1),
];
/// The `$raw` sites: never proven.
const NOT_PROVEN: &[(u32, &str, u32)] = &[
    (24, "i32.load", 4),
    (29, "i32.load8_u", 1),
    (35, "i32.store", 4),
];

struct Target {
    name: &'static str,
    cpu: Cpu,
    /// Flags that select `--safety-bounds software`.
    software: &'static [&'static str],
    /// Flags that select `--safety-bounds none`.
    none: &'static [&'static str],
    /// The guard's trap instruction, a 4-byte word.
    trap: u32,
}

const TARGETS: &[Target] = &[
    Target {
        name: "rv32",
        cpu: Cpu::Rv32Imac,
        software: &[
            "-b",
            "riscv",
            "--target",
            "rv32imac",
            "--relocatable",
            "--all-exports",
            "--safety-bounds",
            "software",
        ],
        none: &[
            "-b",
            "riscv",
            "--target",
            "rv32imac",
            "--relocatable",
            "--all-exports",
            "--safety-bounds",
            "none",
        ],
        // ebreak
        trap: 0x0010_0073,
    },
    Target {
        name: "aarch64",
        cpu: Cpu::CortexA53,
        // `software` is the AArch64 default: no flag.
        software: &["-b", "aarch64", "--all-exports"],
        none: &["-b", "aarch64", "--all-exports", "--safety-bounds", "none"],
        // brk #0
        trap: 0xD420_0000,
    },
];

fn fixture() -> Vec<u8> {
    wat::parse_str(FIXTURE).expect("fixture parses")
}

/// The fixture with `i32.const 63` replaced by `i32.const -1`: `slot & -1`
/// is `slot`, so the five accesses off `$base` are unbounded. Operator
/// count, kinds and widths are unchanged, so every `(func, pc)` key of the
/// fixture's document still validates; only `module_sha256` tells them apart.
fn mutated() -> Vec<u8> {
    let needle = "i32.const 63 ";
    assert_eq!(FIXTURE.matches(needle).count(), 1, "the mask moved");
    wat::parse_str(FIXTURE.replace(needle, "i32.const -1 ")).expect("mutated fixture parses")
}

fn document(hash: &str, sites: &[(u32, &str, u32)]) -> String {
    let entries: Vec<String> = sites
        .iter()
        .map(|(pc, op, w)| format!(r#"{{"func":0,"pc":{pc},"op":"{op}","width":{w}}}"#))
        .collect();
    format!(
        r#"{{ "schema": "scry/safe-accesses/v1", "scry_version": "3.2.4",
              "module_sha256": "{hash}", "memory_min_bytes": {SIZE},
              "premises": {{ "bounded_memory": true }},
              "counts": {{ "access_sites": 8, "proven_safe": {} }},
              "proven_safe": [{}] }}"#,
        sites.len(),
        entries.join(",")
    )
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "synth-oracle-proven-safe-{}-{n}",
        std::process::id()
    ));
    std::fs::create_dir_all(&d).unwrap();
    d
}

struct Built {
    obj: CompiledObject,
    stderr: String,
    /// The `synth-proven-safe-elisions-v1` sidecar, when one was written.
    attestation: Option<serde_json::Value>,
}

impl Built {
    fn probe(&self) -> &[u8] {
        self.obj
            .function_bytes("probe")
            .expect("probe is in the object")
    }

    fn traps(&self, t: &Target) -> usize {
        let b = self.probe();
        assert_eq!(b.len() % 4, 0, "{}: probe is not whole words", t.name);
        b.as_chunks::<4>()
            .0
            .iter()
            .filter(|c| u32::from_le_bytes(**c) == t.trap)
            .count()
    }

    fn att(&self) -> &serde_json::Value {
        self.attestation
            .as_ref()
            .expect("an attestation was written")
    }

    /// The `pc` of every attested elision, in order.
    fn attested_pcs(&self) -> Vec<u64> {
        self.att()["elisions"]
            .as_array()
            .expect("elisions is a list")
            .iter()
            .map(|e| {
                assert_eq!(e["func"], serde_json::json!(0));
                e["pc"].as_u64().expect("pc")
            })
            .collect()
    }
}

/// Compile `wasm` with `flags`, and `--proven-safe <doc>` when given.
fn build(wasm: &[u8], flags: &[&str], doc: Option<&str>) -> Built {
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, wasm).unwrap();
    let out = dir.join("m.o");
    let json = dir.join("safe-accesses.json");
    let mut all: Vec<&str> = flags.to_vec();
    if let Some(d) = doc {
        std::fs::write(&json, d).unwrap();
        all.extend(["--proven-safe", json.to_str().unwrap()]);
    }
    let run = compile(&input, &all, &out).expect("synth runs");
    assert!(run.status.success(), "{all:?}: {}", run.stderr);
    assert!(
        !run.stderr.contains("skipping function"),
        "{all:?}: synth skipped the probe:\n{}",
        run.stderr
    );
    let attestation = std::fs::read_to_string(ElisionAttestation::sidecar_path(&out))
        .ok()
        .map(|s| serde_json::from_str(&s).expect("the attestation is JSON"));
    assert_eq!(attestation.is_some(), doc.is_some(), "{all:?}: sidecar");
    Built {
        obj: run.object.expect("object parsed"),
        stderr: run.stderr,
        attestation,
    }
}

fn args(slot: u32, raw: u32) -> Vec<WasmValue> {
    vec![WasmValue::I32(slot), WasmValue::I32(raw)]
}

/// 240 in-bounds steps. `$raw` alternates between the record area the
/// proven accesses read (so a later step loads what an earlier one stored)
/// and the whole memory, up to the last address at which all three `$raw`
/// accesses fit (`raw + 8 + 4 <= SIZE`). `slot` carries high bits, which the
/// fixture's mask must remove.
fn in_bounds_steps() -> Vec<Vec<WasmValue>> {
    let mut x = 0x9E37_79B9u32;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        x
    };
    let mut v = Vec::new();
    for i in 0..240u32 {
        let slot = next();
        let raw = match i % 4 {
            0 => 244 + next() % 1024,
            1 => 256 + 16 * (next() % 64) - 8,
            2 => next() % (SIZE - 11),
            _ => SIZE - 12 - next() % 16,
        };
        v.push(args(slot, raw));
    }
    v.push(args(63, SIZE - 12));
    v.push(args(0, 0));
    v
}

/// `$raw` values at which wasm traps, and the slots they run with.
fn oob_cases() -> Vec<Vec<WasmValue>> {
    let raws = [
        // Only the third `$raw` access (store, offset 8) is out of bounds.
        SIZE - 11,
        SIZE - 8,
        SIZE - 4,
        // The first one (load, 4 bytes) is.
        SIZE - 3,
        SIZE - 1,
        SIZE,
        0x7FFF_FFFF,
        0x8000_0000,
        // `raw + 8` wraps 2^32.
        0xFFFF_FFF8,
        0xFFFF_FFFC,
        0xFFFF_FFFF,
    ];
    let mut v = Vec::new();
    for raw in raws {
        for slot in [0, 37, 0xFFFF_FFFF] {
            v.push(args(slot, raw));
        }
    }
    v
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

#[test]
fn elided_sites_in_bounds_agree_with_kiln() {
    let w = fixture();
    let doc = document(&hex_sha256(&w), PROVEN);
    let steps = in_bounds_steps();
    let seq: Vec<(&str, &[WasmValue])> = steps.iter().map(|a| ("probe", a.as_slice())).collect();
    for t in TARGETS {
        let cfg = EmuConfig::new(t.cpu);
        for (label, built) in [
            ("elided", build(&w, t.software, Some(&doc))),
            ("guarded", build(&w, t.software, None)),
        ] {
            let cases = run_sequence_env(&w, &built.obj, &seq, FUEL, &Imports::new(), &cfg)
                .unwrap_or_else(|e| panic!("{} {label}: harness error {e:?}", t.name));
            assert_eq!(
                cases.len(),
                steps.len(),
                "{} {label}: a step did not run",
                t.name
            );
            let mut nonzero = 0;
            for c in &cases {
                assert!(
                    c.verdict.is_agree() && matches!(c.emulator, EmuOutcome::Values(_)),
                    "{} {label} probe{:x?}: {:?} (kiln {:?}, synth {:?})",
                    t.name,
                    c.args,
                    c.verdict,
                    c.reference,
                    c.emulator
                );
                if c.emulator != EmuOutcome::Values(vec![WasmValue::I32(0)]) {
                    nonzero += 1;
                }
            }
            // Non-vacuity: the loads see what earlier steps stored.
            assert!(
                nonzero > 100,
                "{} {label}: {nonzero} non-zero results",
                t.name
            );
            if label == "elided" {
                assert_eq!(built.att()["sites_elided"], serde_json::json!(5));
            }
        }
        synth_oracle::oracle_line(&format!(
            "ORACLE proven-safe {}: {} in-bounds steps agree with kiln on the 5-site object \
             and on the guarded object, memory compared after each",
            t.name,
            steps.len()
        ));
    }
}

/// Run every out-of-bounds case on `obj`; return the cases that do NOT end
/// in a trap kiln agrees with.
fn oob_failures(w: &[u8], obj: &CompiledObject, t: &Target) -> (usize, Vec<String>) {
    let cfg = EmuConfig::new(t.cpu);
    let env = env_for(w, &Imports::new()).unwrap();
    let cases = oob_cases();
    let mut f = Vec::new();
    for a in &cases {
        let c = run_case_env(w, obj, "probe", a, FUEL, &Imports::new(), &cfg, &env)
            .unwrap_or_else(|e| panic!("{} probe{a:x?}: harness error {e:?}", t.name));
        assert!(
            is_oob_trap(&c.reference),
            "{} probe{a:x?}: kiln did not trap out of bounds: {:?}",
            t.name,
            c.reference
        );
        if !c.verdict.is_agree() || !matches!(c.emulator, EmuOutcome::Trap { .. }) {
            f.push(format!(
                "{} probe{a:x?}: {:?} / {:?}",
                t.name, c.emulator, c.verdict
            ));
        }
    }
    (cases.len(), f)
}

#[test]
fn an_unlisted_out_of_bounds_access_still_traps() {
    let w = fixture();
    let doc = document(&hex_sha256(&w), PROVEN);
    for t in TARGETS {
        let elided = build(&w, t.software, Some(&doc));
        assert_eq!(elided.att()["sites_elided"], serde_json::json!(5));
        let (n, failures) = oob_failures(&w, &elided.obj, t);
        for f in &failures {
            eprintln!("proven-safe: {f}");
        }
        assert!(
            failures.is_empty(),
            "{}: {} failures",
            t.name,
            failures.len()
        );
        assert_eq!(n, 33, "case count moved");
        synth_oracle::oracle_line(&format!(
            "ORACLE proven-safe {}: {n} out-of-bounds accesses at unlisted sites trap on the \
             5-site object, kiln agrees, memory compared",
            t.name
        ));
    }
}

#[test]
fn a_wrongly_listed_site_is_caught() {
    let w = fixture();
    let all: Vec<_> = PROVEN.iter().chain(NOT_PROVEN).copied().collect();
    let doc = document(&hex_sha256(&w), &all);
    for t in TARGETS {
        let wrong = build(&w, t.software, Some(&doc));
        assert_eq!(
            wrong.traps(t),
            0,
            "{}: a guard survived all 8 marks",
            t.name
        );
        let (n, failures) = oob_failures(&w, &wrong.obj, t);
        assert_eq!(
            failures.len(),
            n,
            "{}: an out-of-bounds access with its guard removed went unnoticed",
            t.name
        );
    }
}

#[test]
fn a_stale_document_elides_nothing() {
    let w = fixture();
    let hash = hex_sha256(&w);
    // One nibble off.
    let mut off = hash.clone().into_bytes();
    off[0] = if off[0] == b'0' { b'1' } else { b'0' };
    let off = String::from_utf8(off).unwrap();
    let m = mutated();
    assert_ne!(hex_sha256(&m), hash);
    for t in TARGETS {
        let guarded = build(&w, t.software, None);
        let stale = build(&w, t.software, Some(&document(&off, PROVEN)));
        assert_eq!(stale.obj.text, guarded.obj.text, "{}: a byte moved", t.name);
        assert_eq!(stale.att()["accepted"], serde_json::json!(false));
        assert_eq!(stale.att()["sites_elided"], serde_json::json!(0));
        assert!(
            stale.stderr.contains("module_sha256 mismatch"),
            "{}: {}",
            t.name,
            stale.stderr
        );

        // The fixture's own document, offered for the mutated module.
        let m_guarded = build(&m, t.software, None);
        let m_stale = build(&m, t.software, Some(&document(&hash, PROVEN)));
        assert_eq!(
            m_stale.obj.text, m_guarded.obj.text,
            "{}: a byte moved",
            t.name
        );
        assert_eq!(m_stale.att()["accepted"], serde_json::json!(false));
        assert_eq!(m_stale.att()["sites_elided"], serde_json::json!(0));
        assert_eq!(m_stale.traps(t), 8);
        // `slot = 4096` puts `$base` at 65792: out of bounds in the mutated
        // module, in bounds (masked to slot 0) in the fixture. The last slot
        // puts it at 0xFFFF_FFF0, sixteen bytes under the wrap.
        let cfg = EmuConfig::new(t.cpu);
        let env = env_for(&m, &Imports::new()).unwrap();
        let mut trapped = 0;
        for slot in [4096u32, 4097, 0x0100_0000, 0x0800_0000, 0x0FFF_FFEF] {
            let a = args(slot, 0);
            let c = run_case_env(
                &m,
                &m_stale.obj,
                "probe",
                &a,
                FUEL,
                &Imports::new(),
                &cfg,
                &env,
            )
            .unwrap_or_else(|e| panic!("{} probe{a:x?}: harness error {e:?}", t.name));
            assert!(
                is_oob_trap(&c.reference)
                    && c.verdict.is_agree()
                    && matches!(c.emulator, EmuOutcome::Trap { .. }),
                "{} mutated probe{a:x?}: {:?} / {:?} / {:?}",
                t.name,
                c.reference,
                c.emulator,
                c.verdict
            );
            trapped += 1;
        }
        synth_oracle::oracle_line(&format!(
            "ORACLE proven-safe {}: a stale module_sha256 elides nothing (.text identical, \
             0 attested); {trapped} unbounded accesses of the mutated module trap, kiln agrees",
            t.name
        ));
    }
}

#[test]
fn the_guard_count_drops_by_exactly_the_accepted_marks() {
    let w = fixture();
    let hash = hex_sha256(&w);
    for t in TARGETS {
        let guarded = build(&w, t.software, None);
        assert_eq!(
            guarded.traps(t),
            8,
            "{}: one trap per guarded access",
            t.name
        );

        let five = build(&w, t.software, Some(&document(&hash, PROVEN)));
        assert_eq!(five.att()["accepted"], serde_json::json!(true));
        assert_eq!(five.att()["sites_offered"], serde_json::json!(5));
        assert_eq!(five.att()["sites_elided"], serde_json::json!(5));
        assert_eq!(five.attested_pcs(), [9, 11, 14, 17, 22]);
        assert_eq!(
            guarded.traps(t) - five.traps(t),
            5,
            "{}: guards removed != marks accepted",
            t.name
        );
        assert!(five.probe().len() < guarded.probe().len());

        // Each proven site alone: exactly one guard goes.
        for site in PROVEN {
            let one = build(&w, t.software, Some(&document(&hash, &[*site])));
            assert_eq!(one.attested_pcs(), [u64::from(site.0)]);
            assert_eq!(one.traps(t), 7, "{}: site {site:?}", t.name);
        }

        // All eight: the unchecked lowering, byte for byte.
        let all: Vec<_> = PROVEN.iter().chain(NOT_PROVEN).copied().collect();
        let eight = build(&w, t.software, Some(&document(&hash, &all)));
        let none = build(&w, t.none, None);
        assert_eq!(eight.att()["sites_elided"], serde_json::json!(8));
        assert_eq!(eight.traps(t), 0);
        assert_eq!(
            eight.probe(),
            none.probe(),
            "{}: an elided access is not the --safety-bounds none access",
            t.name
        );
        synth_oracle::oracle_line(&format!(
            "ORACLE proven-safe {}: probe carries {} guard traps in {} B, {} in {} B with 5 sites \
             attested, 7 with each of 5 sites alone, 0 in {} B with all 8 (= --safety-bounds none)",
            t.name,
            guarded.traps(t),
            guarded.probe().len(),
            five.traps(t),
            five.probe().len(),
            none.probe().len()
        ));
    }
}
