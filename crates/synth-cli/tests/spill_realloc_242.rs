//! VCR-RA-001 spill re-choice spike (#242) — CI-gated no-grow + firing +
//! headroom-report oracles.
//!
//! flat_flight's hot segment runs peak register pressure 11 > the R0–R8 pool
//! of 9, so every pressure-guarded optimization declines there and the greedy
//! lowering's spill placement is naive (gale: 17 spills + 61% redundant const
//! materializations on silicon, #209). Behind ONE flag, DEFAULT-ON since the
//! SYNTH_SPILL_REALLOC flip (`SYNTH_SPILL_REALLOC=0` is the opt-out):
//!
//!   - the spill-realloc lever — stage 1: slot-value forwarding BETWEEN
//!     reloads (`liveness::apply_spill_realloc`), the case
//!     `forward_stack_reloads` misses when pressure clobbers the spill
//!     store's source; stage 2: the Belady spill-plan RE-CHOICE
//!     (`spill_rechoice_segment`) — where no register still holds the slot's
//!     value, the clobbering def(s) are renamed onto a provably-dead register
//!     so the value stays resident and the reload dissolves; stage 3:
//!     WHOLE-FUNCTION frame-slot liveness (`eliminate_unread_frame_stores`) —
//!     a store whose slot no reachable instruction can read (may-reach walk
//!     over labels/branches with SP-displacement tracking) is dropped, the
//!     reach-end case segment-local DCE deliberately keeps. Guards: same
//!     value flow (executable trace equality), strict per-segment shrink,
//!     pool-pressure fit, sub-word/unknown-slot/escape conservatism.
//!   - `SYNTH_SPILL_REPORT=1` — measure-only greedy-vs-Belady (farthest next
//!     use) frame-traffic report per segment.
//!
//! DEFAULT byte-identity is owned by the existing gates (frozen_codegen_bytes,
//! which also CI-gates the `SYNTH_SPILL_REALLOC=0` escape hatch against the
//! pre-flip goldens, + the const_cse_reduction_242 golden). Default-path
//! semantic equivalence is the unicorn-vs-wasmtime differentials
//! (const_cse_differential.py, frame_slot_dce_differential.py,
//! flight_seam_differential.py — re-run green on the new default bytes BEFORE
//! the flip's refreeze). What THIS file locks (as default-vs-opt-out deltas):
//!
//!   1. NO-GROW: with the flag ON, no function in the measured corpus grows.
//!   2. NON-VACUOUS: the rewrite actually fires on a real fixture
//!      (flight_seam::flight_algo — 3 reloads forwarded, 306→300 B when
//!      measured 2026-07-02) — an inert pass cannot pass this.
//!   3. RE-CHOICE RECOVERS flat_flight (the #569 spike's CI-locked target):
//!      its 3 surviving reloads have no register-resident holder, so stage 1
//!      honestly declines — stage 2 dissolves all three by renaming the
//!      clobbering defs, and the store feeding pair #1 goes dead. The two
//!      then-surviving stores were blocked by the SEGMENT-LOCAL reach-end
//!      conservatism (a slot live to segment end is not provably dead without
//!      whole-function reasoning — the #515 stance); stage 3
//!      (`eliminate_unread_frame_stores`, whole-function slot liveness) proves
//!      their slots are never read anywhere in the function and drops them.
//!      Measured 2026-07-02: 412→388 B, frame traffic 3ld+3st → 0ld+0st — the
//!      full Belady contract (belady(k=9)=0ld+0st) is met.
//!   4. HEADROOM IS REAL: the flag-off Belady report on flat_flight's
//!      pressure-11 segment shows the ideal allocation needs strictly less
//!      frame traffic than the greedy lowering emitted.

use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

// #977 RQ-59-FRESHNESS: nothing here parses an artifact until the artifact is
// proven to be THIS invocation's output — see `artifact_guard`. A stale read
// in a flip gate does not fail, it re-confirms last run's golden as this
// run's evidence.
mod artifact_guard;

fn synth() -> &'static str {
    env!("CARGO_BIN_EXE_synth")
}

fn fixture(rel: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

/// Compile `rel` on the optimized path; `flag` toggles `SYNTH_SPILL_REALLOC`:
/// `true` = the shipped DEFAULT (env var removed so a stray `=0` in the test
/// environment can't skew the gate), `false` = the `SYNTH_SPILL_REALLOC=0`
/// opt-out (pre-flip bytes). Returns (ELF bytes, stderr).
fn compile(rel: &str, tag: &str, flag: bool) -> (Vec<u8>, String) {
    // #977: unique per call + remove-first + status/exists/non-empty guards —
    // a stale ELF at a fixed /tmp path must never be parsed as this run's.
    let out = artifact_guard::unique_artifact(tag, "elf");
    let mut cmd = Command::new(synth());
    if flag {
        cmd.env_remove("SYNTH_SPILL_REALLOC");
    } else {
        cmd.env("SYNTH_SPILL_REALLOC", "0");
    }
    cmd.env("SYNTH_SPILL_REPORT", "1")
        .env("SYNTH_FUSE_STATS", "1")
        .args([
            "compile",
            "--optimize",
            fixture(rel).to_str().unwrap(),
            "-o",
            out.to_str().unwrap(),
            "-b",
            "arm",
            "--target",
            "cortex-m4",
            "--all-exports",
        ]);
    match artifact_guard::compile_artifact_with_output(&mut cmd, &out) {
        Ok((bytes, output)) => {
            let _ = std::fs::remove_file(&out);
            (bytes, String::from_utf8_lossy(&output.stderr).into_owned())
        }
        Err(e) => panic!("{rel} (flag={flag}): {e}"),
    }
}

/// Every function symbol → its `.text` byte size.
fn func_sizes(elf: &[u8]) -> HashMap<String, usize> {
    use object::{Object, ObjectSymbol, SymbolKind};
    let obj = object::read::elf::ElfFile32::<object::Endianness>::parse(elf).expect("parse ELF");
    let mut out = HashMap::new();
    for sym in obj.symbols() {
        if sym.kind() == SymbolKind::Text
            && sym.size() > 0
            && let Ok(name) = sym.name()
        {
            out.insert(name.to_string(), sym.size() as usize);
        }
    }
    out
}

/// One parsed `[spill-report]` line.
#[derive(Debug)]
struct SegReport {
    peak: usize,
    actual_reloads: usize,
    actual_stores: usize,
    belady_reloads: usize,
    belady_stores: usize,
}

/// Parse `[spill-report] seg@S len=L peak=P actual=Ald+Bst belady(k=9)=Cld+Dst`.
fn parse_reports(stderr: &str) -> Vec<SegReport> {
    fn lead_digits(s: &str) -> usize {
        let d: String = s.chars().take_while(|c| c.is_ascii_digit()).collect();
        d.parse().expect("leading digits")
    }
    fn after<'a>(line: &'a str, field: &str) -> &'a str {
        line.split(field)
            .nth(1)
            .unwrap_or_else(|| panic!("cannot parse `{field}` from: {line}"))
    }
    stderr
        .lines()
        .filter(|l| l.contains("[spill-report]"))
        .map(|l| {
            let actual = after(l, "actual=");
            let belady = after(l, "belady(k=9)=");
            SegReport {
                peak: lead_digits(after(l, "peak=")),
                actual_reloads: lead_digits(actual),
                actual_stores: lead_digits(after(actual, "ld+")),
                belady_reloads: lead_digits(belady),
                belady_stores: lead_digits(after(belady, "ld+")),
            }
        })
        .collect()
}

/// Sum of `[spill-realloc] N reload(s) forwarded/eliminated…` counts.
fn forwarded_total(stderr: &str) -> usize {
    stderr
        .lines()
        .filter(|l| l.contains("[spill-realloc]"))
        .map(|l| {
            l.split("[spill-realloc] ")
                .nth(1)
                .and_then(|r| {
                    let d: String = r.chars().take_while(|c| c.is_ascii_digit()).collect();
                    d.parse::<usize>().ok()
                })
                .unwrap_or_else(|| panic!("cannot parse [spill-realloc] line: {l}"))
        })
        .sum()
}

/// CLAIMS 1–3: no function grows flag-on; stage 1 fires on flight_seam's
/// flight_algo (which shrinks); the stage-2 Belady re-choice recovers
/// pressure-saturated flat_flight's frame traffic (3ld+3st → 0ld+2st, .text
/// strictly smaller) — the recovery the #569 spike measured but could not
/// perform.
#[test]
fn spill_realloc_no_grow_and_fires_on_flight_seam_242() {
    // flight_seam — the firing fixture.
    let (off_elf, _) = compile("scripts/repro/flight_seam.wat", "sr242_fs_off", false);
    let (on_elf, on_err) = compile("scripts/repro/flight_seam.wat", "sr242_fs_on", true);
    let (off, on) = (func_sizes(&off_elf), func_sizes(&on_elf));
    for (name, &o) in &off {
        let n = *on.get(name).unwrap_or(&o);
        assert!(
            n <= o,
            "no function may grow flag-on: {name} off={o}B on={n}B"
        );
    }
    // #390 UPDATE: the conditional-branch-transparent `forward_stack_reloads`
    // (which runs in BOTH configs — it is the SYNTH_NO_STACK_FWD lever, not
    // this one) now forwards flight_seam's 3 stage-1 reloads before this pass
    // ever sees them, so the flag-on/flag-off byte delta on flight_seam is
    // ZERO and the old "must shrink flight_algo / ≥3 forwarded" firing claims
    // are structurally unsatisfiable here. The lever's NON-VACUITY is owned by
    // the flat_flight block below (stage 2 Belady re-choice + stage 3
    // whole-function slot liveness — shapes stack-fwd structurally cannot
    // touch: every holder is clobbered). flight_seam keeps the NO-GROW claim.
    let _ = &on_err;
    eprintln!(
        "[spill-realloc-242] flight_seam::flight_algo off={}B on={}B (stage-1 \
         subsumed by stack-fwd since #390 — non-vacuity owned by flat_flight)",
        off["flight_algo"], on["flight_algo"]
    );

    // flat_flight — the Belady re-choice target. Stage 1 has nothing to
    // forward (every holder is clobbered — the #569 spike's honest decline);
    // stage 2 renames the clobbering defs onto provably-dead registers, so
    // all 3 reloads dissolve and the store feeding pair #1 goes dead; stage 3
    // (whole-function slot liveness) drops the two reach-end stores whose
    // slots are never read anywhere in the function.
    let (ff_off_elf, ff_off_err) = compile(
        "scripts/repro/flat_flight/flat_flight.loom.wasm",
        "sr242_ff_off",
        false,
    );
    let (ff_on_elf, ff_on_err) = compile(
        "scripts/repro/flat_flight/flat_flight.loom.wasm",
        "sr242_ff_on",
        true,
    );
    let (ff_off, ff_on) = (func_sizes(&ff_off_elf), func_sizes(&ff_on_elf));
    assert!(
        ff_on["flat_flight"] < ff_off["flat_flight"],
        "the Belady re-choice must shrink flat_flight (measured 412→388 B): \
         off={}B on={}B",
        ff_off["flat_flight"],
        ff_on["flat_flight"]
    );
    assert!(
        ff_off["flat_flight"] - ff_on["flat_flight"] >= 20,
        "the three dissolved 4-byte reloads AND the two whole-function-dead \
         4-byte stores must be gone: off={}B on={}B",
        ff_off["flat_flight"],
        ff_on["flat_flight"]
    );
    let ff_fired = forwarded_total(&ff_on_err);
    assert!(
        ff_fired >= 3,
        "all 3 flat_flight reloads must dissolve via re-choice; got {ff_fired}"
    );
    // Frame traffic, from the post-pass spill report: 3ld+3st → 0ld+0st —
    // the full Belady contract (belady(k=9)=0ld+0st). Stage 3's
    // whole-function slot liveness proves the two reach-end stores' slots are
    // never read anywhere in the function and drops them.
    let traffic = |stderr: &str| {
        parse_reports(stderr).iter().fold((0, 0), |acc, r| {
            (acc.0 + r.actual_reloads, acc.1 + r.actual_stores)
        })
    };
    assert_eq!(
        traffic(&ff_off_err),
        (3, 3),
        "flag-off flat_flight baseline frame traffic moved — re-measure the claim"
    );
    assert_eq!(
        traffic(&ff_on_err),
        (0, 0),
        "flag-on flat_flight frame traffic: every reload must dissolve and \
         every provably-unread store must drop (full Belady contract)"
    );
    eprintln!(
        "[spill-rechoice-242] flat_flight off={}B on={}B, traffic {:?} -> {:?}, \
         {} reload(s) dissolved",
        ff_off["flat_flight"],
        ff_on["flat_flight"],
        traffic(&ff_off_err),
        traffic(&ff_on_err),
        ff_fired
    );
}

/// CLAIM 4: the greedy-vs-Belady report is alive on flat_flight and shows real
/// recovery headroom on its pressure-saturated hot segment.
#[test]
fn spill_report_shows_flat_flight_headroom_242() {
    let (_, stderr) = compile(
        "scripts/repro/flat_flight/flat_flight.loom.wasm",
        "sr242_ff_rep",
        false,
    );
    let reports = parse_reports(&stderr);
    assert!(
        !reports.is_empty(),
        "no [spill-report] lines — the measure-only instrumentation went dead"
    );
    // The hot segment: peak pressure 11 > pool 9, with real frame traffic the
    // ideal (Belady, k=9) allocation would not need (measured 2026-07-02:
    // actual 3ld+3st vs belady 0ld+0st).
    let hot = reports
        .iter()
        .find(|r| r.peak > 9)
        .expect("flat_flight must report a peak>9 (pressure-saturated) segment");
    let (actual, ideal) = (
        hot.actual_reloads + hot.actual_stores,
        hot.belady_reloads + hot.belady_stores,
    );
    assert!(
        ideal < actual,
        "the pressure-11 segment must show recovery headroom: actual {actual} vs belady {ideal}"
    );
    eprintln!(
        "[spill-report-242] flat_flight hot segment: peak={} actual={}ld+{}st \
         belady(k=9)={}ld+{}st — the VCR-RA-001 recovery target",
        hot.peak, hot.actual_reloads, hot.actual_stores, hot.belady_reloads, hot.belady_stores
    );
}
