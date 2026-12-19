#!/usr/bin/env python3
"""RQ-57-MCDC (#912) — score witness MC/DC over synth's OWN decision logic.

Why this script exists rather than reading a percentage off `witness report`
-----------------------------------------------------------------------------
Three separate things make the raw module-level number unusable as a gate, and
each of them is the "instrument measuring the wrong surface" class this repo
keeps finding:

1.  A `wasm32-wasip1` link drags in wasi-libc (`malloc.c`, `stpcpy.c`, …) and
    Rust `std` (`panicking.rs`, `core::fmt`, …). Those contribute THOUSANDS of
    never-evaluated conditions. `3/770 full MC/DC` says almost nothing about
    synth. Scoring must be restricted to synth's own functions.

2.  witness's `source_file` / `source_line` are NOT reliable for scoping. They
    are DWARF line attributions of INLINED code, so `resolve_owner`'s decision
    reports as `static_data_addr.rs:355` (the decision is at :274) and
    `validate_reloc_resolutions`' decisions report as `backend.rs:480` and
    `num.rs:85` — files in other crates entirely. That is upstream
    pulseengine/witness#179. `source_file` is also only a BASENAME, so six
    crates' `backend.rs` collide.

    The manifest's per-branch `function_name` IS reliable: it is the Rust
    symbol of the function the branch physically lives in. This script scopes
    and reports by DEMANGLED FUNCTION, never by file, and prints the reported
    line only as an advisory.

3.  A ratio cannot notice a DELETED condition — removing `|| rs2 == Reg::RA`
    from a predicate removes a gap row and the percentage IMPROVES. So the
    floors below are COUNTS (conditions present, conditions proved) as well as
    a gap ceiling.

Usage:
    scripts/mcdc_gate.py <mcdc-run-dir>      # dir written by scripts/mcdc_run.sh
    scripts/mcdc_gate.py <dir> --report-only # print, never fail

Exit codes (#1100 — the two failure modes are DIFFERENT things and must not
be confusable; CI fails on any nonzero):
    0   all floors met (advisory report-shape notes may still print)
    1   FAIL[branch-population] — the REAL ALARM: the instrument-side branch
        population moved; a condition was deleted from (or added to) a gated
        predicate. Also used for FAIL[restatement-ledger] (script-integrity:
        a floor constant moved without its RESTATEMENTS append).
    2   FAIL[reconstruction-drift] — a report-side floor missed while every
        BRANCH_POPULATION pin matched exactly: witness's layout-sensitive
        decision reconstruction moved under the binary (witness#208). The
        output names the drifted functions and prints the auditable
        RE-STATEMENT block; never lower a floor without it.
"""

from __future__ import annotations

import argparse
import json
import re

# RQ-82-VALUELESSKEY (#1458): the restatement ledger is author-written YAML,
# so a bare key must read as ABSENT, not as the string "None".
from artifact_fields import field_text
import sys
from pathlib import Path

# ───────────────────────────────────────────────────────────────────────────
# THE SCORED SURFACE — "the right parts" (#912)
#
# Not every decision in synth is worth an MC/DC obligation. These three module
# prefixes are the predicate classes where a MISSED CONDITION HAS ALREADY
# SHIPPED A SOUNDNESS BUG IN THIS REPO:
#
#   * static_data_addr  — validator accept/reject. VCR-VER-003 (#777). Its
#                         whole job is to hard-error the #757 wrong-segment
#                         miscompile; a missed condition green-washes it.
#                         Also carries the #798 served-image gate.
#   * alloc_validator   — validator accept/reject. VCR-RA-003 (#815). #871
#                         shipped an unsaved-`ra` miscompile: a non-leaf
#                         function returning into its own call site. The fix
#                         WAS a condition added to the save-set predicate.
#   * riscv backend     — guard emission. The #953/#959 sentinel-vs-value
#                         class, three consecutive releases: `mem_size == 0`
#                         was EXEMPT from the power-of-two mask gate, so
#                         `(memory 0)` emitted an identity mask (0-1 =
#                         0xFFFF_FFFF) and every access ran unmasked.
#
# EXPLICITLY OUT OF SCOPE (named, not hidden — see #912 for the argument):
#   * synth_synthesis::instruction_selector — 225 boolean-operator lines; a
#     lane-sized surface of its own, and its decisions are already gated by
#     ~30 execution differentials.
#   * the aarch64 `bounds_check` / `form_ea` closures — reachable only by
#     driving a whole function body through the selector; named residual.
#   * synth_backend::wcet* — the decline predicates are match-dispatch
#     (`scan_for_decline`: 1 boolean-operator line in 1061), so most of that
#     surface has no compound decision to measure.
# RQ-58-MIRRORS (#242): `count_params_heuristic` joins the scored set because
# decision logic MOVED there, not because a floor needed help.
#
# `count_params` existed as three byte-equivalent private copies, one per
# backend. The RV32 copy lived in `synth_backend_riscv::backend::` and was
# therefore scored here. Collapsing the three into
# `synth_core::count_params_heuristic` took its decisions OUT of every scored
# prefix and the floors tripped — correctly. The logic did not disappear, it
# relocated, so the SCOPE follows it. No floor was lowered.
#
# MEASURED, and the reason this entry names ONE FUNCTION rather than the
# module. On ubuntu-latest / rustc 1.96.1 / witness 0.42.0, 56 rows:
#   main                                      22 dec · 130 cond · 57 proved · 50 dead
#   after the collapse, no scope change       21 · 131 · 56 · 45   (dec+proved trip)
#   + the whole `synth_core::wasm_op::`       26 · 145 · 57 · 54   (dead ceiling trips)
#   + only `count_params_heuristic`           22 · 135 · 57 · 48   (all floors met)
# The module-wide form drags in `rewrite_memory_grow_zero` (#539) and
# `referenced_locals` (#970) — 9 unreached conditions that no row exercises,
# which is a real coverage GAP but a SEPARATE decision: widening scope needs
# its own rows and its own re-measured dead ceiling, and doing it as a side
# effect of a mirror collapse is the sloppiness this lane exists to stop.
# Named as a follow-up, not smuggled in.
# RQ-89-MEMLAYER6 (#1145): `npa_multi_memory::plan` joins the scored set on
# the same criterion as the three classes above — it is a validator
# accept/reject on a soundness bug class. Its rule (keep a memory-k offset
# raw, refuse a value that addresses both memories, never pick another
# domain's stack pointer) is what stands between a multi-memory
# --native-pointer-abi module and a SILENT cross-memory miscompile; the
# RQ-88-MEMLAYER5 scratch lift without it executed exactly that. ONE
# function, not the module: the provenance WALK (`analyze`/`walk`) is a
# large match-dispatch over every WasmOp whose arms no row set can make
# a meaningful MC/DC claim about, and scoping it would trade the dead
# ceiling for noise (the `wasm_op::` lesson above). The rows are the
# `npa_plan_gate` block in scripts/mcdc_run.sh.
SCORED_PREFIXES = (
    "synth_core::npa_multi_memory::plan",
    "synth_core::static_data_addr::",
    "synth_core::wasm_op::count_params_heuristic",
    "synth_backend_riscv::alloc_validator::",
    "synth_backend_riscv::backend::",
)

# ───────────────────────────────────────────────────────────────────────────
# DECLARED FLOORS — measured, not guessed (see #912 / the PR body for the run
# these came from). Raise them when a lane adds rows; never lower them to make
# a red gate green.
#
# THE FLOORS ARE THE CI PLATFORM'S MEASURED BASELINE — and the platform is
# part of the measurement, which the first CI run proved rather than argued.
#
#   ubuntu-latest x86_64, rustc 1.96.1, witness 0.42.0, 56 rows:
#       22 decisions / 130 conditions / 57 proved / 23 gap / 50 dead
#       4 decisions at FULL MC/DC
#   macOS aarch64,   rustc 1.96.1, witness 0.42.0, the same 56 rows:
#       20 decisions / 144 conditions / 63 proved / 31 gap / 50 dead
#       3 decisions at FULL MC/DC
#
# Same toolchain VERSION, same witness, same rows — different HOST. These are
# counts of decisions reconstructed from LOWERED WASM, so how `std` inlines
# moves them: `validate_final_allocation_rv32` presents as 9 decisions / 44
# conditions on Linux and 4 / 43 on macOS, and `ensure_supported_target`
# disappears entirely on Linux. Recording both numbers rather than only the
# convenient one: a developer running this locally on macOS will NOT meet these
# floors, and that is a platform delta, not a regression. Use `--report-only`
# locally and read the DELTA against your own previous run; the absolute floors
# belong to the platform the gate actually blocks on.
#
# Witness-version invariance was verified separately (0.28.0 and 0.42.0 give
# identical numbers on the same host), so the tool is not what moves these.
#
# RQ-61-MVPANIC (#1093) RE-STATEMENT — the SECOND instance of the #990 class,
# and it followed the protocol above rather than re-deriving it. FLOOR_PROVED
# 57 -> 56, nothing else moved.
#
#   THE DISCRIMINATING MEASUREMENT, run on the instrument side (the stable
#   surface this file designates as the arbiter), main b2abf951 vs the #1093
#   branch, using this script's own extraction:
#
#     main   175 scored branches across 20 functions
#     branch 176 scored branches across 20 functions
#     functions whose population DIFFERS: exactly 1 —
#       synth_backend_riscv::backend::compile_function_with_opts  9 -> 10
#       (the intended #1093 arity guard; BRANCH_POPULATION re-pinned to 10)
#     of the 19 equal-count functions, 19/19 carry byte-identical
#       (kind, instr_index) branch signatures.
#
#   So NO condition was deleted and none became unreachable. The report side
#   nonetheless moved 32 dec/141 cond/60 proved -> 27/132/56, and the loss
#   decomposes entirely onto functions this PR never touched (sp_slot_store
#   -2 with its full_mcdc decision vanishing from the report,
#   validate_final_allocation_rv32 -4 on a 13->12 decision regrouping,
#   build_options -1, validate_reloc_resolutions -1, offset +4 by
#   validate_served_image going 0 -> 4 scored conditions).
#
#   HYPOTHESIS "the new guard just needs more rows" WAS KILLED, not assumed:
#   the guard's branch has hits: 7 in run.json and its driver flips both
#   outcomes (asserted in the harness host test), yet the report places it in
#   NO decision. No number of rows can prove a condition witness never scores.
#   And the FIRST red — the guard alone, before any harness change existed —
#   already moved dec 32->29 / dead 48->51 in DIFFERENT functions, so the
#   perturbation is a property of adding code anywhere, not of the driver.
#
#   56 is the MEASURED value with ZERO slack, deliberately: the pre-existing
#   57 sat 5 below its own 62 baseline, and widening that gap would absorb
#   exactly the noise that needs to stay visible. This floor will very likely
#   red again on the next unrelated-code PR until witness#208 is fixed. That
#   recurrence is the argument, filed as #1100, for moving the real assertion
#   onto the stable surface instead of re-stating a report-side number each
#   time. Upstream: pulseengine/witness#208 (fresh instance commented).
#
# RQ-59-ZEROINIT (#990) RE-STATEMENT, with the evidence that forced it — read
# before touching these numbers again. The #990 PR added ~100 lines of UNSCORED
# code to a crate linked into the harness wasm (the zero-init classifier in
# synth-synthesis, pulled in via the RV32 selector). ZERO scored-function
# source changed, the 56 rows did not change — and on this exact platform the
# scored table went 26 dec/6 full -> 21 dec/3 full (validate_final_allocation
# 7->4, validate_served_image 2->0, count_params closure 1->0,
# validate_reloc_resolutions 2->1 and its full-credit gone, build_options full
# 1->0, sp_slot_load swapped for sp_slot_store, spanned GAINED 2). On macOS,
# same source pair, same rustc 1.96.1, same witness 0.42.0, the delta had the
# OPPOSITE sign (17->22, full 7->7). The DISCRIMINATING measurement: the
# instrument-side manifests of the two builds carry an IDENTICAL branch
# population for every scored function (175 branches, per-function counts
# byte-for-byte equal). So no condition was deleted and none became
# unreachable — witness's REPORT-side decision reconstruction (how branches
# group into decisions) is a function of binary layout, not only of source.
# Filed upstream: pulseengine/witness#208 (family: #198, #179).
#
# Consequence, and the honest split enforced below:
#   * The DELETION-SENSITIVE check — the reason this gate counts instead of
#     ratios — now lives on the STABLE surface: BRANCH_POPULATION pins the
#     instrument-side branch count of every scored function EXACTLY. A deleted
#     condition drops its function's count deterministically at opt-level 0;
#     an unrelated-layout shift provably does not (that is the #990 A/B).
#   * The decision/full floors below still bite (a row-set or harness
#     regression that stops driving outcomes shows up here) but they measure
#     witness's layout-sensitive reconstruction and are re-derived
#     2026-08-21 from the #990 branch (ubuntu-latest, rustc 1.96.1, witness
#     0.42.0, 56 rows: 21 dec / 139 cond / 62 proved / 3 full / 48 dead).
#     They may move again on an unrelated-code PR until witness#208 is fixed;
#     when they move, the manifest pins are what says whether anything real
#     was lost — 26->21 here was reconstruction noise over an unchanged
#     branch population, which is why this is a re-statement WITH evidence
#     and not a floor lowered to go green.
#
# ci-checks: mcdc scored decisions >= 21
# ci-checks: mcdc scored conditions >= 130
# ci-checks: mcdc scored conditions proved >= 56
# ci-checks: mcdc fully-proved decisions >= 3
# ci-checks: mcdc dead conditions <= 51
FLOOR_DECISIONS = 21
FLOOR_CONDITIONS = 130
FLOOR_PROVED = 56
FLOOR_FULL_MCDC_DECISIONS = 3
# DEAD is CEILINGED, not ignored. 51 scored conditions are never evaluated —
# 40 of them in `is_straight_line`, whose match arms cover RV32 opcodes the row
# set does not construct. (This is the one count that is IDENTICAL on both
# hosts, which is what you would expect of "never reached".) That is an honest residual, but an
# UNFLOORED residual is how a number rots: a change that stopped reaching the
# segment barriers would raise `dead`, lower nothing else, and pass. It is also
# a third potency surface — mutation (a) moved dead 50 -> 52.
CEILING_DEAD = 51

# ───────────────────────────────────────────────────────────────────────────
# RE-STATEMENT LEDGER (#1100 / RQ-61-MCDCFLOOR) — every movement of the
# report-side floors above, WITH the evidence that authorized it, in
# claims.yaml's waiver spirit: permission is PER-MOVEMENT, never standing.
#
# The floors are coupled to binary layout through witness's DWARF-based
# decision reconstruction (upstream witness#208): adding code ANYWHERE can
# move them on functions the change never touched. The #990 protocol, made
# enforceable here rather than folklore:
#
#   * a floor miss WITH a BRANCH_POPULATION mismatch is the REAL ALARM —
#     a condition was deleted from (or added to) a gated predicate. The
#     gate exits 1 and OFFERS NO re-statement: with the population moved,
#     the floor miss is (or may be) a real coverage loss.
#   * a floor miss WITHOUT a population mismatch is reconstruction drift —
#     the gate exits 2, attributes the movement per-function against
#     REPORT_SHAPE, and prints the ledger entry the re-statement must carry.
#   * a re-statement is an APPEND here in the SAME diff that moves a floor
#     constant. check_restatement_ledger() refuses the run when the newest
#     entry's floors do not equal the live constants, so a floor cannot
#     move without a ledger append — and the claims.yaml
#     SYNTH-MCDC-FLOOR-RESTATEMENT pins bind the constants' exact values,
#     so the movement is ALSO a visible claims.yaml diff checked by the
#     claim-check job on every PR, no wasm toolchain required. Movement and
#     evidence travel in the SAME diff.
#
# Entry fields (all load-bearing, all checked by check_restatement_ledger):
#   date                 YYYY-MM-DD of the evidence run
#   refs                 the PR/issue carrying the full evidence — non-empty
#   floors               ALL FIVE constants as of this entry (not just the
#                        one that moved — so the ledger alone reconstructs
#                        the constants' full history)
#   population_evidence  WHY nothing real was lost: the instrument-side
#                        branch-population comparison, in prose a later
#                        reader can check against the mcdc-evidence
#                        artifacts. Mandatory: a loosening with no stated
#                        population evidence is the exact anti-pattern
#                        #1100 exists to prevent.
#   drift                per-function decomposition of the report-side
#                        movement — REQUIRED whenever a floor moved DOWN
#                        (or the dead ceiling UP) vs the previous entry.
RESTATEMENTS = (
    {
        "date": "2026-08-14",
        "refs": "#912 / PR #978 (RQ-57-MCDC) — the original measured statement",
        "floors": {"decisions": 22, "conditions": 130, "proved": 57, "full": 4, "dead": 50},
        "population_evidence": (
            "initial statement, not a loosening: measured on ubuntu-latest / "
            "rustc 1.96.1 / witness 0.42.0, 56 rows; red-first mutations (a) "
            "condition-deletion and (b) row-drop in the CI job comment"
        ),
        "drift": "",
    },
    {
        "date": "2026-08-21",
        "refs": "#990 / PR #1016 (RQ-59-ZEROINIT); upstream witness#208",
        "floors": {"decisions": 21, "conditions": 130, "proved": 57, "full": 3, "dead": 50},
        "population_evidence": (
            "instrument-side manifests IDENTICAL main vs branch: 175 branches, "
            "per-function counts byte-for-byte equal, ZERO scored-source change "
            "— ~100 UNSCORED lines (the zero-init classifier) moved the report "
            "side 26 dec/6 full -> 21/3; opposite sign on macOS, same sources"
        ),
        "drift": (
            "validate_final_allocation 7->4 dec, validate_served_image 2->0, "
            "count_params closure 1->0, validate_reloc_resolutions 2->1 with "
            "its full credit gone, build_options full 1->0, sp_slot_load "
            "swapped for sp_slot_store, spanned GAINED 2"
        ),
    },
    {
        "date": "2026-08-28",
        "refs": "#1093 / PR #1096 (RQ-61-MVPANIC); filed #1100; upstream witness#208",
        "floors": {"decisions": 21, "conditions": 130, "proved": 56, "full": 3, "dead": 50},
        "population_evidence": (
            "this gate's own extraction, main b2abf951 vs branch a3b01739: "
            "175 -> 176 scored branches across 20 functions; exactly ONE "
            "population differs (compile_function_with_opts 9 -> 10, the "
            "intended #1093 guard, re-pinned); 19/19 equal-count functions "
            "carry byte-identical (kind, instr_index) branch signatures"
        ),
        "drift": (
            "proved 60->56 entirely on untouched functions: sp_slot_store -2 "
            "(its full_mcdc decision VANISHED from the report), "
            "validate_final_allocation_rv32 -4 (13->12 decision regrouping), "
            "build_options -1, validate_reloc_resolutions -1; offset by "
            "validate_served_image 0->4 scored cond, runtime_image +1, "
            "spanned +1"
        ),
    },
    {
        "date": "2026-09-16",
        "refs": "#1267 / PR #1295 (RQ-67-VFPREACH); upstream witness#208",
        "floors": {"decisions": 21, "conditions": 130, "proved": 56, "full": 3, "dead": 51},
        "population_evidence": (
            'THE CLEANEST POPULATION EVIDENCE THIS LEDGER HAS CARRIED, and the reason this is a RESTATEMENT and not a loosening. The gate\'s own line: "BRANCH_POPULATION exact-match on this run: 176 branches across 20 scored functions, every pin equal" -- every pin, not 19 of 20 (#1093) and not 175->176 (#990). The instrument side did not move at all. DEAD ROSE BECAUSE THE RECONSTRUCTION GOT BIGGER, NOT BECAUSE COVERAGE GOT WORSE: this run reconstructed 149 conditions against a pinned floor of 130 and PROVED 65 against a floor of 56 -- every floor beaten by a WIDER margin than the statement being restated -- and the one extra dead condition sits inside that larger reconstruction (compile_function_with_opts cond 4->8 of its pinned-equal 10, of which dead 3->4). CAUSE: RQ-67-VFPREACH changes synth-synthesis, a path dependency of synth-backend-riscv, so inlining moved under witness in EIGHT functions the branch never edits -- none of the lane\'s own ARM code is in the scored surface at all (it is static_data_addr / alloc_validator / wasm_op). witness#208 layout sensitivity, third occurrence, same shape as #990 and #1093.'
        ),
        "drift": (
            'is_ret dec 1 full 1 cond 2 prov 2 gap 0 dead 0 -> dec 2 full 2 cond 4 prov 4 gap 0 dead 0; validate_final_allocation_rv32 dec 12 full 6 cond 35 prov 23 gap 12 dead 0 -> dec 11 full 5 cond 45 prov 28 gap 17 dead 0; compile_function_with_opts dec 1 full 0 cond 4 prov 1 gap 0 dead 3 -> dec 3 full 0 cond 8 prov 2 gap 2 dead 4; resolve_owner dec 1 full 0 cond 2 prov 0 gap 2 dead 0 -> dec 1 full 0 cond 3 prov 2 gap 1 dead 0; runtime_image dec 1 full 0 cond 3 prov 2 gap 1 dead 0 -> dec 1 full 0 cond 2 prov 1 gap 1 dead 0; validate_reloc_resolutions dec 1 full 1 cond 3 prov 3 gap 0 dead 0 -> dec 2 full 0 cond 7 prov 3 gap 4 dead 0; validate_reloc_resolutions_spanned dec 2 full 0 cond 12 prov 7 gap 5 dead 0 -> dec 3 full 2 cond 10 prov 8 gap 2 dead 0; validate_served_image dec 2 full 1 cond 4 prov 2 gap 2 dead 0 -> dec 1 full 0 cond 3 prov 1 gap 2 dead 0'
        ),
    },
)

_FLOOR_KEYS = ("decisions", "conditions", "proved", "full", "dead")


def check_restatement_ledger() -> list[str]:
    """The ledger is load-bearing, so its consistency is CHECKED, not trusted.

    Returns human-readable problems; any problem refuses the whole run
    (exit 1) before anything is scored — a gate whose floors have
    inconsistent provenance must not certify anything.
    """
    problems: list[str] = []
    if not RESTATEMENTS:
        return ["RESTATEMENTS is empty — the floors have no provenance"]
    prev: dict | None = None
    for i, e in enumerate(RESTATEMENTS):
        who = f"RESTATEMENTS[{i}] ({e.get('date', '?')})"
        for field in ("date", "refs", "population_evidence"):
            if not field_text(e, field):
                problems.append(
                    f"{who}: empty {field!r} — evidence is mandatory; a floor "
                    f"movement without it is the #1100 anti-pattern"
                )
        floors = e.get("floors", {})
        if sorted(floors) != sorted(_FLOOR_KEYS):
            problems.append(f"{who}: floors must state ALL of {_FLOOR_KEYS}")
            continue
        if prev is not None:
            loosened = []
            for k in _FLOOR_KEYS:
                worse = floors[k] > prev[k] if k == "dead" else floors[k] < prev[k]
                if worse:
                    loosened.append(k)
            if loosened and not field_text(e, "drift"):
                problems.append(
                    f"{who}: loosens {loosened} but carries no per-function "
                    f"'drift' decomposition — a later reader cannot audit it"
                )
        prev = floors
    live = {
        "decisions": FLOOR_DECISIONS,
        "conditions": FLOOR_CONDITIONS,
        "proved": FLOOR_PROVED,
        "full": FLOOR_FULL_MCDC_DECISIONS,
        "dead": CEILING_DEAD,
    }
    last = RESTATEMENTS[-1].get("floors", {})
    if last != live:
        problems.append(
            f"live floors {live} != newest ledger entry {last} — a constant "
            f"moved without a RESTATEMENTS append (or the append forgot to "
            f"update the constants); "
            f"movement and evidence travel in the SAME diff"
        )
    return problems


# ───────────────────────────────────────────────────────────────────────────
# REPORT_SHAPE (#1100) — the ADVISORY per-function report-side baseline: the
# attribution surface for the drift classifier. NEVER itself a failure.
#
# (dec, full, cond, proved, gap, dead) per scored function. A function pinned
# in BRANCH_POPULATION but ABSENT here had NO reconstructed decision in the
# baseline run (witness#208: e.g. sp_slot_store's 2 branches are instrumented
# and pinned, yet the report groups them into no decision at all).
#
# Semantics, deliberately ASYMMETRIC with BRANCH_POPULATION:
#   * floors met + shape moved      -> compact advisory note (the audit trail
#     in the CI log; layout drift with headroom is witness#208 noise, not a
#     defect, and failing on it would red every unrelated-code PR)
#   * floor missed + population OK  -> this table names WHICH functions'
#     report-side counts moved while their instrument population did not, so
#     the re-statement is mechanical rather than archaeological
#   * re-pinned ONLY as part of a RESTATEMENTS append (the printed
#     RE-STATEMENT block includes the paste)
#
# Derived from main 465f23a2 (CI run 33573076825, mcdc-evidence artifact),
# ubuntu-latest / rustc 1.96.1 / witness 0.42.0 — totals 27 dec / 9 full /
# 132 cond / 56 proved / 26 gap / 50 dead.
REPORT_SHAPE = {
    "synth_backend_riscv::alloc_validator::is_ret": (1, 1, 2, 2, 0, 0),
    "synth_backend_riscv::alloc_validator::is_straight_line": (1, 0, 52, 12, 0, 40),
    "synth_backend_riscv::alloc_validator::validate_final_allocation_rv32": (12, 6, 35, 23, 12, 0),
    "synth_backend_riscv::backend::build_options": (1, 0, 5, 3, 0, 2),
    "synth_backend_riscv::backend::compile_function_with_opts": (1, 0, 4, 1, 0, 3),
    "synth_backend_riscv::backend::ensure_supported_target": (1, 0, 2, 0, 2, 0),
    "synth_core::static_data_addr::resolve_owner": (1, 0, 2, 0, 2, 0),
    "synth_core::static_data_addr::resolve_owner::_$u7b$$u7b$closure$u7d$$u7d$": (1, 0, 2, 0, 2, 0),
    "synth_core::static_data_addr::runtime_image": (1, 0, 3, 2, 1, 0),
    "synth_core::static_data_addr::validate_reloc_resolutions": (1, 1, 3, 3, 0, 0),
    "synth_core::static_data_addr::validate_reloc_resolutions_spanned": (2, 0, 12, 7, 5, 0),
    "synth_core::static_data_addr::validate_served_image": (2, 1, 4, 2, 2, 0),
    "synth_core::wasm_op::count_params_heuristic": (1, 0, 4, 1, 0, 3),
    "synth_core::wasm_op::count_params_heuristic::_$u7b$$u7b$closure$u7d$$u7d$": (1, 0, 2, 0, 0, 2),
}

# ───────────────────────────────────────────────────────────────────────────
# THE STABLE, DELETION-SENSITIVE SURFACE (witness#208 / #990): the
# instrument-side branch population per scored function, pinned EXACTLY.
#
# At opt-level 0 the branches witness instruments in a function are a
# deterministic image of that function's own source conditions — the #990 A/B
# measured them byte-for-byte identical across a build whose report-side
# decision counts moved 26->21. So THIS table is what notices a deleted (or
# added) condition in a gated predicate; the report-side floors above notice
# a run that stopped driving outcomes. EXACT, not a floor, in claims.yaml's
# value-must-EQUAL spirit: an added condition is also a diff someone must
# look at (it needs rows), and slack is where drift hides.
#
# Derived from the manifest (demangled `function_name` over SCORED_PREFIXES),
# rustc 1.96.1 / witness 0.42.0. On mismatch the gate prints a REPIN block;
# repin ONLY with the diff in hand — a count that moved without a source
# change to that function is witness#208 territory, not a repin.
BRANCH_POPULATION = {
    # NEW (RQ-89-MEMLAYER6, #1145): the per-memory layering rule — host
    # value / stack-pointer / constant accept-raw-refuse. Driven by the
    # npa_plan_gate rows. Value from the gate's own REPIN output (witness
    # 0.42.0 / rustc 1.96.1, instrument side), not hand-counted.
    "synth_core::npa_multi_memory::plan": 17,
    "synth_backend_riscv::alloc_validator::is_ret": 4,
    "synth_backend_riscv::alloc_validator::is_saved_by_pass": 1,
    "synth_backend_riscv::alloc_validator::is_straight_line": 52,
    "synth_backend_riscv::alloc_validator::sp_slot_load": 2,
    "synth_backend_riscv::alloc_validator::sp_slot_store": 2,
    # VCR-RA-003 (#1803): the validator's body moved into `_with_homes`; the
    # old name is a one-line wrapper (`_with_homes(instrs, &[])`) inlined away,
    # so it no longer appears. 47 + 2 -> 58 + 3: the home exemption, the
    # pairwise overlap check and its sort closure. Harness rows
    # `ra_validate_homes` drive the new conditions both ways.
    "synth_backend_riscv::alloc_validator::validate_final_allocation_rv32_with_homes": 58,
    "synth_backend_riscv::alloc_validator::validate_final_allocation_rv32_with_homes::_$u7b$$u7b$closure$u7d$$u7d$": 3,
    "synth_backend_riscv::backend::build_options": 8,
    # NEW (RQ-89-PAGESIZEAPI, #1339): the RV32 page-size refusal — `log2 ==
    # 16` accepts, otherwise refuse with a message chosen by `log2 == 0`.
    # Written as two single-condition `if`s, not a `match` on the integer:
    # the first draft's match lowered to a jump table that this instrument
    # scored as 18 branches / 18 conditions, 17 of them DEAD (no row can
    # reach table slots 1..15 meaningfully). Driven by the
    # rv_page_size_gate rows (16 compiles; 0 and 5 refuse). Value from the
    # gate's own REPIN output (witness 0.42.0 / rustc 1.96.1), not
    # hand-counted.
    "synth_backend_riscv::backend::check_page_log2": 2,
    # 13 -> 14 (#1856): the opt-in `SYNTH_OUTLINE_TRAPS` pass adds ONE
    # branch (`if crate::trap_layout::enabled()`). Value from the gate's own
    # REPIN output on PR #1857's run (witness 0.42.0 / rustc 1.96.1), not
    # hand-counted; it was the ONLY population that moved.
    # 11 -> 13 (RQ-91-RV32ISA, #1744): the extension-profile refusal adds
    # TWO branches — `target_profile(&config.target)?` (the `?`) and
    # `if let Some((ext, op)) = profile.first_violation(&selection.ops)`.
    # Value from the gate's own REPIN output on #1792's run (witness
    # 0.42.0 / rustc 1.96.1), not hand-counted; it was the ONLY population
    # that moved. No floor or ceiling moves: that run's report side was
    # 28 dec / 5 full / 146 cond / 61 proved / 50 dead against 21/3/130/56/51.
    # 10 -> 11 (RQ-89-PAGESIZEAPI, #1339): the `check_page_log2(0,
    # config.memory0_page_log2)?` call at the top of the function — the `?`
    # is the ONE added branch, taken by the rv_page_size_gate 0/5 rows.
    # 9 -> 10 (RQ-61-MVPANIC, #1093): the parameter-taking-block-type decline
    # (`find_param_block_type` over the ordinal blocktype-arity side-table —
    # the aarch64 VCR-A64-CF-001 refusal ported) added ONE condition at the
    # top of the function. Driven both ways by the rv_param_block_gate rows
    # (params=0 compiles, params=1/2 decline). Value taken from the gate's
    # own REPIN output on the #1096 evidence, not hand-counted.
    "synth_backend_riscv::backend::compile_function_with_opts": 14,
    # v0.92 wrong-code batch 2 (#1780, RV32 wide locals): the new
    # `declared_wide_locals` builds the declared-width table with one
    # closure carrying one branch. A source change, so a repin; the value
    # is the gate's own REPIN output on #1780's run, not hand-counted.
    "synth_backend_riscv::backend::declared_wide_locals::_$u7b$$u7b$closure$u7d$$u7d$": 1,
    "synth_backend_riscv::backend::effective_num_params": 1,
    "synth_backend_riscv::backend::ensure_supported_target": 4,
    # NEW (VCR-MEM-004 on RV32, Refs #901): `--proven-safe` guard elision.
    # The function's one decision is `matches!(opts.bounds,
    # RvBoundsMode::Software { .. })` — marks are consulted only under
    # software bounds. 2 branches, value from the gate's own REPIN output on
    # #1851's run 48833722033 (witness 0.42.0 / rustc 1.96.1), not
    # hand-counted; it was the ONLY population that moved. No floor or
    # ceiling moves: that run's report side was 40 dec / 8 full / 160 cond /
    # 66 proved / 50 dead against 21/3/130/56/51.
    "synth_backend_riscv::backend::guard_elision_marks": 2,
    "synth_core::static_data_addr::resolve_owner": 4,
    "synth_core::static_data_addr::resolve_owner::_$u7b$$u7b$closure$u7d$$u7d$": 2,
    "synth_core::static_data_addr::runtime_image": 3,
    "synth_core::static_data_addr::validate_reloc_resolutions": 8,
    # 13 -> 16 (#1563): the span became the reloc's PROVEN access width —
    # `match r.access_width { Some(w) => .., None => .. }` and the exact-width
    # implicit-zero arm `None if exact && j > 0` added three branches. Driven
    # by the static_data_addr width_1563_* unit tests and the
    # vcr_ver_003_addr_777 #1563 CLI rows. Value taken from the gate's own
    # REPIN output (witness 0.42.0 / rustc 1.96.1, the pinned pair), on which
    # this was the ONLY population that moved; the same local run of origin/main
    # matched every pin exactly.
    "synth_core::static_data_addr::validate_reloc_resolutions_spanned": 16,
    "synth_core::static_data_addr::validate_served_image": 5,
    "synth_core::static_data_addr::validate_served_image::_$u7b$$u7b$closure$u7d$$u7d$": 1,
    "synth_core::wasm_op::count_params_heuristic": 5,
    "synth_core::wasm_op::count_params_heuristic::_$u7b$$u7b$closure$u7d$$u7d$": 2,
}


def demangle(sym: str) -> str:
    """Rust legacy (`_ZN…E`) symbol -> `crate::module::fn`.

    Only the path components are needed; the trailing `17h<hash>` disambiguator
    and any generic arguments are dropped. Falls back to the raw symbol so an
    unrecognised mangling is visible rather than silently dropped.
    """
    m = re.match(r"^_ZN(.*)E$", sym)
    if not m:
        return sym
    body, parts, i = m.group(1), [], 0
    while i < len(body):
        j = i
        while j < len(body) and body[j].isdigit():
            j += 1
        if j == i:
            break
        n = int(body[i:j])
        seg = body[j : j + n]
        i = j + n
        if re.fullmatch(r"h[0-9a-f]{16}", seg):
            continue
        parts.append(seg)
    return "::".join(parts) if parts else sym


def load(run_dir: Path):
    manifest = json.loads((run_dir / "instrumented.wasm.witness.json").read_text())
    report = json.loads((run_dir / "report.json").read_text())
    return manifest, report


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("run_dir", type=Path)
    ap.add_argument("--report-only", action="store_true")
    args = ap.parse_args()

    ledger_problems = check_restatement_ledger()
    if ledger_problems:
        print("FAIL[restatement-ledger] — the floors' provenance is inconsistent;")
        print("refusing to score anything against constants with a broken ledger:")
        for p in ledger_problems:
            print(f"  {p}")
        return 1

    manifest, report = load(args.run_dir)
    if report.get("schema") != "https://pulseengine.eu/witness-mcdc/v3":
        print(f"note: unexpected report schema {report.get('schema')!r}", file=sys.stderr)

    branch_fn = {b["id"]: demangle(b.get("function_name", "")) for b in manifest["branches"]}

    # The stable surface first (witness#208 / #990): the instrument-side
    # branch population per scored function, compared EXACTLY against
    # BRANCH_POPULATION. This is the deletion-sensitive check; the
    # report-side floors below measure witness's layout-sensitive decision
    # reconstruction on top of it.
    pop: dict[str, int] = {}
    for fn in branch_fn.values():
        if fn.startswith(SCORED_PREFIXES):
            pop[fn] = pop.get(fn, 0) + 1
    pop_fails = []
    for fn in sorted(set(BRANCH_POPULATION) | set(pop)):
        want, got = BRANCH_POPULATION.get(fn), pop.get(fn, 0)
        if want is None:
            pop_fails.append(f"UNPINNED scored function in manifest: {fn} ({got} branches)")
        elif got != want:
            pop_fails.append(f"branch population moved: {fn} = {got} (pinned {want})")
    if pop_fails:
        print("BRANCH POPULATION (instrument-side, the stable surface) — MISMATCH:")
        for f in pop_fails:
            print(f"  {f}")
        print("\nREPIN block (paste over BRANCH_POPULATION ONLY if the diff shows a")
        print("source change to these functions — an unmoved source means")
        print("witness#208, not a repin):")
        for fn in sorted(pop):
            print(f'    "{fn}": {pop[fn]},')
        print()

    # A decision belongs to a function when its conditions' branches do. A
    # decision straddling two functions (inlining) is attributed to the one
    # owning the most conditions, and flagged.
    per_fn: dict[str, dict] = {}
    scored_decisions = []
    for dec in report["decisions"]:
        owners: dict[str, int] = {}
        for c in dec["conditions"]:
            owners[branch_fn.get(c["branch_id"], "?")] = (
                owners.get(branch_fn.get(c["branch_id"], "?"), 0) + 1
            )
        owner = max(owners, key=lambda k: owners[k])
        if not owner.startswith(SCORED_PREFIXES):
            continue
        scored_decisions.append((owner, dec, len(owners) > 1))
        st = per_fn.setdefault(
            owner, {"decisions": 0, "full": 0, "proved": 0, "gap": 0, "dead": 0}
        )
        st["decisions"] += 1
        statuses = [c["status"] for c in dec["conditions"]]
        for s in statuses:
            st[s if s in ("proved", "gap", "dead") else "gap"] += 1
        if statuses and all(s == "proved" for s in statuses):
            st["full"] += 1

    tot = {k: sum(v[k] for v in per_fn.values()) for k in ("decisions", "full", "proved", "gap", "dead")}
    conditions = tot["proved"] + tot["gap"] + tot["dead"]

    print("MC/DC over synth's own decision logic (RQ-57-MCDC, #912)")
    print(f"  witness {report.get('witness_version')}  schema {report.get('schema')}")
    print(f"  attribution_source: {manifest.get('attribution_source')} "
          f"(function names; file:line is unreliable — witness#179)")
    print()
    print(f"{'function':<62}{'dec':>5}{'full':>6}{'cond':>6}{'prov':>6}{'gap':>5}{'dead':>6}")
    print("-" * 96)
    for fn in sorted(per_fn):
        v = per_fn[fn]
        c = v["proved"] + v["gap"] + v["dead"]
        short = fn if len(fn) <= 60 else "…" + fn[-59:]
        print(f"{short:<62}{v['decisions']:>5}{v['full']:>6}{c:>6}{v['proved']:>6}{v['gap']:>5}{v['dead']:>6}")
    print("-" * 96)
    print(f"{'TOTAL':<62}{tot['decisions']:>5}{tot['full']:>6}{conditions:>6}"
          f"{tot['proved']:>6}{tot['gap']:>5}{tot['dead']:>6}")
    print()

    # The gap rows themselves — the point of the exercise. A percentage without
    # these is the thing #912 spent six releases mistaking for a result.
    print("GAP ROWS (condition proved by no unique-cause / masking pair):")
    n_gap = 0
    for owner, dec, straddles in scored_decisions:
        gaps = [c for c in dec["conditions"] if c["status"] == "gap"]
        if not gaps:
            continue
        n_gap += len(gaps)
        flag = "  [inlined across functions]" if straddles else ""
        print(f"  {owner}  (decision #{dec['id']}, reported at "
              f"{dec['source_file']}:{dec['source_line']}){flag}")
        for c in gaps:
            gc = c.get("gap_closure") or {}
            print(f"      c{c['index']}: need a row {gc.get('evaluated')} "
                  f"with outcome != {gc.get('outcome_must_differ_from')} "
                  f"(pair with row {gc.get('paired_with_row')})")
    if n_gap == 0:
        print("  (none)")
    print()

    floor_fails = []
    if tot["decisions"] < FLOOR_DECISIONS:
        floor_fails.append(f"scored decisions {tot['decisions']} < floor {FLOOR_DECISIONS}")
    if conditions < FLOOR_CONDITIONS:
        floor_fails.append(f"scored conditions {conditions} < floor {FLOOR_CONDITIONS}")
    if tot["proved"] < FLOOR_PROVED:
        floor_fails.append(f"proved conditions {tot['proved']} < floor {FLOOR_PROVED}")
    if tot["full"] < FLOOR_FULL_MCDC_DECISIONS:
        floor_fails.append(
            f"fully-proved decisions {tot['full']} < floor {FLOOR_FULL_MCDC_DECISIONS}"
        )
    if tot["dead"] > CEILING_DEAD:
        floor_fails.append(f"dead conditions {tot['dead']} > ceiling {CEILING_DEAD}")

    # Per-function report-shape delta vs the pinned advisory baseline — the
    # attribution surface for the drift classifier (#1100). ZERO means "no
    # decision reconstructed in this function".
    def _shape_of(fn: str) -> tuple[int, int, int, int, int, int]:
        v = per_fn.get(fn)
        if not v:
            return (0, 0, 0, 0, 0, 0)
        c = v["proved"] + v["gap"] + v["dead"]
        return (v["decisions"], v["full"], c, v["proved"], v["gap"], v["dead"])

    def _fmt_shape(t) -> str:
        return f"dec {t[0]} full {t[1]} cond {t[2]} prov {t[3]} gap {t[4]} dead {t[5]}"

    shape_delta = []
    for fn in sorted(set(REPORT_SHAPE) | set(per_fn)):
        want = REPORT_SHAPE.get(fn, (0, 0, 0, 0, 0, 0))
        got = _shape_of(fn)
        if got != want:
            shape_delta.append((fn, want, got))

    would = "(report-only) would " if args.report_only else ""
    verdict = 0

    if pop_fails:
        # MODE 1 — THE REAL ALARM. A condition was deleted from (or added to)
        # a gated predicate: the instrument-side population moved. This is
        # the case a ratio cannot see, and NO re-statement applies to it.
        verdict = 1
        print(f"{would}FAIL[branch-population] — THE REAL ALARM: the instrument-side branch")
        print("population moved. A condition was deleted from (or added to) a gated")
        print("predicate — the case a ratio cannot see:")
        for f in pop_fails:
            print(f"  FAIL: {f}")
        for f in floor_fails:
            print(f"  FAIL (secondary, may be a consequence): {f}")
        print()
        print("Do NOT re-state any floor on this evidence: with the population moved,")
        print("a floor miss is (or may be) a REAL coverage loss. Resolve the branch")
        print("population first — the REPIN block above applies only when the diff")
        print("shows a source change to those functions.")
    elif floor_fails:
        # MODE 2 — RECONSTRUCTION DRIFT (witness#208, the #990/#1093/#1100
        # class): a report-side floor missed while every scored function's
        # instrument-side branch population matched its pin EXACTLY. Nothing
        # was deleted; witness's layout-sensitive decision reconstruction
        # moved under the binary. Still red (exit 2, distinct from the real
        # alarm's exit 1) — but the output makes the re-statement mechanical
        # and auditable instead of archaeological.
        verdict = 2
        print(f"{would}FAIL[reconstruction-drift] — a report-side floor missed while the")
        print("instrument-side branch population matched EVERY pin exactly")
        print("(witness#208; the #990/#1100 class — NOT a deleted condition):")
        for f in floor_fails:
            print(f"  FAIL: {f}")
        print()
        if shape_delta:
            print("Functions whose REPORT-side counts moved while their INSTRUMENT")
            print("population did not (vs REPORT_SHAPE, the pinned baseline):")
            for fn, want, got in shape_delta:
                pop_note = BRANCH_POPULATION.get(fn)
                suffix = f"  [instrument population pinned-equal: {pop_note}]" if pop_note else ""
                print(f"  {fn}:")
                print(f"      {_fmt_shape(want)} -> {_fmt_shape(got)}{suffix}")
        else:
            print("REPORT_SHAPE shows no per-function movement vs its baseline — the")
            print("baseline itself is stale relative to the floors; re-derive both")
            print("from the last green run's mcdc-evidence artifact.")
        print()
        print("RE-STATEMENT block — the auditable path (#1100). Paste ONLY if this")
        print("PR's diff contains no scored-source change explaining the loss (an")
        print("explained loss is a real regression, not drift — witness#208, not a")
        print("licence). Update FLOOR_*/CEILING_DEAD, REPORT_SHAPE and the")
        print("claims.yaml SYNTH-MCDC-FLOOR-RESTATEMENT pins in the SAME diff;")
        print("missed floors are prefilled at this run's MEASURED value (zero")
        print("slack), unmissed floors are left standing:")
        restate = {
            "decisions": min(FLOOR_DECISIONS, tot["decisions"]),
            "conditions": min(FLOOR_CONDITIONS, conditions),
            "proved": min(FLOOR_PROVED, tot["proved"]),
            "full": min(FLOOR_FULL_MCDC_DECISIONS, tot["full"]),
            "dead": max(CEILING_DEAD, tot["dead"]),
        }
        drift_txt = "; ".join(
            f"{fn.rsplit('::', 1)[-1] or fn} {_fmt_shape(want)} -> {_fmt_shape(got)}"
            for fn, want, got in shape_delta
        )
        n_branches = sum(pop.values())
        print("    {")
        print('        "date": "<YYYY-MM-DD of this run>",')
        print('        "refs": "<the PR carrying this evidence> / #1100; upstream witness#208",')
        print(f'        "floors": {restate!r},')
        print(f'        "population_evidence": "BRANCH_POPULATION exact-match on this run: '
              f'{n_branches} branches across {len(pop)} scored functions, every pin equal",')
        print(f'        "drift": "{drift_txt}",')
        print("    },")
        print("  updated REPORT_SHAPE entries:")
        for fn in sorted(set(REPORT_SHAPE) | set(per_fn)):
            got = _shape_of(fn)
            if got != (0, 0, 0, 0, 0, 0):
                print(f'    "{fn}": {got},')
    elif shape_delta:
        # Floors met, populations pinned-equal, but the reconstruction's
        # per-function shape moved — witness#208 noise absorbed by headroom.
        # ADVISORY, deliberately: failing on it would red every
        # unrelated-code PR. This note is the audit trail in the CI log.
        print(f"note: report-shape drift vs pinned baseline in {len(shape_delta)} function(s)")
        print("      (ADVISORY — floors met, branch populations pinned-equal;")
        print("      witness#208 layout noise, logged for the audit trail):")
        for fn, want, got in shape_delta:
            print(f"  {fn}: {_fmt_shape(want)} -> {_fmt_shape(got)}")
        print()

    if verdict and not args.report_only:
        return verdict
    print("PASS: all MC/DC floors met")
    return 0


if __name__ == "__main__":
    sys.exit(main())
