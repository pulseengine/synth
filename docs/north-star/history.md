# North Star — history and measurements

Moved from `CLAUDE.md` (which keeps the binding rules in one paragraph each).
This page is the record of HOW those rules were earned. Every figure on it is a
dated measurement at the release named beside it, not a live value: the live
values are printed by `python3 scripts/claim_check.py claims.yaml --metric`
on every CI run, and a second copy of a measured number is how it goes stale.

The goal, unchanged: **replace synth's patch-accreting code generator with
foundationally-verified, allocator-robust infrastructure — correctness from
construction, not an ever-growing pile of locally-correct patches.**

## The v0.60 extension — two invariants

**EXTENSION (v0.60, researched 2026-08-25 — the goal was right and too narrow).**
Two invariants, both earned rather than asserted:

1. **Derive what you check against from the artifact you ship.** No
   hand-written mirror of a shipped thing. This was invented locally three
   times before anyone named it — the generated Rocq model (#667), real-encoder
   WCET pricing (#936), the family-aware ratchets (RQ-58-METRIC) — and the
   external literature says the same failure recurs everywhere it is violated.
   Crocus (ASPLOS 2024) verified ISLE lowering rules against HAND-WRITTEN
   instruction specs; Arrival (OOPSLA2 2025) then found an `sdiv`
   miscompilation Crocus had **erroneously verified**, because the hand spec was
   wrong — and fixed the class by deriving 93 % of specs from Arm's
   authoritative machine-readable ISA. synth's own #1021 is the same shape one
   tier down: `rule_i32_popcnt` was genuinely proved, but `ArmSemantics`
   executes `POPCNT` atomically (`set_reg s rd (I32.popcnt v)`), so the R11
   clobber in its ENCODER EXPANSION was unrepresentable in the model. An atomic
   model of a multi-instruction expansion is not a missing feature; it is a
   silent claim that the expansion is scratch-free.

2. **Reach is part of correctness.** A proof about input we refuse is worth
   nothing, and a verified compiler that refuses most real input is verified
   about almost nothing. The live acceptance figures are the LADDER in
   `docs/status/ACCEPTANCE_LADDER.md` — per backend, per invocation rung, over
   a named real-world corpus, with its measurement date and commit — and they
   are cited from there, never copied here (#1286: the single rates this
   paragraph used to quote were the v0.59 #1017 census of a DIFFERENT,
   805-module corpus, marked superseded by RQ-64-SCOPEGAP, and a second copy
   of a measured number is how it goes stale). The research conclusion does not
   depend on those rates: the largest blockers were WELL-TRODDEN ELSEWHERE and
   closable WITHOUT spending the trust story — AArch64 import dispatch is the
   Wasker/wasm2c undefined-symbol pattern, which IS synth's own ARM
   `--relocatable` design ported; multi-memory became a **Wasm 3.0 standard on
   2025-09-17**, so declining it is no longer "we only do standardized wasm".

The list of what the research says NOT to do stays in `CLAUDE.md`, in place.

**Strategic note:** no safety-certified wasm runtime exists. synth's structural
advantage is having NO RUNTIME TO CERTIFY — the CompCert-shaped story that
DO-333 (the DO-178C formal-methods supplement) already tells authorities how to
consume.

## The v0.58 correction — subtraction

**CORRECTION (v0.58, measured — the goal is right, the strategy was not).**
A rule is NOT done when it is proven. It is done when the hand-written arm it
replaces is **DELETED**. Measured v0.42.0 → v0.57.0: `instruction_selector.rs`
grew **24,909 → 29,616** lines (churn **5,515 added / 808 deleted**, 6.8:1)
while VCR-SEL-001's verified rules went **40 → 50 and then sat flat for twelve
releases** (RQ-58-METRIC re-derived this: the manifest reached 50 at
**v0.45.0**, not v0.50 — 40 at v0.42/v0.43, 41 at v0.44, 50 ever since, so the
stall is nearly twice as long as first reported);
the workspace grew 130,658 → 174,578 lines. We were building the
verified path ALONGSIDE the unverified one, and the unverified one was winning
on volume — because "replace" was never measured, only asserted.

The compounding cost: each release added a proof, a checker for the proof, a
doc claim about the checker and a ledger pin for the doc — all hand-maintained
(57 files say "mirror", 11 "hand-maintained", exactly **1** "single source of
truth"). v0.57 then found **5 of its 10** defects were in checkers, and three
doc claims had rotted behind a green gate. Verification machinery became its
own defect surface because nothing was ever retired.

So the metric is now **subtraction**, CI-pinned so it can go the wrong way
(RQ-58-METRIC): selector line count and wildcard count are CEILINGS that must
fall; the rule count is a FLOOR that must rise. Adding a hand-written lowering
without deleting one must turn the gate red.
The ratchet that enforces this, the waiver rule and the pin-debt ratchet are in
[ratchets.md](ratchets.md).

## Why not "clean up the codebase"

This is NOT "clean up the codebase" — refactoring the hand-written selector
without a per-step execution oracle is how you inject the miscompiles this
project exists to prevent. Every subtraction is gated on byte-identity or an
execution differential; a deletion that moves emitted bytes without an oracle
proving the new bytes correct is REFUSED, not explained. The recurring greedy fixes
(reciprocal-mult cost-gate, register-exhaustion hard-fail, the "selector missed
an op" class #223/#226/#232) are symptoms of two single-pass hand-written
components: the instruction selector and the register allocator. Filed as the
phased, parallelizable **VCR-\*** rivet program (epic #242,
`artifacts/verified-codegen-roadmap.yaml`), built incrementally — behavior
frozen and oracle-gated every step. The tracks:

- [Track A — core](track-a-core.md): the allocator and the verified selector DSL.
- [Track B — semantics](track-b-semantics.md): the Sail-generated ISA model and the WasmCert source semantics.
- [Track C — validation](track-c-validation.md): differential oracles, the static-data validator and gate `VCR-VER-001`.
- [Track D — schedulability](track-d-schedulability.md): the sound WCET bound.

## Shipped default-on levers

Shipped default-on levers (v0.13–v0.30, each evidence-gated with a CI-pinned
opt-out): cmp→select fusion (ARM+RV32), i32 local promotion, immediate-shift
folds (ARM+RV32), base-CSE, const-CSE (gale-confirmed gust_mix 90→86 B),
dead-frame-elim, uxth-fold. The gale #209 numbers that motivated Track A
(flat_flight 315 cyc vs 99 native, 61 % redundant consts, 17 spills) are
historical — flat_flight sits at its Belady optimum (frame traffic 0) since
v0.24.0. See the README "Roadmap — North Star" section for the full table.
