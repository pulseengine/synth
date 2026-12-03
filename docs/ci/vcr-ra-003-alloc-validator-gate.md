# ci.yml notes: job `vcr-ra-003-alloc-validator-gate`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-RA-003 (#242): the UNCONDITIONAL register-allocation validator
(synth_synthesis::liveness::validate_final_allocation) runs on every ARM
compile in the default build and hard-errors on a violation of FOUR
invariants: (1) callee-saved preservation (#490), (2) spill-slot
non-aliasing (#331), and — PHASE 2 (#49), whole-function past straight-line
— (3) caller-saved preservation across a call and (4) value availability
across a control-flow join. This job pins the gate's halves as an explicit,
self-describing red so a regression is visible on its own name:
  (1) RED-FIRST non-vacuity: the ra003_red_* unit tests synthetically
      revert / construct a known clobber and assert the validator CATCHES
      it (revert #490 prologue -> CalleeSavedNotSaved; drop epilogue restore
      -> CalleeSavedNotRestored; alias two live values on one slot ->
      SpillSlotAliased; a caller-saved value live across a bl ->
      CallerSavedLiveAcrossCall; a value in R4 on one join path but not the
      other -> JoinValueNotAvailable; a BrTable -> NotAttempted loud
      decline). The ra003_green_* tests assert it is SILENT on correct code.
  (2) SILENT-ON-REAL-CODEGEN: the frozen suite compiles the whole ARM
      fixture set THROUGH the unconditional validator; if it false-positived
      on any real function that fixture would fail to compile, so 10/10 green
      (control_step 0x00210A55, flight_algo 0x07FDF307 byte-identical) is the
      validator's "Consistent on every real function" proof.
  (3) PHASE-2 SILENT + FIRES ON REAL BRANCHY CODEGEN: the phase-2 repro
      compiles branchy / memory-touching / call-bearing fixtures (real CF
      joins the availability check reasons about) and asserts ZERO false
      positives — the guard against the R11-linmem-base regression this lane
      found (a join reading the reserved base register, defined nowhere in
      the stream, must be seeded available not flagged).
RQ-72-CIPOOL (#1062 increment 3): moved off the GitHub-hosted quota.
This job is PURE cargo — actions/checkout, dtolnay/rust-toolchain,
actions/cache and nothing else — which is the same shape as `Clippy`,
a REQUIRED context that has run on this pool since increment 2. It is
NOT required, so the worst case of a pool problem here is a red to
revert, never a deadlocked merge.
```

<a id="note-2"></a>
## Note 2

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
