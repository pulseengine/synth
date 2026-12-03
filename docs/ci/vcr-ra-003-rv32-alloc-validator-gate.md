# ci.yml notes: job `vcr-ra-003-rv32-alloc-validator-gate`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-RA-003 for RISC-V (#815, epic #242): the RV32 analogue of the ARM
register-allocation validator. A PARALLEL re-implementation
(synth_backend_riscv::alloc_validator::validate_final_allocation_rv32) keyed
on the RV32 calling convention — NOT a reuse of the ARM-coupled
validate_final_allocation. It runs UNCONDITIONALLY on every RV32 compile in
the default `--features riscv` build (wired in backend.rs
compile_function_with_opts, on the selector's `selection.ops`) and
hard-errors on a violation of the two STRAIGHT-LINE invariants #815 names:
  (1) CALLEE-SAVED PRESERVATION — a body write of an s-register the pass
      saves (s1, s2..s10, mirroring `preserve_callee_saved`; the reserved
      s0/fp + s11/linmem-base excluded) must be saved by the prologue
      `sw s_k, off(sp)` + restored by every epilogue `lw s_k, off(sp)` ->
      CalleeSavedNotSaved / CalleeSavedNotRestored.
  (2) SPILL-SLOT NON-ALIASING — a frame slot `off(sp)` overwritten by a
      second `sw` while its value is still reloaded downstream, per
      straight-line segment (an `addi sp` frame adjust resets the map) ->
      SpillSlotAliased.
A `Call` (the ARM phase-2 across-call/across-join frontier, no RV CFG yet)
is a NON-FATAL NotAttempted (decline > guess). This job pins the gate:
  (a) RED-FIRST non-vacuity: the ra003rv_red_* unit tests synthetically
      revert a known-fixed clobber (drop the prologue save -> CalleeSavedNotSaved;
      drop the epilogue restore -> CalleeSavedNotRestored; alias two live
      values on one slot -> SpillSlotAliased) and assert the validator
      CATCHES it. The ra003rv_green_* tests assert it is SILENT on correct
      code + a Call -> NotAttempted.
  (b) SILENT-ON-REAL-CODEGEN: the frozen RV32 oracle compiles the RV32
      fixtures THROUGH the unconditional validator; if it false-positived on
      a real function that fixture would fail to compile, so 10/10 green
      (control_step 0x00210A55 byte-identical) is the "Consistent on every
      real RV32 function" proof — PLUS a dedicated repro sweeping 9 fixtures
      × {relocatable, default} = 18 pairs asserting ZERO false positives.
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
