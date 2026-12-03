# ci.yml notes: job `control-step-584-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #209, #584): EXECUTE the control_step silicon fixture
(4x unsigned constant div_u — the reciprocal-multiply cost-gate repro)
compiled via the SHIPPED direct path (--relocatable) under unicorn
(UC_ARCH_ARM / Thumb) and diff control_step_decide's result vs wasmtime
(anchor 0x00210A55, 13 vectors). Previously a dev-only script: its `synth
disasm` text parse drifted into a KeyError on current main (#584, same
class as #570/#489) — symbols now come from the ELF symtab, and CI-gating
it here (flight-seam-570-oracle pattern) so harness drift reddens instead
of rotting. The r12_spill_496 oracle covers control_step on the DEFAULT
optimized path; this covers the --relocatable direct path. Isolated job:
emulation deps pip-installed here ONLY.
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
