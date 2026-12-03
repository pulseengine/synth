# ci.yml notes: job `rv32-shift-fold-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #472): EXECUTE the RV32 immediate-shift-fold lever
under unicorn (UC_ARCH_RISCV) in BOTH flag states and diff vs wasmtime. The
lever ships flag-off (SYNTH_RV_SHIFT_FOLD) awaiting the on-silicon flip, so
nothing else exercises the flag-on path; this continuously validates it
(slli/srli/srai folds incl. the &31 mask on >=32 and negative amounts, and
the variable-shift non-fold) against regression — the RV32 analogue of the
cmp-select oracle above. Isolated job: emulation deps pip-installed here ONLY.
RQ-73-CIPOOL (#1062 increment 4): moved off ubuntu-latest. This job
needs python + pip only, and its `pip install` now carries the PEP
668 fallback, so it runs where `no_new_privs` forbids apt but pip
is fine. NOT a required context — retargeting one of those leaves a
NAME that never runs and deadlocks every merge, with no red to
revert.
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
