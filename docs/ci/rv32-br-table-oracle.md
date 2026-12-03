# ci.yml notes: job `rv32-br-table-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#882: RV32 lowers `br_table` as a compare-and-branch chain (entry 0 vs
x0, li+beq per further entry, jal to default) — the last op standing
between gale's wdg-thin driver and a complete RV32 lowering. The
differential EXECUTES gale's exact shape (targets [0,1,0] default 1) plus
3-distinct-target and default-distinct dispatches under unicorn
(UC_ARCH_RISCV) vs wasmtime, with indices covering EVERY table entry AND
out-of-range/unsigned-edge (0x80000000, 0xFFFFFFFF must land on default —
a wrong default or a signed chain compare is loud). A missing export
(the pre-fix decline) fails the vacuity guard, so this can never pass
vacuously. Isolated job: emulation deps pip-installed here ONLY.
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
