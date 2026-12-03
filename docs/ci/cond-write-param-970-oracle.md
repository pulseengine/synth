# ci.yml notes: job `cond-write-param-970-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#970 (RQ-57-CONDPARAM): a parameter written on ONE arm of an `if` was
demoted to a non-param local by the read-first `count_params` heuristic,
and — its first access being a WRITE — missed the #457 zero-init too, so
the arm that does NOT write it read an UNINITIALISED frame slot. Both
harnesses POISON every stack word below the entry SP (0xDEADBEEF) and
every unused argument register (0xFEEDFACE, a DISTINCT word), so the
failure is legible as a leak of previous-frame bytes rather than as a
plausible zero, and the two mechanisms cannot be confused.

Measured RED on cb80e60c: 22/38 on EACH backend, 12 memory-poison leaks
each. GREEN after the fix: 38/38, 0 leaks. The two oracles are
INDEPENDENT evidence — reverting only the ARM bound reds ARM and leaves
RV32 green, and vice versa (negative control run both ways).

The aarch64 instance of the same defect is covered by the #851
param-homing oracle in the aarch64 job; all three backends now share one
`synth_core::referenced_locals`.
```

<a id="note-2"></a>
## Note 2

```text
PARAMI64 (#1714, v0.91): a narrow param AFTER a wide (or VFP-homed)
param was written / read at an index-derived register instead of its
ABI home. ARM: the direct selector's narrow `local.set`/`local.tee`
wrote `index_to_reg(k)` (R1 for the i32 of `(i64 i32)`, whose home is
R2: the issue's countdown never ended), and the home walk stopped at
`min(4)` (a VFP-skipped `(f32 x4, i32)` param 4 lived in R0, and in a
call body its frame slot was read but never stored). RV32: param k was
`a(k)` (the i32 of `(i64 i32)` read from a1, the i64's high word) and a
stack-passed param in a call body read an unstored slot. EXECUTED vs
wasmtime on cortex-m4 / m7dp / r5, relocatable and image, and RV32,
with all-i32 CONTROLS; every leg's compiled set pinned exactly (RV32
must REFUSE every export touching a wide or stack-passed param).
Unfixed (main 332a22db): 961 failures.
```

<a id="note-3"></a>
## Note 3

```text
#910: close the job with what it EXECUTED. All three oracles must
report, so deleting or skipping any leaves the ledger short and reds
the job.
```
