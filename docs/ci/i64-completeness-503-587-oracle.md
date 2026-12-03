# ci.yml notes: job `i64-completeness-503-587-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #503-i64, #587): EXECUTE the two previously
loud-skipped direct-selector i64 classes under unicorn and diff vs
wasmtime, on BOTH paths (--relocatable = falcon's, and the default):
 * #503-i64 — 64-bit params AAPCS-passed on the STACK (past R3 /
   even-align-spilled), incl. the narrow-after-wide shape that was
   silently MIScompiled (p3 of `(i64 i32 i32 i32)` read from R3 = p2),
   a write-back shape, and a has-call shape. Falcon func_58/func_163.
 * #587 — an i64-dense function whose ~16 concurrent pair spills
   exhausted the fixed 8-slot pool; the pool-grow recovery retry (last
   resort, after the #474 promotion-off fallback) sizes the pool from
   the operand-stack-depth bound. Falcon func_60/func_73.
Isolated job: emulation deps pip-installed here ONLY.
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
