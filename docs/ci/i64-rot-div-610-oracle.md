# ci.yml notes: job `i64-rot-div-610-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #610): EXECUTE the i64 rotl/rotr/div_u/rem_u (+
div_s/rem_s) encoder expansions under unicorn and diff vs wasmtime.
Pre-#610 these compiled without error and returned 0 for EVERY input:
the rot expansions restored saved scratch OVER the result (`POP {R4}`
with rd_lo == R4) and the div/rem expansions ignored their register
operands outright (hardcoded R0:R1/R2:R3). Now wrapped in the fixed-ABI
marshal/restore; divide-by-zero traps (UDF #0) like the i32 guard.
Vectors: rot-by-0 identity, rot 32/63/>=64, div by 1/self/0(trap),
high-bit patterns, _hi twins for the upper result half.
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
