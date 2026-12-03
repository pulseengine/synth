# ci.yml notes: job `call-indirect-650-multitable-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #650): tables are ONE contiguous region of 4-byte
code pointers at R11 (table N at sum(size(0..N))*4, a compile-time
constant -- tables are provably fixed-size, #642). EXECUTE a TWO-table
fixture with OVERLAPPING indices and DISTINCT functions under unicorn on
BOTH ISAs vs the wasmtime oracle: dispatch through both tables must
match, OOB on EITHER table must stop at a UDF (bounds guard against THAT
table's own size), and the aliasing canary (table0[1] != table1[1])
catches a backend that drops the table index. On <= v0.33.1 this is red
at compile: table-1 call_indirect loud-declined (capability upgrade --
red = "declines today", green = correct dispatch). Single-table modules
stay byte-identical by construction (offset 0 = the pre-#650 expansion),
pinned by the frozen-fixture job and the #642/#594/#597 oracles.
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
