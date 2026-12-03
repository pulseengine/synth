# ci.yml notes: job `call-indirect-664-nullslot-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #664): a table with null (uninitialized funcref)
slots no longer poisons the closed world — the type check verifies the
INITIALIZED slots only, and the null-slot trap (WASM Core §4.4.8:
calling an uninitialized element traps) is discharged at RUNTIME: the
layout contract links null slots as ZERO words and the dispatch
null-checks the loaded pointer (`cmp ip,#0; bne ok; udf`) between the
#642 bounds guard and the BLX. EXECUTE the sparse-table fixture (4
slots, only 1 and 3 initialized — the falcon fused-component shape)
under unicorn on BOTH ISAs vs the wasmtime oracle: initialized slots
must match, null AND OOB indices must stop at a UDF. Non-vacuous red: a
build without the null check BLXes address 0 and faults (not a udf).
On <= v0.35.0 this is red at compile: the null slot rejected every type
and the function loud-declined (capability upgrade — red = "declines
today", green = sound sparse-table dispatch). Fully-initialized tables
stay byte-identical by construction (null_check=false emits the
pre-#664 bytes), pinned by the frozen-fixture job and the
#642/#650/#594/#597 oracles.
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
