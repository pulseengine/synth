# ci.yml notes: job `call-indirect-676-heterogeneous-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #676): a HETEROGENEOUS funcref table (mixed
signatures — falcon's fused 41-slot dispatch table) can never satisfy
the closed-world type check, so WASM Core §4.4.8's type check is
discharged at RUNTIME: the object carries a type-id sidecar
(`.synth.table_type_ids`, one u32 structural class id per slot, id 0 =
null) which the layout contract places at R11 + sum(table sizes)*4,
and the dispatch compares the indexed slot's id against the expected
class id (compile-time immediate), UDF-trapping on mismatch — which
subsumes the #664 null trap. EXECUTE the mixed fixture (two signature
classes INTERLEAVED + a structural duplicate type + null slots) under
unicorn on BOTH ISAs vs the wasmtime oracle: matching-class calls must
return wasmtime's values; wrong-class ("indirect call type mismatch"),
null AND OOB indices must all stop at a UDF. Non-vacuous red: a build
without the type check CALLS the wrong-typed function and returns a
wrong value. On <= v0.37.1 this is red at compile: every dispatch
through the mixed table loud-declined (capability upgrade — red =
"declines today", green = sound heterogeneous dispatch). Homogeneous
tables stay byte-identical by construction (type_check=None emits the
pre-#676 bytes), pinned by the frozen-fixture job, the whole-object
no-sidecar test (heterogeneous_table_676.rs) and the
#642/#650/#664/#594/#597 oracles.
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
