# ci.yml notes: job `call-indirect-275-selfcontained-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#275 finale (v0.47): the SELF-CONTAINED Thumb-2 `--cortex-m` image now
lowers `call_indirect` through a flash-resident funcref table addressed
PC-relative (`__synth_func_table` literal, patched post-layout) — never
via R11, the linear-memory base the v0.42 #717 collision corrupted.
Two gates:
 1. EXECUTION differential (falcon shape): the default self-contained
    image (its OWN Reset_Handler startup, nothing fabricated) runs a
    heterogeneous 5-slot dispatch under unicorn vs the wasmtime oracle —
    matching dispatches must return wasmtime's values (incl. a
    linear-memory-reading target: the #717 non-collision proof), and
    OOB / type-mismatch / null-slot cases must all stop AT A UDF
    (§4.4.8). Red on <= v0.46: the dispatchers loud-declined (the #717
    interim), so the harness fails at the symbol probe.
 2. Emission + RESIDUAL declines: cortex-m emits the table; the
    A32/Cortex-R5 self-contained path (no flash-table builder) still
    LOUD-declines with #275; `--relocatable` stays untouched on both
    ISAs.
 3. #1643 (v0.90): the WASM 3.0 type rules at the same dispatch —
    iso-recursive rec-group equivalence and declared subtyping, the
    four spec modules verbatim (type-rec.wast:170/179/188,
    type-subtyping.wast:290/318) plus two hand modules, on cortex-m4,
    cortex-m7dp --safety-bounds software (self-contained, own
    Reset_Handler) and -b aarch64, every outcome from wasmtime with GC
    enabled; the loud declines are an exact table. Red on c20d37b2: 87
    missing traps.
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
