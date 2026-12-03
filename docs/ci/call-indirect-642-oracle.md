# ci.yml notes: job `call-indirect-642-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #642): call_indirect emitted NO table bounds check
and NO type check — an out-of-bounds index read past the table and BLXed
whatever word lay there (uncontrolled indirect branch) where WASM Core
§4.4.8 mandates a trap. EXECUTE the fixture under unicorn on BOTH ISAs
(Thumb-2 cortex-m3 + A32 cortex-r5, table linked at r11) vs the wasmtime
oracle: in-bounds indices must match; OOB indices must stop AT A UDF.
Non-vacuous red: the words past the table are seeded with a valid decoy
function, so an unguarded build "succeeds" at the OOB call and the
harness fails loudly on the decoy's return value. The type check is
discharged at compile time (closed-world table verification in the
selector); its decline paths are unit-gated in synth-core/synth-synthesis.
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
