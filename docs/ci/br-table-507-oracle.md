# ci.yml notes: job `br-table-507-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #507): EXECUTE br_table dispatch compiled via the
DEFAULT optimized path (no --relocatable) under unicorn (UC_ARCH_ARM /
Thumb) and diff the resulting linear memory vs wasmtime across every
selector (incl. out-of-range → default arm) and two table shapes. Guards
the #507 fix: the optimized path DROPPED the br_table dispatch during
wasm→IR, emitting the arm bodies in fall-through with no selector compare —
a silent miscompile (every input hit the last arm). The fix detects
br_table on the raw wasm op stream and forces the direct selector (which
lowers it as a cmp-chain). The frozen byte gate only covers the
--relocatable direct path, so nothing else exercises the default path's
br_table lowering. Isolated job: emulation deps pip-installed here ONLY.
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
