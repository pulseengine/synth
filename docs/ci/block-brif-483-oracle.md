# ci.yml notes: job `block-brif-483-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #483): EXECUTE optimized-path functions with forward
`block`/`br_if` and nested `block`+`br` under unicorn (UC_ARCH_ARM / Thumb)
and diff the resulting linear MEMORY vs wasmtime across both branch
directions. Guards the #483 fix (End labels with the closed block's id, and
the half/byte memory-op byte-size estimate) — before it, a forward br_if
resolved against an id no label held and landed mid-instruction, silently
miscompiling any non-relocatable function with that control flow. The frozen
byte gate only covers the `--relocatable` direct path, so nothing else
exercises the optimized path's branch resolution. Isolated job: emulation
deps pip-installed here ONLY.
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
