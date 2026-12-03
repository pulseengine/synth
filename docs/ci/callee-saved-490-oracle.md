# ci.yml notes: job `callee-saved-490-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #490): EXECUTE optimized-path functions that use
r4-r8 under unicorn (UC_ARCH_ARM / Thumb) with r4-r8 set to sentinels, and
assert both the result matches wasmtime AND every callee-saved register is
restored at return. This is the runtime gate for the #490 fix (the
optimized path now emits the `push {r4-r8,lr}` / `pop {r4-r8,pc}` it was
missing); the frozen byte gate only covers the `--relocatable` direct path,
so nothing else exercises the optimized path's AAPCS compliance. Covers the
16-bit push and the 32-bit PUSH.W (high-register) forms. Isolated job:
emulation deps pip-installed here ONLY.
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
