# ci.yml notes: job `rv32-mem-size-grow-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-SEL-005 (#223/#242): EXECUTE the newly-lowered RV32 memory.size and
memory.grow under unicorn (UC_ARCH_RISCV) and diff vs wasmtime. Closes two
entries off the cross-backend op-parity allowlist — proves memory.size
reports the declared page count, the shared rewrite_memory_grow_zero fold
makes grow(0) return current size, and fixed-memory grow(>0) returns -1.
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
