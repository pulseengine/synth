# ci.yml notes: job `stack-layout-687-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-MEM-003 (#687): EXECUTE the REAL self-contained Cortex-M image (its
own vector-table SP + reset path) under unicorn, both stack layouts. RED:
today's stack-HIGH default silently corrupts linmem canary words on deep
recursion BEFORE any fault (the overflow hazard). GREEN: --stack-layout=low
BusFaults (UC_ERR_WRITE_UNMAPPED below the SRAM start) with every canary
intact — the fault PRECEDES any linmem damage. TRANSPARENT: in-budget
calls match wasmtime under BOTH layouts, and the existing #649 i64-global
-init differential passes unchanged under the low layout (the whole
RAM-anchored layout — R9/R10/R11 startup AND the optimized path's
absolute 0x2000_0100 base — shifts by stack_size as one). Flag-off
byte-identity is pinned by the frozen-fixture job + the startup unit
tests. Isolated job: emulation deps pip-installed here ONLY.
```

<a id="note-2"></a>
## Note 2

```text
#418: self-contained binding of the meld-dissolve embedder import
`env::__cabi_arena_realloc` — the compile must yield an ET_EXEC image
(not a "link me" ET_REL) whose synthesized arena allocator EXECUTES the
canonical-ABI realloc contract identically to a wasmtime host arena
(pointer-independent observables; exhaustion traps on both sides). The
`--relocatable` undefined-symbol seam (#420) is asserted untouched by
cabi_arena_realloc_linkability_418.rs in the `test` job.
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
