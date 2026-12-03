# ci.yml notes: job `rv32-label-return-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#882: gale's i2c-thin driver — a `return` inside a block aborted the
lowering walk, so the frame-closing `end`s never defined their labels
("undefined label `Lend0`" on i2c_step, loud skip) and reachable
else-arm/post-join code was never lowered. The 4-stage differential:
(1) the synthetic shapes (block-end br_if target past a return, then-arm
return with reachable else, the exact nested i2c_step shape) compile
with all exports, (2) they execute under unicorn (UC_ARCH_RISCV) bit-
identical to wasmtime on both the return path and every resumed join,
(3) gale's pinned REAL i2c_thin_882.wasm compiles 7/7 incl. i2c_step,
(4) a real ld.lld link against mmio stubs + i2c_step execution vs
wasmtime (return values AND the mmio register file) — stage 4 is also
the red gate for the #882 param-clobber-across-call fix (params spilled
to frame slots in call-containing bodies; pre-fix i2c_step compiled but
read the callee's leftover a0). Isolated job: emulation deps here only.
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
