# ci.yml notes: job `const-cse-242-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-RA const-CSE (#242): EXECUTE the optimized path compiled with
SYNTH_CONST_CSE=1 under unicorn (UC_ARCH_ARM / Thumb) and diff the returned
value vs wasmtime across redundant-const shapes (large/small/negative/mixed
consts, reuse ACROSS an if/else where the cache must reset, and a
12-live-local function that forces real spills). The const cache aliases a
repeated const to the register already holding it; this proves the aliasing
is semantics-preserving on the flag-ON path. The flag ships DEFAULT-OFF
(off ⇒ byte-identical, pinned by const_cse_reduction_242.rs's golden), so
nothing else exercises the optimized-path const cache. Isolated job:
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
