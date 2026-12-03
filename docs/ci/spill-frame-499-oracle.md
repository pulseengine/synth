# ci.yml notes: job `spill-frame-499-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#499: EXECUTE optimized-path functions whose register pressure fires the
flag-off Const-eviction spill (`sub sp,#N` frame) under unicorn
(UC_ARCH_ARM / Thumb) and diff linear MEMORY + SP balance vs wasmtime.
Guards the #499 fix: the bridge appended fall-off-the-end returns WITHOUT
the `add sp,#N` teardown, so post-#490 the `pop {…,pc}` epilogue read PC
from a spill slot — a shipped crash on straight-line AND control-flow
shapes. Compiles with SYNTH_BASE_CSE=0 (the #592 default relieves the
pressure on these fixtures; the teardown path must stay covered) and
trips loudly if a fixture stops spilling (vacuity guard). Isolated job:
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
