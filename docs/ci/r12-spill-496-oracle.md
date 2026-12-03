# ci.yml notes: job `r12-spill-496-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #496): EXECUTE the two silicon fixtures
(control_step, flight_seam_flat) compiled via the DEFAULT optimized path
(no --relocatable) under unicorn (UC_ARCH_ARM / Thumb) and diff the result
vs wasmtime. Guards the #496 fix: the optimized path used to borrow R12/IP
as last-resort scratch when its R4-R8 pool was exhausted, but R12 is the
encoder's indexed-load base scratch (#212), so under real register pressure
the value collided — control_step execution-faulted (READ_UNMAPPED from
`add ip,ip,ip` = 2×base) and flight_seam_flat produced wrong values. The fix
flags exhaustion and DECLINES the function to the direct selector (which
spills). The frozen byte gate only covers the --relocatable direct path, so
nothing else exercises the default self-contained-image path's register
pressure. Isolated job: emulation deps pip-installed here ONLY.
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
