# ci.yml notes: job `cmp-select-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #428): EXECUTE the cmp->select two-move arm under
unicorn (faithful Thumb-2 IT-block predication) and diff flag-off vs flag-on
vs wasmtime. This is the runtime validation gale's #428 measurement showed no
real fixture provides (the two-move arm is reachable but runtime-dead on real
code). Isolated job: unicorn/wasmtime are pip-installed here ONLY, so the main
`cargo test --workspace` gate is NOT taxed with a C-library build graph.
RQ-73-CIPOOL (#1062 increment 4): moved off ubuntu-latest. This job
needs python + pip only, and its `pip install` now carries the PEP
668 fallback, so it runs where `no_new_privs` forbids apt but pip
is fine. NOT a required context — retargeting one of those leaves a
NAME that never runs and deadlocks every merge, with no red to
revert.
```

<a id="note-2"></a>
## Note 2

```text
RQ-68-REPRO (#1291): the determinism gate synth never had. relay built
drone software through synth twice and got two different files; the ELF
was identical and the SBOM differed only in a wall-clock timestamp, so
codegen was deterministic by ACCIDENT, with nothing to notice if that
changed. A SECOND compiler is built into its own target dir (an uncached
build, deliberately — a shared target would hide build-time
non-determinism), then every scripts/repro/*.wat fixture is compiled by
both into separate output dirs under a pinned SOURCE_DATE_EPOCH and a
scrubbed SYNTH_* environment, failing on ANY exit-code, object or SBOM
difference. Placed in this job, not a new one: 55 of 63 jobs already
target ubuntu-latest (#1062), and a new queue slot costs more than a
longer step. The potency tests plant one byte-changing lever on the
second build and require red.
```

<a id="note-3"></a>
## Note 3

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
