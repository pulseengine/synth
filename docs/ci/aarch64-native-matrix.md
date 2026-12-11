# macos.yml notes: job `aarch64-native-matrix`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

The job itself now lives in `.github/workflows/macos.yml` (owner decision
macos-off-gate, 2026-12-10): it runs on push to `main`, nightly and on
`workflow_dispatch`, never on `pull_request` or `merge_group`, and it is
not a required context. A red run or a runner no-show opens or updates the
tracking issue "macOS CI: hosted macOS job red or no-show". The notes
below are kept verbatim; where they say "gate" or point at a job
"above", they describe the ci.yml placement they were written for.

<a id="note-1"></a>
## Note 1

```text
gale's standing execution-differential (#851): compiles a broad op set with
`synth -b aarch64`, executes each ACCEPTED op NATIVELY on this arm64 runner
(MAP_JIT), and diffs bit-exact vs wasmtime. Exits non-zero ONLY on a
MISCOMPILE — a declined op is fine (the gate is "no accepted op is WRONG"),
so every op auto-flips declined→verified the day its lowering lands. macos
runners are arm64, so this is the real-silicon acceptance gate for the
host-native backend (the unicorn job above is the host-independent partner).
```

<a id="note-2"></a>
## Note 2

```text
NON-VACUITY GUARD: the matrix DECLINES an op when `.text` extraction
fails (empty hex), and declined ops count as PASS — so a missing
objcopy/objdump would make the whole gate green having verified
NOTHING. Point OBJCOPY at brew's llvm (not on the default PATH) and
assert the accepted-op count is at least gale's 0.50.x baseline (32).
```

<a id="note-3"></a>
## Note 3

```text
The matrix above is single-function (loads one function's .text) so it
cannot exercise CALLS. This harness compiles MULTI-function modules,
resolves the R_AARCH64_CALL26 relocations itself, JITs the linked blob
(MAP_JIT), and diffs bit-exact vs wasmtime. It asserts every expected
symbol is present, so a silently-declined caller fails LOUDLY.
```

<a id="note-4"></a>
## Note 4

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
