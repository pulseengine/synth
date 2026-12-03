# ci.yml notes: job `fact-spec-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-PERF-002 Phase 2 (#494): the proof-carrying-specialization lever
(SYNTH_FACT_SPEC, default off; per-elision ordeal obligation). Built
with the `verify` feature (the solver lives in synth-verify — pure-Rust
ordeal, no C++ toolchain): (1) the end-to-end flag/fact gating matrix +
certificate-evidence Rust gates; (2) the in-bounds execution
differential — specialized ≡ wasmtime ≡ unspecialized over the proven
bound ch ∈ [524,1524] under unicorn — plus the wrong-bound loud-decline
green path. Phase 2b (divisor-nonzero, kind 3): the div/rem trap-guard
elision byte gates + differential (incl. the two-guard distinction — the
i64 INT64_MIN/-1 overflow guard is RETAINED under a nonzero-only fact —
and the RED force-admit divergence demo, debug-build lever). Bounds
elision (#494 × #390 guard_bool): the software memory bounds guard falls
to a per-site certificate — byte gates, 1024-case sweep, retained-trap,
decline and RED legs (steps below). Isolated job: emulation deps
pip-installed here ONLY.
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
#1000 (RQ-58-SHIPVERIFY): the capable half of the banner-ordering gate
— a verify-capable binary must still print the strategy banner AND end
in a real verdict. (The missing-capability half runs in the plain
workspace test job, where the test binary is built without `verify`.)
```

<a id="note-3"></a>
## Note 3

```text
#1000 red leg — keep the released-artifact smoke gate falsifiable on
every push, not just at authoring time: against a binary built WITHOUT
the `verify` feature, scripts/release_verify_smoke.sh (the script
release.yml runs against each packaged tarball) must FAIL, and fail
for exactly the capability reason. A gate whose red direction is not
exercised goes vacuous silently — this repo has shipped that class.
```

<a id="note-4"></a>
## Note 4

```text
#1000 green leg — the same script release.yml runs against the
packaged tarballs, here against the freshly built verify binary so a
pre-tag push catches script/CLI drift instead of the release run.
```

<a id="note-5"></a>
## Note 5

```text
#494 phase 2b — divisor-nonzero: in-bounds div/rem differential
(specialized ≡ wasmtime ≡ unspecialized over the proven divisor bound,
incl. the RETAINED-i64-overflow-guard trap assertion), the
Sat loud-decline byte-identity leg, and the RED force-admit divergence
demonstration (the lever exists in debug builds only — CI's synth is
a debug build).
```

<a id="note-6"></a>
## Note 6

```text
#494 phase 3 — branchless select-collapse: the sibling of the Phase-2
if-elision on the shape LLVM actually emits (min/max clamp via select).
In-bounds differential (specialized ≡ wasmtime ≡ unspecialized over the
proven bound; 2 collapses + gust_mix 50 B -> 14 B shrink required) and
the wrong-bound loud-decline byte-identity leg.
```

<a id="note-7"></a>
## Note 7

```text
#494 phase 3+ — redundant-mask (narrowing) elision: a proven-narrow
value makes an `i32.and` mask the identity, so it is deleted. On the
representative gust_kernel lane-pack (`lo | (hi<<11)`, both lanes proven
∈ [0,2047], masks `& 0x7FF` that are NOT uxtb/uxth-foldable) this is an
unambiguous byte win LLVM cannot make (no range on the dissolved
params): in-bounds differential (specialized ≡ wasmtime ≡ unspecialized,
2 elisions + a required shrink) and the wrong-bound loud-decline
byte-identity leg (bound [0,4095] makes `x & 0x7FF != x` Sat).
```

<a id="note-8"></a>
## Note 8

```text
#494 bounds-elision × #390 guard_bool — the `--safety-bounds software`
memory bounds guard falls to a per-site certificate:
UNSAT(P ∧ trap_mem_oob(zext64(index) + offset, size, min_memory_bytes))
(ordeal 0.9.1 trap_mem_oob shape, wraparound-safe 64-bit extension).
Byte gates (poll 184 -> 104 B, all 8 guard UDFs gone, specialized
.text BYTE-IDENTICAL to the unguarded floor), the 1024-case in-bounds
sweep vs wasmtime + unspecialized (return value + full memory image),
the retained-trap leg (out-of-premise inputs still trap on the
UNSPECIALIZED path), the Sat loud-decline byte-identity leg, and the
RED force-admit sandbox-escape demonstration (debug-build lever).
```

<a id="note-9"></a>
## Note 9

```text
#890: the phase-3+ rem_u IDENTITY differential lived in scripts/repro/
unwired, so the headline "with the fact, synth deletes the whole rem_u
(2 B) where clang -Os needs a 24 B reciprocal multiply-subtract" claim
had no standing execution gate — the specialized build's equality with
BOTH wasmtime and the unspecialized build was hand-checked only.
```

<a id="note-10"></a>
## Note 10

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
