# ci.yml notes: job `repro-sweep-selector-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#890: these differentials existed in scripts/repro/ and NOTHING RAN THEM.
Each was written as the execution oracle for a specific miscompile (the
issue number is in the step name) and then left unwired, so every one of
those regressions was un-gated. They are batched here rather than given a
job each because they share one build and one pip install; the step name
identifies which oracle failed. The `# ci-status: wired` header in each
script is CHECKED against this file by scripts/oracle_wiring_check.py, so
deleting a step below turns the claim red instead of silently re-inerting
the gate.
```

<a id="note-2"></a>
## Note 2

```text
v0.91 M0ORACLE (#1301): the ARMv6-M oracle in this job runs on
unicorn's Cortex-M0 CPU model, and whether that model refuses v7-M
encodings is a property of the unicorn RELEASE (measured on 2.1.4,
also PyPI's latest when pinned, so no oracle here changed engine).
The script asserts this version and aborts on any other.
```

<a id="note-3"></a>
## Note 3

```text
#890: these oracles were never CI-run, so their host deps were never
discovered. wat2wasm is absent on the runner and several fixtures
build their .wasm from .wat at test time (the #850/#881 class).
Since 2026-12-11 (wat2wasm-source) the assembler is `wasm-tools parse`
from the varve layer (.github/actions/wasm-tools), not apt's wabt: an
`apt-get update` 403 from packages.microsoft.com once left wabt
uninstalled and no oracle ran (run 48833722033). Equivalence vs wabt
1.0.42 over the fixtures: identical once custom sections are
stripped (the only difference is wasm-tools' `name` section).
```

<a id="note-4"></a>
## Note 4

```text
RQ-62-VERIFYEMBED: the gate assembles its clobber/conform fixtures
from .s with the REAL toolchain (arm-none-eabi-as) and the
subcommand under test shells out to arm-none-eabi-objdump — the
check is over toolchain-emitted code, not synthetic ELF bytes.
```

<a id="note-5"></a>
## Note 5

```text
Negative-controlled BOTH directions on every run: a 4-shape
clobbering object must refuse with the pinned write count naming
all three reserved registers; the acknowledged establishment site,
synth's own Thumb-2 + A32 --relocatable objects, and the misspelled
--allow-writer / 0-instruction non-vacuity probes pin the rest.
```

<a id="note-6"></a>
## Note 6

```text
Executes every ArmOp expansion the shipped rule table emits under
register canaries and asserts nothing outside the declared scratch
contract moved; runs BOTH committed negative-control fixtures (the
real pre-#1039 and pre-#1054 encoder bytes) and requires them to red
on exactly the pinned registers — the gate proves its own potency on
every run, on both register tiers.
```

<a id="note-7"></a>
## Note 7

```text
RQ-89-BRVALUE: the direct selector's stack model at an unreachable
block join, and a function-level br_table edge landing R0 over its
own index. Default, --no-optimize AND --relocatable vs wasmtime, plus
the loud refusal when dead code pops below the block entry.
```

<a id="note-8"></a>
## Note 8

```text
v0.91 I64RET: every i64 producer x every function exit (`return`,
function-level br/br_if/br_table, return in if/loop, dead code
after the exit; fall-through as the control) on --relocatable
cortex-m4/m4f/m7dp/r5 and the self-contained m4/m7dp images, vs
wasmtime. Red on e918c711 (the four explicit-exit sites landed only
R0; the range re-allocator recoloured R1 across a mid-segment pop).
```

<a id="note-9"></a>
## Note 9

```text
Level 3. The llvm-objdump thumbv6m cross-check of the same predicate is
scripts/repro/armv6m_llvm_crosscheck_1301.py (manual: this image has no
LLVM objdump); here the frozen LLVM-derived table gates it. Execution
runs on unicorn's Cortex-M0 model (read back and asserted), which
faults v7-M encodings but EXECUTES IT and CBZ/CBNZ, so the byte check
stays the guard for those. Leg D proves the model refuses a real
cortex-m3 `and.w` every run; leg E pins the 112 per-op probes; leg V
holds wrong references that must disagree. The emulation floor counts
emulator entries, so the VALUE comparisons are asserted here too (the
script holds them to its own measured floor; this is non-vacuity).
```

<a id="note-10"></a>
## Note 10

```text
#1645 + #1640: the self-contained cortex-r5 (A32) image, entered at
the addresses the ELF declares (no `sym & ~1`), every internal `bl`
executed, against wasmtime; plus the loud refusals (single-function
A32 call, no-target self-contained A32).
```

<a id="note-11"></a>
## Note 11

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
