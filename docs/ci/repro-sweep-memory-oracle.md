# ci.yml notes: job `repro-sweep-memory-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#890 companion to the selector sweep: the memory-side oracles that were
written and never wired. The six mem757_* harnesses are the RED-FIRST
reconstructions of gale's wrong-segment miscompile — the class that
produced #757 — and none of them was running. postlink_359_oracle links a
REAL image with arm-none-eabi-ld (the #368 lesson: a unicorn-on-.o oracle
cannot see link-time retargeting), so binutils is installed for it here.
Pinned to ubuntu-24.04 (v0.88, #1564): on the ubuntu-26.04 image that
ubuntu-latest began rolling to on 2026-10-21 this job's apt toolchain
changed underneath it (qemu-user-static has no candidate; the newer
arm-none-eabi-ld rejects an interworking reloc). Unpin when the job is
ported to 26.04 — tracked as its own issue.
```

<a id="note-2"></a>
## Note 2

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

<a id="note-3"></a>
## Note 3

```text
Compiles the fixture exactly as the reach census does (`-b arm`, no
--target → Arm32) AND for cortex-m4, then cross-addresses every
offset access at/around the imm12, imm8 and pair-form boundaries
(plus the >= 2^31 memarg) under unicorn vs wasmtime. RED on main:
A32 i64 pair declined past 4091; A32 word/sub-word immediates were
silently MASKED (`ldr [ip,#904]` for offset=5000); Thumb-2 i64
clamped a negative offset to 0.
```

<a id="note-4"></a>
## Note 4

```text
Every A32 label branch shipped as a zero-displacement `b pc+8` with
no relocation (#1639), and every selector-written numeric branch
(--safety-bounds software guards #1641, i32 div/rem trap guards,
optimized-path branches, incl. #1206's eight loop back-edges) was read
in Thumb units by the A32 encoder — `offset: 0` became a branch to
itself. RED on main c20d37b2: 908 of the 1471 A32 vectors wrong/hung
(383 of 640 on each #1206 image leg); the cortex-m4 controls green.
Needs arm-none-eabi-ld (installed above): the objects are LINKED.
```

<a id="note-5"></a>
## Note 5

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
