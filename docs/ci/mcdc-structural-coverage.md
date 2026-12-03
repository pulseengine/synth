# ci.yml notes: job `mcdc-structural-coverage`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#912 asked for MC/DC and sat N/A for six releases on a SURFACE argument:
`witness` measures MC/DC on a Wasm artifact and synth emits ARM/RV32/A64
machine code, so "run witness on synth's output" is a category error.
True about the OUTPUT — and irrelevant, because the decisions that ship a
miscompile are in synth's own Rust, which compiles to Wasm fine.

This job builds `synth-mcdc-harness` (a thin ROW DRIVER — it calls the
REAL pub fns, it re-implements nothing) for wasm32-wasip1, drives one
truth-table row per `witness run --invoke-with-args`, and scores the
result over synth's OWN functions only.

WHY THE MODULE-WIDE PERCENTAGE IS NOT THE GATE: a wasip1 link drags in
wasi-libc and Rust std, so the raw figure is `3/770 full MC/DC` and says
nothing about synth. And a ratio cannot notice a DELETED condition —
removing one makes the percentage IMPROVE. scripts/mcdc_gate.py scores by
DEMANGLED FUNCTION (witness's source_file is an inlined-DWARF basename and
is unreliable — upstream witness#179) and floors COUNTS.

RED-FIRST (verified locally before this job was written, both mutations
restored byte-identical afterwards):
  (a) delete the #871 condition `|| rs2 == Reg::RA` from the RV32
      allocation validator -> 20/144/63/3 becomes 19/142/54/2; all four
      floors trip. The CONDITION-COUNT drop is the signal a ratio misses.
  (b) drop ONE truth-table row (`ra_validate:14`) -> conditions stay 144
      but proved falls 63->62 and fully-proved decisions 3->2. Two
      mutations, two distinct failure paths.

PINNED: witness v0.42.0 and the workspace's stable toolchain. The scored
numbers were identical under witness 0.28.0 and 0.42.0 (14 minor versions
apart), so the measurement is not tracking the tool's phrasing. If a
toolchain bump changes std inlining and moves the counts, RE-MEASURE and
state the new baseline — never lower a floor to go green.
```

<a id="note-2"></a>
## Note 2

```text
PINNED, deliberately, unlike every other job here: the floors are counts
of decisions and conditions RECONSTRUCTED FROM LOWERED WASM, so they are
sensitive to how `std` inlines. `@stable` is a moving target and a Rust
release could red this gate with no code change. Bumping this version is
allowed — it obliges a RE-MEASURE of the floors, not a lowering.

RESTORED to 1.96.1: dependabot #984 auto-bumped this to 1.100.0 as an
"action version" — but for dtolnay/rust-toolchain the ref IS the rustc
version, so the bump silently changed the measured compiler with no
re-measure of the floors, defeating the pin's whole purpose. Every
baseline in scripts/mcdc_gate.py and scripts/repro/mcdc_912_gate.md is
a 1.96.1 measurement. Do not let dependabot move this line: a bump is
only valid inside a PR that re-measures and restates the floors.
```

<a id="note-3"></a>
## Note 3

```text
The row drivers must reach the outcomes their doc comments claim. A
driver that returned one verdict for every row would make the whole
MC/DC run vacuous while still printing a number.
```

<a id="note-4"></a>
## Note 4

```text
witness#208/#990: the BRANCH_POPULATION check is a NEW checker born of
a checker defect — it ships with its own committed potency tests
(drop/grow/unpinned red-and-name-the-function, REPIN guard text,
exact-match green, unscored-noise green), same rule as
scripts/test_claim_check.py for the RQ-58-METRIC ratchet.
```

<a id="note-5"></a>
## Note 5

```text
Invoked through `bash`, not as `./…`: scripts/ is mode 644 in this repo
(cf. scripts/oracle_run.py), so an `exec` form exits 126 on a fresh
checkout even though it runs fine locally after a `chmod`.
```
