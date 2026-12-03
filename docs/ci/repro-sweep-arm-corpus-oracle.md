# ci.yml notes: job `repro-sweep-arm-corpus-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-58-SELECT973, the second half and the larger one. #973 — `select` on an
i64-comparison condition returning the then-arm on every vector where the
else-arm was due — was found only because a lane compiled
`scripts/repro/*.wat` for ARM BY HAND. Nothing in CI did that. The
`repro-sweep-*` jobs above run hand-listed oracles, each pinned to the one
fixture its issue was about, so a fixture written for RV32 or aarch64 never
reached the ARM backend even when its shape is backend-independent.
`rv32_cmp_select_472.wat` carried the #973 shape as `sel_cmp_i64` since
v0.11 and no ARM build ever saw it — MEASURED: run against the PRE-fix
binary this sweep reports 7 wrong vectors for exactly that export, so the
leg is red-first against the defect it was built for, using a fixture that
was already in the tree.

Two phases, because compiling alone would NOT have caught #973 (it compiled
perfectly and returned the wrong number): a no-wildcard COMPILE census over
every fixture, then an EXECUTION differential against wasmtime over every
all-i32 export of every module pure enough to emulate faithfully.

Turning this on surfaced 48 pre-existing wrong vectors unrelated to #973 —
#989 (a local.set/tee clobbers a live local.get of the same local) and #990
(a local written on one arm of a br_if is never zero-inited, so the merge
reads uninitialised stack). They are LISTED by name against their issue
inside the harness and ratcheted in both directions, not narrowed away.
```

<a id="note-2"></a>
## Note 2

```text
Deliberately NO wabt. Both oracles here assemble `.wat` with wasmtime's
OWN assembler (`wasmtime.wat2wasm` / `Module.from_file`), so the
reference side is ONE toolchain: what parses and what runs cannot
disagree, and the executed population does not depend on the runner's
wabt build. That host-dependency class (#850/#881) is the one thing a
never-before-run job discovers the hard way.
```

<a id="note-3"></a>
## Note 3

```text
#1711: a fused-compare select with MORE than two predicated moves (the
i64-pair select's four, the in-place pair select's two `movne`s) —
the cmp->select fusion retargeted only the first move, so every i64
select on a fused i32 compare returned wrong halves. Every compare
kind x {i64 const, i64 register, f64, f32, i32} x Thumb-2 m4/m4f/m7dp
(relocatable AND self-contained) + A32 cortex-r5.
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
