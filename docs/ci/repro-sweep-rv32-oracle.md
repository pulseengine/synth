# ci.yml notes: job `repro-sweep-rv32-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#890: every RV32 oracle below pins a regression gale found on real
qemu_riscv32 silicon (#220 callee-saved, #226 live-range clobber, #232
overflow-guard clobber, #317 i64 sign, #343 if-join) — and none of them
was wired, so the backend those findings hardened had no standing
execution gate for them.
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
The i64 div/rem core runs on a fixed register file that bypasses the
allocator, so a value pending BELOW its operands was overwritten
(`5 + 7/2` returned 6). Grades the class (all four i64 div/rem ops)
and its siblings at pending depth 1 and 2, i32 and i64, plus two
`if`-arm shapes and a br_if / loop shape, vs wasmtime; ARM control
legs on the class. RED on main 34781a8c: 108 wrong vectors over 27
exports, all in the class.
```

<a id="note-4"></a>
## Note 4

```text
i64.clz/ctz/popcnt pushed an i32-typed result, so a direct return
left a1 stale (clz(4) read back 0x<stale>0000001f) and every i64
consumer declined on a type mismatch. Grades the class and its
one-word-result siblings (extend*, eqz, wrap) through seven consumer
shapes, vs wasmtime; ARM control legs. RED on main 34781a8c: 54
wrong vectors over 9 exports and 15 declines, all in the class.
```

<a id="note-5"></a>
## Note 5

```text
A br carried its whole operand-stack delta (a void target got the
unwound value as its "result"), and only `return` ended the
reachable region, so code after an if read a dead arm's register:
t_i32_void_target(0) returned 0xfffffffa, wasmtime 93. Pins the
exact compiled set of if_arm_dead_value_1691.wat on RV32 (a decline
is a FAIL), plus same-class shapes (two value-carrying edges into
one frame, multi-value joins incl. permuted branch-free if/else,
a br_table dead tail, one pinned decline) and every corpus export
whose bytes the fix moved, vs wasmtime. RED on main 265235dc: 137
failures over all four legs (23 pinned exports declined, 114 wrong
vectors).
```

<a id="note-6"></a>
## Note 6

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
