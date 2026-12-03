# ci.yml notes: job `join-alias-1189-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#1189: on the ARM direct selector (`--relocatable`, and every
self-contained function the optimized path hands down) the then-arm of
an `if (result)` can leave a register-homed LOCAL's home register as its
result, and the #313 join `mov R_then, R_else` then WRITES the local —
ir0(0) returned 18 for wasmtime's 9, exit 0, no decline. The committed
fixture holds main's (f4780608) own objects for the two ARM legs; every
run re-executes them under unicorn and requires the 14 measured
SILENT-WRONG vectors to return EXACTLY the recorded wrong values (the
permanent proof this harness can see the defect). The live half runs
the current compiler on all four legs (ARM relocatable, ARM
self-contained, RV32, AArch64) plus the call-containing control, and
every vector must match wasmtime — the clean shapes (non-param local,
else-only home read, dead-after-join, #509 block join, loop result,
local.tee, call-containing function; all of RV32 and AArch64) are
pinned MATCH so the measured boundary cannot move silently. RV32's
refusal of the i64-param module (#312 via #952) is pinned as a
recorded decline, not manufactured into a wrong answer.
```

<a id="note-2"></a>
## Note 2

```text
`set -euo pipefail` per #890. The `ci-checks: emulations >= 223`
floor counts 74 fixture + 149 live unicorn entries; it CANNOT see
the wrong/match partition, the RV32 decline (#1113 — a refused
compile emulates nothing) or a live leg dropped in favour of the
fixture, so each carries an in-script floor and the greps below pin
the printed counts (the #1112 pattern): a red half that stopped
demonstrating the miscompile, or a live half that stopped covering
a leg, must not stay green.
```
