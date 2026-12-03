# ci.yml notes: job `param-block-silent-1097-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#1097 (RQ-61-MVORACLE): the EVIDENCE for the #1096 parameter-taking
block-type decline, kept executable. The committed fixture holds the
PRE-#1096 compiler's own emitted objects (rev c4b463f3^); every run
re-executes them under unicorn against wasmtime-first expected values
and requires the four demonstrated SILENT-WRONG vectors to return
EXACTLY the pinned wrong values (if/ARM + if/RV32: uninitialized-
register canary instead of 7; block/RV32: dropped br_if param;
loop/RV32: mangled back-edge join, 2 for 10) — a decline with its
justification re-proven, not archived. The green half asserts the
current compiler CLEANLY declines all six shape x backend legs (exit
!= 0, no panic, no object, the shared #1093 needle) and that the guard
module of supported neighbours still compiles and matches wasmtime.
Negative results are pinned as such: block/ARM was CORRECT pre-#1096
(conservative leg) and loop/ARM was already #509-declined — neither is
asserted wrong, per "do not manufacture a wrong answer".
```

<a id="note-2"></a>
## Note 2

```text
`set -euo pipefail` per #890. The `ci-checks: emulations >= 19`
floor counts the 11 fixture + 8 guard unicorn entries; it CANNOT
see the decline half (#1113 — a refused compile emulates nothing),
so that half carries its own in-script floor (refusals == 6) and
the grep below pins its printed count (the #1112 pattern). The
silent-wrong partition is likewise pinned in-script AND grepped:
a red half that stopped demonstrating the miscompile must not
stay green. RQ-64-MVLOWER (#1093): `refusals:` and `lowered legs:`
are pinned EXACTLY — a leg moves from one count to the other only
in the PR that relaxes its guard, together with its oracle vectors.
```
