# ci.yml notes: job `litpool-islands-345`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-71-MUSL (#1349): PROVE the portable release asset before promising it.

`release.yml` only runs on a tag push, so a new target added there is
UNVERIFIED until the tag — and changing the release workflow between an RC
and its tag is the unreviewed late change this process exists to prevent
(v0.70 shipped the 2.39 floor rather than make one). This job builds the
SAME target with the SAME feature set on every PR, and runs the issue's own
two acceptance commands on the result, so the release.yml matrix entry is
verified by construction rather than on the day it matters.

MEASURED on the published v0.70.0 x86_64 asset: `ELF 64-bit LSB pie
executable, dynamically linked, interpreter /lib64/ld-linux-x86-64.so.2`,
max GLIBC_ symbol GLIBC_2.39 — excluding Ubuntu 22.04 (2.35), Debian 12
(2.36), RHEL 9 / AL2023 (2.34), Ubuntu 20.04 (2.31) and Alpine entirely.
These binaries feed the varve `pulseengine` realm's rolling layer, whose
portability is the MAXIMUM floor across its payloads.

Deliberately NOT a required context: it is new, and a required name that has
never run deadlocks merges. It reddens the PR that breaks it, which is the
job's whole purpose.
```

<a id="note-2"></a>
## Note 2

```text
SELF-HOSTED on purpose, for the reason RQ-72-CIPOOL exists and the
maintainer raised during the v0.71 cut. This job compiles the whole
scripts/repro corpus TWICE — once with islands, once with the opt-out —
which is ~400 compiles plus six unicorn emulations. Putting that on
`ubuntu-latest`, which RQ-61-CICAP and the v0.71 measurements both found
saturated while the self-hosted pool idled, would make the queue worse
for every other lane in this file.
```

<a id="note-3"></a>
## Note 3

```text
Self-hosted distro python can be PEP 668 externally-managed, where a
bare `pip install --user` REFUSES — the reason the first version of
this job failed.
Versions are PINNED rather than floating: an oracle whose emulator
moves under it reports a different population next release without
anyone deciding to (the reason the spec-corpus job pins these too).
```

<a id="note-4"></a>
## Note 4

```text
THE DECLINE PIN, now narrowed to the opt-out leg. `emit_literal_pool`
has exactly ONE `return Err` for the #345 condition, so this still
guards `imm12 > 0xFFF` against being loosened into a wrong-address
load — the reason that pin existed and that islands do not change.
```

<a id="note-5"></a>
## Note 5

```text
THE ACCEPT SIDE plus the negative control. Byte-identity across every
corpus module that needs no island is what proves the change is
confined to the shapes it targets; execution is what proves the
islanded code is CORRECT and not merely accepted.
```

<a id="note-6"></a>
## Note 6

```text
THE ORACLE THE FIRST ISLAND FIX OWED. The guard above reasons about
BRANCH offsets; the encode loop also records FOUR others from
`code.len()` (`Bl`, `MovwSym`, `MovtSym`, `LdrSym`), and an island
inserted between the record and the emission left every one of them
pointing INTO the island. Two reproductions compiled at rc=0 on shapes
v0.71 refused loudly. Neither existing leg could see it: byte-identity
compares only modules that need NO island, and the executed module has
no calls and one literal. This reads the invariants off the emitted
ELF — a relocation must land on a BL, a literal load must resolve to a
relocated word — so it checks the bytes against the relocations rather
than consulting the bookkeeping that was wrong.
```

<a id="note-7"></a>
## Note 7

```text
RQ-73-ISLANDPASS (#1331): the EXECUTION gate on a module whose control
flow SPANS an island placement — the shape v0.72 could only refuse.
Deep rather than broad: ONE module, RUN, because the invariant check
above cannot see a branch that is mis-targeted but still lands on an
instruction boundary (such a target IS in the instruction-start set).
Demonstrated, not assumed: with the v0.72 span guard disabled, INV1
PASSED on the emitted object while this gate caught the wrong answer.
RQ-73-SC5 (#345): SC-5 on the FINAL bytes. v0.72's cold review found
`validate_branch_targets` running BEFORE island insertion, so the gate
that claims to cover "the instruction-start set of THE FINAL STREAM"
had narrowed to a PREFIX of the pipeline. #1331 fixed the coordinate
system; this is the demonstration, because moving a call site without
one "would restore the wording and not the guarantee". It DECODES the
emitted .text rather than asking the compiler, and carries a FROZEN
mis-targeted stream it must flag — so it is a gate that has been
watched fail.
```

<a id="note-8"></a>
## Note 8

```text
RQ-76-FALCON (#1318): a value-carrying branch at f32 — the shape behind
SIX of the seven functions the external reporter's `opt.wasm` declined.
The direct selector landed carried values in a CORE register, so a
carried f32 fell through to the INTEGER peek and refused with "invalid
wasm or an unlowered float op reached the integer path". The module is
valid wasm; the diagnostic blamed the reporter for a gap in this
selector, and the i64 sibling arm had been declining honestly since #509.

EXECUTED, not merely compiled. The fix makes the branch edges and the
fall-through rendezvous in a frame slot; a rendezvous that reloads
BEFORE the join label, or stores to a different slot than it reloads,
still COMPILES and returns a plausible float. Both mutations were
applied and both turn this step RED (25 of 60 emulations wrong).
-0.0 is in the argument set because the cheap no-new-instruction copy
is an arithmetic identity, and -0.0 + 0.0 is +0.0 — a `==` comparison
cannot see that, so the comparison is bit-exact.
```

<a id="note-9"></a>
## Note 9

```text
RQ-91-O2FLOAT (#1691): an `if` arm that ends in a br / br_table /
return / unreachable left its dead values on the direct selector's
simulated stack (#1215 cleaned up only a plain block's end), and the
code after the if read a dead arm's register instead of the value
beneath the if: cpetig's `wasm-opt -O2` controller, silent, exit 0.
EXECUTED bit-exact against wasmtime on cortex-m4f/m7/m7dp (relocatable
and image) and cortex-r5 A32, i32/i64/f32/f64, with arity-held
CONTROLS and the loud below-entry-height refusal pinned on every leg.
Unfixed: 788 failures (8 shapes are refused and 15 exports wrong).
```

<a id="note-10"></a>
## Note 10

```text
RQ-88-JESSDIVERGE10 (#1436): a float local's home S/D register was
rewritten by `local.set`/`local.tee` while an earlier `local.get`/
`local.tee` of the SAME local was still on the operand stack naming it
— the float twin of #989. It was the reporter's `ekf#estimate`
divergence (gravity compensation stored +9.81 where wasm stores 0).
EXECUTED bit-exact against wasmtime: straight-line, param-home,
if/block/loop and f64 legs, plus two different-local NEGATIVE
CONTROLS. Unfixed: 88 of 136 vectors wrong.
```

<a id="note-11"></a>
## Note 11

```text
RQ-89-INTALIAS (#1566): the INTEGER twin of #1436 at a control-flow
boundary — an entry pushed before an if/block/loop still naming a
param's home register, the local rewritten on ONE path inside it. The
#989 snapshot ran on the writing path only, so the other path read a
temp nobody filled. EXECUTED against wasmtime with every non-argument
core register poisoned; two different-local / consumed-before NEGATIVE
CONTROLS. Unfixed: 32 of 80 executed vectors wrong + 1 export declined
(VCR-RA-003), 8 of 11 exports.
```
