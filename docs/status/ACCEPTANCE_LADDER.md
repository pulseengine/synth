# Acceptance ladder — re-measured at v0.92

**Re-measured 2026-12-17** on synth at `930ee0fa` (the v0.92 release-prep commit; a debug
`cargo build -p synth-cli` printing `synth 0.92.0`, matching the workspace version), over
the same **243-module reachable corpus** (131 core + 112 components, unique by sha256).
**THE CORPUS MOVED:** `$WORK/corpora/wasm-243` no longer resolves; since a work-volume
scrub the corpus sits at `$WORK/kept-from-work-scrub/corpora/wasm-243`. Its integrity was
re-verified in the same session from `modules/`: `cd
$WORK/kept-from-work-scrub/corpora/wasm-243/modules && shasum -a 256 -c
../MANIFEST.sha256` printed **243 `: OK` lines** (the positive control) and 0 others. The
command is the one under "Reproducing", unchanged except for the corpus path, once per
backend. The v0.92 cold review (F1) found the corpus present while the v0.92 notes said
it was not mounted; this measurement replaces that claim.

**Previous measurement, kept for the delta below:** re-measured 2026-10-16 on synth at `897dbf69` (`synth --version` = `synth 0.87.0`,
matching the workspace version), over the **243-module reachable corpus** (131 core
+ 112 components, unique by sha256). **Every rung on every backend is identical to
the v0.63 measurement** (2026-09-06, `e3a09ac2`): delta 0 everywhere. Corpus
integrity was re-verified in the same session, with the paths relative to
`modules/` as the manifest requires: `cd $WORK/corpora/wasm-243/modules &&
shasum -a 256 -c ../MANIFEST.sha256` exited 0 with **243 `: OK` lines** (the
positive control) and 0 failures. Raw outputs: RQ-88-LADDER10.

> **MEASURED at v0.92 (2026-12-17):** every one of the 112 components now declines
> on every backend, at module level, as the note below expected. The note is kept
> as the record of when the change landed.
>
> **COMPONENT INPUTS NOW DECLINE — RE-MEASUREMENT PENDING (noted 2026-11-08,
> RQ-91-COMPEXPORTS, #1191).** As of this change, every component-encoded input
> (binary layer 1, or component text) is refused at MODULE LEVEL, on every
> backend and mode, before decode: synth had been decoding a component as one
> flattened core module, which exported internal interfaces, omitted declared
> ones and, on a measured shape, bound an export to the wrong function body.
> The last per-stratum figures on record, v0.62's (RQ-62-REACH, `ae92a35f`),
> accepted **6 / 5 / 5 of the 112 components** on arm / riscv / aarch64; those
> are EXPECTED to become declines, which lowers the rungs above by up to that
> many. This is NOT a measured figure: the rungs in this table were NOT
> re-measured for this change, because `$WORK/corpora/wasm-243` was not
> mounted. Re-measurement is pending until it is; until then, cite the table
> above WITH this note.

> **THE CORPUS IS EXTERNAL TO THIS REPO, AND IT IS REACHABLE.** `corpora/` is not
> tracked here; the corpus lives at `$WORK/corpora/wasm-243`, on a work
> volume of the release machine that is not always mounted (mounted 2026-10-20;
> not mounted 2026-10-22). v0.78–v0.81 recorded the ladder as BLOCKED on a remote
> host refusing every offered auth method, and v0.82–v0.87 on its
> `authorized_keys`. That disposition was CARRIED, not measured: the
> corpus sat at its last-known path, verifying, throughout. The first re-check in
> v0.87 printed ZERO OK because it ran from the corpus root instead of `modules/`
> — so a re-check of this corpus needs the positive control above, not just an
> exit code. A blocked disposition goes stale like any other number.
>
> Every rung below carries the measurement date and commit in this header and
> MUST be cited with them — a ladder figure quoted without its date is the #1286
> defect.

Produced by `scripts/repro/partial_census_1017.py --ladder`. Rungs are reported
**separately and never summed into one rate** — see "Why a ladder" below.

## The ladder

At v0.92 (2026-12-17, `930ee0fa`, synth 0.92.0), over all 243 modules:

| backend | default | +embedder-ack | +allow-skipped | +no-optimize | NEVER |
|---------|---------|---------------|----------------|--------------|-------|
| **arm** | 21 (8.6 %) | **+44 → 65 (26.7 %)** | +0 | +0 | 178 |
| **riscv** | 59 (24.3 %) | +0 | +2 | +0 | 182 |
| **aarch64** | 64 (26.3 %) | +0 | +2 | +0 | 177 |

The core stratum alone (131 modules): arm 21 / +44 → 65 / +0 / +0 / 66 NEVER; riscv
59 / +0 / +2 / +0 / 70; aarch64 64 / +0 / +2 / +0 / 65. The component stratum (112):
0 accepted on every backend, 112 NEVER (component input refused, #1191).

Previous measurement (v0.88: 2026-10-16, `897dbf69`, synth 0.87.0; identical to v0.63):

| backend | default | +embedder-ack | +allow-skipped | +no-optimize | NEVER |
|---------|---------|---------------|----------------|--------------|-------|
| **arm** | 27 (11.1 %) | **+72 → 99 (40.7 %)** | +3 | +0 | 141 |
| **riscv** | 50 (20.6 %) | +0 | +11 | +0 | 182 |
| **aarch64** | 49 (20.2 %) | +0 | +1 | +0 | 193 |

**ARM FELL from 99 to 65 accepted.** At v0.92 56 of the 66 core NEVER modules decline
at module level with `A32 branch resolution (#1639): size probe failed: ...
encode_operand2: immediate ... is not an ARM32 rotated immediate`. Remember that this
ladder's `arm` rung compiles **A32**, not Cortex-M Thumb-2 (`-b arm` with no
`--target`). The refusal is older than v0.92: 4 of the 56 were sampled, and each is
refused the same way by the v0.91.0 binary (06291e03), by 32311983 and by 2be978bd. So
it arrived between v0.88's measurement and v0.91.0. It was not attributed further and
the other 52 were not sampled. The rest of the fall is not attributed either. The v0.88
measurement did not split core from components. The last per-stratum figures, v0.62's,
had 6 components accepted on arm and 5 each on riscv and aarch64, and all components now
decline (#1191). By default accepts, riscv moves 50 to 59 and aarch64 49 to 64; their
`+allow-skipped` rungs move 11 to 2 and 1 to 2. 2 core modules per backend are now refused as invalid
(`unexpected end-of-file`): input validation (#1207, v0.92) now refuses these two
corpus files before decode.

- **default** — `--all-exports --relocatable`, no other flags. What a consumer
  gets with no knowledge of the embedder contract.
- **+embedder-ack** — `--embedder-data-init --embedder-global-init`. The
  consumer ACKNOWLEDGES an embedder obligation. These modules compile today.
- **+allow-skipped** — `--allow-skipped-exports`. **Categorically different: a
  PARTIAL object is a third state, not a pass.** Counted, labelled, and never
  folded into accepts.
- **+no-optimize** — **STRUCTURALLY INERT under this base invocation, and not
  a measured negative.** Every rung runs `--relocatable`, and
  `arm_backend.rs:990` selects the direct path on
  `no_optimize || relocatable || …`, so the flag changes nothing on ARM here;
  riscv and aarch64 never read it at all. "+0" is the only value this rung can
  report. **Nothing about the two `#197` selector paths follows from it** —
  the optimized ARM selector is never reached by this ladder. Measuring that
  needs a run WITHOUT `--relocatable`, which is a different ABI and a
  different measurement. Kept and labelled rather than deleted, because a rung
  that cannot move is the checker-that-cannot-fail class this release spent
  its scope finding, here in a measurement harness.

## Why a ladder, and not one number

v0.62 published `arm 11 %, riscv 16 %, aarch64 19 %` measured with ONE fixed
invocation. On arm that under-reports by a factor of **3.7**: 27 modules become
99 the moment the embedder obligation is acknowledged.

`--embedder-data-init` / `--embedder-global-init` are **not a feature switch**.
They are the `#952`/`#1041`/`#1052` honest-refusal pattern: synth refuses to
emit an object whose data or globals the embedder must initialise unless the
caller states that it will. Counting those refusals as "cannot compile" says
synth cannot do work it demonstrably can.

**This does NOT mean the flags should be default** — see `RQ-63-ACKDEFAULT`.
The refusal is correct; only the reporting was wrong.

## What moved this release, and what did not

Against v0.62's census on the same corpus:

| backend | v0.62 | v0.63 | delta | cause |
|---|---|---|---|---|
| arm | 27 | 27 | **+0** | `RQ-63-ARMI64OFF` cleared its 46-module blocker and gained **zero** reach — all 46 landed on the next rung |
| riscv | 40 | 50 | **+10** | `RQ-63-RVGLOBAL` |
| aarch64 | 46 | 49 | **+3** | `RQ-63-A64STACK` |

**A BLOCKER COUNT IS NOT A REACH ESTIMATE.** The census records only the FIRST
decline per function, so clearing a top blocker does not add its count — it
reveals the next layer. All three v0.63 lanes reported this independently, and
the full corpus confirms it: `RQ-63-A64STACK` cleared 77 modules and gained 3;
`RQ-63-ARMI64OFF` cleared 46 and gained 0. Any plan built on primary-blocker
counts systematically overestimates every fix.

The clearest instance: **aarch64's `MemoryCopy` went 45 → 106 modules without
anyone touching `MemoryCopy`.** Those modules were always blocked by it, hidden
behind an earlier decline.

## NEVER buckets at v0.92 (2026-12-17, `930ee0fa`)

By primary blocker, over all 243 modules, as the instrument printed them (each table's
rows sum to its NEVER count; the instrument asserts it):

| arm (178) | riscv (182) | aarch64 (177) |
|---|---|---|
| 112 component input (#1191) | 112 component input (#1191) | 112 component input (#1191) |
| 56 A32 branch resolution (#1639): `encode_operand2` non-rotated immediate | 48 `CallIndirect` unsupported in the RV32 skeleton | 54 value-stack too deep (GP temp regs exhausted) |
| 6 `GI-FPU-002` scalar f64 | 13 `LocalGet` unsupported in the RV32 skeleton | 7 `br_table` exceeds the compare-chain threshold |
| 2 invalid module (truncated file) | 4 `I32Clz` unsupported in the RV32 skeleton | 2 invalid module (truncated file) |
| 1 A32 branch resolution (#1639): `LdrSym` literal pool | 2 invalid module (truncated file) | 1 multi-memory (#406) |
| 1 no exported functions | 1 `br_table` exceeds the compare-chain threshold | 1 no exported functions |
| | 1 multi-memory (#406) | |
| | 1 no exported functions | |

The sections below are the v0.63 / v0.88 measurement and are kept as history.

## NEVER buckets — the real capability gaps (v0.63 / v0.88 measurement)

Attributed from the MOST PERMISSIVE invocation, so a blocker surviving every
flag is a genuine gap and not a missing acknowledgement.

### arm (141)
| n | blocker |
|---|---------|
| 71 | register exhaustion — no free callee-saved register to hold a call result while reloading a preserved param |
| 41 | `#929` AAPCS: an i64 call argument needs an even-aligned register PAIR |
| 7 | start section — no backend invokes it |
| 5 | `rule_i32_rotl` side condition |
| 4 | `call_indirect` type/table mismatch |
| 4 | `encode_operand2` non-rotated immediate |
| 3 | `GI-FPU-002` scalar f32 without an FPU |

#### arm (141), re-attributed under RQ-64-HISTOGRAM (#1159, v0.64)

The table above is the v0.63 measurement as its instrument printed it. That
instrument did not mask HEX payloads, so `encode_operand2`'s non-rotated
immediates fragmented one row per value (`0x624` 4, `0x5dc` 1) and — the
under-ranking one level down — inside four more modules each fragment lost
`_modal()`'s plurality vote to a cause that happened to carry no varying
payload (`yolo_inference_{release,debug}`: 84 functions across ~20 immediates,
largest fragment 6, vs 58 for `GI-FPU-002`). Same binary, same corpus, rungs
identical (27 / 72 / 3 / 141), only the bucketing fixed:

| n | blocker |
|---|---------|
| 70 | register exhaustion — no free callee-saved register to hold a call result while reloading a preserved param |
| 40 | `#929` AAPCS: an i64 call argument needs an even-aligned register PAIR |
| **9** | **`encode_operand2` non-rotated immediate** — was 4 + 1 in two rows, plus four modules attributed elsewhere; rank 5 → 3 |
| 7 | start section — no backend invokes it |
| 5 | `rule_i32_rotl` side condition |
| 4 | `call_indirect` type/table mismatch |
| 2 | WASM decode failure |
| 1 | `GI-FPU-002` scalar f32 without an FPU — was 3 |
| 1 · 1 · 1 | `call_indirect` type-id sidecar · `LdrSym` Thumb-2-only · no exports |

The riscv and aarch64 tables below are unchanged: their records carry no hex
payload, so the fix is a no-op there by construction. The instrument now
asserts on every run that its printed rows sum to the modules they rank, and
its `--self-test` (the two shapes above, a negative control) is CI-wired.

Three totals for the same bucket exist and only one is the tool's: the v0.63
table above transcribes 7 of the instrument's 12 rows (135 of 141); a pre-fix
listing reviewed during v0.64 transcribed 9 (138); the instrument printed all
12 (141) — replayed over the exact NEVER set, both v0.63.0's and main's
pre-fix script print twelve rows. Those shortfalls are transcription, not
tooling; the `12 rows sum to 141 = 141 modules ranked` line the report now
prints is there so the next transcription can be checked against it.

### riscv (182)

> **RE-MEASURED at v0.92 (2026-12-17):** neither the 62-module memory-offset row nor
> the `Call` row appears among the v0.92 riscv NEVER buckets above. The note below is
> kept as history.
>
> **NOT RE-MEASURED since v0.92's #1254 / #1724 (noted 2026-11-21).** RV32 now
> LOWERS a memarg offset past the 12-bit immediate (the 62-module row below)
> and a call inside a control frame with values beneath its arguments (part of
> the 18-module `Call` row; other `Call` declines — more than 8 arguments, an
> i64 argument, multi-value — remain). The rows are the v0.63/v0.88 measurement
> and are NOT corrected: how many of those modules now compile, or hit their
> next blocker, is unmeasured, because the corpus was not mounted. Cite them
> with this note.

| n | blocker |
|---|---------|
| 62 | immediate too large for memory offset |
| 51 | multi-memory `#406` — no per-memory base lowering |
| 30 | `call_indirect` unsupported in the RV32 skeleton |
| 18 | `Call` unsupported in the RV32 skeleton |
| 7 | start section |
| 6 | non-contiguous global index space |

### aarch64 (193)
| n | blocker |
|---|---------|
| 106 | `MemoryCopy` |
| 51 | multi-memory `#406` |
| 22 | active data segments not materialised |
| 7 | start section |
| 2 | `MemoryFill` |

## One cross-backend observation worth recording

riscv's top blocker at that measurement — *"immediate too large for memory
offset"* (62 modules; LOWERED since v0.92 #1254, not re-measured, see the note
on the riscv table) — is the **same class** as the A32 defect `#1167` this
release fixed. The two
backends handled it oppositely: **RV32 declines loudly; A32 silently masked the
offset and emitted a wrong address at exit 0.** Identical gap, and only one of
them was a miscompile. The loud one cost acceptance; the silent one cost
correctness.

## Reproducing

```sh
python3 scripts/repro/partial_census_1017.py \
  --synth ./target/debug/synth --backend <arm|riscv|aarch64> \
  --ladder --json ladder.json <corpus-root>
```

The corpus is not carried by CI (243 modules, 426 MB); the manifest pins it by
sha256 so a re-run is checkable. `<corpus-root>` is
`$WORK/kept-from-work-scrub/corpora/wasm-243` since the v0.92 measurement; the earlier
`$WORK/corpora/wasm-243` no longer resolves.
