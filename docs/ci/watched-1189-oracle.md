# ci.yml notes: job `watched-1189-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-66-WATCHED: the v0.65 mutation survey classified four codegen
decisions UNTESTED — bytes change, the whole named suite stays green.
Each is a specification for an oracle that did not exist; this job
runs the three EXECUTION oracles written to those specifications (the
fourth, the AAPCS dead-at-return set in liveness.rs, is a unit test
and rides `test`). Every one was proven RED on its recorded mutant
(applied with `mutation_survey.py`'s own Edit context manager) and
GREEN on the clean tree before being wired here — the transcripts are
in the RQ-66-WATCHED PR.
  cmn_residual_compare_1189       the direct selector's hand-written
                                  negative-immediate `cmn` compare
                                  table (`I32Eq => EQ` inverted survived)
  i64_result_pair_1189            the optimized path's i64-result
                                  `mov r1, <hi>` epilogue move (deleted
                                  survived)
  self_contained_boot_sweep_1189  EVERY self-contained corpus image
                                  booted through its own shipped
                                  Reset_Handler and executed against
                                  wasmtime (the startup data-copy count
                                  register r2 -> r3 survived: nothing in
                                  the suite booted a shipped startup, and
                                  the one harness that did never asserted
                                  the boot FINISHED). Its first run found
                                  #1240 and #1241.
Each image boots on RAM filled with a pattern: the harness fabricates no memory
contents, so what the exports read is what the artifact's reset path
copied. Known-open findings are pinned by EXACT count inside each
script (#1204, #1211, #1240, #1241, the memory.grow envelope); a pin
that moves in either direction is red.
```

<a id="note-2"></a>
## Note 2

```text
I64TEE (#1713, and the optimized-path half of #1241): every kind of
i64 local round trip — local.set/tee/get of params and non-params,
straight-line, in blocks, ifs and loops (incl. a back-edge read
before the defining write) — executed against wasmtime on
--relocatable cortex-m4 / cortex-m7dp / cortex-r5 (A32) and on the
self-contained cortex-m4 image (optimized and --no-optimize), booted
through its own Reset_Handler. RED on 332a22db: a param copied into a
local lost its high word on every leg, and #1241's three named shapes
were wrong on the optimized image.
```
