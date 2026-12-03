# ci.yml notes: job `selector-parity-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-65-PARITY (#197). synth ships TWO lowering paths over the same WASM
semantics — the optimized `ir_to_arm` path and the direct
`select_with_stack` path — and until this job they had never been
compared. Every module in tests/wast/ + the official spec test suite is
compiled BOTH ways (default vs --no-optimize, otherwise identical) and
every assertion both images accept is executed on both, through each
image's OWN shipped Reset_Handler under unicorn, and held to wasmtime.
The first run found #1203 (fixed with it), #1204, #1205, #1206 — all
silent, exit-0, default-configuration miscompiles the direct-only #928
oracle could not see. Every open finding is PINNED by exact count inside
the script (a pin that moves is red), so this job is green only when
the divergence set is exactly the recorded one. RQ-65-DECLINE (v0.65)
is the first pin movement: #1205, #1208 and #1213 became declines, and
their pins were removed in the same PR — the moving pin was the
red-first evidence.

`submodules: recursive` is load-bearing: the spec suite is a submodule
and the script hard-fails on an empty corpus rather than passing 0/0.
```

<a id="note-2"></a>
## Note 2

```text
The exact-count pins inside the script are measured against ONE
reference engine. wasmtime-py 46 could not parse the suite's
br_table.wast (module declined, 125 assertions never ran); 48
parses it and found five more shared-wrong shapes. A floating
`pip install wasmtime` would move the pinned population on the
next release — pin it, and move the pin deliberately.
```
