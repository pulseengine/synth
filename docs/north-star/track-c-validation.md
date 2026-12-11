# Track C — validation

Moved from `CLAUDE.md`. Part of the phased **VCR-\*** rivet program (epic #242,
`artifacts/verified-codegen-roadmap.yaml`); the other tracks are indexed in
[history.md](history.md). Figures are dated measurements at the release named beside them.

- **Track C (validation):** the differential oracles are CI-gated jobs
  (cmp-select, RV32 shift-fold/const-addr-fold, callee-saved, spill-frame,
  symtab-based frozen-fixture differentials). `VCR-VER-003` (#777, implemented
  v0.46; phase 2 v0.47) is a per-compilation *static-data addressing* validator
  (`synth_core::static_data_addr`): for every static-data reloc it proves the
  bytes the packed `.data` serves equal the runtime-image bytes (overlapping
  active segments applied later-wins), hard-erroring the compile on the #757
  wrong-segment miscompile. Concrete byte-equality (not SMT), unconditional
  (runs in the default `--features riscv` build), red-first gated (same
  validator Mismatch on `.position()` / Consistent on `.rposition()`).
  Phase 2 (#777 follow-ups): conservative multi-byte SPAN validation against
  the shipped init blob on the mixed split (the staggered-overlap straddle is
  refused with a span diagnostic); the self-contained `--cortex-m` #758 ROM
  image is packed by a shared later-wins packer and validated unconditionally;
  RV32 active data segments SHIP since v0.48 (#798): sparse `.wasm_data`
  records ([off][len][bytes], declaration order) placed in flash by the
  generated linker.ld and byte-copied to `__linear_memory_base + off` by the
  generated startup at reset — the emitted blob is READ BACK and
  validate_served_image hard-errors the compile on any served/runtime
  disagreement (the v0.47 warning is gone; the de-vacuated control_step
  differential + a full-boot unicorn oracle gate it); AArch64 ships memory 0's
  active segments since v0.92 (plan B step 2, #851) in the same record
  format, inside a `__synth_init_memory(base)` entry the embedder calls once
  (base in x0; there is no startup on that path) — `data_init::plan` reads
  the emitted body back (decodes its `adr`, `served_image_from_records`) and
  hard-errors on any served/runtime disagreement, a segment past memory 0's
  initial size is refused, and the kiln oracle
  (`aarch64_data_segments_kiln_oracle.rs`) executes the initializer.
- **Gate `VCR-VER-001`:** DEMONSTRATED (implemented, evidence in
  `scripts/repro/vcr_ver_001_gate.md`) — the v0.11.20 reciprocal-mult
  cost-gate was deleted outright (PR #322, differential bit-identical); the
  #496 exhaustion decline is revertable behind `SYNTH_SPILL_ON_EXHAUST`
  (red case green, anchors byte-identical, declines 14→8) with the flip
  held on a measured i32-shape cycle regression (missing capability:
  post-exhaustion code quality on the optimized path).
