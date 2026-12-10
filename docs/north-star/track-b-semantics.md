# Track B — semantics

Moved from `CLAUDE.md`. Part of the phased **VCR-\*** rivet program (epic #242,
`artifacts/verified-codegen-roadmap.yaml`); the other tracks are indexed in
[history.md](history.md). Figures are dated measurements at the release named beside them.

- **Track B (semantics):** `VCR-ISA-001` Sail-generated Rocq ISA model —
  approved, Sail/ASL bridge spike landed (92 Qed, `coq/Synth/ARM/SailArmBridge.v`);
  "generate, don't mirror" landed (#667): the shipped `sel_dsl::RULES` table
  EMITS the covered ops' Rocq lowerings
  (`coq/Synth/Synth/VcrSelRulesGenerated.v`, `Module Gen`), and `VcrSelRules.v`
  DEFINES `rule_X := Gen.rule_X` — the generated file is the single model
  source, the 80 correctness Qed are stated directly about it, and a
  selector-table change regenerates `Gen` and breaks the matching proof, so the
  #682 model↔selector drift is unrepresentable at the instruction-sequence level
  for those ops (the interim `VcrSelRulesGenCheck.v` reflexivity gate was
  retired as vacuous/subsumed). `VCR-WASM-001` WasmCert-Coq source semantics —
  phases 1–3 landed: the i32 (19 ops) AND i64 (22 ops) integer fragments
  transcribed from the
  pinned coq9.0-wasm-2.2.0 sources with line-level provenance and proven
  refined by `exec_wasm_instr` (104 Qed, `coq/Synth/WASM/WasmCertBridge.v`;
  all 22 i64 ops carry both op-level and executor-level refinement);
  real external dep nix-feasible, bazel-deferred (roadmap entry).
