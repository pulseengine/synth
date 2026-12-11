# Rocq proof suite — notes

Moved from `CLAUDE.md`, which keeps the key files, the migration notes and the
pinned headline count. `coq/STATUS.md` is the complete coverage matrix.

## Common proof pattern

```coq
Theorem i32_add_correct : forall wstate astate v1 v2 stack',
  wstate.(stack) = VI32 v2 :: VI32 v1 :: stack' ->
  get_reg astate R0 = v1 -> get_reg astate R1 = v2 ->
  exec_wasm_instr I32Add wstate = Some (...) ->
  exists astate',
    exec_program (compile_wasm_to_arm I32Add) astate = Some astate' /\
    get_reg astate' R0 = I32.add v1 v2.
Proof. intros. synth_binop_proof. Qed.
```

## Proof status — the detail behind the headline count

The headline Qed / Admitted count is in `CLAUDE.md` and `coq/STATUS.md`, pinned by
`claims.yaml`; it is not copied here. It carries +2 `admit.` tactics across `coq/Synth/`. The 80 selector-DSL rule theorems
(`VcrSelRules.v`) are stated directly about the GENERATED model (VCR-ISA-001
#667: `rule_X := Gen.rule_X`, single source `VcrSelRulesGenerated.v` emitted
from the shipped `sel_dsl::RULES`); the former 40-lemma `VcrSelRulesGenCheck.v`
reflexivity gate was retired as vacuous once the hand-written mirror was gone
(512 → 472). This count is CI-gated: `claims.yaml` +
`scripts/claim_check.py` re-derive it on every commit — when a proof lands, update
the docs AND `claims.yaml` in the same PR. Proofs are tiered:
T1 (result-correspondence), T2 (existence-only), T3 (admitted). Remaining admits:
2 ArmRefinement.v — 0 division admits
(all four i32 div/rem trap guards discharged against `exec_program_br`, #73)
and 0 i64 admits. (#166: the 2 Compilation.v example admits were discharged
via `vm_compute`; the former CorrectnessSimple.v `i32_const_correct` T3 was
closed in #933 by normalizing `I32Const` at the WASM model boundary — the
theorem as previously stated quantified over un-normalized `Z` representatives
and was false; the reconstruction arithmetic (`movw_movt_reconstruct_Z`,
`i32_const_large_reconstruct`) plus boundary normalization now discharge it;
the 2 ArmRefinement.v admits
are opaque-`sail_exec_instr`-axiom placeholders superseded by `SailArmBridge.v`.)
All i32 AND i64 operations have T1 proofs (i64 T1 parity since v0.11.0).

## Key files

- `Common/Base.v` — Foundational definitions, tactics (`get_set_reg_eq`, etc.)
- `Common/Integers.v` — I32/I64 integer modules (CompCert-style `repr`/`unsigned`/`signed`)
- `Synth/Compilation.v` — The `compile_wasm_to_arm` function mapping WASM ops to ARM instruction sequences
- `Synth/Tactics.v` — Automation: `synth_binop_proof`, `synth_comparison_proof`, `synth_unop_proof`
- `Synth/Correctness*.v` — Per-category correctness proofs
- `ARM/ArmSemantics.v` — ARM instruction execution model
- `WASM/WasmSemantics.v` — WebAssembly stack machine model

## Rocq 9 migration notes

- Use `From Stdlib Require Import ...` (not bare `Require Import ZArith`)
- The stdlib moved to `Stdlib` prefix (e.g., `From Stdlib Require Import Lia`)
- `Require Import` does NOT re-export to dependent files; use `Export` or import directly
- `Z.mod_mod` signature changed — some proofs need reworking
- All `.v` files use `-Q Synth Synth` logical mapping (see `coq/_CoqProject`)
