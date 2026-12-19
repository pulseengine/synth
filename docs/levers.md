# Environment levers (`SYNTH_*`)

The compiler reads a set of `SYNTH_*` environment variables ("levers") that are
not command-line flags: opt-outs for optimisations that ship on, opt-ins for
work that ships off, debug and statistics output, solver budgets, test seams
and one tool path. This page documents every one of them.

**This page is checked against the source.** The CI job `lever-docs` runs
`cargo run -p synth-oracle --bin lever-docs`, which scans `crates/*/src/**/*.rs`
and `crates/*/build.rs` for every `SYNTH_*` name in non-test code and fails when
a name has no `###` entry below, or when an entry names a lever no non-test code
mentions any more. The scanner's rules and limits are in the header comment of
`crates/synth-oracle/src/bin/lever-docs.rs`; `lever-docs --list` prints the
derived names. The checker pins the SET of levers, not the prose: the value
grammar and effect described per entry are hand-written from the code at the
time of writing, so re-read the named function when it matters.

Read this first if you are asking "can an environment variable change the
bytes I ship?". The answer is the **Emitted bytes** line of each entry and the
inventory table. A lever that says `yes` changes the compiled object; `no`
means stderr output, a refusal, or a verification budget only. No lever is read
by the AArch64, x86-64, aWsm or Wasker backends; every lever below is read by
the ARM (Thumb-2 / A32) backend and its synthesis crate, the RISC-V backend,
the `synth` CLI or `synth-verify`.

## How a value is read

The spelling of the read, not the lever's name, decides what a value means.
Three shapes exist in the tree, and they are not interchangeable:

- **Presence** (`var(..).is_ok()`, `var(..).is_err()`, `var_os(..).is_some()`):
  only whether the variable is set matters. `SYNTH_NO_STACK_FWD=0` and
  `SYNTH_NO_STACK_FWD=` (empty) both count as SET. For the `.is_ok()` /
  `.is_err()` forms a value that is not valid UTF-8 reads as unset; the
  `var_os` forms see it as set.
- **Enable unless `0`** (`is_ok_and(|v| v != "0")`): unset and `0` are off;
  any other value, including empty, is on.
- **Disable on exactly `0`** (`is_ok_and(|v| v == "0")`, or
  `map_or(true, |v| v != "0")` for `SYNTH_RANGE_REALLOC`): only the single
  character `0` turns the pass off; unset, empty, `1` and everything else leave
  it on.
- A numeric budget (`parse::<u64>()`): a value that does not parse is silently
  ignored and the default applies.

The `NO_` prefix names a lever's polarity, not its value shape: the `SYNTH_NO_*`
levers below are presence levers, so writing `=0` does NOT leave the pass on.

Every lever name set in the process environment is also recorded when the CLI
writes an SBOM: `synth_core::sbom::synth_build_environment` scans the whole
environment for the prefix `SYNTH_` and the SBOM carries each as a
`synth:build-env:<NAME>` property with its value (#1293). That generic
prefix scan reads every `SYNTH_*` variable, including ones this page does not
list; it changes no emitted code.

One lever is read only by test code and therefore has no entry: `SYNTH_SEL_DSL_REGEN`
(the `sel_dsl` regeneration test in `synth-synthesis`; it rewrites the generated
Rocq lowering file and does nothing in the compiler).

## Inventory

The inventory is the same set as the entries below (the checker enforces both
directions). "Emitted bytes" is whether setting the lever, to a value that
changes its behaviour, can change the compiled output.

| Lever | Class | Emitted bytes |
|---|---|---|
| `SYNTH_A64_FRAME_LOCALS` | default-on optimisation opt-out | yes |
| `SYNTH_ABI_CONTRACT_AUDIT` | debug / statistics output | no |
| `SYNTH_ALIAS_DEBUG` | debug / statistics output | no |
| `SYNTH_BASE_CSE` | default-on optimisation opt-out | yes |
| `SYNTH_CONST_CSE` | default-on optimisation opt-out | yes |
| `SYNTH_DEAD_FRAME_ELIM` | default-on optimisation opt-out | yes |
| `SYNTH_FACT_SPEC` | opt-in experimental | yes, only when the module carries a `wsc.facts` section |
| `SYNTH_FACT_SPEC_FORCE_ADMIT` | test-only plant (debug builds) | yes, unsoundly, by design |
| `SYNTH_FUSE_STATS` | debug / statistics output | no |
| `SYNTH_GRAPH_ALLOC` | opt-in experimental | yes |
| `SYNTH_GRAPH_ALLOC_DUMP` | debug / statistics output | no |
| `SYNTH_GRAPH_ALLOC_FORCE` | test-only plant | yes |
| `SYNTH_GRAPH_ALLOC_STATS` | debug / statistics output | no |
| `SYNTH_HOME_ALIAS_AUDIT` | debug / statistics output (can refuse a compile) | no, on any compile that succeeds |
| `SYNTH_NO_CMP_SELECT_FUSE` | default-on optimisation opt-out | yes |
| `SYNTH_NO_IMM_SHIFT_FOLD` | default-on optimisation opt-out | yes |
| `SYNTH_NO_LITPOOL_ISLANDS` | default-on optimisation opt-out | yes |
| `SYNTH_NO_LOCAL_PROMOTE` | default-on optimisation opt-out | yes |
| `SYNTH_NO_NZCV_VERIFY` | default-on check opt-out | no, except that it lets through a stream the check would have refused |
| `SYNTH_NO_STACK_FWD` | default-on optimisation opt-out | yes |
| `SYNTH_OUTLINE_TRAPS` | opt-in experimental | yes |
| `SYNTH_NZCV_SELFTEST_PLANT` | test-only plant (debug builds) | no (makes the check refuse) |
| `SYNTH_OBJDUMP` | tool path | no |
| `SYNTH_ORDEAL_DEADLINE_MS` | verification budget | no, except through fact-spec admission |
| `SYNTH_ORDEAL_MAX_CONFLICTS` | verification budget | no, except through fact-spec admission |
| `SYNTH_PATH_DEBUG` | debug / statistics output | no |
| `SYNTH_POSTEX_DEBUG` | debug / statistics output | no |
| `SYNTH_RA003_VERBOSE` | debug / statistics output | no |
| `SYNTH_RANGE_REALLOC` | default-on optimisation opt-out | yes |
| `SYNTH_REALLOC_STATS` | debug / statistics output | no |
| `SYNTH_RECOVERY_STATS` | debug / statistics output | no |
| `SYNTH_RV_ADDR_FOLD` | opt-in experimental | yes |
| `SYNTH_RV_CMP_SELECT` | default-on optimisation opt-out | yes |
| `SYNTH_RV_LOCAL_PROMO` | default-on optimisation opt-out | yes |
| `SYNTH_RV_SHIFT_FOLD` | default-on optimisation opt-out | yes |
| `SYNTH_SHADOW_ALLOC` | debug / statistics output | no |
| `SYNTH_SHIFT_MASK_ELIDE` | default-on optimisation opt-out | yes |
| `SYNTH_SOLVER_DIFF` | verification budget (differential oracle) | no |
| `SYNTH_SPILL_ON_EXHAUST` | opt-in experimental | yes |
| `SYNTH_SPILL_REALLOC` | default-on optimisation opt-out | yes |
| `SYNTH_SPILL_REPORT` | debug / statistics output | no |
| `SYNTH_UXTH_FOLD` | default-on optimisation opt-out | yes |
| `SYNTH_VALIDATOR_DEBUG` | debug / statistics output | no |

## Default-on optimisation opt-outs

These passes ship on. Setting the lever as described switches the pass off and
restores the bytes from before the pass existed (or before it was flipped on).
Each is a byte-changing switch: a build with one set is a different build, and
the SBOM records it. "Byte-changing" is a statement about the output, not about
whether the result is still correct; the correctness evidence for each pass is
in the documents the entry cites, not on this page.

### `SYNTH_A64_FRAME_LOCALS`

- **Read by:** `synth-backend-aarch64`, `backend::module_ctx` (`FRAME_LOCALS_ENV`).
- **Grammar:** presence (`var_os(..).is_none()` selects register homes); any
  value, including `0`, disables.
- **Unset:** AArch64 integer locals live in callee-saved register homes
  (RQ-92-A64REGLOCAL).
- **Effect:** with it set every local stays in a frame slot, and the object is
  byte-identical to the one emitted before register homes existed.
- **Emitted bytes:** yes (AArch64 only).
- **Also documented:** `artifacts/release-v0.92/RQ-92-A64REGLOCAL.yaml`;
  `docs/embedder-abi-relocatable-aarch64.md`.

### `SYNTH_NO_LOCAL_PROMOTE`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`var(..).is_err()`); any value, including `0`, disables.
- **Unset:** i32 local promotion into registers is on.
- **Effect:** with it set the first rung of the register-exhaustion recovery
  ladder (promotion on) is skipped and the function is lowered with frame-slot
  locals. Promotion also falls back to off by itself when a function exhausts
  registers with it on, so the lever matters when you want the frame-slot
  lowering unconditionally.
- **Emitted bytes:** yes.
- **Also documented:** `CHANGELOG.md` (v0.12 / v0.13 entries).

### `SYNTH_NO_LITPOOL_ISLANDS`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`var_os(..).is_some()`).
- **Unset:** literal pools are placed in islands (RQ-72-ISLANDS, #345).
- **Effect:** with it set the pool is emitted as one block at the end of the
  function, as before islands existed. Read before the label fixed point
  because pool placement is part of that fixed point.
- **Emitted bytes:** yes (Thumb-2 only; the placement logic is Thumb-2).
- **Also documented:** `CHANGELOG.md`.

### `SYNTH_OUTLINE_TRAPS`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`;
  `synth-backend-riscv`, `trap_layout::enabled` (both selection runs in
  `backend.rs`).
- **Grammar:** presence (`var_os(..).is_some()`).
- **Unset:** every inline trap guard keeps its shape, so the in-range path
  takes a branch (ARM `B<c> +0; UDF`, RV32 `b<c> Lok; ebreak`) or a jump
  (RV32 bounds guard `bltu ..., Lt; j Lok; Lt: ebreak`).
- **Effect:** PROTOTYPE (#1856). Each guard's trap moves after the
  function's last instruction (one per guard), so the in-range path falls
  through a not-taken branch.
  - **ARM:** ARMv7-M Thumb-2 only. The pass first turns every positional
    branch of the function into a label branch; if any does not resolve to
    one instruction start, the function is left unchanged. ARMv6-M and A32
    are not rewritten.
  - **RV32:** the bounds guard also loses its `j`. A guard whose trap might
    land beyond B-type reach (+4094 B) stays inline.
  - **AArch64:** not rewritten.
- **Emitted bytes:** yes (ARM Thumb-2 and RV32).
- **WCET:** the ARM bound prices a conditional branch whose emitted target is
  a `UDF` as not taken (1 cycle instead of 4), in a function that has a
  return. This holds with or without the lever: it also covers a branch to an
  inline wasm `unreachable`. With the lever set, every outlined guard
  qualifies. The soundness argument is on `wcet::trap_branch_pricing`.
- **Also documented:** `outline_trap_guards` in `arm_backend.rs`, and
  `synth-backend-riscv/src/trap_layout.rs`.

### `SYNTH_NO_CMP_SELECT_FUSE`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** presence (`var(..).is_err()` selects the fusion).
- **Unset:** `select` fed by a compare is fused to predicated moves.
- **Effect:** with it set the pre-fusion lowering is used.
- **Emitted bytes:** yes.
- **Also documented:** the comment at the read site; `CHANGELOG.md`.

### `SYNTH_NO_STACK_FWD`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** presence (`var(..).is_err()`); `=0` still disables.
- **Unset:** a frame reload that follows a store of the same slot becomes a
  register move.
- **Effect:** with it set the frame-resident bytes are kept.
- **Emitted bytes:** yes.
- **Also documented:** `docs/ci/frame-slot-dce-242-oracle.md`; `CHANGELOG.md`.

### `SYNTH_NO_IMM_SHIFT_FOLD`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** presence (`var(..).is_err()`); `=0` still disables.
- **Unset:** a shift by a constant folds to the immediate-shift form.
- **Effect:** with it set the constant is materialised and a register-shift is used.
- **Emitted bytes:** yes.
- **Also documented:** the comment at the read site; `CHANGELOG.md`.

### `SYNTH_RANGE_REALLOC`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** disable on exactly `0` (`map_or(true, |v| v != "0")` is the
  on-condition, so any value other than `0`, including empty, leaves it on).
- **Unset:** range re-allocation of straight-line segments is on.
- **Effect:** with `0` the verified segment re-allocation pass does not run, and
  neither does the callee-saved-save shrink that follows it.
- **Emitted bytes:** yes.
- **Also documented:** the comment at the read site; `CHANGELOG.md`.

### `SYNTH_SPILL_REALLOC`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** disable on exactly `0`.
- **Unset:** the post-exhaustion spill re-allocation pass is on (VCR-RA-001,
  default-on since v0.24.0 per `CLAUDE.md`). It never runs on ARMv6-M
  (`IsaVariant::Thumb`), whatever the value.
- **Effect:** with `0` the pass is skipped and frame values stay in their slots.
- **Emitted bytes:** yes.
- **Also documented:** `CLAUDE.md` (Track A); `CHANGELOG.md`.

### `SYNTH_DEAD_FRAME_ELIM`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** disable on exactly `0`.
- **Unset:** dead frame stores are eliminated.
- **Effect:** with `0` the pre-flip bytes are restored.
- **Emitted bytes:** yes.
- **Also documented:** the comment at the read site (gated by
  `frozen_codegen_bytes.rs`); `CHANGELOG.md`.

### `SYNTH_SHIFT_MASK_ELIDE`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** disable on exactly `0`.
- **Unset:** a provably redundant `and #0x1f` before a variable shift is dropped.
- **Effect:** with `0` the mask is kept everywhere.
- **Emitted bytes:** yes.
- **Also documented:** `docs/ci/trap-semantics-oracle.md`; `CHANGELOG.md`.

### `SYNTH_UXTH_FOLD`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** disable on exactly `0`.
- **Unset:** a mask-and that equals a zero-extension is folded to `uxth`/`uxtb`.
- **Effect:** with `0` the pre-flip bytes are restored.
- **Emitted bytes:** yes.
- **Also documented:** the comment at the read site; `CHANGELOG.md`.

### `SYNTH_CONST_CSE`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** disable on exactly `0`.
- **Unset:** constant common-subexpression elimination is on, except that it
  always declines while any `--volatile-segment` range is marked, whatever the
  value.
- **Effect:** with `0` every constant is rematerialised at each use.
- **Emitted bytes:** yes.
- **Also documented:** `docs/ci/const-cse-242-oracle.md`; `CHANGELOG.md`.

### `SYNTH_BASE_CSE`

- **Read by:** `synth-synthesis`, `optimizer_bridge::ir_to_arm_impl`.
- **Grammar:** disable on exactly `0`.
- **Unset:** the base-address CSE planner runs. It does not run while software
  bounds checks are active (`--safety-bounds software`), whatever the value, and
  it excludes accesses inside a marked volatile range.
- **Effect:** with `0` the planner is skipped and each access keeps its own
  address materialisation.
- **Emitted bytes:** yes.
- **Also documented:** `docs/ci/spill-frame-499-oracle.md`; `CHANGELOG.md`.

### `SYNTH_RV_LOCAL_PROMO`

- **Read by:** `synth-backend-riscv`, `selector::select_with_declared_locals`.
- **Grammar:** disable on exactly `0`.
- **Unset:** RV32 local promotion, gated by a measured size decision, is on.
- **Effect:** with `0` local promotion is never consulted.
- **Emitted bytes:** yes (RV32 only).
- **Also documented:** the comment at the read site (gated by `frozen_codegen_bytes.rs`); `CHANGELOG.md`.

### `SYNTH_RV_CMP_SELECT`

- **Read by:** `synth-backend-riscv`, `selector::select_with_declared_locals`.
- **Grammar:** disable on exactly `0`.
- **Unset:** RV32 compare-to-select fusion is on.
- **Effect:** with `0` `select` takes the branch-on-boolean lowering.
- **Emitted bytes:** yes (RV32 only).
- **Also documented:** the comment at the read site; `CHANGELOG.md`.

### `SYNTH_RV_SHIFT_FOLD`

- **Read by:** `synth-backend-riscv`, `selector::select_attempt`.
- **Grammar:** disable on exactly `0`.
- **Unset:** RV32 constant-shift folding runs after the epilogue exists.
- **Effect:** with `0` the pre-flip bytes are restored.
- **Emitted bytes:** yes (RV32 only).
- **Also documented:** `docs/ci/rv32-shift-fold-oracle.md`; `CHANGELOG.md`.

### `SYNTH_NO_NZCV_VERIFY`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`var_os(..).is_some()`).
- **Unset:** the NZCV-liveness check over the emitted Thumb bytes runs on ARMv7-M
  (it always runs on ARMv6-M; this lever does not reach it).
- **Effect:** with it set the check is skipped on ARMv7-M and a one-time
  `warning: SYNTH_NO_NZCV_VERIFY is set` line is printed to stderr. The check is
  read-only, so on any input it accepts the bytes are the same either way; on an
  input it would refuse, setting the lever yields an object instead of an error.
  It is an escape hatch for a false rejection (RQ-91-M0FLAGS, #1301).
- **Emitted bytes:** no for accepted input; see above for refused input.
- **Also documented:** the comment at the read site; `crates/synth-cli/tests/nzcv_verifier_wiring_1301.rs` pins its wiring.

## Opt-in experimental levers

These ship off. With the lever unset the compiler's output is the shipping
output.

### `SYNTH_GRAPH_ALLOC`

- **Read by:** `synth-synthesis`, `graph_alloc::enabled`, consulted from
  `arm_backend::compile_wasm_to_arm`.
- **Grammar:** enable unless `0` (`is_ok_and(|v| v != "0")`); unset or `0` is off.
- **Unset:** the shipping allocator only; the graph-colouring module is not called.
- **Effect:** a validated whole-function colouring is offered and ships only
  when its final-byte size is strictly smaller than the shipping allocation's;
  any decline keeps the shipping bytes.
- **Emitted bytes:** yes, when a colouring is accepted.
- **Also documented:** `CHANGELOG.md`; `docs/ci/trap-semantics-oracle.md` and
  `docs/ci/mutation-survey-discrimination.md` mention it.

### `SYNTH_SPILL_ON_EXHAUST`

- **Read by:** `synth-synthesis`, `optimizer_bridge::spill_on_exhaust_enabled`
  (a test-only API setter takes precedence over the environment).
- **Grammar:** presence (`var(..).is_ok()`); **`=0` ENABLES it.**
- **Unset:** register-pool exhaustion declines the function to the direct selector.
- **Effect:** allocation-time spilling replaces that decline. Held off pending
  silicon numbers (#580).
- **Emitted bytes:** yes, for functions that would otherwise be declined.
- **Also documented:** `README.md` ("Spill-on-exhaustion is opt-in"),
  `CLAUDE.md` (Track A, gate `VCR-VER-001`), `CHANGELOG.md`.

### `SYNTH_FACT_SPEC`

- **Read by:** `synth-cli`, `fact_spec_enabled` in `main.rs`.
- **Grammar:** enable unless `0` (`is_ok_and(|v| v != "0")`).
- **Unset:** proof-carrying specialisation does not run.
- **Effect:** when set AND the module carries a parseable `wsc.facts` section,
  the per-function fact-spec pass runs before selection and drops guards whose
  obligations the solver proves. A module without that section is unaffected.
  The solver budgets below can change which obligations are admitted.
- **Emitted bytes:** yes, only for a module with a facts section.
- **Also documented:** `docs/design/proof-carrying-specialization.md`,
  `docs/design/wsc-facts-encoding.md`; `CHANGELOG.md`.

### `SYNTH_RV_ADDR_FOLD`

- **Read by:** `synth-backend-riscv`, `selector::select_attempt`.
- **Grammar:** presence (`var_os(..).is_some()`); **`=0` ENABLES it.**
- **Unset:** constant memory addresses are materialised as before.
- **Effect:** a constant address folds into the access immediate off `s11`.
- **Emitted bytes:** yes (RV32 only).
- **Also documented:** `docs/ci/rv32-const-addr-fold-oracle.md`; `CHANGELOG.md`.

## Debug, audit and statistics output

None of these changes emitted bytes. They print to stderr (or, for
`SYNTH_HOME_ALIAS_AUDIT`, can turn a compile into a refusal). All are read per
call, so a function compiled with one set prints per function.

### `SYNTH_ABI_CONTRACT_AUDIT`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`var_os(..).is_some()`).
- **Effect:** prints one `[abi-contract-audit]` verdict per function for the
  shipping allocator's rewrite. Report-only by design.
- **Emitted bytes:** no.

### `SYNTH_ALIAS_DEBUG`

- **Read by:** `synth-synthesis`, `liveness::validate_final_allocation_in_areas_with_vfp_homes`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[alias-dbg]` detail when the final-allocation validator
  reports a spill-slot aliasing finding.
- **Emitted bytes:** no.

### `SYNTH_FUSE_STATS`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream` (one read
  per rewrite pass).
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints one count line per pass (`[cmp-select-fuse]`, `[stack-fwd]`,
  `[uxth-fold]` and the other post-allocation passes).
- **Emitted bytes:** no.

### `SYNTH_GRAPH_ALLOC_DUMP`

- **Read by:** `synth-synthesis`, `graph_alloc::reallocate` and the colouring helpers.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[ga-dump]` instruction listings. Only reached when the
  graph allocator runs, i.e. with `SYNTH_GRAPH_ALLOC` set.
- **Emitted bytes:** no.

### `SYNTH_GRAPH_ALLOC_STATS`

- **Read by:** `synth-synthesis`, `graph_alloc` (several functions) and
  `liveness::apply_range_coloring`; also `synth-backend`,
  `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[graph-alloc]` decline reasons and census lines, including
  the complete set of instructions a rewrite refused. The census path returns
  the same decline the quiet path does.
- **Emitted bytes:** no.
- **Also documented:** `docs/status/MUTATION_SURVEY.md` mentions it.

### `SYNTH_HOME_ALIAS_AUDIT`

- **Read by:** `synth-synthesis`, `home_alias::selector_hook` (constant
  `AUDIT_ENV`), called from `instruction_selector::select_with_stack`.
- **Grammar:** set means armed; the value is a comma-separated list of flags,
  `verbose` and `plant`, and any other text arms it quietly. Whitespace around
  each flag is trimmed.
- **Unset:** the audit does not run.
- **Effect:** armed, the audit checks every function for a write to the home
  register of a local that is read again, and a hit turns the compile into an
  error naming the write (the `#1189-class home-register write` needle).
  `verbose` prints one `home-alias-audit:` count line per audited function.
  `plant` injects a probe write so the audit's own detection can be shown to fire.
- **Emitted bytes:** no on any compile that succeeds; a hit (or `plant`) makes
  the compile fail instead of producing an object.
- **Also documented:** `docs/ci/home-alias-audit-1189.md`,
  `docs/analysis/HOME_REGISTER_ALIAS_CLASS_1189.md`; `CHANGELOG.md`.

### `SYNTH_PATH_DEBUG`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm` (three sites).
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[path-debug]` lines naming which selector path (optimised
  or direct) compiled each function and, for the direct path, why.
- **Emitted bytes:** no.
- **Also documented:** `docs/status/MUTATION_SURVEY.md`; the selector-parity
  oracle reads the leading text.

### `SYNTH_POSTEX_DEBUG`

- **Read by:** `synth-synthesis`, `liveness::try_reallocate_segment` and
  `liveness::spill_rechoice_segment`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[postex-dbg]` detail for segment re-allocation and
  spill-rechoice declines.
- **Emitted bytes:** no.

### `SYNTH_RA003_VERBOSE`

- **Read by:** `synth-backend-riscv`, `backend::compile_function_with_opts`;
  `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** presence (`var_os(..).is_some()`).
- **Effect:** prints a `VCR-RA-003` line when the final register-allocation
  validator reports `NotAttempted` (it held what it could check and declined to
  reason further on that shape). Quiet otherwise, to avoid noise on every
  branchy function.
- **Emitted bytes:** no.
- **Also documented:** `docs/ci/trap-semantics-oracle.md` mentions it.

### `SYNTH_REALLOC_STATS`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints one `[range-realloc]` segment-count line per function.
- **Emitted bytes:** no.
- **Also documented:** `CHANGELOG.md`.

### `SYNTH_RECOVERY_STATS`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[recovery-stats]` per rung of the register-exhaustion
  recovery ladder, so a failure that climbed the whole ladder is distinguishable
  from one that never did (#1318). The source states it is logging only.
- **Emitted bytes:** no.
- **Also documented:** `docs/ci/trap-semantics-oracle.md`, `docs/status/MUTATION_SURVEY.md`; `CHANGELOG.md`.

### `SYNTH_SHADOW_ALLOC`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** runs the register allocator on the selected stream and prints what
  it found (`allocate_function`, peak pressure); the source describes it as
  measure-only and side-effect-free.
- **Emitted bytes:** no.
- **Also documented:** `CHANGELOG.md`.

### `SYNTH_SPILL_REPORT`

- **Read by:** `synth-backend`, `arm_backend::finish_allocated_stream`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[spill-report]` lines comparing emitted frame traffic with
  a farthest-next-use allocation, on the final stream.
- **Emitted bytes:** no.
- **Also documented:** `CHANGELOG.md`.

### `SYNTH_VALIDATOR_DEBUG`

- **Read by:** `synth-synthesis`, `liveness::try_reallocate_segment`.
- **Grammar:** presence (`.is_ok()`).
- **Effect:** prints `[validator] REJECT` with the original and rewritten
  segment when the segment validator rejects a rewrite.
- **Emitted bytes:** no.

## Test-only plants and seams

Levers that exist so a test or oracle can force a path. Do not set them in a
build you ship.

### `SYNTH_GRAPH_ALLOC_FORCE`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`.
- **Grammar:** enable unless `0` (`is_ok_and(|v| v != "0")`); only consulted
  when `SYNTH_GRAPH_ALLOC` produced a validated candidate.
- **Effect:** ships every validated colouring WITHOUT the final-byte arbiter (the
  pre-arbiter behaviour), so an execution differential sees the colourer's
  proposals on every reachable shape. The source says "never set in production".
- **Emitted bytes:** yes.

### `SYNTH_FACT_SPEC_FORCE_ADMIT`

- **Read by:** `synth-verify`, `fact_spec::force_admit_unsound`, compiled only
  when `debug_assertions` is on (a release build has no read).
- **Grammar:** enable unless `0` (`is_ok_and(|v| v != "0")`).
- **Effect:** treats a `Sat` verdict on the divide-by-zero guard obligation as an
  admit, so the oracle can demonstrate the divergence an unsound admit would
  cause. Only meaningful with `SYNTH_FACT_SPEC` and a facts section.
- **Emitted bytes:** yes, and unsoundly by design (the zero-divisor guard is
  dropped); the certificate line marks a forced admit.
- **Also documented:** `docs/design/proof-carrying-specialization.md`.

### `SYNTH_NZCV_SELFTEST_PLANT`

- **Read by:** `synth-backend`, `arm_backend::compile_wasm_to_arm`, only when
  `cfg!(debug_assertions)`.
- **Grammar:** presence (`var_os(..).is_some()`).
- **Effect:** relabels every `Cmp` as flag-preserving without changing a byte, so
  any compare whose flags reach a branch must be refused. It proves the NZCV
  check's wiring runs; it does nothing in a release binary.
- **Emitted bytes:** no (the check refuses; no object is produced).
- **Also documented:** the comment at the read site;
  `crates/synth-cli/tests/nzcv_verifier_wiring_1301.rs`.

## Verification budgets

These bound or select the SMT engine used by `synth verify` and by fact-spec
admission. They never change what the instruction selector emits. They change a
verification verdict (a query that does not finish is `Unknown`, which is not a
proof), and through fact-spec admission an `Unknown` retains a guard, so with
`SYNTH_FACT_SPEC` set they can change the bytes of a module with a facts section.

### `SYNTH_ORDEAL_DEADLINE_MS`

- **Read by:** `synth-verify`, `solver::configured_deadline_ms`, used by
  `OrdealSolver`, the Z3 differential solver and `trap::prove_trap_*`.
- **Grammar:** a number (`parse::<u64>()`, milliseconds); a value that does not
  parse is ignored and the default `DEFAULT_DEADLINE_MS` applies. `0` disables
  the wall-clock deadline and falls back to the conflict budget.
- **Unset:** the per-query deadline is `DEFAULT_DEADLINE_MS`.
- **Emitted bytes:** no (see the section note).
- **Also documented:** `docs/ci/verify.md`, `docs/ci/test.md`; `CHANGELOG.md`.

### `SYNTH_ORDEAL_MAX_CONFLICTS`

- **Read by:** `synth-verify`, `solver::OrdealSolver::new`.
- **Grammar:** a number (`parse::<u64>()`); a value that does not parse is
  ignored and `DEFAULT_MAX_CONFLICTS` applies. `0` means unbounded.
- **Unset:** `DEFAULT_MAX_CONFLICTS`.
- **Effect:** the conflict cap, used only when the deadline is off
  (`SYNTH_ORDEAL_DEADLINE_MS=0`); ordeal's bound is one-of, a deadline or a cap.
- **Emitted bytes:** no (see the section note).
- **Also documented:** `CHANGELOG.md`; `docs/design/proof-carrying-specialization.md`.

### `SYNTH_SOLVER_DIFF`

- **Read by:** `synth-verify`, `solver::new_solver`, compiled only with the
  `z3-solver` feature.
- **Grammar:** exactly `1` (`as_deref() == Ok("1")`); any other value, `true`
  included, is off.
- **Unset:** the ordeal engine alone.
- **Effect:** every query is checked by both ordeal and Z3 (the differential
  oracle). In a build without the `z3-solver` feature the lever is not read.
- **Emitted bytes:** no.
- **Also documented:** `README.md`, `docs/ci/verify.md`; `CHANGELOG.md`.

## Tool path

### `SYNTH_OBJDUMP`

- **Read by:** `synth-cli`, `verify_embedder::run_objdump` (`synth verify-embedder`).
- **Grammar:** a path to an `objdump`-compatible executable, run as
  `<path> -d <elf>`. Any failure to run it or a non-zero exit is an error; it
  does not fall back to the probe list.
- **Unset:** probes `arm-none-eabi-objdump`, `llvm-objdump` and `objdump`.
- **Effect:** chooses the disassembler for the register-contract check.
- **Emitted bytes:** no (the command reads an ELF; it writes nothing).
- **Also documented:** `docs/embedder-abi-relocatable-arm.md`.
