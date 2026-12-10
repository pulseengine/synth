# Track D — schedulability (WCET)

Moved from `CLAUDE.md`. Part of the phased **VCR-\*** rivet program (epic #242,
`artifacts/verified-codegen-roadmap.yaml`); the other tracks are indexed in
[history.md](history.md). Figures are dated measurements at the release named beside them.

- **Track D (schedulability, #778):** `--emit-wcet` emits a SOUND static
  per-function worst-case cycle bound (`synth-wcet-v1` sidecar) as gale spar's
  T3/T4 `C_i` input — a bound, not a DWT observation. Loop-free functions get an
  EXACT sum of documented Cortex-M3/M4 worst-case per-op cycles (MAX over {M3,M4};
  the sound-critical model constants are `STRAIGHTLINE_CEIL_PER_HALFWORD = 5`,
  `Umull = 5`, `Mls/Mla = 2`, `Sdiv/Udiv = 12`, `BL_BLX_CALL_OVERHEAD_CYCLES = 4`
  (1+P, P≤3, the branch-with-refill class), and the four i64 software
  div/rem = `LoopedExpansion` decline, pinned in `claims.yaml`). Phase 2
  (v0.47): canonical const-bound counted loops (const init/step/bound, head- or
  bottom-test, nested-multiplicative, memory-writing bodies) are PROVEN by a
  conservative symbolic walk over the final stream (`wcet_loops.rs`, real-
  encoder byte layout — NOT the estimator, which drifted on high-reg
  `SetCond` until EST1206 (#1206) made it exhaustively encoder-checked) and
  bounded `trip × per-op worst cases`; `--wcet-hints`
  (`synth-wcet-hints-v1`, UNTRUSTED scry seam) entries are verified against
  synth's own derived trip and REJECTED with machine reasons
  (`hint-below-derived-trip` / `hint-unverifiable-induction`) otherwise —
  equality-exit shapes bound only under a verified hint. Phase 3 (v0.48):
  INTER-PROCEDURAL COMPOSITION over the DIRECT call graph (`wcet_compose.rs`, a
  pure memoized DFS over per-function intermediates) — a caller with a direct
  `BL func_N` to a LOCAL bounded callee is now BOUNDED (`total = own_cycles +
  Σ_site multiplier × callee_total`), the per-site multiplier being the call
  site's proven execution count so a callee invoked inside a proven loop is
  counted `trip×` (never once). Decline-honesty residuals (moved, never deleted):
  recursion / any call-graph cycle → `recursion`, indirect `Blx`/`call_indirect`
  → `indirect-call`, external/import direct call → `call`, a declined callee →
  `callee-unbounded` (a decline propagates UP). Phase 4 (#49): BOUNDED
  SELF-RECURSION via a VERIFIED depth-hint (`wcet_recursion.rs`) — the `recursion`
  decline is CONVERTED for exactly one provably-sound shape: a SINGLE-self-call
  chain (mult 1) whose controlling value is ENTRY-INDEPENDENTLY bounded by a mask
  (`m = param & K ∈ [0,K]`), decreasing by a const step toward a base guard on the
  SAME masked quantity, with the self-call proven control-dependent on that guard.
  synth DERIVES its own max depth (`exit_index` seeded at `init = mask`, wrap/
  divisibility-safe) and the composer folds the self-edge as `(max_depth+1) ×
  frame_cost` (the `+1` base frame is sound-critical, pinned in `claims.yaml`); a
  `--wcet-hints` `recursion_depth` entry only GATES consumption (opt-in, mirroring
  the equality-exit loop gate) — the emitted depth is always synth's DERIVED
  ceiling, never the raw hint. Decline-honesty MOVED not deleted: a too-low hint →
  `hint-below-derived-depth`; a TREE recursion (two self-calls, e.g. fib — `depth ×
  per-frame` would under-count exponentially), an UNCAPPED runtime-param countdown
  (unbounded at one end of i32), mutual / indirect recursion → still LOUD-decline
  `recursion` + `hint-unverifiable-recursion`. Data-dependent loops, non-canonical
  shapes, i64-software-div and cores outside the M3/M4 class (the M7s, and the
  bare `thumbv7em-none-eabihf` triple, which names M4F and M7 parts alike) still
  LOUD-DECLINE with a machine reason. `-t cortex-m4f` is the M4 class since
  #1829 (the gate keys on `TargetSpec::cortex_m`, not the triple): integer code
  gets the M4 bound, and every VFP instruction, VPUSH/VPOP included, declines
  `unmodeled-op` with the op named. Frozen-safe (`.text`
  unchanged, hints/sidecar byte-invisible); gated by `wcet_bound_gate.rs` (bound ≥
  actual + trip-aware floor + red-first hint rejection + decline matrix + composed
  exact-literal chain + recursion/indirect decline honesty + masked-recursion
  accept/reject) and the `wcet_phase4_49_recursion_soundness.py` unicorn cross-
  check (`md(0xFFFFFFFF)` executes 267 insns across all 16 frames ≤ 752 cyc,
  entry-independent). Phase 5 (#778): DATA-DEPENDENT masked-ceiling LOOP
  certificates (`wcet_loops.rs`) — the scry seam extended past const-trip to a
  loop whose exit bound is a MASKED value `i REL (x & K)`. `x & K ∈ [0, K]` for
  ANY runtime `x` (`Sym::Masked`, mask sign-bit clear; base identity irrelevant),
  so synth DERIVES the worst-case trip as the MAX over BOTH endpoints of `[0, K]`
  (`rhs = K` and `rhs = 0`, both required to terminate — a single endpoint would
  undercount a count-DOWN loop, the fatal class; the both-endpoints max is pinned
  in `claims.yaml`). Like the equality-exit and recursion-depth seams it is
  HINT-GATED (unhinted masked loop still declines `loop`) and DERIVE-not-trust
  (emitted trip is synth's derived ceiling, source `mask-ceiling`); a too-low hint
  → `hint-below-derived-trip`; an UNMASKED `i < param` (no entry-independent
  ceiling) still LOUD-DECLINES `loop` + `hint-unverifiable-induction` (the mask is
  the sole discriminator — the decline MOVED onto the masked shape, not widened to
  every runtime bound). Gated by `wcet_bound_gate.rs` (count-up/-down accept +
  unhinted/too-low/unmasked reject) and the `wcet_phase5_778_masked_loop_soundness.py`
  unicorn cross-check (count-down `cd(0)` executes 180 insns ≤ 339 cyc). Richer
  certificates (clamp-bounded controlling values, data-dependent recursion depths,
  scry) are a named follow-up. #936: `I64Const`/`I64Ldr`/`I64Str` are now
  PRICED rather than declined — reachable on the RELOCATABLE/direct selector
  (`select_with_stack`, #197; `coverage()` in `estimator_encoder_agreement.rs`
  hand-asserts they are OffPath for the optimized selector, a claim that file's
  own doc says it cannot prove exhaustively). `I64Const`/`I64Str` are the two
  opcode families gale's whole-object `--emit-wcet` run over a real `gust:os`
  composite found behind all 9 of its `unmodeled-op` declines (and 11
  `callee-unbounded` cascades behind those); `I64Ldr` is a separate finding —
  #921's own `unmodeled-op` reproduction used `i64.load` — priced alongside
  its two siblings because it shares `i64_effective_base`'s address-
  materialization shape. Sized from the REAL Thumb-2 encoder's own byte length
  per instance (`straightline_expansion_real`), not a hand-mirrored predicate:
  an exact hand mirror of `i64_effective_base`'s offset-fold threshold was
  tried first and found UNSOUND at authoring (the address-materialization
  `ADD` can need its own `MOVW` for a large offset, which only the real
  encoder's own output reflects) — the same drift class `op_mnemonic`'s "no
  second source of truth to forget to update" already guards against
  elsewhere in this file. The #936 audit's HONEST RESIDUAL —
  `scan_for_decline` reports only the FIRST decline per function, and
  `I64Sub` (a saturating trunc-sat conversion sequence),
  `I64ExtendI32S`/`I64ExtendI32U`, and `I32WrapI64` were ALSO real
  direct-selector emissions with no price — was closed by RQ-59-WCETI64
  (v0.59): all four are priced by the same real-encoder mechanism (measured
  per op, decline scan re-run after each; nothing new surfaced behind any of
  them), so the narrowing shape (`i64.load` + `i32.wrap_i64`) and the
  widen-store shape (`i64.extend_i32_s` + `i64.store`) now BOUND. `I64Sub`'s
  only real emission (the f64 trunc-sat decompose) cannot even compile on a
  sound core — priced so a future integer-path emission is covered, not
  latent. Still-loud declines, measured: `memory.size`/`memory.grow`
  (`unmodeled-op`), i64 software div/rem (`looped-expansion`, deliberate).
  Gated by `wcet_bound_gate.rs` (leaf + cascade-composition + converted
  narrow shape + still-declines pins) and the
  `wcet_phase6_936_i64_leaf_soundness.py` +
  `wcet_phase7_936_i64_conv_soundness.py` unicorn cross-checks.
