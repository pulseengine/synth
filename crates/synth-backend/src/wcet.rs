//! #778 (v0.46 Wave-1 Lane 2) — sound static WCET-bound computation over the
//! final Thumb-2 instruction stream.
//!
//! This module owns the two soundness-critical pieces the [`synth_core::wcet`]
//! schema is populated from:
//!
//! 1. [`op_worst_case_cycles`] — a per-`ArmOp` DOCUMENTED WORST-CASE cycle count
//!    for the Cortex-M3 / Cortex-M4(F) in-order pipeline under a zero-wait-state
//!    instruction memory. Every data-dependent op takes its MAXIMUM (`SDIV`/`UDIV`
//!    → 12, not the 2-cycle best case). The match is EXHAUSTIVE with NO wildcard,
//!    so a newly-added `ArmOp` variant fails to compile until it is consciously
//!    given a worst-case number or classified as a looped expansion — the same
//!    tripwire discipline as `estimator_encoder_agreement.rs`.
//!
//! 2. [`function_wcet`] — the classifier + summation. It reconstructs byte
//!    positions over the final `arm_instrs` list (the same list the encoder
//!    consumes), detects any residual label branch, any call, and any op whose
//!    encoder expansion contains an internal runtime loop; on any of these it
//!    DECLINES. Backward branches (loops) are handed to the
//!    [`crate::wcet_loops`] analyzer (#778 phase 2): a loop whose trip count is
//!    STATICALLY PROVEN (const-initialized counter, const step, const bound,
//!    canonical single-backward-branch shape) multiplies its instructions'
//!    worst cases by the proven execution count; anything unproven keeps the
//!    loud `loop` decline. `--wcet-hints` entries are verified there (and
//!    rejected with machine reasons when wrong/unverifiable — never trusted).
//!
//! The whole computation is a pure observation of an already-decided instruction
//! list: it touches no `.text`, so the emitted bytes are byte-identical whether or
//! not a bound is computed (frozen-safe).
//!
//! ## Cycle numbers — provenance
//!
//! The per-instruction worst cases below are the MAX over the documented
//! Cortex-M3 and Cortex-M4 figures (ARM Cortex-M3 / Cortex-M4 Technical Reference
//! Manuals, "Instruction timings"), because a SINGLE shared table serves both
//! cover cores (STM32F100 = M3, NUCLEO-G474RE = M4). Where the two diverge the M3
//! (slower) number wins: `MLA`/`MLS` = 2 (M3; 1 on M4), `UMULL` = 5 (M3 3–5; 1 on
//! M4). Loads/stores are 2 cycles (pipelined single access), taken branches add a
//! pipeline-refill penalty (up to 3 → we use the worst), `SDIV`/`UDIV` are 2–12
//! (we use 12). Where an op EXPANDS to a fixed straight-line
//! sequence (Popcnt SWAR, i64 shift/rotate/clz/ctz/setcond), the entry is a
//! conservative over-estimate of that sequence's summed worst case; each such
//! entry is justified inline. Since a loop-free function executes every
//! instruction at most once, a per-instruction over-estimate keeps the SUM sound.

use synth_core::wcet::{
    WcetCallSite, WcetDecline, WcetDeclineSite, WcetFunction, WcetFunctionHints, WcetIntermediate,
};
use synth_synthesis::{ArmInstruction, ArmOp};

use crate::wcet_loops::{LoopAnalysis, analyze_loops};

/// The worst-case cycle cost of a DIRECT `BL`/`BLX` call instruction itself
/// (the branch-with-link, EXCLUDING the callee body which is composed separately).
///
/// PROVENANCE — MAX over {Cortex-M3, Cortex-M4}. Both TRMs time `BL`/`BLX` as
/// `1 + P` where `P` is the pipeline-refill penalty, "1 to 3 depending on the
/// alignment and width of the target instruction, and whether the processor manages
/// to speculate the address early" (ARM Cortex-M3 / Cortex-M4 Technical Reference
/// Manuals, instruction-timing summary). The worst case is `1 + 3 = 4`. This is the
/// SAME branch-with-refill class the table already prices for `Bx`/`BOffset`/
/// `BCondOffset` (also 4), so a direct call's branch overhead is 4 cycles. The
/// callee's own return (`BX LR` / `POP {PC}`) is already counted inside the
/// callee's own bound, so NO return penalty is added here (that would double-count).
///
/// SOUND-CRITICAL: pinned in `claims.yaml` (SYNTH-WCET-CYCLE-MODEL). Editing it
/// reddens the claim-check and forces a conscious re-derivation against the TRM.
const BL_BLX_CALL_OVERHEAD_CYCLES: u64 = 4;

/// A conservative per-16-bit-halfword ceiling for a straight-line multi-byte
/// encoder expansion built from ALU/shift/compare/move/short-multiply plus the
/// occasional small register-list `PUSH`/`POP`. It is sound iff EVERY instruction
/// in a priced expansion has a worst case ≤ `CEIL × (its halfword span)`:
///
///  - a 16-bit (1-halfword) ALU/shift/mov/cmp/forward-branch is ≤ 3 cycles → ≤ 5;
///  - a 32-bit (2-halfword) op — including UMULL/MLA (M3 worst ≈ 5) — is priced at
///    2×5 = 10 ≥ its worst;
///  - a 16-bit `PUSH`/`POP` of up to 4 registers is 1+4 = 5 cycles → exactly ≤ 5.
///
/// Hardware `SDIV`/`UDIV` (up to 12) do NOT appear in any priced expansion — the
/// only i64 division is the looped-expansion decline (it also pushes 4 registers,
/// but is never priced here) — so no single instruction
/// exceeds the ceiling. 5 cycles/halfword is therefore a sound over-estimate of any
/// priced straight-line block; the block executes exactly once in a loop-free
/// function, so summing the ceiling stays sound.
///
/// RE-AUDITED against `arm_encoder.rs` (#946), because the previous note was
/// STALE. It claimed "the audited expansions push at most 3 registers, so this
/// holds with margin; the i64 software div/rem, which pushes 4, is a
/// LoopedExpansion decline and is never priced here". The margin does not
/// exist. Enumerating every 16-bit `PUSH`/`POP` and its owning arm:
///
///  - `I64Popcnt`: `0xB438`/`0xBC38`, 3 registers → 1+3 = 4 ≤ 5. PRICED.
///  - `I64DivU`: `0xB4F0`/`0xBCF0`, 4 registers. `LoopedExpansion` — not priced.
///  - `emit_i64_fixed_abi_entry`: `0xB40F` = `PUSH {R0-R3}`, **4 registers** →
///    1+4 = 5, EXACTLY the ceiling for its 1 halfword, zero margin. Reached by
///    `I64Rotl` and `I64Rotr`, which ARE priced (`Cycles(straightline_expansion)`)
///    — so a 4-register push does occur in a priced arm, contrary to the old note.
///    Its paired pops (`emit_i64_fixed_abi_exit`) are single-register (2 cycles).
///
/// The bound is unchanged and still sound — 5 ≥ 5 holds — and this is precisely
/// why the constant had to be 4→5: at 4 the priced `I64Rotl`/`I64Rotr` prologue
/// push would have been UNDER-counted, not merely tight. The claims.yaml pin
/// (`SYNTH-WCET-CYCLE-MODEL`) is on the constant, which does not move.
///
/// FORWARD CONSTRAINT (kept from the #946 doc sweep, which reached the same
/// conclusion independently): because the ceiling now holds EXACTLY rather
/// than with margin, any future 16-bit `PUSH`/`POP` of 5+ registers in a
/// PRICED arm would exceed it and must force a re-derivation of this constant.
const STRAIGHTLINE_CEIL_PER_HALFWORD: u64 = 5;

/// Worst-case cycles for a straight-line multi-byte expansion, sized from the
/// op's ENCODER byte length (via `estimate_arm_byte_size`, which the
/// `estimator_encoder_agreement` oracle pins exactly to the real encoder). Using
/// the estimator rather than a hand literal makes the bound provably ≥ the real
/// straight-line cost and self-maintaining: a future encoder change to a priced
/// expansion moves the estimator and the bound rides it.
fn straightline_expansion(op: &ArmOp) -> u64 {
    let byte_len = synth_synthesis::estimate_arm_byte_size(op) as u64;
    (byte_len / 2) * STRAIGHTLINE_CEIL_PER_HALFWORD
}

/// Worst-case cycles for a straight-line multi-byte expansion, sized from the
/// REAL Thumb-2 encoder's OWN byte length for THIS exact instance — used for
/// ops the synth-synthesis byte-size estimator does not cover (#936:
/// `I64Const`/`I64Ldr`/`I64Str` are RELOCATABLE/direct-selector-only —
/// `select_with_stack`, forced by `--relocatable`, #197 — so they are
/// classified `OffPath` for the OPTIMIZED selector `estimator_encoder_agreement`
/// pins, and `estimate_arm_byte_size` falls to its `_ => 2` default for them,
/// which would silently under-count). Calling the real encoder directly means
/// there is nothing to pin against — it cannot drift from itself the way a
/// hand-written mirror could (`op_mnemonic`'s "no second source of truth to
/// forget to update"). `None` on an encode failure: a function already
/// compiled successfully into `arm_instrs`, so every op in it is encodable in
/// practice; a caller declines `Unmodeled` rather than trusting an un-costed
/// op. Reuses the SAME pinned `STRAIGHTLINE_CEIL_PER_HALFWORD` ceiling and the
/// same per-instruction-≤-ceiling argument (I64Const/I64Ldr/I64Str expand to
/// only MOVW/MOVT/LDR/STR/ADD.W; the RQ-59-WCETI64 four — I64Sub,
/// I64ExtendI32S/U, I32WrapI64 — to only SUBS/SBC.W/MOV/MOV.W/ASR.W/NOP: all
/// 1-cycle-class primitives already priced well under the ceiling, with no
/// internal branch, loop, or SP motion).
fn straightline_expansion_real(op: &ArmOp) -> Option<u64> {
    let bytes = crate::arm_encoder::ArmEncoder::new_thumb2()
        .encode(op)
        .ok()?;
    Some((bytes.len() as u64 / 2) * STRAIGHTLINE_CEIL_PER_HALFWORD)
}

/// Classification of an `ArmOp` for the cycle model.
enum OpCost {
    /// A single-execution op with this documented worst-case cycle count.
    Cycles(u64),
    /// The op's encoder expansion contains an internal RUNTIME loop (emitted once,
    /// executed many times). A straight sum of its body bytes would undercount, so
    /// any function containing it is declined.
    LoopedExpansion,
    /// The op is not lowered onto the sound Thumb-2 scalar-integer path this model
    /// covers (VFP scalar/MVE vector/off-path pseudo-ops). A function containing it
    /// is declined rather than guessed.
    Unmodeled,
}

/// The DOCUMENTED WORST-CASE cycle cost of one `ArmOp`, or a decline classification.
///
/// EXHAUSTIVE — no wildcard. A new `ArmOp` variant will not compile until it is
/// consciously classified here.
#[allow(clippy::match_same_arms)] // grouping by cycle count is clearer than merging
fn op_cost(op: &ArmOp) -> OpCost {
    use ArmOp::*;
    use OpCost::{Cycles, LoopedExpansion, Unmodeled};

    match op {
        // --- 1-cycle data-processing (register/immediate ALU, moves, extends) ---
        Add { .. }
        | Sub { .. }
        | Adds { .. }
        | Subs { .. }
        | Adc { .. }
        | Sbc { .. }
        | And { .. }
        | Orr { .. }
        | Eor { .. }
        | Rsb { .. }
        | Mvn { .. } => Cycles(1),
        // RQ-91-M0FLAGS (#1301): the flag-setting forms retire like their
        // flag-preserving twins (1 cycle on M3 and M4, MULS included).
        Movs { .. }
        | Mvns { .. }
        | Ands { .. }
        | Orrs { .. }
        | Eors { .. }
        | Lsls { .. }
        | Lsrs { .. }
        | Asrs { .. }
        | Muls { .. } => Cycles(1),
        Mov { .. } | Movw { .. } | Movt { .. } | MovwSym { .. } | MovtSym { .. } => Cycles(1),
        Clz { .. } | Rbit { .. } => Cycles(1),
        Sxtb { .. } | Sxth { .. } | Uxtb { .. } | Uxth { .. } => Cycles(1),
        Cmp { .. } | Cmn { .. } => Cycles(1),
        // Shifts: immediate and register forms both retire in 1 cycle on M4.
        Lsl { .. }
        | Lsr { .. }
        | Asr { .. }
        | Ror { .. }
        | LslReg { .. }
        | LsrReg { .. }
        | AsrReg { .. }
        | RorReg { .. } => Cycles(1),

        // --- multiply / multiply-accumulate: MAX over {M3, M4} ---
        // MUL is single-cycle on M3 and M4. MLA/MLS: 1 on M4E, but 2 on M3
        // (ARMv7-M) — take 2 so the single shared table is sound on both cover
        // cores (STM32F100 = M3, NUCLEO-G474RE = M4).
        Mul { .. } => Cycles(1),
        Mls { .. } | Mla { .. } => Cycles(2),
        // UMULL long multiply: 1 cycle on M4, but 3–5 (data-dependent) on M3.
        // Take the M3 MAX (5). REACHABLE: synth emits UMULL for the
        // reciprocal-multiply divide-by-constant (the cost-gate was deleted, PR
        // #322), so `x / 10` on `-t cortex-m3` must not undercount.
        Umull { .. } => Cycles(5),

        // --- hardware divide: DATA-DEPENDENT 2..12, take the MAX (12) ---
        Sdiv { .. } | Udiv { .. } => Cycles(12),

        // --- loads / stores: 2 cycles (pipelined single access) ---
        Ldr { .. }
        | Str { .. }
        | Ldrb { .. }
        | Ldrh { .. }
        | Ldrsb { .. }
        | Ldrsh { .. }
        | Strb { .. }
        | Strh { .. }
        | LdrSym { .. } => Cycles(2),

        // --- branches: 1 (not taken) + up to 3 pipeline-refill on taken → 4 ---
        // We use the worst case (taken) unconditionally; a not-taken conditional is
        // strictly cheaper, so the over-estimate is sound.
        BOffset { .. } | BCondOffset { .. } | Bx { .. } => Cycles(4),

        // --- calls: the BRANCH-WITH-LINK overhead only (1 + up-to-3 refill = 4).
        // The callee body is composed in separately over the direct call graph
        // (#778 phase 3); a DIRECT `Bl func_N` to a local bounded callee is priced
        // as this overhead + callee bound. An INDIRECT `Blx <reg>` still declines
        // (callee not statically known) — that classification is made in
        // `classify_call` / the intermediate builder, not here. ---
        Bl { .. } | Blx { .. } => Cycles(BL_BLX_CALL_OVERHEAD_CYCLES),

        // --- select / predication ---
        // SetCond = IT + MOV + MOV (6 B, 3 insns); SelectMove = IT + MOV (4 B).
        SetCond { .. } => Cycles(3),
        SelectMove { .. } => Cycles(2),
        Select { .. } => Unmodeled, // pseudo, lowered upstream — never in final stream

        // --- Popcnt: fixed SWAR bit-twiddle, straight-line. Sized by the
        // estimator (encoder-pinned, below) — never a hand literal. ---
        Popcnt { .. } => Cycles(straightline_expansion(op)),
        // UDF trap: 1 cycle to fault (worst-case reach; execution ends there).
        Udf { .. } => Cycles(1),

        // === i64 SOFTWARE div/rem: internal 64-iteration runtime loop → decline ===
        I64DivU { .. } | I64DivS { .. } | I64RemU { .. } | I64RemS { .. } => LoopedExpansion,

        // === i64 straight-line expansions (fixed byte size, NO internal loop) ===
        // Sized by `estimate_arm_byte_size` — NOT a hand-transcribed literal. That
        // estimator is pinned EXACTLY to the real encoder length for every one of
        // these ops by the `estimator_encoder_agreement` oracle, so
        // `(len/2) × CEIL` is provably ≥ the real straight-line cost AND cannot go
        // stale: a future encoder change to any of these expansions moves the
        // estimator (or breaks the oracle) and the bound tracks it automatically —
        // exactly the drift a hand literal could not catch.
        I64SetCond { .. }
        | I64SetCondZ { .. }
        | I64Mul { .. }
        | I64Shl { .. }
        | I64ShrU { .. }
        | I64ShrS { .. }
        | I64Rotl { .. }
        | I64Rotr { .. }
        | I64Clz { .. }
        | I64Ctz { .. }
        | I64Popcnt { .. }
        | I64Extend8S { .. }
        | I64Extend16S { .. }
        | I64Extend32S { .. } => Cycles(straightline_expansion(op)),

        // === I64Const / I64Ldr / I64Str (#936): REAL, straight-line, ===
        // === single-execution — priced, not declined ===
        // Unlike the rest of the "i64 pseudo binops" bucket below, these three
        // are NOT always folded upstream: the RELOCATABLE/direct selector
        // (`select_with_stack`, forced by `--relocatable`, #197) emits them
        // straight into the final `arm_instrs` stream
        // (`instruction_selector.rs`: i64.const, i64.load/i64.store,
        // LocalSet/LocalTee spill and incoming-param-slot stores) — confirmed
        // reachable by a gale whole-object `--emit-wcet` run over a real
        // `gust:os` composite, where these were the ONLY two opcodes behind
        // all 9 `unmodeled-op` declines (I64Ldr shares the identical
        // `i64_effective_base` address-materialization shape as I64Str and is
        // priced alongside it to avoid an identical cascade-blocking decline).
        // `encode_thumb`'s arms for these ops (arm_encoder.rs) each expand to
        // a FIXED-length sequence of already-priced primitives with NO
        // internal runtime loop:
        //   - I64Const: 1-2 `MOVW`/`MOVT` per half (MOVT elided when the half
        //     fits in 16 bits) = 2..4 instructions, each 1 cycle (same row as
        //     `Movw`/`Movt` above).
        //   - I64Ldr/I64Str: `i64_effective_base` optionally materializes an
        //     indexed address into `ip` first (0, 1, or 2 `ADD`/`ADD.W`, each
        //     1 cycle, same row as `Add` above — a frame access with no index
        //     register adds nothing), then two `LDR`/`STR` (2 cycles each,
        //     same row as `Ldr`/`Str` above).
        // Priced via [`straightline_expansion_real`] — the REAL encoder's own
        // byte length for THIS instance, not the (non-covering, `_ => 2`)
        // synth-synthesis byte-size estimator [`straightline_expansion`]
        // above uses.
        //
        // RQ-59-WCETI64 (#936 residual): `I64Sub`, `I64ExtendI32S`,
        // `I64ExtendI32U` and `I32WrapI64` — the four ops #936's own audit
        // named as real emissions with no price — join the same
        // real-encoder-priced arm. Each `encode_thumb` expansion is a FIXED
        // sequence of already-priced 1-cycle primitives with NO internal
        // runtime loop and NO SP motion:
        //   - I64Sub: `SUBS` (16-bit) + `SBC.W` (32-bit) = 6 B;
        //   - I64ExtendI32S: optional `MOV` + `ASR.W rdhi, rdlo, #31` = 4-6 B;
        //   - I64ExtendI32U: optional `MOV` + `MOV/MOV.W rdhi, #0` = 2-6 B;
        //   - I32WrapI64: `NOP` (rd == rnlo) or `MOV` = 2 B.
        // Reachability, MEASURED per op (decline scan re-run after each, since
        // `scan_for_decline` reports only the FIRST decline per function):
        //   - I32WrapI64 (rule_i32_wrap_i64) and I64ExtendI32S
        //     (rule_i64_extend_i32_s) are live pseudo-ops on the
        //     direct/relocatable selector — pricing them flips the #936
        //     "narrow an i64 read to i32" OS shape from declined to bounded;
        //   - I64ExtendI32U's pseudo was already retired from the direct path
        //     by RQ-58-SELDSL (rule_i64_extend_i32_u emits raw Mov/Movw
        //     primitives), so `i64.extend_i32_u` bounded BEFORE this change —
        //     priced belt-and-braces for the `select_default` fallback arm
        //     that still emits the pseudo;
        //   - I64Sub's only real emission is inside
        //     `lower_i64_trunc_sat_from_f64` (the saturating trunc-sat
        //     decompose), whose stream leads with scalar-f64 VFP ops and is
        //     only compilable on a double-precision-FPU target (GI-FPU-002 →
        //     cortex-m7dp), which `sound_core_class` declines
        //     `unsupported-core` before any op scan (measured: the trunc-sat
        //     fixture does not even COMPILE on cortex-m4 — "no functions
        //     compiled successfully") — so pricing it moves no decline today;
        //     it is priced so a future integer-path emission is covered
        //     rather than latent.
        I64Const { .. }
        | I64Ldr { .. }
        | I64Str { .. }
        | I32WrapI64 { .. }
        | I64ExtendI32S { .. }
        | I64ExtendI32U { .. }
        | I64Sub { .. } => match straightline_expansion_real(op) {
            Some(c) => Cycles(c),
            None => Unmodeled,
        },

        // === prologue/epilogue stack ops: real, straight-line, single-execution ===
        // Cortex-M4 STM/LDM (PUSH/POP) = 1 + N cycles for N registers. A POP that
        // writes PC is also a branch (pipeline refill up to 3). We price BOTH as
        // `1 + N + 3` — a sound over-estimate for PUSH (no refill) and the exact
        // worst case for POP-to-PC (function return, the common epilogue).
        Push { regs } => Cycles(1 + regs.len() as u64 + 3),
        Pop { regs } => Cycles(1 + regs.len() as u64 + 3),

        // RQ-67-VFPREACH (#1267) priced VPUSH/VPOP {d8-d15} at 1 + 16 + 3
        // (sixteen 32-bit words through the `1 + N` transfer model). That
        // price was never reachable while every FPU core declined
        // `unsupported-core`; #1829 makes the Cortex-M4F summable, and there
        // it is NOT a sound per-instruction number. With lazy FP stacking on
        // (FPCCR.LSPEN, the reset default) the FIRST floating-point
        // instruction a handler executes after preempting FP-active code
        // performs the deferred state preservation (S0-S15 + FPSCR) and pays
        // for it; the per-op table cannot see that, so pricing any FP
        // instruction alone would under-count it. So every VFP instruction —
        // these two included — declines `unmodeled-op` with the op named, and
        // a function the M4F class BOUNDS contains no FP instruction at all.
        // Measured reach: both ops are emitted only on the GI-FPU-002 wide-VFP
        // rung, i.e. only in functions whose f32 ops already decline, so this
        // moves no bound on any core.
        VPushCalleeSavedVfp | VPopCalleeSavedVfp => Unmodeled,

        // === off-path pseudo-ops ===
        // Label/Nop are zero-cost real placeholders. The rest are verification-only
        // pseudo-ops the encoder REFUSES (Ok-or-Err, #615): a compile that reached
        // one would already have errored, so they cannot appear in a stream we are
        // pricing. Classified Unmodeled = decline as a belt-and-braces guard.
        Label { .. } | Nop => Cycles(0),
        B { .. } | Bcc { .. } | Bhs { .. } | Blo { .. } => Unmodeled, // residual label branch
        LocalGet { .. }
        | LocalSet { .. }
        | LocalTee { .. }
        | GlobalGet { .. }
        | GlobalSet { .. } => Unmodeled,
        Call { .. } | CallIndirect { .. } | BrTable { .. } => Unmodeled,
        MemorySize { .. } | MemoryGrow { .. } => Unmodeled,

        // === i64 pseudo binops/compares: mostly lowered to 32-bit pairs =====
        // === upstream — NOT a blanket "never in stream" claim (#936 audit) ===
        // I64Const/I64Ldr/I64Str were priced above, out of this bucket, once
        // #936 found them REAL on the direct/relocatable selector; the #936
        // audit's four residual real emissions (`I64Sub`,
        // `I64ExtendI32S`/`I64ExtendI32U`, `I32WrapI64`) followed in
        // RQ-59-WCETI64 (see the priced arm above). What REMAINS here is
        // exactly the set with NO real emission site in
        // `instruction_selector.rs` today (checked in the #936 audit and
        // re-checked by RQ-59-WCETI64): `I64Add`/`I64And`/`I64Or`/`I64Xor`/
        // `I64Eqz`/`I64Eq`/`I64Ne`/`I64Lt*`/`I64Le*`/`I64Gt*`/`I64Ge*` — the
        // selector expands those WASM ops to 32-bit primitives before the
        // WCET pass sees them (measured: `i64.lt_s`/`i64.eqz`/`i64.sub`
        // fixtures all bound WITHOUT touching these pseudo arms). Unmodeled =
        // belt-and-braces decline, not a live decline surface.
        I64Add { .. }
        | I64And { .. }
        | I64Or { .. }
        | I64Xor { .. }
        | I64Eqz { .. }
        | I64Eq { .. }
        | I64Ne { .. }
        | I64LtS { .. }
        | I64LtU { .. }
        | I64LeS { .. }
        | I64LeU { .. }
        | I64GtS { .. }
        | I64GtU { .. }
        | I64GeS { .. }
        | I64GeU { .. } => Unmodeled,

        // === all F32/F64 scalar VFP + all MVE vector: not on the sound integer path ===
        // #1829: on the Cortex-M4F (the one FPU core `sound_core_class` now
        // accepts) these reach the op scan and decline `unmodeled-op` with the
        // op NAMED in the decline site, never an integer price. They stay
        // unpriced on purpose: several are multi-instruction pseudo-op
        // expansions (min/max/nearest/trunc-sat NaN handling), VDIV/VSQRT have
        // their own 14-cycle worst case, and the lazy-stacking cost of a first
        // FP instruction (see VPushCalleeSavedVfp above) is outside the table.
        // Scalar f64 never reaches here on the M4F: the selector refuses it on
        // a single-precision FPU (GI-FPU-002, #369) before WCET runs.
        F32Add { .. }
        | F32Sub { .. }
        | F32Mul { .. }
        | F32Div { .. }
        | F32Abs { .. }
        | F32Neg { .. }
        | F32Sqrt { .. }
        | F32Ceil { .. }
        | F32Floor { .. }
        | F32Trunc { .. }
        | F32Nearest { .. }
        | F32Min { .. }
        | F32Max { .. }
        | F32Copysign { .. }
        | F32Eq { .. }
        | F32Ne { .. }
        | F32Lt { .. }
        | F32Le { .. }
        | F32Gt { .. }
        | F32Ge { .. }
        | F32Const { .. }
        | F32Load { .. }
        | F32Store { .. }
        | F32ConvertI32S { .. }
        | F32ConvertI32U { .. }
        | F32ConvertI64S { .. }
        | F32ConvertI64U { .. }
        | F32ReinterpretI32 { .. }
        | I32ReinterpretF32 { .. }
        | I32TruncF32S { .. }
        | I32TruncF32U { .. }
        | F64Add { .. }
        | F64Sub { .. }
        | F64Mul { .. }
        | F64Div { .. }
        | F64Abs { .. }
        | F64Neg { .. }
        | F64Sqrt { .. }
        | F64Ceil { .. }
        | F64Floor { .. }
        | F64Trunc { .. }
        | F64Nearest { .. }
        | F64Min { .. }
        | F64Max { .. }
        | F64Copysign { .. }
        | F64Eq { .. }
        | F64Ne { .. }
        | F64Lt { .. }
        | F64Le { .. }
        | F64Gt { .. }
        | F64Ge { .. }
        | F64Const { .. }
        | F64Load { .. }
        | F64Store { .. }
        | F64ConvertI32S { .. }
        | F64ConvertI32U { .. }
        | F64ConvertI64S { .. }
        | F64ConvertI64U { .. }
        | F64PromoteF32 { .. }
        | F32DemoteF64 { .. }
        | F64ReinterpretI64 { .. }
        | I64ReinterpretF64 { .. }
        | I64TruncF64S { .. }
        | I64TruncF64U { .. }
        | I32TruncF64S { .. }
        | I32TruncF64U { .. }
        | MveLoad { .. }
        | MveStore { .. }
        | MveConst { .. }
        | MveAnd { .. }
        | MveOrr { .. }
        | MveEor { .. }
        | MveMvn { .. }
        | MveBic { .. }
        | MveAddI { .. }
        | MveSubI { .. }
        | MveMulI { .. }
        | MveNegI { .. }
        | MveCmpEqI { .. }
        | MveCmpNeI { .. }
        | MveCmpLtS { .. }
        | MveCmpLtU { .. }
        | MveCmpGtS { .. }
        | MveCmpGtU { .. }
        | MveCmpLeS { .. }
        | MveCmpLeU { .. }
        | MveCmpGeS { .. }
        | MveCmpGeU { .. }
        | MveDup { .. }
        | MveExtractLane { .. }
        | MveInsertLane { .. }
        | MveAddF32 { .. }
        | MveSubF32 { .. }
        | MveMulF32 { .. }
        | MveNegF32 { .. }
        | MveAbsF32 { .. }
        | MveCmpEqF32 { .. }
        | MveCmpNeF32 { .. }
        | MveCmpLtF32 { .. }
        | MveCmpLeF32 { .. }
        | MveCmpGtF32 { .. }
        | MveCmpGeF32 { .. }
        | MveDupF32 { .. }
        | MveExtractLaneF32 { .. }
        | MveReplaceLaneF32 { .. }
        | MveDivF32 { .. }
        | MveSqrtF32 { .. } => Unmodeled,
    }
}

/// #1856: the cycles of the instructions the ENCODER adds in front of an op
/// that [`op_cost`] prices as one instruction.
///
/// A register-offset access whose static offset exceeds an immediate
/// field is one `ArmOp` but encodes as `MOVW; MOVT; ADD; LDR/STR` (#350, #382);
/// a wide `ADD`/`MOV` immediate expands the same way. The flat row undercounts
/// those by up to 3 cycles each. Every added instruction is a `MOVW`, `MOVT`
/// or `ADD` (1 cycle on M3 and M4), so the cost is their count, read off the
/// real encoder's bytes for this exact instance. An op that does not encode
/// cannot be in a compiled stream; it is charged the longest expansion.
fn materialized_operand_cycles(op: &ArmOp) -> u64 {
    use ArmOp::*;
    if !matches!(
        op,
        Ldr { .. }
            | Str { .. }
            | Ldrb { .. }
            | Ldrh { .. }
            | Ldrsb { .. }
            | Ldrsh { .. }
            | Strb { .. }
            | Strh { .. }
            | Add { .. }
            | Sub { .. }
            | Mov { .. }
    ) {
        return 0;
    }
    let Ok(bytes) = crate::arm_encoder::ArmEncoder::new_thumb2().encode(op) else {
        return 3;
    };
    let (mut at, mut count) = (0, 0u64);
    while at + 1 < bytes.len() {
        // A first halfword of 0b11101/0b11110/0b11111 starts a 32-bit encoding.
        at += if bytes[at + 1] >> 3 >= 0b11101 { 4 } else { 2 };
        count += 1;
    }
    count.saturating_sub(1)
}

/// The documented worst-case cycle cost of `op`, for the fixture gate and any
/// straight-line summation. Panics if `op` is not a straight-line priced op
/// (looped/unmodeled) — callers on the sound path must classify first via
/// [`function_wcet`], which declines before it would sum such an op.
pub fn op_worst_case_cycles(op: &ArmOp) -> u64 {
    match op_cost(op) {
        OpCost::Cycles(c) => c + materialized_operand_cycles(op),
        OpCost::LoopedExpansion | OpCost::Unmodeled => {
            panic!("op_worst_case_cycles called on a non-straight-line op: {op:?}")
        }
    }
}

/// Map a WCET core KEY (see [`wcet_core_key`]: the CPU name when the target
/// knows its CPU, else the triple) to the SOUND core class the zero-wait per-op
/// table holds for, or `None` if the core is not soundly summable and must be
/// declined.
///
/// SOUNDNESS NOTE — the `-eabihf` ambiguity (#1829): the Cortex-M4F, Cortex-M7
/// and Cortex-M7dp `TargetSpec`s ALL carry the triple `thumbv7em-none-eabihf`,
/// so the triple alone CANNOT distinguish the in-order M4F (sound to sum) from
/// the dual-issue M7 (NOT sound: cache wait-states can make actual cycles exceed
/// a zero-wait sum). The triple therefore stays declined. The CPU travels
/// separately, as [`synth_core::target::TargetSpec::cortex_m`], and
/// [`wcet_core_key`] turns it into a name:
///
///  - `cortex-m3` / `thumbv7m-none-eabi` → Cortex-M3 (ARMv7-M, in-order);
///  - `cortex-m4` / `thumbv7em-none-eabi` → Cortex-M4 (ARMv7E-M, in-order);
///  - `cortex-m4f` → the SAME Cortex-M4 class. The M4F is the M4 core with
///    the FPv4-SP unit; integer instructions retire exactly as on the M4, and
///    for integer code the emitted `.text` is byte-identical to `cortex-m4`.
///    FP instructions are not priced (`op_cost` declines each `unmodeled-op`
///    with the op named), so a bounded M4F function contains no FP instruction.
///  - `cortex-m7`, `cortex-m7dp`, the bare `thumbv7em-none-eabihf` triple
///    (whose CPU is unknown: LLVM/Rust use it for M4F and M7 parts alike) and
///    everything else → `None`.
pub fn sound_core_class(core: &str) -> Option<&'static str> {
    match core {
        "thumbv7m-none-eabi" | "cortex-m3" => Some("cortex-m3"),
        "thumbv7em-none-eabi" | "cortex-m4" | "cortex-m4f" => Some("cortex-m4"),
        _ => None,
    }
}

/// The key the WCET gate classifies a target by (#1829): the Cortex-M CPU's
/// name when the [`TargetSpec`](synth_core::target::TargetSpec) knows it, else
/// the triple. Exhaustive over the variants, no wildcard, so a new Cortex-M
/// variant has to be named here before it compiles; [`sound_core_class`] then
/// decides whether that name is summable (an unlisted name declines).
pub fn wcet_core_key(target: &synth_core::target::TargetSpec) -> &str {
    use synth_core::target::CortexMVariant;
    match target.cortex_m {
        Some(CortexMVariant::M3) => "cortex-m3",
        Some(CortexMVariant::M4) => "cortex-m4",
        Some(CortexMVariant::M4F) => "cortex-m4f",
        Some(CortexMVariant::M7) => "cortex-m7",
        Some(CortexMVariant::M7DP) => "cortex-m7dp",
        Some(CortexMVariant::M33) => "cortex-m33",
        Some(CortexMVariant::M55) => "cortex-m55",
        None => &target.triple,
    }
}

/// The classification of a call-shaped instruction for composition (#778 phase 3).
enum CallClass {
    /// A DIRECT `BL func_<idx>` to a callee that may be a local/bounded function —
    /// resolved against the module by the composer. Carries the target label.
    Direct(String),
    /// An INDIRECT call (`Blx <reg>` or `call_indirect`): callee not statically
    /// known → the function DECLINES [`WcetDecline::IndirectCall`].
    Indirect,
    /// A DIRECT `BL <label>` to a runtime helper / external symbol that has NO
    /// per-function body in this module (`__aeabi_*`, a bridge): cannot compose a
    /// bound → the function DECLINES [`WcetDecline::Call`].
    External,
}

/// Classify a call-shaped `ArmOp`, or `None` if `op` is not a call.
///
/// A `BL func_<idx>` is the selector's shape for a direct local call (or a direct
/// relocatable-import call, whose `func_N` symbol the ELF builder retargets to the
/// import name — that import has no body here, so the composer resolves it to
/// External and declines). `Blx`/`CallIndirect` are indirect by construction. (The
/// `__meld_dispatch_import` label this used to class as indirect is no longer
/// emitted by any selector, #1699.)
fn classify_call(op: &ArmOp) -> Option<CallClass> {
    match op {
        ArmOp::Bl { label } => {
            if is_local_func_label(label) {
                Some(CallClass::Direct(label.clone()))
            } else {
                Some(CallClass::External)
            }
        }
        ArmOp::Blx { .. } | ArmOp::CallIndirect { .. } => Some(CallClass::Indirect),
        // `Call` is a pseudo-op lowered upstream; if one survived, treat it as a
        // direct call by name so composition can still resolve it (its label is a
        // function name). CallIndirect handled above.
        ArmOp::Call { func_idx, .. } => Some(CallClass::Direct(format!("func_{func_idx}"))),
        _ => None,
    }
}

/// Is `label` the selector's DIRECT-local-call shape `func_<decimal index>`?
fn is_local_func_label(label: &str) -> bool {
    label
        .strip_prefix("func_")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

/// (#921) Build the decline site for instruction `idx`. A free function rather
/// than an inherent impl: `WcetDeclineSite` is defined in synth-core, and only
/// this crate has the encoder needed to compute the byte offset.
fn decline_site_at(instrs: &[ArmInstruction], idx: usize) -> WcetDeclineSite {
    WcetDeclineSite {
        op: op_mnemonic(&instrs[idx].op),
        offset: byte_offset_of(instrs, idx),
    }
}

/// The `ArmOp` variant name, derived from `Debug` rather than a match table.
///
/// Deliberately NOT a hand-written table: this repo keeps paying for
/// hand-maintained mirrors that drift from the thing they mirror (#682, #890).
/// A new `ArmOp` variant gets a correct name here for free, and there is no
/// second source of truth to forget to update.
fn op_mnemonic(op: &ArmOp) -> String {
    let s = format!("{op:?}");
    s.split([' ', '{', '(']).next().unwrap_or("").to_string()
}

/// Byte offset of instruction `idx` within the function, from the REAL encoder.
///
/// Same source of truth `wcet_loops` uses for `head_offset`, so a consumer can
/// cross-reference a decline site and a loop head in ONE disassembly. Returns
/// `None` if any preceding op is one the encoder refuses — an offset that
/// cannot be computed is omitted, never estimated: `estimate_arm_byte_size` is
/// not exact for every op (a high-register `SetCond` widens its IT-block MOVs),
/// and a drifted offset would send the reader to the wrong instruction, which
/// is worse than sending them nowhere.
fn byte_offset_of(instrs: &[ArmInstruction], idx: usize) -> Option<u64> {
    let encoder = crate::arm_encoder::ArmEncoder::new_thumb2();
    let mut pos: u64 = 0;
    for instr in instrs.iter().take(idx) {
        pos += encoder.encode(&instr.op).ok()?.len() as u64;
    }
    Some(pos)
}

/// Scan for op-class declines that are INDEPENDENT of inter-procedural composition:
/// residual label branches, looped expansions, indirect calls, external direct
/// calls, and unmodeled ops. Direct local calls (`BL func_N`) are NOT a decline
/// here — they are recorded as call sites and resolved by the composer. Backward
/// branches (loops) are NOT a decline here either; they go to [`crate::wcet_loops`].
///
/// Returns the first composition-independent decline reason, or `None`.
fn scan_for_decline(instrs: &[ArmInstruction]) -> Option<(WcetDecline, Option<WcetDeclineSite>)> {
    for (idx, instr) in instrs.iter().enumerate() {
        // Call-shaped ops: only a DIRECT local call is composable; everything else
        // (indirect / external) is a composition-independent decline.
        if let Some(class) = classify_call(&instr.op) {
            match class {
                CallClass::Direct(_) => {} // composable — recorded, not declined
                CallClass::Indirect => return Some((WcetDecline::IndirectCall, None)),
                CallClass::External => return Some((WcetDecline::Call, None)),
            }
            continue;
        }
        // A residual label branch: direction is not statically known here.
        if matches!(
            &instr.op,
            ArmOp::B { .. } | ArmOp::Bcc { .. } | ArmOp::Bhs { .. } | ArmOp::Blo { .. }
        ) {
            return Some((WcetDecline::UnresolvedBranch, None));
        }
        match op_cost(&instr.op) {
            // #921: both of these name a SPECIFIC op the model cannot cost, so
            // both carry the site. Without it the consumer's only route forward
            // is bisecting the object by hand.
            OpCost::LoopedExpansion => {
                return Some((
                    WcetDecline::LoopedExpansion,
                    Some(decline_site_at(instrs, idx)),
                ));
            }
            OpCost::Unmodeled => {
                return Some((WcetDecline::UnmodeledOp, Some(decline_site_at(instrs, idx))));
            }
            OpCost::Cycles(_) => {}
        }
    }
    None
}

/// Compute the sound per-function WCET result over the FINAL Thumb-2 instruction
/// stream `instrs` (the list the encoder consumes). `triple` is the WCET core
/// key, [`wcet_core_key`] of `config.target`; a non-soundly-summable core (see
/// [`sound_core_class`])
/// declines with [`WcetDecline::UnsupportedCore`].
///
/// Returns a [`WcetFunction::Bounded`] with the summed worst-case cycles when the
/// function is proven loop-free / call-free — or when every loop's trip count is
/// statically proven (#778 phase 2) — on a soundly-summable core, else a
/// [`WcetFunction::Declined`] with a machine-readable reason.
pub fn function_wcet(name: &str, instrs: &[ArmInstruction], triple: &str) -> WcetFunction {
    function_wcet_with_hints(name, instrs, triple, None, &[])
}

/// [`function_wcet`] with an optional UNTRUSTED `--wcet-hints` entry for this
/// function (#778 phase 2, the scry seam). Every hint is soundly verified by
/// [`crate::wcet_loops`] before use; wrong/unverifiable hints are rejected with
/// machine reasons in the returned record — never trusted into a bound.
///
/// This is the SINGLE-FUNCTION view: it collapses the phase-3 intermediate to a
/// `WcetFunction` treating every direct call as unresolvable (External → `call`
/// decline), which is the correct answer when no module context is available. The
/// module-level driver instead calls [`function_wcet_intermediate`] and composes
/// (see [`crate::wcet_compose`]).
pub fn function_wcet_with_hints(
    name: &str,
    instrs: &[ArmInstruction],
    triple: &str,
    hints: Option<&WcetFunctionHints>,
    trap_branches: &[usize],
) -> WcetFunction {
    match function_wcet_intermediate(name, instrs, triple, hints, None, trap_branches) {
        WcetIntermediate::Declined {
            name,
            reason,
            site,
            hint_rejections,
        } => match site {
            // #921: carry the named op + offset through to the sidecar.
            Some(s) if hint_rejections.is_empty() => {
                WcetFunction::declined_at(name, reason, s.op, s.offset)
            }
            _ => WcetFunction::declined_with_rejections(name, reason, hint_rejections),
        },
        WcetIntermediate::Composable {
            name,
            own_cycles,
            instr_count,
            call_sites,
            loops,
            recursion_cert: _,
            hint_rejections,
        } => {
            // No module context here: an unresolved direct call cannot be composed,
            // so a composable function WITH call sites declines `call`; one with no
            // calls is a genuine intra-procedural bound. A self-recursion certificate
            // is only foldable by the module composer (it needs the self-edge), so in
            // this single-function view a recursive function still declines `call`.
            if call_sites.is_empty() {
                WcetFunction::Bounded {
                    name,
                    cycles: own_cycles,
                    instr_count,
                    loops,
                    recursion: None,
                    hint_rejections,
                    hint_key: None,
                }
            } else {
                WcetFunction::declined_with_rejections(name, WcetDecline::Call, hint_rejections)
            }
        }
    }
}

/// #1856: a conditional branch to an out-of-line trap, priced NOT taken: 1
/// cycle (ARM DDI 0439 table 3-1, B<c> not taken), instead of the 4 every
/// other branch is charged.
pub const TRAP_BRANCH_CYCLES: u64 = 1;

/// #1856: which of `trap_branches` this function may price at
/// [`TRAP_BRANCH_CYCLES`].
///
/// `trap_branches` comes from the ARM backend (`trap_branch_indices`), which
/// reads off the final, island-inclusive layout every conditional branch whose
/// target is a `UDF`: the function's shared software-bounds trap (#1860) as
/// much as an inline wasm `unreachable`. Nothing here infers a target from
/// an offset: the island-free positions this module can compute are not the
/// emitted ones.
///
/// Why the bound stays sound:
/// * An execution that RETURNS never takes such a branch (taking it executes
///   the `UDF`, which never returns), so 1 cycle is its exact cost there.
/// * An execution that TRAPS takes exactly one such branch, once, and stops
///   at its `UDF` (still priced, 1 cycle). Before that it is an execution of
///   the same instructions with every trap branch not taken, so each
///   instruction ran at most its proven count. It pays at most
///   `1 + P - TRAP_BRANCH_CYCLES = 3` cycles over the sum, and it never
///   executes a return of this function: a `Bx` (4) or a `Pop` (>= 4) the sum
///   charges at least once. So it also finishes within the bound.
///
/// That last step needs a return in the stream, so without a `Bx` or a `Pop`
/// that loads PC NOTHING is re-priced. An index that is not a `BCondOffset` is
/// ignored the same way (the price stays the taken one).
fn trap_branch_pricing(
    instrs: &[ArmInstruction],
    trap_branches: &[usize],
) -> std::collections::BTreeSet<usize> {
    let has_return = instrs.iter().any(|i| match &i.op {
        ArmOp::Bx { .. } => true,
        ArmOp::Pop { regs } => regs.contains(&synth_synthesis::Reg::PC),
        _ => false,
    });
    if !has_return {
        return Default::default();
    }
    trap_branches
        .iter()
        .copied()
        .filter(|&i| {
            matches!(
                instrs.get(i).map(|x| &x.op),
                Some(ArmOp::BCondOffset { .. })
            )
        })
        .collect()
}

/// Compute the per-function WCET INTERMEDIATE (#778 phase 3): either a
/// composition-independent decline, or a [`WcetIntermediate::Composable`] whose
/// `own_cycles` prices every instruction (each `BL`'s branch overhead included) at
/// its proven execution count, with the direct call sites recorded for the composer
/// to resolve against the whole module.
///
/// `triple` is [`wcet_core_key`] of `config.target` (#1829: the CPU name when
/// known, else the triple); a non-soundly-summable core declines
/// [`WcetDecline::UnsupportedCore`]. Loop trip counts are proven exactly as in
/// phase 2 (unproven loops → `loop` decline); the ONLY phase-3 change is that a
/// direct local `BL func_N` is a recorded call site instead of an immediate decline.
pub fn function_wcet_intermediate(
    name: &str,
    instrs: &[ArmInstruction],
    triple: &str,
    hints: Option<&WcetFunctionHints>,
    self_label: Option<&str>,
    trap_branches: &[usize],
) -> WcetIntermediate {
    let declined = |reason, hint_rejections| WcetIntermediate::Declined {
        name: name.to_string(),
        reason,
        site: None,
        hint_rejections,
    };
    if sound_core_class(triple).is_none() {
        return declined(WcetDecline::UnsupportedCore, Vec::new());
    }
    if let Some((reason, site)) = scan_for_decline(instrs) {
        return WcetIntermediate::Declined {
            name: name.to_string(),
            reason,
            site,
            hint_rejections: Vec::new(),
        };
    }
    // Loop analysis: prove a trip count for every backward-branch region, or
    // keep the loud `loop` decline.
    let (multipliers, loops, hint_rejections) = match analyze_loops(instrs, hints) {
        LoopAnalysis::NoLoops { hint_rejections } => (None, Vec::new(), hint_rejections),
        LoopAnalysis::Proven {
            multipliers,
            loops,
            hint_rejections,
        } => (Some(multipliers), loops, hint_rejections),
        LoopAnalysis::Unproven { hint_rejections } => {
            return declined(WcetDecline::Loop, hint_rejections);
        }
    };
    let mult_at = |i: usize| -> u128 { multipliers.as_ref().map_or(1u128, |m| m[i]) };

    // Every instruction's documented worst case × its proven worst-case execution
    // count (1 everywhere for a loop-free function). u128 through the sum so deep
    // nesting cannot silently wrap; an astronomically large product declines rather
    // than emitting a truncated (unsound) number. Each direct `BL` contributes its
    // branch overhead here (via op_worst_case_cycles); the callee body is added by
    // the composer.
    //
    // #1856: a conditional branch whose ONLY target is a trap is priced not
    // taken ([`TRAP_BRANCH_CYCLES`]); see [`trap_branch_pricing`] for which
    // branches qualify and why the bound stays sound for executions that trap.
    let trap_priced = trap_branch_pricing(instrs, trap_branches);
    let cycles_wide: u128 = instrs
        .iter()
        .enumerate()
        .map(|(i, instr)| {
            let cost = if trap_priced.contains(&i) {
                TRAP_BRANCH_CYCLES
            } else {
                op_worst_case_cycles(&instr.op)
            };
            (cost as u128).saturating_mul(mult_at(i))
        })
        .fold(0u128, u128::saturating_add);
    let Ok(own_cycles) = u64::try_from(cycles_wide) else {
        return declined(WcetDecline::Loop, hint_rejections);
    };

    // Record every DIRECT call site with the BL's proven execution-count multiplier
    // — a call inside a proven loop is counted `trip` times by the composer, never
    // once (the #1 composition soundness trap, killed by construction).
    let call_sites: Vec<WcetCallSite> = instrs
        .iter()
        .enumerate()
        .filter_map(|(i, instr)| match classify_call(&instr.op) {
            Some(CallClass::Direct(callee_label)) => Some(WcetCallSite {
                callee_label,
                multiplier: mult_at(i),
            }),
            _ => None,
        })
        .collect();

    // #778 phase 4 (#49): if this function self-recurses (a `BL` to its own
    // `func_<idx>` label), attempt a BOUNDED-recursion certificate. Only a
    // single-self-call chain with an entry-independent masked-slot counter and a
    // VERIFIED depth hint is certified; everything else keeps the phase-3
    // `recursion` decline (moved here, never deleted). Rejected depth hints are
    // merged into this function's hint rejections.
    let mult_at_fn = |i: usize| mult_at(i);
    let recursion_hint = hints.and_then(|h| h.recursion_depth);
    let (recursion_cert, mut rec_rejections) = match crate::wcet_recursion::analyze_recursion(
        instrs,
        self_label,
        &mult_at_fn,
        recursion_hint,
    ) {
        crate::wcet_recursion::RecursionAnalysis::NotRecursive => (None, Vec::new()),
        crate::wcet_recursion::RecursionAnalysis::Unprovable { hint_rejections } => {
            (None, hint_rejections)
        }
        crate::wcet_recursion::RecursionAnalysis::Certified {
            cert,
            hint_rejections,
        } => (Some(cert), hint_rejections),
    };
    let mut hint_rejections = hint_rejections;
    hint_rejections.append(&mut rec_rejections);

    WcetIntermediate::Composable {
        name: name.to_string(),
        own_cycles,
        instr_count: instrs.len(),
        call_sites,
        loops,
        recursion_cert,
        hint_rejections,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synth_synthesis::{Condition, MemAddr, Operand2, Reg};

    fn insn(op: ArmOp) -> ArmInstruction {
        ArmInstruction {
            op,
            source_line: None,
        }
    }

    #[test]
    fn loop_free_sum_is_exact() {
        let instrs = vec![
            insn(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Imm(1),
            }), // 1
            insn(ArmOp::Add {
                rd: Reg::R0,
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            }), // 1
            insn(ArmOp::Ldr {
                rd: Reg::R2,
                addr: synth_synthesis::MemAddr {
                    base: Reg::R1,
                    offset: 0,
                    offset_reg: None,
                },
            }), // 2
            insn(ArmOp::Bx { rm: Reg::LR }), // 4
        ];
        match function_wcet("leaf", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 1 + 1 + 2 + 4),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    /// #1856: a conditional branch to a trap is priced NOT taken (1), every
    /// other branch keeps the taken price (4).
    #[test]
    fn trap_branch_priced_not_taken_1856() {
        let instrs = vec![
            insn(ArmOp::Cmp {
                rn: Reg::R0,
                op2: Operand2::Imm(0),
            }), // 1
            insn(ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 1,
            }), // 1 when priced as a trap branch, else 4
            insn(ArmOp::Bx { rm: Reg::LR }), // 4
            insn(ArmOp::Udf { imm: 0 }),     // 1
        ];
        let cycles = |traps: &[usize]| match function_wcet_with_hints(
            "f",
            &instrs,
            "cortex-m4",
            None,
            traps,
        ) {
            WcetFunction::Bounded { cycles, .. } => cycles,
            other => panic!("expected bounded, got {other:?}"),
        };
        assert_eq!(cycles(&[]), 1 + 4 + 4 + 1);
        assert_eq!(cycles(&[1]), 1 + TRAP_BRANCH_CYCLES + 4 + 1);
        // An index that is not a conditional branch is ignored.
        assert_eq!(cycles(&[0, 2]), 1 + 4 + 4 + 1);
    }

    /// #1856 red case: without a return in the stream a trapping execution
    /// has nothing to absorb the taken branch's 3 extra cycles, so nothing is
    /// re-priced.
    #[test]
    fn trap_branch_needs_a_return_1856() {
        let instrs = vec![
            insn(ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 0,
            }),
            insn(ArmOp::Udf { imm: 0 }),
        ];
        assert!(trap_branch_pricing(&instrs, &[0]).is_empty());
        let mut with_pop = instrs.clone();
        with_pop.push(insn(ArmOp::Pop {
            regs: vec![Reg::R4, Reg::PC],
        }));
        assert_eq!(trap_branch_pricing(&with_pop, &[0]).len(), 1);
        let mut with_plain_pop = instrs;
        with_plain_pop.push(insn(ArmOp::Pop {
            regs: vec![Reg::R4],
        }));
        assert!(trap_branch_pricing(&with_plain_pop, &[0]).is_empty());
    }

    /// #1856: a load whose static offset the encoder materializes costs every
    /// instruction of the expansion, not the flat 2 cycles.
    #[test]
    fn materialized_offset_is_priced_1856() {
        let ldr = |offset| ArmOp::Ldr {
            rd: Reg::R0,
            addr: synth_synthesis::MemAddr {
                base: Reg::R11,
                offset_reg: Some(Reg::R1),
                offset,
            },
        };
        assert_eq!(op_worst_case_cycles(&ldr(0)), 2); // LDR
        assert_eq!(op_worst_case_cycles(&ldr(0x123)), 3); // ADDW; LDR
        assert_eq!(op_worst_case_cycles(&ldr(0x1234)), 4); // MOVW; ADD; LDR
        assert_eq!(op_worst_case_cycles(&ldr(0x11170)), 5); // MOVW; MOVT; ADD; LDR
    }

    #[test]
    fn backward_branch_declines_loop() {
        // A conditional branch to itself-minus (offset -4 halfwords = backward).
        let instrs = vec![
            insn(ArmOp::Cmp {
                rn: Reg::R0,
                op2: Operand2::Imm(0),
            }),
            insn(ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: -4,
            }),
        ];
        assert!(matches!(
            function_wcet("spin", &instrs, "cortex-m4"),
            WcetFunction::Declined {
                reason: WcetDecline::Loop,
                ..
            }
        ));
    }

    #[test]
    fn forward_branch_is_loop_free() {
        // offset -1 is a FORWARD branch (lands at the next halfword) — must NOT
        // be mistaken for a loop.
        let instrs = vec![
            insn(ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: -1,
            }),
            insn(ArmOp::Bx { rm: Reg::LR }),
        ];
        assert!(matches!(
            function_wcet("fwd", &instrs, "cortex-m4"),
            WcetFunction::Bounded { .. }
        ));
    }

    #[test]
    fn call_declines() {
        let instrs = vec![insn(ArmOp::Bl {
            label: "callee".into(),
        })];
        assert!(matches!(
            function_wcet("caller", &instrs, "cortex-m4"),
            WcetFunction::Declined {
                reason: WcetDecline::Call,
                ..
            }
        ));
    }

    #[test]
    fn looped_i64_div_declines() {
        let instrs = vec![insn(ArmOp::I64DivU {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R2,
            rnhi: Reg::R3,
            rmlo: Reg::R4,
            rmhi: Reg::R5,
            elide_zero_guard: false,
        })];
        assert!(matches!(
            function_wcet("div", &instrs, "cortex-m4"),
            WcetFunction::Declined {
                reason: WcetDecline::LoopedExpansion,
                ..
            }
        ));
    }

    // #936 — I64Const/I64Ldr/I64Str are now PRICED (bounded), not declined.
    // Each expected cycle count is `(real encoder byte-length / 2) ×
    // STRAIGHTLINE_CEIL_PER_HALFWORD`, cross-checked against the encoder's
    // own byte length rather than hand-derived, so a future encoder change
    // to these expansions moves both sides together and this stays honest.

    #[test]
    fn i64_const_small_is_bounded() {
        // value=0: both halves fit in 16 bits -> MOVW rdlo + MOVW rdhi only,
        // no MOVT -> 8 bytes -> (8/2)*5 = 20 cycles.
        let instrs = vec![
            insn(ArmOp::I64Const {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                value: 0,
            }),
            insn(ArmOp::Bx { rm: Reg::LR }), // 4
        ];
        match function_wcet("k_small", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 20 + 4),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_const_wide_is_bounded() {
        // value=-1: both halves need MOVT -> MOVW+MOVT per half -> 16 bytes
        // -> (16/2)*5 = 40 cycles.
        let instrs = vec![insn(ArmOp::I64Const {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            value: -1,
        })];
        match function_wcet("k_wide", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 40),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_str_frame_is_bounded() {
        // No offset_reg (a frame/local store): i64_effective_base emits
        // nothing extra -> 2x STR -> 8 bytes -> 20 cycles.
        let instrs = vec![insn(ArmOp::I64Str {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr {
                base: Reg::SP,
                offset: 0,
                offset_reg: None,
            },
        })];
        match function_wcet("s_frame", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 20),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_str_indexed_large_offset_is_bounded() {
        // offset_reg = Some(..) (a real i64.store) with a static offset large
        // enough that i64_effective_base's address materialization ITSELF
        // needs a MOVW to build the immediate before the two ADD.W folds ->
        // 20 bytes -> 50 cycles. This is the #936 case that proved a
        // hand-mirrored predicate would have UNDER-counted: a naive
        // "offset>0xFFF costs 2 extra ADDs" mirror predicts 16 bytes/6
        // cycles here, missing the immediate-materialization ADD.W's own
        // MOVW — which is exactly why this op is priced from the REAL
        // encoder ([`straightline_expansion_real`]) and not a hand mirror.
        let instrs = vec![insn(ArmOp::I64Str {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr {
                base: Reg::R11,
                offset: 0x2000,
                offset_reg: Some(Reg::R2),
            },
        })];
        match function_wcet("s_idx", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 50),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_ldr_is_bounded() {
        // Same shape/derivation as I64Str (shared `i64_effective_base`);
        // priced alongside it (#936) to avoid a cascade-blocking decline
        // identical to I64Str's.
        let instrs = vec![insn(ArmOp::I64Ldr {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr {
                base: Reg::SP,
                offset: 0,
                offset_reg: None,
            },
        })];
        match function_wcet("l_frame", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 20),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    // RQ-59-WCETI64 (#936 residual) — the audit's remaining four real
    // direct-selector emissions are PRICED by the same real-encoder
    // mechanism. Expected cycles = `(real encoder byte-length / 2) ×
    // STRAIGHTLINE_CEIL_PER_HALFWORD` (= 5), with the byte length taken from
    // `encode_thumb`'s actual output per shape — both the aliased
    // (register-reuse) and non-aliased forms are pinned because the encoder
    // emits DIFFERENT byte lengths for them (the exact per-instance
    // sensitivity a hand-mirrored size predicate would have gotten wrong).

    #[test]
    fn i32_wrap_i64_aliased_is_bounded() {
        // rd == rnlo: a genuine 16-bit NOP -> 2 bytes -> (2/2)*5 = 5 cycles.
        let instrs = vec![insn(ArmOp::I32WrapI64 {
            rd: Reg::R0,
            rnlo: Reg::R0,
        })];
        match function_wcet("w_alias", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 5),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i32_wrap_i64_move_is_bounded() {
        // rd != rnlo: a 16-bit MOV -> 2 bytes -> 5 cycles.
        let instrs = vec![insn(ArmOp::I32WrapI64 {
            rd: Reg::R0,
            rnlo: Reg::R2,
        })];
        match function_wcet("w_mov", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 5),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_extend_i32_s_aliased_is_bounded() {
        // rdlo == rn: no MOV, just ASR.W rdhi, rdlo, #31 -> 4 bytes -> 10.
        let instrs = vec![insn(ArmOp::I64ExtendI32S {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rn: Reg::R0,
        })];
        match function_wcet("es_alias", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 10),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_extend_i32_s_move_is_bounded() {
        // rdlo != rn: 16-bit MOV + 32-bit ASR.W -> 6 bytes -> 15.
        let instrs = vec![insn(ArmOp::I64ExtendI32S {
            rdlo: Reg::R2,
            rdhi: Reg::R3,
            rn: Reg::R0,
        })];
        match function_wcet("es_mov", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 15),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_extend_i32_u_is_bounded() {
        // rdlo == rn, low rdhi: just the 16-bit `MOVS rdhi, #0` zero-fill ->
        // 2 bytes -> 5. (The direct selector itself emits raw Mov/Movw via
        // rule_i64_extend_i32_u since RQ-58-SELDSL — this pseudo remains
        // live only on the `select_default` fallback path; priced
        // belt-and-braces so a stream carrying it bounds rather than
        // silently declining.)
        let instrs = vec![insn(ArmOp::I64ExtendI32U {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rn: Reg::R0,
        })];
        match function_wcet("eu", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 5),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn i64_sub_is_bounded() {
        // SUBS (16-bit) + SBC.W (32-bit) -> 6 bytes -> 15. Today's only real
        // emission is inside the f64 trunc-sat decompose (unreachable on a
        // sound core: cortex-m4 cannot even compile it); priced so a future
        // integer-path emission is covered rather than latent.
        let instrs = vec![insn(ArmOp::I64Sub {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        })];
        match function_wcet("sb", &instrs, "cortex-m4") {
            WcetFunction::Bounded { cycles, .. } => assert_eq!(cycles, 15),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn m7_declines_unsupported_core() {
        let instrs = vec![insn(ArmOp::Bx { rm: Reg::LR })];
        assert!(matches!(
            function_wcet("f", &instrs, "cortex-m7"),
            WcetFunction::Declined {
                reason: WcetDecline::UnsupportedCore,
                ..
            }
        ));
    }

    // ---- #1829: the CPU, not the triple, picks the core class ----

    /// The pre-#1829 gate, kept verbatim as the reference: it classified the
    /// TRIPLE. The new gate must agree with it on every target name except
    /// `cortex-m4f`, which is the one behaviour this change moves.
    fn pre_1829_class(triple: &str) -> Option<&'static str> {
        match triple {
            "thumbv7m-none-eabi" | "cortex-m3" => Some("cortex-m3"),
            "thumbv7em-none-eabi" | "cortex-m4" => Some("cortex-m4"),
            _ => None,
        }
    }

    const EVERY_TARGET_NAME_1829: &[&str] = &[
        "thumbv6m-none-eabi",
        "cortex-m0",
        "cortex-m0plus",
        "thumbv7m-none-eabi",
        "cortex-m3",
        "thumbv7em-none-eabi",
        "cortex-m4",
        "thumbv7em-none-eabihf",
        "cortex-m4f",
        "cortex-m7",
        "cortex-m7dp",
        "thumbv8.1m.main-none-eabi",
        "cortex-m55",
        "armv7r-none-eabihf",
        "cortex-r5",
        "aarch64-none-elf",
        "cortex-a53",
        "x86_64",
        "rv32imac",
        "rv32gc",
    ];

    #[test]
    fn core_gate_moves_only_cortex_m4f_1829() {
        use synth_core::target::TargetSpec;
        for name in EVERY_TARGET_NAME_1829 {
            let spec = TargetSpec::from_triple(name).unwrap();
            let new = sound_core_class(wcet_core_key(&spec));
            let old = pre_1829_class(&spec.triple);
            if *name == "cortex-m4f" {
                assert_eq!(old, None, "pre-#1829 declined cortex-m4f");
                assert_eq!(new, Some("cortex-m4"), "cortex-m4f is the M4 class");
            } else {
                assert_eq!(new, old, "{name}: only cortex-m4f may move");
            }
        }
        // The CLI's no-`--target` Arm32 default keeps its pre-#1829 class too.
        let default = TargetSpec {
            isa: synth_core::target::IsaVariant::Arm32,
            ..TargetSpec::cortex_m4()
        };
        assert_eq!(
            sound_core_class(wcet_core_key(&default)),
            pre_1829_class(&default.triple)
        );
    }

    #[test]
    fn m7_and_bare_eabihf_triple_still_decline_1829() {
        use synth_core::target::TargetSpec;
        let instrs = vec![insn(ArmOp::Bx { rm: Reg::LR })];
        for name in ["cortex-m7", "cortex-m7dp", "thumbv7em-none-eabihf"] {
            let spec = TargetSpec::from_triple(name).unwrap();
            assert!(
                matches!(
                    function_wcet("f", &instrs, wcet_core_key(&spec)),
                    WcetFunction::Declined {
                        reason: WcetDecline::UnsupportedCore,
                        ..
                    }
                ),
                "{name} must keep declining unsupported-core"
            );
        }
    }

    #[test]
    fn m4f_integer_bound_equals_m4_bound_1829() {
        use synth_core::target::TargetSpec;
        let instrs = vec![
            insn(ArmOp::Add {
                rd: Reg::R0,
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            }),
            insn(ArmOp::Sdiv {
                rd: Reg::R0,
                rn: Reg::R0,
                rm: Reg::R1,
            }),
            insn(ArmOp::Bx { rm: Reg::LR }),
        ];
        let (m4_spec, m4f_spec) = (TargetSpec::cortex_m4(), TargetSpec::cortex_m4f());
        let m4 = function_wcet("f", &instrs, wcet_core_key(&m4_spec));
        let m4f = function_wcet("f", &instrs, wcet_core_key(&m4f_spec));
        assert!(
            matches!(m4, WcetFunction::Bounded { cycles: 17, .. }),
            "{m4:?}"
        );
        assert_eq!(m4, m4f);
    }

    /// Every VFP instruction declines on the M4F with the op NAMED — never an
    /// integer price, and never the callee-saved VPUSH/VPOP's old 20-cycle
    /// price either (lazy FP stacking is outside the table).
    #[test]
    fn m4f_vfp_ops_decline_by_name_1829() {
        use synth_core::target::TargetSpec;
        use synth_synthesis::VfpReg;
        let m4f = TargetSpec::cortex_m4f();
        let key = wcet_core_key(&m4f);
        let cases = [
            (
                ArmOp::F32Add {
                    sd: VfpReg::S0,
                    sn: VfpReg::S0,
                    sm: VfpReg::S1,
                },
                "F32Add",
            ),
            (ArmOp::VPushCalleeSavedVfp, "VPushCalleeSavedVfp"),
            (ArmOp::VPopCalleeSavedVfp, "VPopCalleeSavedVfp"),
        ];
        for (op, name) in cases {
            let instrs = vec![
                insn(ArmOp::Mov {
                    rd: Reg::R0,
                    op2: Operand2::Imm(1),
                }),
                insn(op),
                insn(ArmOp::Bx { rm: Reg::LR }),
            ];
            match function_wcet("f", &instrs, key) {
                WcetFunction::Declined {
                    reason: WcetDecline::UnmodeledOp,
                    op: Some(op),
                    ..
                } => assert_eq!(op, name),
                other => panic!("{name}: expected a named unmodeled-op decline, got {other:?}"),
            }
        }
    }
}
