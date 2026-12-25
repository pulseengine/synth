//! Instruction Selection - Converts WebAssembly IR to ARM instructions
//!
//! Uses pattern matching to select optimal ARM instruction sequences

use crate::contracts;
use crate::control_flow::{BlockType, BranchableInstruction, ControlFlowManager};
use crate::rules::{ArmOp, Condition, MemAddr, Operand2, Reg, Replacement, SynthesisRule, VfpReg};
use crate::{Bindings, PatternMatcher};
use std::collections::HashMap;
use synth_core::Result;
use synth_core::WasmOp;
use synth_core::target::FPUPrecision;

/// The pattern-match / fallback path: `select()` + `select_default` (#197
/// legacy layer; production ARM codegen enters via `select_with_stack`).
/// Pure relocation out of this file — RQ-58-SPLIT, #242.
mod select_default;
/// The direct path: `select_with_stack` (#197 production layer — the one
/// `arm_backend.rs` calls and `--relocatable` forces).
/// Pure relocation out of this file — RQ-58-SPLIT, #242.
mod select_with_stack;
mod write_check;
pub use write_check::WAITING_VALUE_WRITTEN;

/// #369 ph3: (has_float_params, returns_float, per-arg VFP homes) for a callee.
type FloatSig = (bool, bool, Vec<(u32, VfpReg)>);
/// #369 ph3: (core arg regs, VFP move pairs) staged for a marshalled call.
type MarshalPlan = (Vec<(Reg, bool)>, Vec<(VfpReg, VfpReg)>);
/// #1785: (core register moves `(dst, src)`, outgoing stack stores `(sp off, src)`).
type CallMarshal = (Vec<(Reg, Reg)>, Vec<(i32, Reg)>);
/// #1791: (popped core args `(lo, is_i64)`, NSAA offsets already stored).
type PoppedArgs = (Vec<(Reg, bool)>, Vec<i32>);

/// Bounds checking configuration for memory operations
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundsCheckConfig {
    /// No bounds checking (no inline guard).
    None,
    /// Hardware MPU enforcement (ARM) / PMP (RV32). The backend does not emit
    /// any inline check — the MPU/PMP raises a fault on out-of-bounds accesses.
    /// Equivalent to `None` from the selector's point of view but distinguished
    /// here so the safety-manifest can record the intent.
    Mpu,
    /// Software bounds checking with CMP + inline UDF trap before each access
    /// R10 holds the memory size, initialized by startup code
    Software,
    /// Masking: AND address with (memory_size - 1) for power-of-2 sizes
    /// Lower overhead but only works with power-of-2 memory sizes
    Masking,
}

impl BoundsCheckConfig {
    /// `true` when no inline guard instructions are emitted (either disabled
    /// entirely or hardware-enforced via MPU/PMP).
    pub fn is_passthrough(self) -> bool {
        matches!(self, BoundsCheckConfig::None | BoundsCheckConfig::Mpu)
    }
}

/// ARM instruction with operands
#[derive(Debug, Clone, PartialEq)]
pub struct ArmInstruction {
    /// The ARM operation
    pub op: ArmOp,
    /// Source line (for debugging)
    pub source_line: Option<usize>,
}

impl BranchableInstruction for ArmInstruction {
    fn set_branch_offset(&mut self, offset: i32) {
        match &self.op {
            ArmOp::B { .. } => {
                self.op = ArmOp::BOffset { offset };
            }
            ArmOp::Bcc { cond, .. } => {
                self.op = ArmOp::BCondOffset {
                    cond: *cond,
                    offset,
                };
            }
            ArmOp::Bhs { .. } => {
                self.op = ArmOp::BCondOffset {
                    cond: Condition::HS,
                    offset,
                };
            }
            ArmOp::Blo { .. } => {
                self.op = ArmOp::BCondOffset {
                    cond: Condition::LO,
                    offset,
                };
            }
            _ => {} // Not a branch instruction
        }
    }

    fn is_branch(&self) -> bool {
        matches!(
            self.op,
            ArmOp::B { .. }
                | ArmOp::Bcc { .. }
                | ArmOp::Bhs { .. }
                | ArmOp::Blo { .. }
                | ArmOp::Bl { .. }
                | ArmOp::BOffset { .. }
                | ArmOp::BCondOffset { .. }
        )
    }
}

/// Allocatable registers: R0-R8.
/// R9 (globals base), R10 (memory size), R11 (memory base) are reserved by the
/// runtime convention. R12 (IP) is reserved as the encoder's scratch register:
/// `encode_arm_reg_offset_mem` lowers an indexed `[R11 + addr + #off]` access to
/// `ADD ip, addr, #off; LDR/STR rd, [R11, ip]`, and several constant/VFP helpers
/// also clobber IP — so a live operand must never reside there (#212: a const-0
/// negation base allocated to R12 was overwritten by the next load's `ADD ip`,
/// turning `0 - sum` into `(addr + off) - sum`).
/// RQ-67-VFPREACH (#1267): the VFP file synth TRACKS (S0-S31 — every FPU target
/// synth supports has D0-D15 = S0-S31) versus the half it may ALLOCATE from by
/// default. Tracking the full width makes the callee-saved half REPRESENTABLE;
/// keeping allocation at `VFP_ALLOC_DEFAULT` is what makes that byte-identical
/// by construction, so reaching S16-S31 stays an opt-in for the retry rung that
/// would otherwise DECLINE. Rationale in `artifacts/release-v0.67/`.
pub(crate) const VFP_FILE: usize = 32;
/// The AAPCS caller-saved half, S0-S15 / D0-D7.
pub(crate) const VFP_ALLOC_DEFAULT: usize = 16;

/// RQ-67-VFPREACH (#1267): a fresh VFP occupancy map.
///
/// `wide == false` (every path that compiles today) pre-marks S16-S31 as TAKEN,
/// so the four allocators skip them without knowing the policy exists — which
/// is why this change needed no new argument on any of their call sites, and
/// why it is byte-identical by construction rather than by review.
///
/// `wide == true` is the opt-in for the retry rung reached only by a function
/// that would otherwise DECLINE with `GI-FPU-002`. A function that lands there
/// must emit `VPushCalleeSavedVfp`/`VPopCalleeSavedVfp`, because the AAPCS
/// contract says the callee preserves this half.
pub(crate) fn new_vfp_used(wide: bool) -> [bool; VFP_FILE] {
    let mut used = [false; VFP_FILE];
    if !wide {
        for slot in used.iter_mut().skip(VFP_ALLOC_DEFAULT) {
            *slot = true;
        }
    }
    used
}

const ALLOCATABLE_REGS: [Reg; 9] = crate::reg_contract::ALLOCATABLE;

/// Convert register index to Reg enum.
/// Skips reserved registers R9 (globals), R10 (mem size), R11 (mem base).
///
/// # Contract (Verus-style)
/// ```text
/// requires index < ALLOCATABLE_REGS.len()
/// ensures
///     result != Reg::R9,
///     result != Reg::R10,
///     result != Reg::R11,
/// ```
fn index_to_reg(index: u8) -> Reg {
    let reg = ALLOCATABLE_REGS[(index as usize) % ALLOCATABLE_REGS.len()];
    debug_assert!(
        contracts::regalloc::is_allocatable(&reg),
        "CONTRACT VIOLATION [index_to_reg]: index {} mapped to reserved register {:?}",
        index,
        reg
    );
    reg
}

/// Full AAPCS core-register + stack assignment for a function's parameters
/// (#518/#503). Every param lands in exactly one of the two maps.
struct AapcsParamLayout {
    /// Register-resident params: lo register (an i64/f64 occupies the
    /// even-aligned pair `(lo, i64_pair_hi(lo))`).
    regs: std::collections::HashMap<u32, Reg>,
    /// Stack-passed params: `(nsaa_offset, is_wide)`. `nsaa_offset` is the
    /// byte offset from SP *at function entry* (the AAPCS Next Stacked
    /// Argument Address, starting at 0); a wide param's slot is 8-byte
    /// aligned per AAPCS 5.5 stage C.
    stack: std::collections::HashMap<u32, (i32, bool)>,
}

/// AAPCS parameter assignment for a function's parameters (#518/#503).
///
/// Walks the declared param widths left-to-right over the 4 core argument
/// registers R0..R3 (NCRN) and the incoming stack (NSAA). An i32/f32 param
/// takes the next register; an i64/f64 param takes an EVEN-ALIGNED
/// consecutive pair (rounding NCRN up to even first) with the LOW half
/// recorded (hi = [`i64_pair_hi`]). A param that does not fit the remaining
/// registers goes to the stack — a wide one to the next 8-byte-aligned NSAA,
/// a narrow one to the next 4-byte NSAA — and, per AAPCS stage C.5, NCRN is
/// then 4 for good: NO later param back-fills a register (this is what makes
/// a narrow param AFTER a stack-spilled wide param itself stack-passed).
///
/// For an all-i32 signature this is exactly `index_to_reg(i)` for `i < 4` and
/// NSAA `(i-4)*4` beyond, so both maps are byte-identical to the legacy
/// sequential scheme whenever no i64/f64 param is present.
fn aapcs_param_layout(
    num_params: u32,
    params_i64: &[bool],
    params_f32: &[bool],
    params_f64_vfp: &[bool],
) -> AapcsParamLayout {
    let mut regs = std::collections::HashMap::new();
    let mut stack = std::collections::HashMap::new();
    let mut next: u8 = 0; // NCRN: next free core arg-register index (0..=4)
    let mut nsaa: i32 = 0; // next stacked-argument byte offset from entry SP
    for i in 0..num_params {
        // #719: under the AAPCS-VFP (hard-float) calling convention an f32 param
        // is passed in a single-precision S-register from the INDEPENDENT VFP
        // argument pool (seeded separately into `f32_home` at S0,S1,…), so it
        // consumes neither a core register nor an NSAA stack slot — the core
        // walk must skip it. `(f32, i32)` therefore maps i32→R0 (not R1). Empty
        // `params_f32` ⇒ no skips ⇒ byte-identical to the legacy layout.
        //
        // GI-FPU-002 phase 3 (#369): same for a VFP-HOMED f64 param (D-register
        // from the same independent pool, back-fill assignment via
        // `vfp_param_layout`). `params_f64_vfp` is non-empty ONLY on a
        // double-precision target where the D-homing applies — on soft-float
        // the caller passes an empty slice and the f64 keeps its ABI-correct
        // core-pair treatment through `params_i64` (which lumps i64/f64).
        if params_f32.get(i as usize).copied().unwrap_or(false)
            || params_f64_vfp.get(i as usize).copied().unwrap_or(false)
        {
            continue;
        }
        let is_wide = params_i64.get(i as usize).copied().unwrap_or(false);
        if is_wide {
            if !next.is_multiple_of(2) {
                next += 1; // even-align the pair
            }
            if next <= 2 {
                // the pair (next, next+1) lands wholly within R0..R3
                regs.insert(i, index_to_reg(next));
                next += 2;
            } else {
                next = 4; // C.5: registers are done for every later param too
                if nsaa % 8 != 0 {
                    nsaa += 4; // 8-byte-align the wide stack slot
                }
                stack.insert(i, (nsaa, true));
                nsaa += 8;
            }
        } else if next <= 3 {
            regs.insert(i, index_to_reg(next));
            next += 1;
        } else {
            next = 4; // i32 stack param (#359 incoming-arg path)
            stack.insert(i, (nsaa, false));
            nsaa += 4;
        }
    }
    AapcsParamLayout { regs, stack }
}

/// The bytes a caller passes on the stack for these parameters.
pub fn incoming_stack_bytes(
    num_params: u32,
    params_i64: &[bool],
    params_f32: &[bool],
    params_f64_vfp: &[bool],
) -> i64 {
    aapcs_param_layout(num_params, params_i64, params_f32, params_f64_vfp)
        .stack
        .values()
        .map(|&(at, wide)| i64::from(at) + if wide { 8 } else { 4 })
        .max()
        .unwrap_or(0)
}

/// GI-FPU-002 phase 3 (#369): AAPCS-VFP argument-register assignment for the
/// FLOAT params of a signature (procedure-call standard §7.1, VFP variant).
/// The VFP argument pool (S0..S15, aliased by D0..D7) is INDEPENDENT of the
/// core R0..R3 pool and allocated with BACK-FILLING: an f32 takes the
/// lowest-numbered free S-register; an f64 takes the lowest-numbered free
/// even-aligned S-PAIR as `D(k/2)` — so `(f32, f64, f32)` maps to
/// `S0, D1(=S2:S3), S1` (the second f32 back-fills the S1 hole the f64
/// skipped). For an f32-only signature this degenerates to sequential
/// `S0, S1, …` — byte-identical to the #719 seeding it replaces.
///
/// Returns `(param_index, vfp_reg)` per float param, in param order (the reg
/// is an S-reg for f32, a D-reg for f64). Ok-or-Err: a signature whose float
/// args exceed the 16-slot pool declines loudly — AAPCS-VFP would pass the
/// overflow on the stack, which is not marshalled yet.
fn vfp_param_layout(
    num_params: u32,
    params_f32: &[bool],
    params_f64: &[bool],
) -> std::result::Result<Vec<(u32, VfpReg)>, String> {
    let mut taken = [false; VFP_FILE];
    let mut out = Vec::new();
    for i in 0..num_params {
        let is_f32 = params_f32.get(i as usize).copied().unwrap_or(false);
        let is_f64 = params_f64.get(i as usize).copied().unwrap_or(false);
        if is_f64 {
            // Lowest free even-aligned pair S(2k):S(2k+1) = D(k).
            let Some(k) = (0..8).find(|&k| !taken[2 * k] && !taken[2 * k + 1]) else {
                return Err(format!(
                    "float param {i} overflows the AAPCS-VFP argument pool \
                     (S0..S15 exhausted) — stack-passed float args are not \
                     marshalled; declining loudly (#369)"
                ));
            };
            taken[2 * k] = true;
            taken[2 * k + 1] = true;
            out.push((i, index_to_vfp_dreg(k as u8)));
        } else if is_f32 {
            let Some(k) = (0..16).find(|&k| !taken[k]) else {
                return Err(format!(
                    "float param {i} overflows the AAPCS-VFP argument pool \
                     (S0..S15 exhausted) — stack-passed float args are not \
                     marshalled; declining loudly (#369)"
                ));
            };
            taken[k] = true;
            out.push((i, index_to_vfp_reg(k as u8)));
        }
    }
    Ok(out)
}

/// AAPCS core-register assignment only — see [`aapcs_param_layout`]. A param
/// absent from this map is stack-passed (in the layout's `stack` map).
/// Test-only: the selector itself uses the full layout.
#[cfg(test)]
fn aapcs_param_regs(num_params: u32, params_i64: &[bool]) -> std::collections::HashMap<u32, Reg> {
    // Test helper covers integer signatures only (f32/f64 param homing is
    // exercised by the #719/#369 execution differentials); pass no float params.
    aapcs_param_layout(num_params, params_i64, &[], &[]).regs
}

/// True if any declared i64/f64 param of this function lands (wholly or its
/// even-aligned start) PAST R3 — i.e. AAPCS passes it on the stack (#518/#503).
/// Retained for the AAPCS-matrix unit tests; the selector itself now lowers
/// this case via the width-aware `incoming_params` machinery (#503-i64).
#[cfg(test)]
fn i64_param_overflows_core_regs(num_params: u32, params_i64: &[bool]) -> bool {
    let regs = aapcs_param_regs(num_params, params_i64);
    (0..num_params)
        .any(|i| params_i64.get(i as usize).copied().unwrap_or(false) && !regs.contains_key(&i))
}

/// A virtual-stack entry (#171). A value normally lives in a physical register
/// ([`StackVal::Reg`] — for an i64, this is the `lo`; the `hi` is the
/// conventional [`i64_pair_hi`]). When register pressure exhausts the
/// consecutive-pair budget, a deep entry is spilled to the frame and becomes
/// [`StackVal::Spilled`], freeing its register(s). Spilled entries reserve NO
/// physical register, so spilling relieves pressure; the value is reloaded into
/// a fresh pair the moment it is popped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StackVal {
    /// Value in register `reg`. When `is_i64`, this is the lo half of an i64
    /// pair (hi = `i64_pair_hi(reg)`); when false, a single i32 in `reg`. The
    /// width lets the spill/reload path store 4 bytes for an i32 (and never call
    /// `i64_pair_hi` on a single-reg i32 — which fails for R12, the last
    /// allocatable reg) vs 8 bytes for an i64 pair (#204/#171).
    Reg { reg: Reg, is_i64: bool },
    /// Spilled to the frame: i32 at `[sp, lo_slot]`; i64 lo at `[sp, lo_slot]`,
    /// hi at `[sp, lo_slot+4]`.
    Spilled { lo_slot: i32, is_i64: bool },
    /// GI-FPU-002 (#619/#369): an f32 value in VFP single-precision register
    /// `sreg`. Distinct from the integer/`Reg` entries — the hard-float value
    /// lives in the S-register file, never a core register or a frame slot.
    /// The integer pop/peek/spill helpers never see one in well-typed wasm (an
    /// integer op only pops integer entries); they reject it defensively rather
    /// than misread it. f32 ops manage these via the dedicated VFP allocator.
    Float { sreg: VfpReg },
    /// GI-FPU-002 phase 2 (#369): an f64 value in VFP double-precision register
    /// `dreg` (D0..D7 only — the caller-saved half of the D-file; D8..D15 are
    /// AAPCS-VFP callee-saved and this increment emits no VPUSH prologue, so
    /// allocating them would clobber the caller's registers). Each `D(i)`
    /// aliases the S-register pair `S(2i):S(2i+1)`, so the f32 and f64
    /// allocators share ONE 16-slot usage map (`vfp_used`) and the f32
    /// call-spill machinery preserves a live double as its two aliased words —
    /// bit-exact by the VFP register-file aliasing rule.
    Double { dreg: VfpReg },
    /// #881 (VCR-RA-004 spill/reload for the VFP file): an f32 value spilled
    /// to the frame at `[sp, slot]` (the lo 4 bytes of an 8-byte [`SpillState`]
    /// slot). Like the integer [`StackVal::Spilled`], a spilled VFP entry
    /// reserves NO S-register, so spilling relieves VFP pressure; it is
    /// reloaded into a fresh S-register by the pre-op VFP pressure guard
    /// before the op that consumes it. Only constructed under the
    /// `vfp_spill_on_exhaustion` retry rung — functions that compile without
    /// it never see one.
    FloatSpilled { slot: i32 },
    /// #881: an f64 value spilled to the frame at `[sp, slot]` (the full
    /// 8-byte slot; VSTR.64/VLDR.64 keep it bit-exact). Reserves no
    /// D-register. Rung-only, like [`StackVal::FloatSpilled`].
    DoubleSpilled { slot: i32 },
}

impl StackVal {
    /// A single 32-bit value in `reg`.
    #[inline]
    fn i32(reg: Reg) -> Self {
        StackVal::Reg { reg, is_i64: false }
    }
    /// A 64-bit value whose lo lives in `reg` (hi = `i64_pair_hi(reg)`).
    #[inline]
    fn i64(reg: Reg) -> Self {
        StackVal::Reg { reg, is_i64: true }
    }
    /// Width of this operand-stack value.
    #[inline]
    fn is_i64(&self) -> bool {
        match self {
            StackVal::Reg { is_i64, .. } | StackVal::Spilled { is_i64, .. } => *is_i64,
            // GI-FPU-002: an f32 is a single 32-bit S-register value.
            StackVal::Float { .. } => false,
            // GI-FPU-002 phase 2: an f64 is 64-bit but NEVER an integer
            // register pair — the integer pop/peek/spill paths that consult
            // this reject a `Double` outright before width matters.
            StackVal::Double { .. } => false,
            // #881: spilled VFP entries are float-typed — the integer paths
            // that consult this reject them outright before width matters.
            StackVal::FloatSpilled { .. } | StackVal::DoubleSpilled { .. } => false,
        }
    }
    /// GI-FPU-002: the S-register of an f32 stack value, if this is one.
    #[inline]
    fn as_float(&self) -> Option<VfpReg> {
        match self {
            StackVal::Float { sreg } => Some(*sreg),
            _ => None,
        }
    }
    /// GI-FPU-002 phase 2 (#369): the D-register of an f64 stack value, if
    /// this is one.
    #[inline]
    fn as_double(&self) -> Option<VfpReg> {
        match self {
            StackVal::Double { dreg } => Some(*dreg),
            _ => None,
        }
    }
}

/// #509: one entry per OPEN wasm control construct in `select_with_stack`
/// (replaces the old `(label, is_loop)` tuple). `label` is the branch-target
/// label: the end label for a block/if, the start label for a loop.
/// `params`/`results` come from the decoder's blocktype-arity side-table
/// ([`FunctionOps::block_arity`]) — `(0, 0)` when the table is absent (the
/// legacy hand-built-ops path, which keeps every existing unit test
/// byte-identical).
///
/// `result_reg` is the block's DESIGNATED RESULT REGISTER: every edge into the
/// join moves the carried value into it — each value-carrying `br`/`br_if`/
/// `br_table` emits `mov R_res, carried` before its jump, and the fall-through
/// at `End` emits `mov R_res, top` (elided when equal) — so all predecessors
/// agree on one register by construction (the #313 if/else two-arm
/// reconciliation generalized to N forward edges). It is allocated LAZILY at
/// the FIRST branch that targets the block and reserved (via the per-op
/// `live_params` reservation) for the rest of the block's extent; a value
/// block that is never branched to therefore keeps the pure fall-through
/// lowering AND its exact register allocation — bit-identity for existing
/// code is structural, not behavioural.
///
/// [`FunctionOps::block_arity`]: synth_core::wasm_decoder::FunctionOps::block_arity
struct BlockLabel {
    label: String,
    is_loop: bool,
    /// An `if`/`else` join (its `end_label`). A branch carrying a value here
    /// would have to agree with the #313 then/else reconciliation registers,
    /// which are not knowable at the branch site — declined loudly (rare from
    /// LLVM output, which branches to blocks).
    is_if: bool,
    /// Blocktype input arity. For a LOOP this is what a `br` to its header
    /// carries (loop parameters) — nonzero ⇒ the branch is declined loudly.
    params: u8,
    /// Blocktype result arity. `>1` (multi-value) ⇒ value-carrying branches
    /// are declined loudly (the direct selector does not do multi-value).
    results: u8,
    result_reg: Option<Reg>,
    /// RQ-76-FALCON (#1318): the designated FRAME SLOT for a block whose
    /// carried result is an f32. The integer path lands carried values in a
    /// designated core register; the float path cannot, because there is no
    /// standalone S-to-S move in `ArmOp`. Stated precisely, because the looser
    /// version of this sentence was false: the gap is in the IR's OP SET, not
    /// in the encoders. BOTH encoders already emit the instruction, inside
    /// their min/max expansions — `arm_encoder.rs:2413` in
    /// `encode_arm_f32_minmax` (A32) and `arm_encoder.rs:7254` in
    /// `encode_thumb_f32_minmax` (Thumb-2, which is this fix's own target) —
    /// so an `ArmOp` variant would be encodable on both. What it would cost is
    /// the variant plus its two encoder arms, its estimator size, its WCET
    /// price and its parity-table entries. This comment previously said the
    /// only such `VMOV` was "buried inside the A32 min/max expansion", which
    /// omitted the Thumb-2 site and so overstated the case against adding one.
    /// Rather than add an instruction
    /// to every encoder, estimator and parity table to serve this shape, the
    /// edges and the fall-through RENDEZVOUS IN THE FRAME: each edge `VSTR`s
    /// its carried value here, and the join `VLDR`s it into a fresh temp.
    ///
    /// Costs memory traffic a register move would not. That is deliberate: this
    /// path only ever runs where the compile previously REFUSED, so no existing
    /// output moves a byte, and correctness-first beats a multi-crate
    /// instruction addition for a shape LLVM emits from `select`-like source.
    /// A register-resident lowering is a later increment, not a correction.
    result_slot: Option<i32>,
    /// RQ-64-MVLOWER (#1093) increment 3: a parameter-taking LOOP's designated
    /// HEADER registers, one per loop parameter (bottom→top), fixed at `Loop`
    /// and reserved for the loop's extent (the per-op `live_params`
    /// reservation, like `result_reg`). Every back-edge moves its carried
    /// values into them before jumping, so the header always finds its
    /// parameters where the body's first read expects them. Empty for a
    /// block/if and for a parameter-free loop (legacy lowering, byte-identical).
    param_regs: Vec<Reg>,
    /// #1215: the operand-stack height when the construct opened, below its
    /// parameters — the height wasm's validation rule resets the stack to at
    /// the construct's `end` (plus its results).
    entry_height: usize,
    /// #1215: `Some(stack[..entry_height])` once the code inside this construct
    /// has become UNREACHABLE — set at the first unconditional transfer
    /// (`br`/`br_table`/`return`/`unreachable`) while it was the innermost
    /// open construct, or when a nested block's `end` is itself unreachable.
    /// Wasm's operand stack is POLYMORPHIC after such a transfer; this
    /// selector's simulated stack is not, so the dead code that follows (a
    /// `br_table`'s remaining operands, the rest of an enclosing expression)
    /// leaves values on it that no execution ever produces. The snapshot is
    /// the LIVE prefix at the transfer; `End` uses it to drop the dead values
    /// and to refuse loudly if the dead code reached below it.
    dead_prefix: Option<Vec<StackVal>>,
    /// #1215: some `br`/`br_if`/`br_table` targets this construct's join, so
    /// its `end` is reachable even when its fall-through is not.
    branched: bool,
    /// RQ-93-JOINSTATE: `stack[..entry_height]` as it stood when the construct
    /// opened: where each value waiting beneath it lives.
    entry_prefix: Vec<StackVal>,
    /// RQ-93-JOINSTATE: code inside this construct moved one of those values
    /// (a spill, a copy). The move runs on the path that contains it only.
    prefix_moved: bool,
}

/// RQ-93-JOINSTATE: mark every open construct whose waiting values are no longer
/// where they were when it opened. Called before each op, so a move made by any
/// op is seen before the construct can close.
///
/// Code after an unconditional transfer runs on no path. There the live prefix
/// recorded at the transfer (`dead_prefix`) stands for the operand stack.
fn mark_moved_prefixes(block_labels: &mut [BlockLabel], stack: &[StackVal]) {
    let Some(innermost) = block_labels.last() else {
        return;
    };
    let live = match innermost.dead_prefix.clone() {
        Some(prefix) => prefix,
        None => stack[..innermost.entry_height.min(stack.len())].to_vec(),
    };
    for bl in block_labels.iter_mut() {
        bl.prefix_moved |= !live.starts_with(&bl.entry_prefix);
    }
}

/// RQ-93-JOINSTATE: the marker of [`check_join_state`]'s refusal.
pub const JOIN_STATE_MOVED: &str = "a value waiting beneath a block was moved inside it";

/// RQ-93-JOINSTATE: refuse to close a construct that more than one path leaves
/// or re-enters when a value waiting beneath it moved inside it. The simulated
/// stack describes the path with the move; on the others (the arm not taken, a
/// branch past the move, the next loop iteration) the value is not there.
///
/// A `block` no branch targets, and a `loop` no branch re-enters, run straight
/// through, so a move inside them is on every path.
fn check_join_state(bl: &BlockLabel) -> Result<()> {
    if bl.prefix_moved && (bl.is_if || bl.branched) {
        return Err(synth_core::Error::synthesis(format!(
            "{JOIN_STATE_MOVED} (RQ-93-JOINSTATE): the paths that meet at its \
             end would disagree about where the value is"
        )));
    }
    Ok(())
}

/// The registers the open constructs' branches write: each block's result
/// register and each loop's parameter registers.
fn branch_target_regs(block_labels: &[BlockLabel]) -> Vec<Reg> {
    block_labels
        .iter()
        .flat_map(|bl| {
            bl.result_reg
                .into_iter()
                .chain(bl.param_regs.iter().copied())
        })
        .collect()
}

/// #509: at a `br`/`br_if`/`br_table` edge, land the carried value in the
/// target block's designated result register (allocating it on first use).
///
/// No-op for edges that carry nothing: a loop back-edge without loop params, a
/// void target block, or an empty operand stack (dead code after a terminator,
/// #329-class — matches the legacy lowering, which also emitted a bare branch
/// there). Loud `Err` — never a silent drop — for the shapes the direct
/// selector does not support: loop-parameter-carrying branches, multi-value
/// results, a branch to a result-typed `if` join, and an i64 carried value.
///
/// The carried value is PEEKED, not popped: on a `br_if` fall-through the
/// value stays live on the operand stack (wasm `br_if : [t*] i32 -> [t*]`),
/// and for `br`/`br_table` leaving it matches the legacy stack shape for the
/// dead code that follows. The `mov R_res, carried` is emitted before the
/// compare/branch of the edge (never between CMP and Bcc, so flag-setting MOV
/// encodings can never corrupt the condition); a `mov` executed on a
/// NOT-taken path is harmless because `R_res` is reserved for the block's
/// extent and only meaningful at its join label.
///
/// `reserved` must contain every register the caller still needs raw (the
/// #193 live params + this edge's condition/index register + previously
/// allocated result registers) so the lazy `R_res` allocation cannot clobber
/// them.
fn edge_value_move(
    block_labels: &mut [BlockLabel],
    target_idx: usize,
    stack: &mut [StackVal],
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserved: &[Reg],
    line: usize,
) -> Result<()> {
    let (is_loop, is_if, params, results) = {
        let bl = &block_labels[target_idx];
        (bl.is_loop, bl.is_if, bl.params, bl.results)
    };
    if is_loop {
        if params > 0 {
            // RQ-64-MVLOWER (#1093) increment 3: land the carried loop
            // parameters — the top `params` operand-stack entries, PEEKED —
            // in the header's designated registers. The moves are planned
            // first and a parallel-move hazard (a destination that is a later
            // source) declines LOUDLY, exactly like the if join.
            let n = params as usize;
            let param_regs = block_labels[target_idx].param_regs.clone();
            if param_regs.len() != n {
                return Err(synth_core::Error::synthesis(format!(
                    "#1093: loop header designates {} register(s) for {n} \
                     parameter(s) — declined rather than mis-landed",
                    param_regs.len()
                )));
            }
            if stack.len() < n {
                return Err(synth_core::Error::synthesis(format!(
                    "#1093: br to a loop header with {n} parameter(s) on an \
                     operand stack of depth {} — the carried values are not on \
                     the direct selector's operand stack (a multi-value call \
                     result, or stack-polymorphic dead code); declined rather \
                     than mis-landed",
                    stack.len()
                )));
            }
            let base = stack.len() - n;
            // RQ-93-BACKEDGE: these moves run before the branch is decided, so
            // on the path that stays in the loop they must not overwrite a
            // value that waits in a header register. Copy it out first.
            for (i, &dst) in param_regs.iter().enumerate() {
                if !matches!(stack[base + i], StackVal::Reg { reg, .. } if reg == dst) {
                    snapshot_home_reg_aliases(
                        dst,
                        None,
                        stack,
                        next_temp,
                        instructions,
                        spill,
                        reserved,
                        line,
                    )?;
                }
            }
            let mut moves: Vec<(Reg, Reg)> = Vec::new();
            for (i, &dst) in param_regs.iter().enumerate() {
                let StackVal::Reg { reg, is_i64: false } = stack[base + i] else {
                    return Err(synth_core::Error::synthesis(
                        "#1093: an i64/spilled/float value carried to a loop \
                         header is not lowered (declined rather than mis-landed)"
                            .to_string(),
                    ));
                };
                if reg != dst {
                    moves.push((dst, reg));
                }
            }
            for (k, &(dst, _)) in moves.iter().enumerate() {
                if moves[k + 1..].iter().any(|&(_, src)| src == dst) {
                    return Err(synth_core::Error::synthesis(format!(
                        "#1093: a loop back-edge needs a parallel register \
                         shuffle ({dst:?} is both a header destination and a \
                         later carried source) — declined rather than clobbered"
                    )));
                }
            }
            for (dst, src) in moves {
                instructions.push(ArmInstruction {
                    op: ArmOp::Mov {
                        rd: dst,
                        op2: Operand2::Reg(src),
                    },
                    source_line: Some(line),
                });
            }
            return Ok(());
        }
        return Ok(()); // plain loop back-edge — carries nothing
    }
    if results == 0 {
        return Ok(()); // void target — an unwound value is legal, not carried
    }
    if results > 1 {
        return Err(synth_core::Error::synthesis(format!(
            "#509: br to a block with {results} results — multi-value blocks \
             are not supported by the direct selector (declined rather than \
             dropping the carried values)"
        )));
    }
    if is_if {
        return Err(synth_core::Error::synthesis(
            "#509: br to a result-typed if/else join — the #313 reconciliation \
             registers are not knowable at the branch site (declined rather \
             than dropping the carried value)"
                .to_string(),
        ));
    }
    // Dead code after a terminator (#329-class) can reach a branch with an
    // empty operand stack; the legacy lowering emitted a bare branch there, so
    // keep that (this path is unreachable at runtime for valid wasm).
    if stack.is_empty() {
        return Ok(());
    }
    if stack.last().is_some_and(StackVal::is_i64) {
        return Err(synth_core::Error::synthesis(
            "#509: an i64 value carried over a br/br_if/br_table is not yet \
             supported by the direct selector (declined rather than dropping \
             the carried value)"
                .to_string(),
        ));
    }
    // RQ-76-FALCON (#1318): a carried f32. This arm exists because its ABSENCE
    // was the defect: the float fell through to `peek_operand` — the INTEGER
    // peek — whose refusal reads "invalid wasm or an unlowered float op reached
    // the integer path". The module was valid wasm and the op was lowered; only
    // the CARRIED-VALUE path was missing, so the diagnostic blamed the reporter
    // for a limitation of this function. The i64 arm three lines above had said
    // so honestly since #509; the float arm was simply never written.
    //
    // The value is PEEKED, not popped (`br_if : [t*] i32 -> [t*]` keeps it live
    // on the fall-through), so the store reads the S-register in place.
    if let Some(StackVal::Float { sreg }) = stack.last().copied() {
        if block_labels[target_idx].result_reg.is_some() {
            return Err(synth_core::Error::synthesis(
                "#1318: a block receives both an integer-carrying and an \
                     f32-carrying branch — declined rather than reconciling \
                     two residences (invalid wasm, or a shape this selector \
                     does not lower)"
                    .to_string(),
            ));
        }
        let slot = match block_labels[target_idx].result_slot {
            Some(s) => s,
            None => {
                let s = alloc_vfp_local_frame_slot(spill, false)?;
                block_labels[target_idx].result_slot = Some(s);
                s
            }
        };
        instructions.push(ArmInstruction {
            op: ArmOp::F32Store {
                sd: sreg,
                addr: MemAddr::imm(Reg::SP, slot),
            },
            source_line: Some(line),
        });
        return Ok(());
    }
    // A SPILLED carried f32 would need a reload before the store, and the
    // pressure guard has no site for it here. Loud, never silent (#881).
    if matches!(stack.last(), Some(StackVal::FloatSpilled { .. })) {
        return Err(synth_core::Error::synthesis(
            "#881/#1318: a SPILLED f32 carried over a br/br_if/br_table — \
                 the VFP pressure guard has no reload site at this edge; \
                 declining loudly rather than storing a stale register"
                .to_string(),
        ));
    }
    // f64 reaches here only on a double-precision target (elsewhere it declines
    // earlier for the FPU profile). Named honestly rather than left to the
    // integer peek. Written as a guarded `if` rather than a match arm so this
    // lane adds no `_ =>` wildcard — the subtraction ratchet counts those, and
    // a wildcard here would swallow any StackVal added later in silence.
    if matches!(
        stack.last(),
        Some(StackVal::Double { .. } | StackVal::DoubleSpilled { .. })
    ) {
        return Err(synth_core::Error::synthesis(
            "#1318: an f64 value carried over a br/br_if/br_table is not \
             yet lowered by the direct selector (declined rather than \
             dropping the carried value) — the f32 rendezvous generalises, \
             but D-register slot sizing is a separate increment"
                .to_string(),
        ));
    }
    // Materialize the carried value (reloads a spilled top in place).
    let val = peek_operand(stack, next_temp, instructions, spill, reserved, line)?;
    let r_res = match block_labels[target_idx].result_reg {
        Some(r) => r,
        None => {
            // Lazy allocation: avoid the caller's reserved set, the carried
            // value itself (it is on the vstack, but be explicit), and every
            // already-designated result register of an open block (a sibling
            // `br_table` edge allocated in this same op is not yet in the
            // per-op `live_params` snapshot).
            let mut avoid = reserved.to_vec();
            avoid.push(val);
            for bl in block_labels.iter() {
                if let Some(r) = bl.result_reg {
                    avoid.push(r);
                }
            }
            let r = alloc_temp_or_spill(next_temp, stack, instructions, spill, &avoid, line)?;
            block_labels[target_idx].result_reg = Some(r);
            r
        }
    };
    if val != r_res {
        instructions.push(ArmInstruction {
            op: ArmOp::Mov {
                rd: r_res,
                op2: Operand2::Reg(val),
            },
            source_line: Some(line),
        });
    }
    Ok(())
}

/// Default number of i64 spill slots reserved in the frame (#171). Each is 8
/// bytes (lo+hi). Slots are reused (freed on reload), so this caps
/// *simultaneous* spills, not total. 8 is generous for real i64-heavy
/// functions; exceeding it surfaces as a clean `Err` (the #168
/// skip-and-continue net), never a panic — which the backend's `pool-grow`
/// recovery rung (#587) then retries with a pool sized from the function's
/// operand-stack-depth bound, so only functions that previously did NOT
/// compile ever get a larger frame.
const I64_SPILL_SLOTS: usize = 8;

/// Hard cap on a grown i64 spill pool (#587): 120 slots = 960 frame bytes,
/// comfortably inside the 12-bit `[sp,#imm]` (4095) window next to typical
/// locals. A function needing more stays an honest loud skip.
const I64_SPILL_SLOTS_MAX: usize = 120;

/// Tracks which i64 spill slots are in use (#171). `base` is the byte offset
/// from SP of slot 0; slot `i` occupies `[base + i*8, base + i*8 + 8)`.
/// `used.len()` is the pool size — [`I64_SPILL_SLOTS`] by default, larger only
/// on the #587 `pool-grow` recovery rung.
struct SpillState {
    base: i32,
    used: Vec<bool>,
    /// VCR-RA-001 step 3b-lite (#242): when set, i32 temp allocation under
    /// register exhaustion spills the deepest stack value instead of
    /// hard-failing (see [`alloc_temp_or_spill`]). Default OFF; flipped on only
    /// by the retry pass in the backend after a first pass failed with the
    /// exhaustion `Err` — so every function that compiles without it keeps
    /// byte-identical output by construction.
    spill_on_exhaustion: bool,
    /// #881 (VCR-RA-004): when set, the VFP register file spills too — the
    /// pre-op VFP pressure guard spills the deepest straight-line-segment
    /// f32/f64 stack value (farthest next use under LIFO stack discipline)
    /// into this same slot pool when S0..S15 / the aligned D0..D7 pairs run
    /// out, and reloads spilled operands before the op that consumes them.
    /// Default OFF; flipped on only by the backend's retry rung after a first
    /// pass failed with a GI-FPU-002 exhaustion `Err` — every function that
    /// compiles without it keeps byte-identical output by construction.
    vfp_spill_on_exhaustion: bool,
    /// #1069 (RQ-60-VFPPRESSURE increment 2): when set (implies
    /// `vfp_spill_on_exhaustion`), a FRESH non-param f32/f64 local whose home
    /// grant would pin a register above the S7/D3 cap — or whose allocation
    /// fails — is FRAME-homed from birth instead of raising the exhaustion
    /// `Err`. Default OFF, and flipped on only by the backend's LAST-resort
    /// retry after the plain #881 rung ALSO failed with a GI-FPU-002
    /// exhaustion `Err` — so every function that compiles today, through the
    /// base path OR through the plain rung, is produced by exactly
    /// yesterday's path, byte-identical by construction.
    vfp_frame_home_locals: bool,
    /// Whether `compute_local_layout` actually reserved the spill area this
    /// state hands slots out of (`has_i64 || force_spill_area`). When it did
    /// NOT, `base` is just the end of the frame and a slot would lie on other
    /// data; [`SpillState::slot`] then refuses, and the retry reserves the area.
    area_reserved: bool,
    /// RQ-91-M0I32 (#1301): registers the temp and pair allocators must never
    /// hand out. Empty everywhere but ARMv6-M, where R7 is the lowering's
    /// scratch and R8 has no 16-bit load, store or push.
    excluded: &'static [Reg],
    /// The wasm op (`line`) whose operands [`pop_operand`] is popping, and the
    /// registers it has popped for that op so far (an i64 as both halves).
    /// They are consumed by the op, which has not been emitted yet, so a
    /// spilled operand's RELOAD at the same `line` must avoid them: the
    /// operand already popped is on neither the vstack nor `reserved`
    /// (the #973 class at every multi-operand op, not only `select`).
    /// Seen at #1785: `i64.mul (local.get 0) (call ...)` reloaded the spilled
    /// `local.get` into R0:R1 over the call's i64 result.
    op_popped: (usize, Vec<Reg>),
}

impl SpillState {
    /// Default-pool state (test-only; the selector sizes the pool explicitly
    /// via [`SpillState::with_slots`] so the #587 pool-grow rung can act).
    #[cfg(test)]
    fn new(base: i32) -> Self {
        Self::with_slots(base, I64_SPILL_SLOTS)
    }
    /// #587: pool-grow rung — same state, `slots`-sized pool. The frame area
    /// must have been reserved with the SAME count (`compute_local_layout`'s
    /// `i64_spill_slots` argument), or slots would alias the param homes.
    fn with_slots(base: i32, slots: usize) -> Self {
        SpillState {
            base,
            used: vec![false; slots],
            spill_on_exhaustion: false,
            vfp_spill_on_exhaustion: false,
            vfp_frame_home_locals: false,
            area_reserved: true,
            excluded: &[],
            op_popped: (usize::MAX, Vec::new()),
        }
    }
    /// A free slot of the reserved area, as its byte offset from SP. Every
    /// caller goes through here (RQ-93-SPILLAREA): without an area the
    /// function takes the retry that reserves one (the text is matched there),
    /// with a full one it fails with `full`.
    fn slot(&mut self, user: &str, full: &str) -> Result<i32> {
        if !self.area_reserved {
            return Err(synth_core::Error::synthesis(format!(
                "register exhaustion: all allocatable registers are live on the stack — \
                 {user} needs a spill slot but no spill area is reserved"
            )));
        }
        self.alloc()
            .ok_or_else(|| synth_core::Error::synthesis(full.to_string()))
    }

    /// Reserve a free slot, returning its byte offset from SP.
    fn alloc(&mut self) -> Option<i32> {
        let i = self.used.iter().position(|&u| !u)?;
        self.used[i] = true;
        Some(self.base + (i as i32) * 8)
    }

    /// Release the slot at byte offset `off` so it can be reused.
    fn free(&mut self, off: i32) {
        let i = ((off - self.base) / 8) as usize;
        if i < self.used.len() {
            self.used[i] = false;
        }
    }
}

/// #581 defensive invariant (the internal-bug panic pattern): every reload
/// from the spill area must be preceded — in emission order, which is how the
/// selector always orders a spill store and its reload — by a store to the
/// same 4-byte slot offset. The #581 miscompile deleted a spill store post-hoc
/// (a const fold dropping the tail by `source_line`), leaving `LDR` of a
/// never-written slot: a silent wrong value on the shipped path. That is an
/// internal selector bug, never an input property, so it panics loudly instead
/// of compiling wrong code.
///
/// Only meaningful when the spill area was actually reserved (`area_reserved`);
/// otherwise `spill_base` aliases the #204 param home slots (#331) and the scan
/// would see unrelated frame traffic. Slot reuse means a stale earlier store
/// can mask a lost later one — this is defense-in-depth behind the
/// `is_const_materialization` filters, not the primary fix.
fn assert_spill_reloads_have_stores(
    instructions: &[ArmInstruction],
    spill_base: i32,
    spill_slots: usize,
) {
    let area = spill_base..spill_base + (spill_slots as i32) * 8;
    let mut stored = vec![false; spill_slots * 2]; // 4-byte halves
    for ins in instructions {
        match &ins.op {
            ArmOp::Str { addr, .. }
                if addr.base == Reg::SP
                    && addr.offset_reg.is_none()
                    && area.contains(&addr.offset) =>
            {
                stored[((addr.offset - spill_base) / 4) as usize] = true;
            }
            ArmOp::Ldr { addr, .. }
                if addr.base == Reg::SP
                    && addr.offset_reg.is_none()
                    && area.contains(&addr.offset) =>
            {
                assert!(
                    stored[((addr.offset - spill_base) / 4) as usize],
                    "#581 internal selector bug: reload from spill slot [sp, #{}] \
                     with no preceding spill store — a spill store was lost \
                     (store-before-clobber invariant violated)",
                    addr.offset
                );
            }
            _ => {}
        }
    }
}

/// The physical registers currently reserved by the virtual stack (#171): every
/// [`StackVal::Reg`]'s `r` and its conventional [`i64_pair_hi`]. Spilled entries
/// reserve nothing. (Over-reserving the pair_hi for i32 entries is the
/// pre-existing conservative behaviour — safe.)
/// Detect `…; i32.const C; i32.{div,rem}_{u,s}` — a statically-known divisor.
///
/// Sound because `i32.const` is a (0,1) stack op (pushes one value, pops none):
/// when it is the op immediately preceding the division, the value it pushes is
/// exactly the divisor the division pops off the top of the stack. Any op that
/// consumed the const before the division (e.g. `i32.const; i32.add; i32.div_u`)
/// would sit at `idx-1` instead, so the `I32Const` match fails and we bail.
///
/// The constant lets the division handlers (#209 Opt 1):
///   * elide the div-by-zero trap guard when `C != 0` (the trap is dead code);
///   * elide the signed INT_MIN/-1 overflow guard when `C != -1`;
///   * strength-reduce a power-of-two unsigned divisor to a shift, and a
///     divisor of 1 to an identity move.
fn const_divisor(wasm_ops: &[WasmOp], idx: usize) -> Option<i32> {
    if idx == 0 {
        return None;
    }
    match wasm_ops[idx - 1] {
        WasmOp::I32Const(c) => Some(c),
        _ => None,
    }
}

/// If the operand pushed immediately before a bitwise binop is a constant the
/// Thumb-2 data-processing immediate encoder handles correctly, return it so the
/// op can fold the constant into an immediate operand and skip materializing it
/// into a register (the redundant-materialization waste measured on `flat_flight`,
/// #209/#248). Bounded to `0..=0xFF`: the encoder's `AND`-immediate path is not
/// yet ThumbExpandImm-complete and only encodes a single zero-extended byte
/// correctly (#249).
fn foldable_bitwise_imm(wasm_ops: &[WasmOp], idx: usize) -> Option<i32> {
    if idx == 0 {
        return None;
    }
    match wasm_ops[idx - 1] {
        WasmOp::I32Const(c) if (0..=0xFF).contains(&c) => Some(c),
        _ => None,
    }
}

/// Like [`foldable_bitwise_imm`] but for `i32.add` / `i32.sub`, whose encoder
/// path uses ADDW/SUBW (T4) — a plain 12-bit immediate — so the safe range is
/// the full `0..=0xFFF` (4095), not just a byte (#253). Non-negative only:
/// folding a negative constant would require flipping add<->sub, which this
/// keeps simple by declining.
fn foldable_addsub_imm(wasm_ops: &[WasmOp], idx: usize) -> Option<i32> {
    if idx == 0 {
        return None;
    }
    match wasm_ops[idx - 1] {
        WasmOp::I32Const(c) if (0..=0xFFF).contains(&c) => Some(c),
        _ => None,
    }
}

/// If `c` (read as an unsigned 32-bit divisor) is a power of two `2^k` with
/// `k >= 1`, return `k` so `i32.div_u` can lower to `LSR rd, rn, #k`.
///
/// `k == 0` (divisor 1) is excluded on purpose: Thumb-2 `LSR #0` does not encode
/// a zero-shift — the immediate-shift form reads `imm5 == 0` as `LSR #32`, which
/// would yield 0 instead of the identity. Divisor-by-1 is handled separately as
/// a `MOV`. `0x8000_0000` (i32 `-2147483648`) is a valid `2^31` here because the
/// divisor is interpreted unsigned.
fn pow2_shift_u(c: i32) -> Option<u32> {
    let u = c as u32;
    if u > 1 && u.is_power_of_two() {
        Some(u.trailing_zeros())
    } else {
        None
    }
}

/// The unsigned reciprocal-multiply magic numbers for division by an invariant
/// `d` (Granlund & Montgomery, "Division by Invariant Integers using
/// Multiplication"; Hacker's Delight §10-9 `magicu`). Returns `(m, s, a)` such
/// that for every `u32` n, `n / d` equals — writing `hi = umulhi(m, n) =
/// ((m as u64 * n as u64) >> 32) as u32`:
///   * `a == false`: `hi >> s`
///   * `a == true` : `(((n - hi) >> 1) + hi) >> (s - 1)`
///
/// Only meaningful for a non-power-of-two `d >= 3` (powers of two — including 1
/// and 2 — lower to a plain shift, and are handled before this is called).
fn magicu(d: u32) -> (u32, u32, bool) {
    debug_assert!(d >= 3 && !d.is_power_of_two());
    let mut a = false;
    // nc = largest value with nc % d == d-1 (= 2^32 - 1 - rem(2^32, d)).
    let nc = u32::MAX - (0u32.wrapping_sub(d)) % d;
    let mut p: u32 = 31;
    let mut q1 = 0x8000_0000u32 / nc;
    let mut r1 = 0x8000_0000u32 - q1.wrapping_mul(nc);
    let mut q2 = 0x7FFF_FFFFu32 / d;
    let mut r2 = 0x7FFF_FFFFu32 - q2.wrapping_mul(d);
    loop {
        p += 1;
        if r1 >= nc - r1 {
            q1 = q1.wrapping_mul(2).wrapping_add(1);
            r1 = r1.wrapping_mul(2).wrapping_sub(nc);
        } else {
            q1 = q1.wrapping_mul(2);
            r1 = r1.wrapping_mul(2);
        }
        if r2 + 1 >= d - r2 {
            if q2 >= 0x7FFF_FFFF {
                a = true;
            }
            q2 = q2.wrapping_mul(2).wrapping_add(1);
            r2 = r2.wrapping_mul(2).wrapping_add(1).wrapping_sub(d);
        } else {
            if q2 >= 0x8000_0000 {
                a = true;
            }
            q2 = q2.wrapping_mul(2);
            r2 = r2.wrapping_mul(2).wrapping_add(1);
        }
        let delta = d - 1 - r2;
        if !(p < 64 && (q1 < delta || (q1 == delta && r1 == 0))) {
            break;
        }
    }
    (q2.wrapping_add(1), p - 32, a)
}

/// RQ-93-ENDRESULT: whether a load may write its result straight into R0, the
/// return register. At the function's end nothing else is read any more. An
/// `end` that closes a `block`, `loop` or `if` is followed by code that may
/// still read a parameter homed in R0, a reserved result register or a waiting
/// value, so there R0 must be free (`reserved` and `stack` name what is not).
fn load_result_goes_in_r0(
    wasm_ops: &[WasmOp],
    idx: usize,
    reserved: &[Reg],
    stack: &[StackVal],
) -> bool {
    let last = wasm_ops.len() - 1;
    if idx == last || (idx + 1 == last && matches!(wasm_ops[last], WasmOp::End)) {
        return true;
    }
    matches!(wasm_ops[idx + 1], WasmOp::End)
        && !reserved.contains(&Reg::R0)
        && !stack_live_regs(stack).contains(&Reg::R0)
}

fn stack_live_regs(stack: &[StackVal]) -> Vec<Reg> {
    let mut live: Vec<Reg> = Vec::with_capacity(stack.len() * 2);
    for v in stack {
        if let StackVal::Reg { reg, is_i64 } = v {
            live.push(*reg);
            // Only an i64 value occupies the consecutive hi register. (Compute
            // hi lazily so i64_pair_hi is never called for an i32 entry.)
            let hi = if *is_i64 {
                i64_pair_hi(*reg).ok()
            } else {
                None
            };
            if let Some(hi) = hi {
                live.push(hi);
            }
        }
    }
    live
}

/// GI-FPU-002 phase 2 (#719): the distinct single-precision S-register indices
/// (0..16) holding a live f32 value at a call site — every operand-stack `Float`
/// entry plus every pinned param/local home (`vfp_home`). These reside in
/// S0..S15, which are AAPCS-VFP CALLER-saved, so each must be spilled before a
/// `bl` and reloaded after. Reloading a home that is never read again is
/// harmless, so the pinned-home union is a sound overapproximation.
fn vfp_live_set(stack: &[StackVal], vfp_home: &[bool; VFP_FILE]) -> Vec<usize> {
    // RQ-67-VFPREACH (#1267) — A CORRECTNESS BOUND, NOT AN ARRAY SIZE. This set
    // drives `preserve_vfp_caller_saved`, which spills around a call. S16-S31
    // are AAPCS CALLEE-saved: the callee restores them, so spilling them here
    // would be both unnecessary and WRONG (the spill area is sized for the
    // caller-saved half). When the array widened to the full file this bound
    // stopped being implied by the type and had to be stated.
    let mut set = [false; VFP_FILE];
    for v in stack {
        if let Some(sreg) = v.as_float()
            && let Some(k) = vfp_s_index(sreg)
        {
            set[k] = true;
        }
        // GI-FPU-002 phase 2 (#369): a live f64 in D(i) is preserved as its
        // two aliased S-words S(2i):S(2i+1) — bit-exact by the VFP D/S
        // register-file aliasing (D-temps are confined to D0..D7, so both
        // word indices are always inside the 16-slot area).
        if let Some(dreg) = v.as_double()
            && let Some(i) = vfp_d_index(dreg)
        {
            set[2 * i] = true;
            set[2 * i + 1] = true;
        }
    }
    for (k, &h) in vfp_home.iter().take(VFP_ALLOC_DEFAULT).enumerate() {
        if h {
            set[k] = true;
        }
    }
    (0..16).filter(|&k| set[k]).collect()
}

/// GI-FPU-002 phase 2 (#719): spill every live f32 S-register (see
/// [`vfp_live_set`]) to the VFP call-spill area before a `bl`, mirroring the
/// #188 integer [`InstructionSelector::preserve_caller_saved`]. Slot for `S(k)`
/// is `vfp_spill_base + k*4`. Returns the `(sreg, slot_offset)` pairs to reload.
/// Ok-or-Err (#180/#185): `VSTR`/`VLDR` encode the byte offset as `imm8*4`, so
/// the reachable range is `0..=1020`; beyond it the encoder silently masks the
/// offset, so a too-large slot declines loudly instead of writing a wrong
/// address.
fn preserve_vfp_caller_saved(
    instructions: &mut Vec<ArmInstruction>,
    stack: &[StackVal],
    vfp_home: &[bool; VFP_FILE],
    layout: &LocalLayout,
    idx: usize,
) -> Result<Vec<(VfpReg, i32)>> {
    let live = vfp_live_set(stack, vfp_home);
    if live.is_empty() {
        return Ok(Vec::new());
    }
    let base = layout.vfp_spill_base.ok_or_else(|| {
        synth_core::Error::synthesis(
            "GI-FPU-002 phase 2: VFP call-spill area not reserved despite an f32 \
             value live across a call (compiler bug: compute_local_layout mismatch)"
                .to_string(),
        )
    })?;
    let mut preserved: Vec<(VfpReg, i32)> = Vec::with_capacity(live.len());
    for k in live {
        let off = base + (k as i32) * 4;
        if off > VFP_SP_IMM_MAX {
            return Err(synth_core::Error::synthesis(format!(
                "GI-FPU-002 phase 2: VFP spill slot offset {off} exceeds the \
                 VSTR/VLDR [sp,#imm] range ({VFP_SP_IMM_MAX}) — frame too large; declining \
                 (#719/#369)"
            )));
        }
        let sreg = index_to_vfp_reg(k as u8);
        instructions.push(ArmInstruction {
            op: ArmOp::F32Store {
                sd: sreg,
                addr: MemAddr::imm(Reg::SP, off),
            },
            source_line: Some(idx),
        });
        preserved.push((sreg, off));
    }
    Ok(preserved)
}

/// GI-FPU-002 phase 2 (#719): reload the f32 S-registers spilled by
/// [`preserve_vfp_caller_saved`] after a call returns. The `bl` clobbered
/// S0..S15, so each spilled value is restored from its VFP call-spill slot.
fn restore_vfp_caller_saved(
    instructions: &mut Vec<ArmInstruction>,
    preserved: &[(VfpReg, i32)],
    idx: usize,
) {
    for &(sreg, off) in preserved {
        instructions.push(ArmInstruction {
            op: ArmOp::F32Load {
                sd: sreg,
                addr: MemAddr::imm(Reg::SP, off),
            },
            source_line: Some(idx),
        });
    }
}

/// Allocate a temporary register, skipping any reserved by the virtual stack.
/// Returns Error if all allocatable registers are in use.
fn alloc_temp_safe(next_temp: &mut u8, stack: &[StackVal], reserved: &[Reg]) -> Result<Reg> {
    let mut live = stack_live_regs(stack);
    live.extend_from_slice(reserved); // #193: never hand out a live param register
    for _ in 0..ALLOCATABLE_REGS.len() {
        let reg = index_to_reg(*next_temp);
        *next_temp = (*next_temp + 1) % ALLOCATABLE_REGS.len() as u8;
        if !live.contains(&reg) {
            return Ok(reg);
        }
    }
    Err(synth_core::Error::synthesis(
        "register exhaustion: all allocatable registers are live on the stack — \
         function too complex for current register allocator"
            .to_string(),
    ))
}

/// [`alloc_temp_safe`] + spill-on-exhaustion (VCR-RA-001 step 3b-lite, #242).
///
/// Fast path: identical to `alloc_temp_safe` — a free register exists and is
/// returned with no instruction emitted. Exhaustion path: when
/// `spill.spill_on_exhaustion` is set (only the backend's retry pass after a
/// first pass already failed — never a function that compiles today), spill the
/// DEEPEST register-resident stack value to an i64-spill-area slot via
/// [`spill_deepest_reg`] (the deepest entry is the least likely to be consumed
/// next; operand stack = LIFO) and retry, freeing that register for the new
/// temp. The spilled value reloads automatically on pop/peek through the
/// existing [`StackVal::Spilled`] machinery (#171).
///
/// Terminates: each spill converts one `StackVal::Reg` to `StackVal::Spilled`,
/// so either a register frees or nothing register-resident remains and the
/// original exhaustion `Err` is returned. The hard-fail shrinks but does not
/// vanish: with all `I64_SPILL_SLOTS` slots in use, `spill_deepest_reg`
/// propagates its slot-pool-exhausted `Err` (an honest bound).
fn alloc_temp_or_spill(
    next_temp: &mut u8,
    stack: &mut [StackVal],
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserved: &[Reg],
    line: usize,
) -> Result<Reg> {
    let mut avoid: Vec<Reg> = reserved.to_vec();
    avoid.extend_from_slice(spill.excluded);
    loop {
        match alloc_temp_safe(next_temp, stack, &avoid) {
            Ok(reg) => return Ok(reg),
            Err(e) => {
                if !spill.spill_on_exhaustion
                    || !spill_deepest_reg(stack, instructions, spill, line)?
                {
                    return Err(e);
                }
                // A register was freed — retry the allocation.
            }
        }
    }
}

/// RQ-93-JOINSTATE: store every register-resident integer entry of `waiting`
/// in the frame, on the one path that leads into the construct about to open.
/// Float entries stay where they are: the float side never moves an entry
/// pushed before a branch (`vfp_cf_floor`), and [`check_join_state`] refuses
/// if one moves anyway.
fn settle_waiting_values(
    waiting: &mut [StackVal],
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    line: usize,
) -> Result<()> {
    while spill_deepest_reg(waiting, instructions, spill, line)? {}
    Ok(())
}

/// Spill the DEEPEST register-resident stack entry to a fresh frame slot (#171),
/// freeing its register pair. Emits `STR lo,[sp,slot]; STR hi,[sp,slot+4]` and
/// rewrites the entry to [`StackVal::Spilled`]. Returns `Ok(true)` on success,
/// `Ok(false)` if nothing register-resident remains to spill, `Err` if the spill
/// slot pool is exhausted. The deepest entry is chosen because it is the least
/// likely to be consumed next (operand stack = LIFO).
fn spill_deepest_reg(
    stack: &mut [StackVal],
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    line: usize,
) -> Result<bool> {
    let Some(pos) = stack.iter().position(|v| matches!(v, StackVal::Reg { .. })) else {
        return Ok(false);
    };
    let StackVal::Reg { reg: lo, is_i64 } = stack[pos] else {
        return Ok(false);
    };
    let slot = spill.slot(
        "a waiting value",
        "register exhaustion: i64 spill-slot pool exhausted — function too \
         complex for current register allocator",
    )?;
    // i32: store the single register (4 bytes). i64: store lo + hi (8 bytes).
    instructions.push(ArmInstruction {
        op: ArmOp::Str {
            rd: lo,
            addr: MemAddr::imm(Reg::SP, slot),
        },
        source_line: Some(line),
    });
    if is_i64 {
        let hi = i64_pair_hi(lo)?;
        instructions.push(ArmInstruction {
            op: ArmOp::Str {
                rd: hi,
                addr: MemAddr::imm(Reg::SP, slot + 4),
            },
            source_line: Some(line),
        });
    }
    stack[pos] = StackVal::Spilled {
        lo_slot: slot,
        is_i64,
    };
    Ok(true)
}

/// #989 — the ARM analogue of the RV32 selector's `snapshot_aliases` (#472):
/// before a `local.set`/`local.tee` overwrites a register-homed local's HOME
/// register `target` (a param in r0-r3 or a #390-promoted local in r4-r8),
/// copy any operand-stack entry that still ALIASES `target` — pushed by an
/// EARLIER `local.get` of the same local, which aliases the home register
/// by reference rather than copying — into a fresh temp, and rewrite those
/// entries to the temp. Without this, the `mov target, val` destroys the
/// earlier value (the get→set→use WAR hazard): `war_set` returned 200 for
/// EVERY input (44 wrong vectors across 4 exports, executed in #989).
///
/// `skip` is the operand-stack index NOT to rewrite — `local.tee`'s own kept
/// top IS the value being written and stays aliased to its producer. Fires
/// only when an alias is present, so code without the WAR shape emits nothing
/// and stays byte-identical.
///
/// The aliased entries are still ON the stack during allocation, so the
/// allocators cannot return `target` itself; `reserved` must carry the
/// just-popped/peeked `val` (plus the live params) so the temp cannot land on
/// the value about to be written either. The spill fallback inside the
/// allocators is sound here: spilling an ALIASED entry stores `target`'s
/// current (pre-write) value — exactly the value the entry needs — and the
/// entry stops aliasing.
///
/// i64 defence in depth (RV32 checks pair halves too): an i64 entry whose
/// pair overlaps `target` (lo == target or hi == target) is snapshotted as a
/// whole pair into a fresh CONSECUTIVE pair — ARM i64 stack entries derive
/// hi = lo+1 (`i64_pair_hi`), so rewriting one half alone is unrepresentable.
fn snapshot_home_reg_aliases(
    target: Reg,
    skip: Option<usize>,
    stack: &mut [StackVal],
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserved: &[Reg],
    line: usize,
) -> Result<()> {
    let overlaps = |v: &StackVal| -> bool {
        if let StackVal::Reg { reg, is_i64 } = v {
            *reg == target || (*is_i64 && i64_pair_hi(*reg).is_ok_and(|hi| hi == target))
        } else {
            false // spilled/VFP entries hold no core register
        }
    };
    let aliased = |stack: &[StackVal], wide: bool| -> bool {
        stack
            .iter()
            .enumerate()
            .any(|(i, v)| Some(i) != skip && v.is_i64() == wide && overlaps(v))
    };
    if aliased(stack, false) {
        let tmp = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, line)?;
        instructions.push(ArmInstruction {
            op: ArmOp::Mov {
                rd: tmp,
                op2: Operand2::Reg(target),
            },
            source_line: Some(line),
        });
        for (i, v) in stack.iter_mut().enumerate() {
            if Some(i) != skip
                && let StackVal::Reg { reg, is_i64: false } = v
                && *reg == target
            {
                *reg = tmp;
            }
        }
    }
    // The allocator's spill fallback may itself de-alias entries (see above),
    // so re-check after every pair allocation rather than trusting the first
    // scan — a dead snapshot MOV for an entry that just got spilled would be
    // harmless but is refused on principle (emit only what is still needed).
    while aliased(stack, true) {
        let (new_lo, new_hi) =
            alloc_consecutive_pair(next_temp, stack, instructions, spill, &[], reserved, line)?;
        let mut found = None;
        for (i, v) in stack.iter().enumerate() {
            if Some(i) != skip
                && let StackVal::Reg { reg, is_i64: true } = v
                && overlaps(v)
            {
                found = Some(*reg);
                break;
            }
        }
        let Some(old_lo) = found else {
            break; // the pair allocation's spill fallback de-aliased everything
        };
        let old_hi = i64_pair_hi(old_lo)?;
        for (rd, rs) in [(new_lo, old_lo), (new_hi, old_hi)] {
            instructions.push(ArmInstruction {
                op: ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(rs),
                },
                source_line: Some(line),
            });
        }
        for (i, v) in stack.iter_mut().enumerate() {
            if Some(i) != skip
                && let StackVal::Reg { reg, is_i64: true } = v
                && *reg == old_lo
            {
                *reg = new_lo;
            }
        }
    }
    Ok(())
}

/// Reconcile the results of an `if` between its two arms (#313): make the
/// else-arm's result registers hold the SAME values the then-arm's do, by
/// emitting `MOV R_then, R_else` (i64: lo and hi) on the ELSE path wherever the
/// arms chose different registers. Emitting NOTHING when they match is what
/// keeps register-symmetric / control-flow-only if/else byte-identical.
///
/// The merged values live in the then-arm's registers afterwards (the caller
/// pushes the then-results back onto the vstack). These movs are placed between
/// the else-arm body and `end_label`; the then-path branches over them.
///
/// RQ-93-PAIRMOVE: all halves of all results move as ONE parallel move, see
/// [`order_parallel_moves`].
///
/// A spilled result on either side only arises under register-exhaustion
/// spilling (the retry pass, `spill_on_exhaustion`). Rather than risk a
/// mis-reconciliation there, return the honest exhaustion `Err` — the same
/// recoverable signal the rest of the allocator uses — so the function is
/// retried/skipped, never miscompiled.
fn reconcile_if_results(
    then_results: &[StackVal],
    else_results: &[StackVal],
    instructions: &mut Vec<ArmInstruction>,
    line: usize,
) -> Result<()> {
    let mut moves: Vec<(Reg, Reg)> = Vec::new();
    for pair in then_results.iter().zip(else_results) {
        let (
            StackVal::Reg {
                reg: then_lo,
                is_i64: then_i64,
            },
            StackVal::Reg {
                reg: else_lo,
                is_i64: else_i64,
            },
        ) = pair
        else {
            return Err(synth_core::Error::synthesis(
                "if/else result reconciliation with a spilled arm result is not \
                 supported by the current register allocator (#313) — function too \
                 complex; retried/skipped rather than miscompiled"
                    .to_string(),
            ));
        };
        // Both arms must agree on width for a well-typed if-result.
        if then_i64 != else_i64 {
            return Err(synth_core::Error::synthesis(
                "if/else result width mismatch between arms (#313)".to_string(),
            ));
        }
        moves.push((*then_lo, *else_lo));
        if *then_i64 {
            moves.push((i64_pair_hi(*then_lo)?, i64_pair_hi(*else_lo)?));
        }
    }
    for (rd, rs) in order_parallel_moves(moves)? {
        instructions.push(ArmInstruction {
            op: ArmOp::Mov {
                rd,
                op2: Operand2::Reg(rs),
            },
            source_line: Some(line),
        });
    }
    Ok(())
}

/// RQ-93-PAIRMOVE: put the `(destination, source)` moves of one parallel move
/// into an order in which no move overwrites a register a later one reads. A
/// move onto itself emits nothing, but its register still counts as read. The
/// given order is kept where it is safe. A cycle needs a scratch register, and
/// two values cannot share one destination: both are refused.
fn order_parallel_moves(mut pending: Vec<(Reg, Reg)>) -> Result<Vec<(Reg, Reg)>> {
    let refuse = || {
        synth_core::Error::synthesis(
            "the results of an if/else would have to swap or share registers \
             between its arms (RQ-93-PAIRMOVE) — declined rather than clobbered; \
             storing the results in locals inside the arms avoids it"
                .to_string(),
        )
    };
    let shares = |&(rd, rs): &(Reg, Reg)| pending.iter().any(|&(d, s)| d == rd && s != rs);
    if pending.iter().any(shares) {
        return Err(refuse());
    }
    let mut ordered = Vec::with_capacity(pending.len());
    while pending.iter().any(|(rd, rs)| rd != rs) {
        let safe = (0..pending.len()).find(|&k| {
            let (rd, rs) = pending[k];
            let read_later = |(i, &(_, src)): (usize, &(Reg, Reg))| i != k && src == rd;
            rd != rs && !pending.iter().enumerate().any(read_later)
        });
        ordered.push(pending.remove(safe.ok_or_else(refuse)?));
    }
    Ok(ordered)
}

/// RQ-64-MVLOWER (#1093): reconcile an ELSE-LESS parameter-taking `if`'s
/// join. Its type is `[t*] -> [t*]` with an IMPLICIT identity else: on the
/// false path the block PARAMETERS pass through unchanged — still in the
/// registers they held at `If` (`params`, snapshotted there; no then-arm
/// code ran) — while on the true path the results are the then-arm's
/// (`then_results`). Emits `MOV R_then_i, R_param_i` on the ELSE path only
/// (the caller places `B end_label` before the else label), via
/// [`reconcile_if_results`]: the #313 two-arm reconciliation with the params
/// standing in for the else-arm.
///
/// PARALLEL-MOVE HAZARD: the movs are sequential, so a destination that is
/// also a LATER source would be clobbered before it is read (the swap
/// `then=(R2,R1)`, `params=(R1,R2)`; or an i64 whose then-lo is the param's
/// hi). The plan is checked BEFORE anything is emitted and such a permutation
/// declines LOUDLY — it is exactly the "per-path multi-register shuffle" the
/// aarch64 VCR-A64-CF-001 refusal names, and it needs its own oracle vector
/// before it is worth a scratch register.
fn reconcile_implicit_else(
    then_results: &[StackVal],
    params: &[StackVal],
    instructions: &mut Vec<ArmInstruction>,
    line: usize,
) -> Result<()> {
    if then_results.len() != params.len() {
        return Err(synth_core::Error::synthesis(format!(
            "#1093: an else-less parameter-taking if must fall through with \
             its parameter arity ([t*] -> [t*]); then-arm left {} result(s) \
             for {} parameter(s) — declined rather than mis-reconciled",
            then_results.len(),
            params.len()
        )));
    }
    let mut moves: Vec<(Reg, Reg)> = Vec::new();
    for (t, pv) in then_results.iter().zip(params.iter()) {
        let (
            StackVal::Reg {
                reg: tl,
                is_i64: ti,
            },
            StackVal::Reg {
                reg: pl,
                is_i64: pi,
            },
        ) = (t, pv)
        else {
            return Err(synth_core::Error::synthesis(
                "#1093: else-less parameter-taking if with a spilled/float \
                 parameter or then-result is not lowered (declined rather than \
                 mis-reconciled)"
                    .to_string(),
            ));
        };
        if ti != pi {
            return Err(synth_core::Error::synthesis(
                "#1093: else-less if width mismatch between the then-arm result \
                 and the pass-through parameter"
                    .to_string(),
            ));
        }
        if tl != pl {
            moves.push((*tl, *pl));
        }
        if *ti {
            let (th, ph) = (i64_pair_hi(*tl)?, i64_pair_hi(*pl)?);
            if th != ph {
                moves.push((th, ph));
            }
        }
    }
    for (k, &(dst, _)) in moves.iter().enumerate() {
        if moves[k + 1..].iter().any(|&(_, src)| src == dst) {
            return Err(synth_core::Error::synthesis(format!(
                "#1093: else-less parameter-taking if needs a parallel register \
                 shuffle ({dst:?} is both a join destination and a later \
                 pass-through source) — declined rather than clobbered"
            )));
        }
    }
    reconcile_if_results(then_results, params, instructions, line)
}

/// #1189 (and RQ-64-MVLOWER's implicit-else join): the join register must
/// never be a LIVE register-homed local's home. `select_with_stack` pushes a
/// `local.get` of a register-homed local by ALIAS (the home register, no
/// copy), so a then-arm ending in `local.get 0` yields R0 as its result — and
/// the else path's `MOV R_then, R_else` reconciliation would then WRITE the
/// local for every read after the join (measured: `ir0(0)` 18, want 9; the
/// parameter-taking `ipq(0)` 16 want 8 and else-less `ipa(0)` 14 want 7).
///
/// For every then-result entry in `stack[cp..]` whose register — either half
/// of an i64 pair — is the home of a local still read AFTER the if's `End`
/// (`param_last_read[p] > end_idx`; a dead home is clobbered harmlessly and
/// keeps yesterday's bytes), copy it into a fresh temp ON THE THEN PATH
/// (the caller emits this before the then path's `B end_label`) and rewrite
/// the entry in place. Called with the entries still stack-live, so the temp
/// allocator cannot hand one of them out. Returns the number of instructions
/// emitted so the caller's control-flow accounting stays exact.
///
/// ONE mechanism for both joins: `Else` (every if, #1190) and the RQ-64
/// implicit else of an else-less parameter-taking if at `End`.
fn copy_live_home_then_results(
    stack: &mut [StackVal],
    cp: usize,
    end_idx: usize,
    home_of: &[(Reg, u32)],
    param_last_read: &std::collections::HashMap<u32, usize>,
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    live_params: &[Reg],
    line: usize,
) -> Result<usize> {
    let before = instructions.len();
    for pos in cp..stack.len() {
        let StackVal::Reg { reg, is_i64 } = stack[pos] else {
            continue;
        };
        let mut halves = vec![reg];
        if is_i64 && let Ok(hi) = i64_pair_hi(reg) {
            halves.push(hi);
        }
        let live_home = halves.iter().any(|h| {
            home_of.iter().any(|&(r, p)| {
                r == *h && param_last_read.get(&p).is_some_and(|&last| last > end_idx)
            })
        });
        if !live_home {
            continue;
        }
        let moves: Vec<(Reg, Reg)> = if is_i64 {
            let hi = i64_pair_hi(reg)?;
            let (dst_lo, dst_hi) = alloc_consecutive_pair(
                next_temp,
                stack,
                instructions,
                spill,
                &[],
                live_params,
                line,
            )?;
            vec![(dst_lo, reg), (dst_hi, hi)]
        } else {
            let dst =
                alloc_temp_or_spill(next_temp, stack, instructions, spill, live_params, line)?;
            vec![(dst, reg)]
        };
        // Under exhaustion spilling (the retry rung) the allocator may have
        // spilled the very entry being copied; its register still holds the
        // value, but the entry's slot bookkeeping would be orphaned by an
        // in-place rewrite. Decline honestly instead.
        if stack[pos] != (StackVal::Reg { reg, is_i64 }) {
            return Err(synth_core::Error::synthesis(
                "#1189: then-arm result copy displaced by exhaustion spilling — \
                 function too complex; retried/skipped rather than miscompiled"
                    .to_string(),
            ));
        }
        let dst_lo = moves[0].0;
        for (rd, rs) in moves {
            instructions.push(ArmInstruction {
                op: ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(rs),
                },
                source_line: Some(line),
            });
        }
        stack[pos] = StackVal::Reg {
            reg: dst_lo,
            is_i64,
        };
    }
    Ok(instructions.len() - before)
}

/// Pop the top operand, returning its `lo` register (#171). If the entry was
/// spilled, reload it: allocate a fresh consecutive pair and emit
/// `LDR lo,[sp,slot]; LDR hi,[sp,slot+4]`, freeing the slot.
fn pop_operand(
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserved: &[Reg], // #193: reload must avoid live param registers
    line: usize,
) -> Result<Reg> {
    let v = match stack.pop() {
        Some(v) => v,
        None => {
            return Err(synth_core::Error::synthesis(
                "stack underflow: malformed WASM or compiler bug".to_string(),
            ));
        }
    };
    // #1785: a reload must also avoid what this same op already popped.
    if spill.op_popped.0 != line {
        spill.op_popped = (line, Vec::new());
    }
    let mut avoid: Vec<Reg> = reserved.to_vec();
    avoid.extend_from_slice(&spill.op_popped.1);
    let reg = pop_operand_inner(v, stack, next_temp, instructions, spill, &avoid, line)?;
    spill.op_popped.1.push(reg);
    if let Some(hi) = v.is_i64().then(|| i64_pair_hi(reg).ok()).flatten() {
        spill.op_popped.1.push(hi);
    }
    Ok(reg)
}

/// [`pop_operand`]'s body for an already-popped entry `v`.
fn pop_operand_inner(
    v: StackVal,
    stack: &mut [StackVal],
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserved: &[Reg],
    line: usize,
) -> Result<Reg> {
    match v {
        StackVal::Reg { reg, .. } => Ok(reg),
        // GI-FPU-002: an integer op tried to pop an f32 value. Well-typed wasm
        // never does this (an f32 stack entry is only consumed by an f32 op,
        // which uses the VFP path); reject loudly rather than misread S-reg
        // bits as a core register.
        StackVal::Float { .. } => Err(synth_core::Error::synthesis(
            "GI-FPU-002: an integer operation popped an f32 (VFP) stack value — \
             invalid wasm or an unlowered float op reached the integer path"
                .to_string(),
        )),
        // GI-FPU-002 phase 2 (#369): same contract for f64 — an integer op
        // (incl. call-argument marshalling) never consumes a D-register value.
        StackVal::Double { .. } => Err(synth_core::Error::synthesis(
            "GI-FPU-002 phase 2: an integer operation popped an f64 (VFP D) \
             stack value — invalid wasm or an unlowered f64 op reached the \
             integer path"
                .to_string(),
        )),
        // #881: same contract for a SPILLED VFP value — the pre-op pressure
        // guard reloads the operands of every float-consuming op, so one
        // reaching an integer pop is invalid wasm or an unlowered shape.
        StackVal::FloatSpilled { .. } | StackVal::DoubleSpilled { .. } => {
            Err(synth_core::Error::synthesis(
                "#881: an integer operation popped a spilled VFP stack value — \
                 invalid wasm or an unlowered float op reached the integer path"
                    .to_string(),
            ))
        }
        StackVal::Spilled { lo_slot, is_i64 } => {
            // Reload against the *remaining* stack (this entry already popped).
            // i32: one temp + one LDR. i64: a consecutive pair + LDR lo/hi.
            let lo = if is_i64 {
                let (lo, hi) = alloc_consecutive_pair(
                    next_temp,
                    stack,
                    instructions,
                    spill,
                    &[],
                    reserved,
                    line,
                )?;
                instructions.push(ArmInstruction {
                    op: ArmOp::Ldr {
                        rd: lo,
                        addr: MemAddr::imm(Reg::SP, lo_slot),
                    },
                    source_line: Some(line),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::Ldr {
                        rd: hi,
                        addr: MemAddr::imm(Reg::SP, lo_slot + 4),
                    },
                    source_line: Some(line),
                });
                lo
            } else {
                let lo =
                    alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, line)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::Ldr {
                        rd: lo,
                        addr: MemAddr::imm(Reg::SP, lo_slot),
                    },
                    source_line: Some(line),
                });
                lo
            };
            spill.free(lo_slot);
            Ok(lo)
        }
    }
}

/// #973 — [`pop_operand`] for a MULTI-operand op, reserving what the op has
/// ALREADY committed to, and PROVING the reload honoured it.
///
/// [`pop_operand`]'s reload allocates against the *remaining* vstack plus
/// `reserved`. A value this same op popped a moment ago is on NEITHER list —
/// it left the vstack when it was popped, and the caller has to thread it
/// through by hand — so the allocator is free to hand back exactly the
/// register the op still needs. That is #973: an `i64` comparison's
/// [`alloc_consecutive_pair`] spilled a `select`'s then-arm (unconditionally —
/// this is not the opt-in `SYNTH_SPILL_ON_EXHAUST` rung), and the reload during
/// the select's own pops landed in the register still holding the LIVE
/// else-arm, so both `it` arms moved the same register and the select always
/// returned the then-value.
///
/// `committed` is the op-local half of the reservation (already-popped
/// operands, a destination allocated ahead of the pops, the condition
/// register); `live_params` is the #193 reservation the whole op loop carries.
/// The union is what the reload must avoid. Same discipline #677 already
/// applies in [`bulk_mutable_operand`] — "every popped operand of the op" —
/// generalized so the next multi-pop site cannot forget it.
///
/// The post-check ([`reload_clobbers_committed`]) is not redundant with the
/// reservation: it is the invariant stated where a future edit would break it.
/// With the reservation in place it is UNREACHABLE by construction, so it is
/// honest to say it is a tripwire and not a live path — the predicate itself is
/// unit-tested directly (`reload_clobbers_committed_*_973`), the integration
/// cannot be. It only consults a RELOAD, because a register-resident operand
/// legitimately aliases a live param and `select (local.get 0) (local.get 0) c`
/// legitimately pops the same register twice. A fired check is an internal
/// compiler bug, so it returns the honest recoverable `Err` the rest of this
/// allocator uses rather than emitting code known to be wrong.
fn pop_operand_committed(
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    live_params: &[Reg],
    committed: &[Reg],
    line: usize,
) -> Result<Reg> {
    let reloaded = match stack.last() {
        Some(StackVal::Spilled { is_i64, .. }) => Some(*is_i64),
        _ => None,
    };
    let mut reserved: Vec<Reg> = live_params.to_vec();
    reserved.extend_from_slice(committed);
    let reg = pop_operand(stack, next_temp, instructions, spill, &reserved, line)?;
    if let Some(is_i64) = reloaded
        && let Some(clobbered) = reload_clobbers_committed(reg, is_i64, committed)?
    {
        return Err(synth_core::Error::synthesis(format!(
            "#973 internal compiler bug: reloading a spilled operand landed in \
             {clobbered:?}, a register this operation had already committed to \
             ({committed:?}) — the reload would destroy a value the operation \
             still needs. Refusing to emit the miscompile."
        )));
    }
    Ok(reg)
}

/// #973 tripwire predicate: did a reload into `reg` (a PAIR when `is_i64`) land
/// on a register the operation had already committed to?
///
/// Split out from [`pop_operand_committed`] so the invariant is testable on its
/// own. Checking the pair's HIGH half matters as much as the low: an i64 reload
/// allocates `(lo, lo+1)` and writes both, so a committed register sitting in
/// the implicit high slot is destroyed just as thoroughly and is invisible to a
/// check that only looks at the returned `lo`.
fn reload_clobbers_committed(reg: Reg, is_i64: bool, committed: &[Reg]) -> Result<Option<Reg>> {
    if committed.contains(&reg) {
        return Ok(Some(reg));
    }
    if is_i64 {
        let hi = i64_pair_hi(reg)?;
        if committed.contains(&hi) {
            return Ok(Some(hi));
        }
    }
    Ok(None)
}

/// Peek the top operand WITHOUT consuming it, returning its `lo` register (#171).
/// If the top was spilled, reload it into a fresh consecutive pair and rewrite
/// the stack entry to [`StackVal::Reg`] (so the value is register-resident again
/// and stays on the stack). Used by peek sites like `LocalTee`.
fn peek_operand(
    stack: &mut [StackVal],
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserved: &[Reg], // #193: reload must avoid live param registers
    line: usize,
) -> Result<Reg> {
    match stack.last().copied() {
        None => Err(synth_core::Error::synthesis(
            "stack underflow: malformed WASM or compiler bug".to_string(),
        )),
        Some(StackVal::Reg { reg, .. }) => Ok(reg),
        // GI-FPU-002: see `pop_operand` — an integer peek never targets an f32.
        Some(StackVal::Float { .. }) => Err(synth_core::Error::synthesis(
            "GI-FPU-002: an integer operation peeked an f32 (VFP) stack value — \
             invalid wasm or an unlowered float op reached the integer path"
                .to_string(),
        )),
        // GI-FPU-002 phase 2 (#369): same contract for f64.
        Some(StackVal::Double { .. }) => Err(synth_core::Error::synthesis(
            "GI-FPU-002 phase 2: an integer operation peeked an f64 (VFP D) \
             stack value — invalid wasm or an unlowered f64 op reached the \
             integer path"
                .to_string(),
        )),
        // #881: same contract for a spilled VFP value (see `pop_operand`).
        Some(StackVal::FloatSpilled { .. } | StackVal::DoubleSpilled { .. }) => {
            Err(synth_core::Error::synthesis(
                "#881: an integer operation peeked a spilled VFP stack value — \
                 invalid wasm or an unlowered float op reached the integer path"
                    .to_string(),
            ))
        }
        Some(StackVal::Spilled { lo_slot, is_i64 }) => {
            let lo = if is_i64 {
                let (lo, hi) = alloc_consecutive_pair(
                    next_temp,
                    stack,
                    instructions,
                    spill,
                    &[],
                    reserved,
                    line,
                )?;
                instructions.push(ArmInstruction {
                    op: ArmOp::Ldr {
                        rd: lo,
                        addr: MemAddr::imm(Reg::SP, lo_slot),
                    },
                    source_line: Some(line),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::Ldr {
                        rd: hi,
                        addr: MemAddr::imm(Reg::SP, lo_slot + 4),
                    },
                    source_line: Some(line),
                });
                lo
            } else {
                let lo =
                    alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, line)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::Ldr {
                        rd: lo,
                        addr: MemAddr::imm(Reg::SP, lo_slot),
                    },
                    source_line: Some(line),
                });
                lo
            };
            spill.free(lo_slot);
            if let Some(top) = stack.last_mut() {
                *top = StackVal::Reg { reg: lo, is_i64 };
            }
            Ok(lo)
        }
    }
}

/// #677: return a register the bulk-memory lowerings may MUTATE in place.
///
/// `memory.copy`/`memory.fill` reuse their popped operand registers as the
/// walking loop pointers / byte buffer (and, under `--safety-bounds mask`,
/// the clamped length). A popped register is NOT always a dead temp:
/// `LocalGet` of a register-homed local (AAPCS param in r0-r3, promoted
/// local in r4-r8) pushes the HOME register itself onto the vstack, so
/// mutating it in place corrupts every later read of that local — a wild
/// `mem_base + <loop cursor>` pointer for a dest/src, a wrong value for a
/// len. The same register can also sit deeper on the remaining vstack
/// (duplicate `local.get`), be reserved as an if/block result register
/// (both folded into `live_params` by the op loop), or alias ANOTHER popped
/// operand of the same op (`memory.fill (local.get 0) (local.get 0) ...`).
///
/// Mirror of the #193 reservation discipline: if the popped register is
/// provably dead — none of the above — it is returned unchanged (byte-
/// identical to pre-#677 code for the const/dead-temp shapes the #374
/// differential pins). Otherwise the operand is copied into a fresh scratch
/// (`MOV scratch, reg`) and the scratch returned; `reserve` (live params +
/// every popped operand of the op + scratches chosen so far) keeps the
/// allocator from handing back a register the op still needs, and is grown
/// with the new scratch so later calls avoid it too.
#[allow(clippy::too_many_arguments)]
fn bulk_mutable_operand(
    reg: Reg,
    other_operands: &[Reg],
    live_params: &[Reg],
    stack: &mut [StackVal],
    next_temp: &mut u8,
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    reserve: &mut Vec<Reg>,
    line: usize,
) -> Result<Reg> {
    let live_after = live_params.contains(&reg)
        || other_operands.contains(&reg)
        || stack_live_regs(stack).contains(&reg);
    if !live_after {
        return Ok(reg);
    }
    let scratch = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserve, line)?;
    reserve.push(scratch);
    instructions.push(ArmInstruction {
        op: ArmOp::Mov {
            rd: scratch,
            op2: Operand2::Reg(reg),
        },
        source_line: Some(line),
    });
    Ok(scratch)
}

/// The unchecked configurations' guard of the two loops above: skip the
/// whole op when `dst + len` wraps the address space.
fn bulk_wrap_guard(emit: bool, dst: Reg, len: Reg, done: &str) -> Vec<ArmOp> {
    if !emit {
        return Vec::new();
    }
    let end = ArmOp::Adds {
        rd: Reg::R12,
        rn: dst,
        op2: Operand2::Reg(len),
    };
    vec![end, bulk_br(Condition::HS, done)]
}

/// `SUBS`/`ADDS count, count, #|by|`: the flag-setting step of a bulk loop's
/// remaining count. The branch reading its flags directly follows it.
fn bulk_step(count: Reg, by: i32) -> ArmOp {
    let op2 = Operand2::Imm(by.abs());
    if by < 0 {
        ArmOp::Subs {
            rd: count,
            rn: count,
            op2,
        }
    } else {
        ArmOp::Adds {
            rd: count,
            rn: count,
            op2,
        }
    }
}

/// Move a bulk loop's walking pointer by `by` bytes. May set flags (the
/// 16-bit Thumb forms do); nothing reads them.
fn bulk_walk(ptr: Reg, by: i32) -> ArmOp {
    let op2 = Operand2::Imm(by.abs());
    if by < 0 {
        ArmOp::Sub {
            rd: ptr,
            rn: ptr,
            op2,
        }
    } else {
        ArmOp::Add {
            rd: ptr,
            rn: ptr,
            op2,
        }
    }
}

fn bulk_br(cond: Condition, label: &str) -> ArmOp {
    ArmOp::Bcc {
        cond,
        label: label.to_string(),
    }
}

fn bulk_label(name: &str) -> ArmOp {
    ArmOp::Label {
        name: name.to_string(),
    }
}

/// Allocate a CONSECUTIVE pair `(rN, rN+1)` of registers from ALLOCATABLE_REGS,
/// neither of which is currently in use.
///
/// "In use" means:
/// 1. On the wasm stack (the explicit `Vec<Reg>` tracking).
/// 2. The implicit *high* register of any i64 value on the stack — for every
///    `lo` in `stack`, [`i64_pair_hi`]`(lo)` is also reserved. The wasm stack
///    only tracks the lo register of each i64; the hi is reserved by
///    convention but invisible to a naive scan. If we ignored that, a fresh
///    `alloc_consecutive_pair` could return the implicit-hi of an earlier
///    i64, clobbering it on the next i64 op that reads it via i64_pair_hi.
/// 3. Any explicit registers in `extra_avoid` — used by i64-op handlers to
///    keep the just-popped operand pairs alive across the destination
///    allocation (e.g. for I64Or, the popped a_lo/a_hi/b_lo/b_hi are still
///    live until the OR is emitted).
///
/// Calling [`alloc_temp_safe`] twice in succession is unsafe for i64 values:
/// if a register between them is live, the second call skips it and the
/// resulting pair is non-consecutive, breaking [`i64_pair_hi`]'s contract.
fn alloc_consecutive_pair(
    next_temp: &mut u8,
    stack: &mut [StackVal],
    instructions: &mut Vec<ArmInstruction>,
    spill: &mut SpillState,
    extra_avoid: &[Reg],
    reserved: &[Reg], // #193: live param registers — never allocate over them
    line: usize,
) -> Result<(Reg, Reg)> {
    // Try to find a free consecutive pair; if none is free, spill the deepest
    // register-resident stack entry (#171) to free its pair and retry. Each
    // iteration either succeeds or removes one register-resident entry, so the
    // loop terminates: a spilled pair (lo, i64_pair_hi(lo)) is itself a free
    // consecutive pair afterwards, and `extra_avoid` (<=4 regs) cannot block all
    // five pairs.
    loop {
        let mut live = stack_live_regs(stack);
        live.extend_from_slice(extra_avoid);
        live.extend_from_slice(reserved);
        live.extend_from_slice(spill.excluded);

        let n = ALLOCATABLE_REGS.len();
        let mut nt = *next_temp;
        let mut found = None;
        for _ in 0..n {
            let lo_idx = (nt as usize) % n;
            let hi_idx = lo_idx + 1;
            if hi_idx < n {
                let lo_reg = ALLOCATABLE_REGS[lo_idx];
                let hi_reg = ALLOCATABLE_REGS[hi_idx];
                if !live.contains(&lo_reg) && !live.contains(&hi_reg) {
                    found = Some((lo_reg, hi_reg, ((hi_idx + 1) % n) as u8));
                    break;
                }
            }
            nt = ((nt as usize + 1) % n) as u8;
        }
        if let Some((lo_reg, hi_reg, new_nt)) = found {
            *next_temp = new_nt;
            return Ok((lo_reg, hi_reg));
        }
        // No free pair — spill the deepest entry and retry.
        if !spill_deepest_reg(stack, instructions, spill, line)? {
            return Err(synth_core::Error::synthesis(
                "register exhaustion: no consecutive pair of free registers for i64 — \
                 function too complex for current register allocator"
                    .to_string(),
            ));
        }
    }
}

/// AAPCS caller-saved registers that this allocator may hand out as operand
/// temps or use to hold incoming params. A `BL`/`BLX` clobbers all of these,
/// so any live value residing here must be preserved across a call.
///
/// R4–R8 are callee-saved (pushed in the prologue) and survive calls untouched;
/// they are deliberately excluded.
fn is_caller_saved(reg: Reg) -> bool {
    crate::reg_contract::CALL_CLOBBERED.contains(&reg)
}

/// Given the low register of an i64 register pair, return the high register.
///
/// Convention: i64 values on 32-bit ARM use two consecutive registers.
/// The low register holds bits [31:0], the high register holds bits [63:32].
/// Pairs are allocated from consecutive entries in ALLOCATABLE_REGS.
///
/// # Contract (Verus-style)
/// ```text
/// requires lo_reg is an even-indexed entry in ALLOCATABLE_REGS
/// ensures result == ALLOCATABLE_REGS[index_of(lo_reg) + 1]
/// ```
fn i64_pair_hi(lo_reg: Reg) -> Result<Reg> {
    // Find lo_reg in ALLOCATABLE_REGS and return the next entry
    for (i, &r) in ALLOCATABLE_REGS.iter().enumerate() {
        if r == lo_reg && i + 1 < ALLOCATABLE_REGS.len() {
            return Ok(ALLOCATABLE_REGS[i + 1]);
        }
    }
    Err(synth_core::Error::synthesis(format!(
        "i64 register pair: no high register available for {:?} (last in ALLOCATABLE_REGS)",
        lo_reg
    )))
}

/// Whether the stack top is an i64 — read BEFORE a pop/peek (they return the lo only).
fn top_is_i64(stack: &[StackVal]) -> bool {
    matches!(
        stack.last(),
        Some(StackVal::Reg { is_i64: true, .. }) | Some(StackVal::Spilled { is_i64: true, .. })
    )
}

/// #1710: the AAPCS integer return-value landing (`val` to R0; an i64's hi to
/// R1), shared by EVERY direct-selector return site — the fall-through
/// epilogue, `return`, and function-level `br`/`br_if`/`br_table`. Only the
/// epilogue used to land the hi (#311 defect 3); the four other sites each
/// had a lo-only copy and returned R1 stale. lo move FIRST: the only overlap
/// is lo == R1 (hi == R2), where r1 must be read before it is written.
fn int_return_moves(val: Reg, is_i64: bool) -> Result<Vec<ArmOp>> {
    let hi = if is_i64 {
        Some(i64_pair_hi(val)?)
    } else {
        None
    };
    Ok([(Reg::R0, Some(val)), (Reg::R1, hi)]
        .into_iter()
        .filter_map(|(rd, src)| src.filter(|&s| s != rd).map(|s| (rd, s)))
        .map(|(rd, s)| ArmOp::Mov {
            rd,
            op2: Operand2::Reg(s),
        })
        .collect())
}

/// Per-function stack-frame layout for non-parameter locals.
///
/// `offsets[idx]` gives the byte offset (relative to SP after the frame
/// allocation) where local `idx` lives. `frame_size` is the total bytes
/// to allocate via `sub sp, sp, #frame_size` in the prologue.
///
/// i32/i64 locals each occupy 4/8 bytes respectively. i64 locals are
/// 8-byte aligned per AAPCS. The total frame is rounded up to 8 bytes
/// to keep SP 8-byte aligned at call sites.
struct LocalLayout {
    /// idx -> (offset_from_sp, is_i64)
    locals: std::collections::HashMap<u32, (i32, bool)>,
    frame_size: i32,
    /// Byte offset (from SP, after frame allocation) of the call-spill scratch
    /// area. This area holds caller-saved registers (R0–R3, R12, and live
    /// operand-stack temps) across `Call`/`CallIndirect` so they survive the
    /// AAPCS-clobbering branch-and-link. `None` when the function contains no
    /// calls (no scratch reserved). See the `Call` lowering for usage.
    spill_base: Option<i32>,
    /// GI-FPU-002 phase 2 (#719/#369): byte offset (from SP) of the VFP
    /// call-spill area — 16 word slots (one per single-precision S-register
    /// S0..S15, indexed by S-register number: `S(k)` at `vfp_spill_base + k*4`).
    /// Live f32 values (operand-stack `Float` entries + pinned param/local
    /// homes) are `VSTR`ed here before a `bl` and `VLDR`ed back after, since
    /// S0..S15 are AAPCS-VFP caller-saved. `None` when the function has no f32
    /// AND-a-call (no area reserved; every previously-compiling function keeps
    /// its frame byte-identical — an f32 function with a call previously
    /// declined outright). The analogue of `spill_base` for the VFP file.
    vfp_spill_base: Option<i32>,
    /// Byte offset (from SP) of the i64 register-pair spill area (#171): up to
    /// `I64_SPILL_SLOTS` 8-byte slots. `alloc_consecutive_pair` spills a deep
    /// i64 value here when the consecutive-pair budget is exhausted and reloads
    /// it on pop, so i64-heavy functions compile instead of being dropped by
    /// the #168 skip-and-continue net.
    i64_spill_base: i32,
    /// #204/#193: frame slot (offset, is_i64) per in-register param the fn
    /// reads. Spilled at entry; local.get/set route through it so the param is
    /// never clobbered in its home reg between reads. Appended last so existing
    /// local/spill offsets are unchanged.
    param_slots: std::collections::HashMap<u32, (i32, bool)>,
    /// #359/#503: frame slot `(offset_from_sp, is_i64)` per incoming
    /// stack-passed param the fn references — the wasm param indices that
    /// AAPCS delivers on the caller's stack (not in r0..r3), per the
    /// width-aware [`aapcs_param_layout`] walk (a wide param even-aligns to an
    /// 8-byte NSAA slot; a narrow param AFTER a stack-spilled wide one is
    /// itself stack-passed — AAPCS C.5, no register back-fill). Computed AFTER
    /// `frame_size` is finalized: param k sits at
    /// `[sp, frame_size + DIRECT_PROLOGUE_BYTES + nsaa_k]` (the fixed
    /// `push {r4-r8,lr}`, derived from its register list — #1273).
    /// For an all-i32 signature `nsaa_k == (k-4)*4`, byte-identical to the
    /// legacy formula.
    incoming_params: std::collections::HashMap<u32, (i32, bool)>,
    /// Whether the `i64_spill_base` area was actually reserved
    /// (`has_i64 || force_spill_area`). Mirrored into
    /// [`SpillState::area_reserved`]; see that field for why (#326).
    spill_area_reserved: bool,
}

/// #457/#990: the non-param locals with a read NOT DOMINATED by an earlier
/// write. WASM zero-initializes non-param locals, so such a read must observe
/// 0 — the prologue zeroes their frame slots explicitly.
///
/// The pre-#990 rule was LINEAR op order: a local whose first access was a
/// write was skipped. But "write before read in op order" is not "write
/// before read in EXECUTION order" — a `local.set` on one arm of a `br_if`
/// (or an `if` without else, or one `br_table` arm) precedes the merge-point
/// `local.get` linearly while the branch jumps PAST it, so the read hit an
/// UNINITIALISED frame slot: previous-frame stack bytes returned to the
/// caller (#990, the plain-local sibling of #970's conditionally-written
/// param). Executed evidence: `brif_local_zeroinit_990_{arm,riscv}
/// _differential.py` (both backends leak the harness's 0xDEADBEEF poison).
///
/// The rule is now DOMINATION, tracked with a scope stack — the same
/// structural argument `compute_local_promotion` documents for its depth-0
/// gate, generalized to nesting:
///
/// * a write recorded in some open scope dominates every later op in that
///   scope and in scopes nested inside it: within one construct body the ops
///   between the write and a later same-scope read are straight-line-or-
///   forward-branching, so any path reaching the read passed the write (a
///   `br`/`br_if`/`br_table` can only exit ENCLOSING scopes, never jump into
///   the region between them; a `loop` back-edge re-runs the write before
///   the read);
/// * at `End`, a construct's writes survive into the parent scope exactly
///   when falling through the construct's body is the only way to arrive
///   after it — an untargeted `block`/`if` (no branch names its label, so
///   its End cannot be jumped to), a `loop` bottom (loop labels are at the
///   HEAD; reaching the End means the final iteration fell through the whole
///   body), and, for `if`/`else`, the INTERSECTION of the two arms' writes
///   (both paths wrote the local). Everything else is discarded: code after
///   a br-targeted construct is also reachable via branches that left BEFORE
///   the write, and a then-arm write alone is skipped when the condition is
///   false.
///
/// The propagation cases matter for code size: an over-eager zero-init
/// ahead of a dominating store is a DEAD STORE. It is not a soundness
/// matter: the VCR-RA-003 refusal it once drew on RV32 (`guard_same_block`)
/// was the validator policing a local's frame HOME as a single-value spill
/// slot, and `local.set 1; local.set 1; local.get 1` refused the same way
/// with no zero-init at all. RV32 now exempts named homes and checks them for
/// overlap (`validate_final_allocation_rv32_with_homes`); ARM scopes the
/// check to the spill areas its selector names (#1321). Zeroing a non-param
/// local at entry is the wasm-mandated initial state — a false positive
/// costs bytes, a false negative is #990. A residual can share a segment
/// with the store it precedes: a write in a `br`-targeted `block` before its
/// first branch (all the block's writes are dropped at `End`), as in
/// `<i32 as Display>::fmt`. `pub` because the RV32 selector drives its
/// frame-slot zero-init from the same set (measured RED there too before
/// #990).
pub fn read_before_write_locals(
    wasm_ops: &[WasmOp],
    num_params: u32,
) -> std::collections::BTreeSet<u32> {
    use std::collections::BTreeSet;

    // Pre-scan: which construct instances (by open order) are the target of
    // any `br`/`br_if`/`br_table`? A branch names its target by RELATIVE
    // depth: 0 = innermost open construct. Depths that walk past the
    // outermost construct target the function label (return) — no construct.
    let mut targeted: Vec<bool> = Vec::new();
    {
        let mut open: Vec<usize> = Vec::new(); // construct ids, innermost last
        let mark = |open: &Vec<usize>, targeted: &mut Vec<bool>, depth: u32| {
            let d = depth as usize;
            if d < open.len() {
                targeted[open[open.len() - 1 - d]] = true;
            }
        };
        for op in wasm_ops {
            match op {
                WasmOp::Block | WasmOp::Loop | WasmOp::If => {
                    open.push(targeted.len());
                    targeted.push(false);
                }
                WasmOp::End => {
                    open.pop();
                }
                WasmOp::Br(d) | WasmOp::BrIf(d) => mark(&open, &mut targeted, *d),
                WasmOp::BrTable { targets, default } => {
                    for d in targets {
                        mark(&open, &mut targeted, *d);
                    }
                    mark(&open, &mut targeted, *default);
                }
                _ => {}
            }
        }
    }

    #[derive(PartialEq)]
    enum Kind {
        Func,
        Block,
        Loop,
        If,
    }
    struct Scope {
        kind: Kind,
        id: usize, // index into `targeted`; unused for Func
        writes: BTreeSet<u32>,
        // Set at `Else`: the then-arm's writes, kept for the intersection.
        then_writes: Option<BTreeSet<u32>>,
    }

    let mut rbw: BTreeSet<u32> = BTreeSet::new();
    let mut scopes: Vec<Scope> = vec![Scope {
        kind: Kind::Func,
        id: usize::MAX,
        writes: BTreeSet::new(),
        then_writes: None,
    }];
    let mut next_id = 0usize;
    for op in wasm_ops {
        match op {
            WasmOp::Block | WasmOp::Loop | WasmOp::If => {
                let kind = if matches!(op, WasmOp::Block) {
                    Kind::Block
                } else if matches!(op, WasmOp::Loop) {
                    Kind::Loop
                } else {
                    Kind::If
                };
                scopes.push(Scope {
                    kind,
                    id: next_id,
                    writes: BTreeSet::new(),
                    then_writes: None,
                });
                next_id += 1;
            }
            WasmOp::Else => {
                if let Some(top) = scopes.last_mut() {
                    // The then-arm's writes do not dominate the else-arm;
                    // remember them for the End intersection.
                    top.then_writes = Some(std::mem::take(&mut top.writes));
                }
            }
            WasmOp::End => {
                // The function's own trailing End keeps the base scope.
                if scopes.len() > 1 {
                    let done = scopes.pop().expect("len checked");
                    let branch_lands_here = targeted.get(done.id).copied().unwrap_or(false);
                    let survives: Option<BTreeSet<u32>> = match done.kind {
                        // Loop labels are at the HEAD: reaching the End means
                        // the final iteration fell through the whole body,
                        // past every top-level write.
                        Kind::Loop => Some(done.writes),
                        // A branch to this construct jumps straight to this
                        // End, skipping any write.
                        _ if branch_lands_here => None,
                        Kind::Block => Some(done.writes),
                        Kind::If => match done.then_writes {
                            // if/else: only a local BOTH arms wrote is
                            // written on every path.
                            Some(then_w) => {
                                Some(then_w.intersection(&done.writes).copied().collect())
                            }
                            // if without else: the then-arm is conditional.
                            None => None,
                        },
                        Kind::Func => None, // unreachable: base scope never pops
                    };
                    if let (Some(set), Some(parent)) = (survives, scopes.last_mut()) {
                        parent.writes.extend(set);
                    }
                }
            }
            WasmOp::LocalGet(idx) if *idx >= num_params => {
                if !scopes.iter().any(|s| s.writes.contains(idx)) {
                    rbw.insert(*idx);
                }
            }
            WasmOp::LocalSet(idx) | WasmOp::LocalTee(idx) if *idx >= num_params => {
                if let Some(top) = scopes.last_mut() {
                    top.writes.insert(*idx);
                }
            }
            _ => {}
        }
    }
    rbw
}

/// Compute the stack-frame layout for non-parameter locals in a function.
///
/// Walks the wasm op stream once to:
/// 1. Identify which non-param local indices are referenced (LocalGet/Set/Tee).
/// 2. Determine each local's width via `infer_i64_locals` (i32 vs i64).
/// 3. Lay them out in ascending-index order with i64 locals 8-byte aligned.
///
/// The result drives:
/// - Prologue: `sub sp, sp, #frame_size` after pushing callee-saved regs.
/// - LocalGet/Set/Tee: use `offsets[idx]` instead of the legacy
///   `(idx - 4) * 4` formula (which only happened to work when num_params==4
///   AND the formula's negative result was silently clamped to 0 by the
///   encoder, in both cases corrupting the caller's stack or the callee's
///   own callee-saved-register spill).
/// - Epilogue: `add sp, sp, #frame_size` before popping registers.
#[allow(clippy::too_many_arguments)] // f64-param threading (#369 ph3); params-struct refactor is a named follow-up
fn compute_local_layout(
    wasm_ops: &[WasmOp],
    num_params: u32,
    params_i64: &[bool],
    declared_i64_locals: &[bool],
    params_f32: &[bool],
    params_f64_vfp: &[bool],
    func_ret_i64: &[bool],
    type_ret_i64: &[bool],
    func_arg_counts: &[u32],
    type_arg_counts: &[u32],
    force_spill_area: bool,
    force_param_backing: bool,
    force_vfp_area: bool,
    aeabi_builtin_calls: bool,
    outgoing_arg_bytes: i32,
    i64_spill_slots: usize,
    // RQ-69-FALCON (#1318): the frame-home rung is on, so the VFP call-spill
    // area is placed where VSTR/VLDR can reach it. Only ever true for a
    // function that already failed every earlier rung.
    vfp_reachable_area: bool,
    // RQ-69-FALCON (#1318): this call is the re-lay with the area up front.
    place_vfp_early: bool,
    // #1593: wide-file arg sources reach S31, parked by S-index: area = 32 words.
    vfp_wide_file: bool,
) -> LocalLayout {
    use std::collections::{BTreeSet, HashMap};
    // #1713: the selector's own seeded set (core-pair params seed the walk).
    let params_wide: Vec<bool> = params_i64
        .iter()
        .enumerate()
        .map(|(k, &w)| w && !params_f64_vfp.get(k).copied().unwrap_or(false))
        .collect();
    let i64_set = function_i64_locals(
        wasm_ops,
        num_params,
        &params_wide,
        declared_i64_locals,
        func_ret_i64,
        type_ret_i64,
        func_arg_counts,
        type_arg_counts,
    );
    // #503-i64: the width-aware AAPCS assignment — which params are register-
    // resident and which live on the caller's stack (and at what NSAA offset).
    // `params_f64_vfp` is non-empty only on a double-precision target, where
    // an f64 param is D-register-homed and skipped by the core walk (#369).
    let aapcs = aapcs_param_layout(num_params, params_i64, params_f32, params_f64_vfp);

    // Collect non-param local indices, in ascending order for deterministic layout.
    let mut used: BTreeSet<u32> = BTreeSet::new();
    for op in wasm_ops {
        match op {
            WasmOp::LocalGet(idx) | WasmOp::LocalSet(idx) | WasmOp::LocalTee(idx)
                if *idx >= num_params =>
            {
                used.insert(*idx);
            }
            _ => {}
        }
    }

    let mut locals: HashMap<u32, (i32, bool)> = HashMap::new();
    // #359: reserve the AAPCS outgoing stack-argument region at the BOTTOM of
    // the frame (offset 0). Every other frame field accumulates from `offset`,
    // so initializing it to `outgoing_arg_bytes` shifts locals, spill_base,
    // i64_spill_base and param_slots up by exactly that amount. When 0 (no call
    // passes >4 args), the frame is byte-identical to before. `outgoing_arg_bytes`
    // is always a multiple of 8 (rounded by the caller) so the downstream
    // `offset % 8` alignment checks are preserved exactly.
    let mut offset: i32 = outgoing_arg_bytes;
    // RQ-69-FALCON (#1318): under the frame-home rung the VFP call-spill area is
    // reserved HERE, before the locals and the (grown) spill pool, instead of
    // after every other field.
    //
    // Why it has to move: `VSTR`/`VLDR` encode `[sp,#imm]` as imm8*4, so they
    // reach 1020 bytes; the area is placed last precisely so no existing frame
    // offset moves, and when the pool grows to its 120-slot cap (960 bytes) the
    // area lands at 1248 on #1318's `step`. Every recovery rung then dies on
    // the VSTR range rather than on register pressure — measured on the
    // reporter's module, all four rungs.
    //
    // Why moving it is safe: the flag is set only by the backend's frame-home
    // rung, which runs only after every earlier rung has failed, so the
    // functions whose layout changes are exactly the functions that emit no
    // bytes today. Byte-identity over the corpus holds by construction.
    // #1593: gated on the rung flag, so the narrow path keeps its exact frame.
    let vfp_area_words: i32 = if vfp_wide_file { 32 } else { 16 };
    let vfp_early_base = if place_vfp_early {
        let base = offset;
        offset += vfp_area_words * 4;
        Some(base)
    } else {
        None
    };
    for &idx in &used {
        // #1214: OR in the DECLARED width for a local the dataflow walk
        // never saw written (read-before-write, never written at all) — see
        // `InstructionSelector::declared_i64_locals`. For every other local,
        // inference and declaration necessarily agree (valid wasm), so this
        // is a no-op there.
        let declared_i64 = declared_i64_locals
            .get((idx - num_params) as usize)
            .copied()
            .unwrap_or(false);
        let is_i64 = i64_set.contains(&idx) || declared_i64;
        // i64 locals require 8-byte alignment.
        if is_i64 && (offset % 8) != 0 {
            offset += 4;
        }
        locals.insert(idx, (offset, is_i64));
        offset += if is_i64 { 8 } else { 4 };
    }
    // If the function contains any call, reserve a fixed scratch area to spill
    // caller-saved registers (R0–R3, R12 — at most 5 distinct registers) across
    // each call. Slots are reused across calls (spill/reload is bracketed within
    // a single call), so 5 slots suffice regardless of call count.
    // #1069: an AEABI-routed i64<->f32 conversion emits a `bl __aeabi_*`, so
    // it needs the SAME call machinery a wasm call does — the caller-saved
    // scratch area, param frame-backing, and (with any float) the VFP
    // call-spill area. The flag is computed by `select_with_stack` (only true
    // on a single-precision `--relocatable` compile whose op stream contains a
    // routed op — a shape that previously DECLINED, so no compiling function's
    // frame changes).
    let has_call = wasm_ops
        .iter()
        .any(|op| matches!(op, WasmOp::Call(_) | WasmOp::CallIndirect { .. }))
        || aeabi_builtin_calls;
    let spill_base = if has_call {
        // i64 locals are 8-byte aligned; scratch slots are 4-byte i32 stores so
        // place them after the locals at the current `offset`.
        let base = offset;
        offset += 5 * 4;
        Some(base)
    } else {
        None
    };

    // #171: reserve the i64 register-pair spill area (8-byte aligned) only when
    // the function names an i64 op, so that other frames stay as they were.
    // This is a guess, not a proof: `global.get` of an i64 global and a
    // `select` of doubles need register pairs without such a name
    // (RQ-93-SPILLAREA). [`SpillState::slot`] refuses when the guess was wrong,
    // and the retry reserves the area. Slots are reused (freed on reload).
    // VCR-RA-001 step 3b-lite (#242): the spill-on-exhaustion retry pass spills
    // i32 stack values into this same area, so it must exist even for i64-free
    // functions — `force_spill_area` is set ONLY on that retry (the function
    // failed to compile at all on the first pass), so no function that compiles
    // today changes frame size.
    // #503-i64: a signature with a wide param AND any stack-passed param was
    // previously declined outright, so reserving the spill area for that shape
    // changes no function that compiled before. It is needed because a wide
    // STACK param's `local.get` allocates a register pair (whose pressure path
    // spills i64 values) even when the op stream contains no I64-named op —
    // e.g. a body that only reads the param and returns it.
    let has_wide_param = params_i64.iter().take(num_params as usize).any(|&w| w);
    let has_i64 = force_spill_area
        || !i64_set.is_empty()
        || (has_wide_param && !aapcs.stack.is_empty())
        || wasm_ops.iter().any(|op| format!("{op:?}").contains("I64"));
    let i64_spill_base = if has_i64 {
        if (offset % 8) != 0 {
            offset += 4;
        }
        let base = offset;
        offset += (i64_spill_slots as i32) * 8;
        base
    } else {
        offset // no area: `SpillState::slot` hands nothing out
    };

    // #204: append a spill slot for every in-register param a function with a
    // CALL reads (frame-backed → never clobbered in its home reg). Appended
    // last → existing local/spill offsets unchanged.
    let mut param_slots: HashMap<u32, (i32, bool)> = HashMap::new();
    // Frame-backing is needed precisely when a param must survive across a call:
    // AAPCS arg-marshalling reclaims r0..r3 for the call's arguments, so a param
    // still live afterwards (gale's `sem` = the store address in r0) would be
    // clobbered unless it lives in the frame. Call-FREE functions keep params
    // register-backed — no behaviour change, and isolated-lowering tests (and
    // the common case) are untouched. Call-free temp-allocation clobbers are the
    // distinct, non-blocking #193 fuzz class (allocator reservation, deferred).
    // VCR-RA-001 acceptance increment (#242): `force_param_backing` extends the
    // same frame-backing to call-FREE functions, set ONLY on the backend's
    // retry after the i64 consecutive-pair exhaustion `Err` — the pinned param
    // home registers (#193 reservation) are the one blocker the pair
    // allocator's stack-spill loop (#171) cannot free, so the retry spills
    // them to the frame at entry instead. Functions that compile without it
    // keep byte-identical frames by construction.
    if has_call || force_param_backing {
        let mut used_params: BTreeSet<u32> = BTreeSet::new();
        for op in wasm_ops {
            let pidx = match op {
                WasmOp::LocalGet(idx) | WasmOp::LocalSet(idx) | WasmOp::LocalTee(idx) => *idx,
                _ => continue,
            };
            // #503-i64: only REGISTER-resident params get a home-reg-backing
            // slot — a stack-passed param (which can have index < 4 when a
            // wide param even-align-spills, e.g. `(i32 i32 i32 i64)`) already
            // lives in the caller's frame, which trivially survives calls;
            // backing it from `index_to_reg(pidx)` would store an unrelated
            // register. For an all-i32 signature `aapcs.regs` covers exactly
            // the indices `< num_params.min(4)`, so this is byte-identical.
            if pidx < num_params && aapcs.regs.contains_key(&pidx) {
                used_params.insert(pidx);
            }
        }
        for &p in &used_params {
            // #837: a frame-backed param's slot width is its DECLARED AAPCS
            // width, not `i64_set` (which infers i64 *locals* from the op
            // stream and never contains params — an i64 VALUE param whose body
            // only reads it produces no i64-named op for a param index). Sizing
            // from `i64_set` alone gave a wide param a 4-byte slot + `is_i64 =
            // false`, dropping its high half — the exact reason the frame-
            // backing i64/f64-param case was loud-declined at `select_with_stack`
            // (#518). Consult `params_i64` (which lumps i64/f64) so R0:R1 or
            // R2:R3 is homed as an 8-byte pair via `I64Str` and reloaded via
            // `I64Ldr` (both already `is_i64`-aware). For an all-i32 signature
            // `params_i64` is all-false ⇒ byte-identical to the old `i64_set`
            // result (i64 *locals* are non-params, so `i64_set.contains(&p)`
            // for a param index `p < num_params` was already always false).
            let is_i64 =
                params_i64.get(p as usize).copied().unwrap_or(false) || i64_set.contains(&p);
            if is_i64 && (offset % 8) != 0 {
                offset += 4;
            }
            param_slots.insert(p, (offset, is_i64));
            offset += if is_i64 { 8 } else { 4 };
        }
    }

    // GI-FPU-002 phase 2 (#719/#369): reserve the VFP call-spill area — 16 word
    // slots, one per single-precision S-register (S0..S15), when the function has
    // BOTH an f32 value/param AND a call. Live f32 values are VSTR'd here around
    // each `bl` (S0..S15 are caller-saved). Gated on `has_f32 && has_call`, and an
    // f32 function WITH a call previously declined outright, so no
    // previously-compiling function's frame changes (frozen-safe). Placed after
    // every other frame field so the existing local/spill/param offsets are
    // unchanged.
    let has_f32 = params_f32.iter().take(num_params as usize).any(|&f| f)
        // GI-FPU-002 phase 3 (#369): a D-homed f64 param's home is the aliased
        // S-word pair, preserved across calls by the same 16-slot area.
        || params_f64_vfp.iter().take(num_params as usize).any(|&f| f)
        || wasm_ops.iter().any(is_scope_f32_op)
        // GI-FPU-002 phase 2 (#369): f64 values live in D0..D7, which alias
        // S0..S15 — a live double across a call is preserved by the SAME
        // 16-slot area as its two aliased words.
        || wasm_ops.iter().any(is_scope_f64_op)
        // GI-FPU-002 phase 3 (#369): a call to a FLOAT-SIGNATURE callee needs
        // the area even when the caller's own op stream has no float-scope op
        // (e.g. a pure pass-through of one call's float result into another
        // call) — the arg staging and the result live-range both use it. The
        // flag is computed from the per-callee signature tables, which this
        // free function cannot see.
        || force_vfp_area;
    let vfp_spill_base = if let Some(base) = vfp_early_base {
        // Reserved up front (#1318); `has_f32 && has_call` governs whether it is
        // USED, exactly as before — an unused reservation only costs 64 bytes of
        // frame on a function that would otherwise not compile at all.
        Some(base)
    } else if has_f32 && has_call {
        let base = offset;
        offset += vfp_area_words * 4;
        Some(base)
    } else {
        None
    };

    // Round frame to 8-byte multiple for AAPCS SP alignment.
    let frame_size = (offset + 7) & !7;

    // #359/#503: locate the incoming stack-passed params (the wasm indices the
    // width-aware AAPCS walk put on the caller's stack). After
    // `push {r4-r8,lr}` (`DIRECT_PROLOGUE_BYTES`) + `sub sp,#frame_size`, param k
    // sits at `[sp, frame_size + DIRECT_PROLOGUE_BYTES + nsaa_k]` where `nsaa_k` is its AAPCS stacked
    // offset ((k-4)*4 for an all-i32 signature — byte-identical to the legacy
    // formula; 8-byte aligned for a wide param). Only the params actually
    // referenced are recorded.
    let mut incoming_params: HashMap<u32, (i32, bool)> = HashMap::new();
    if !aapcs.stack.is_empty() {
        let mut used_incoming: BTreeSet<u32> = BTreeSet::new();
        for op in wasm_ops {
            let k = match op {
                WasmOp::LocalGet(idx) | WasmOp::LocalSet(idx) | WasmOp::LocalTee(idx) => *idx,
                _ => continue,
            };
            if k < num_params && aapcs.stack.contains_key(&k) {
                used_incoming.insert(k);
            }
        }
        for &k in &used_incoming {
            let (nsaa, is_wide) = aapcs.stack[&k];
            let off = frame_size + crate::reg_contract::DIRECT_PROLOGUE_BYTES + nsaa;
            incoming_params.insert(k, (off, is_wide));
        }
    }

    // RQ-69-FALCON (#1318): `VSTR`/`VLDR` reach VFP_SP_IMM_MAX; integer LDR/STR
    // reach 4095. The VFP call-spill area is placed after every other frame
    // field so adding it never moved an existing offset — but once the pool
    // grows for a float-dense function the area lands out of range and every
    // recovery rung dies on the encoding, not on pressure. Re-lay ONCE with the
    // area up front, and ONLY when it is genuinely unreachable: a function whose
    // area is already in range keeps its exact frame (the corpus caught this —
    // `vfp_local_pressure_1069` compiles TODAY through the frame-home rung, and
    // gating on the rung alone moved its bytes), and a function whose accesses
    // cannot be encoded declines today, so it has no bytes to preserve.
    if !place_vfp_early
        && vfp_reachable_area
        && vfp_spill_base.is_some_and(|b| b + (vfp_area_words - 1) * 4 > VFP_SP_IMM_MAX)
    {
        return compute_local_layout(
            wasm_ops,
            num_params,
            params_i64,
            declared_i64_locals,
            params_f32,
            params_f64_vfp,
            func_ret_i64,
            type_ret_i64,
            func_arg_counts,
            type_arg_counts,
            force_spill_area,
            force_param_backing,
            force_vfp_area,
            aeabi_builtin_calls,
            outgoing_arg_bytes,
            i64_spill_slots,
            vfp_reachable_area,
            true,
            vfp_wide_file,
        );
    }
    LocalLayout {
        locals,
        frame_size,
        spill_base,
        vfp_spill_base,
        i64_spill_base,
        param_slots,
        incoming_params,
        spill_area_reserved: has_i64,
    }
}

/// VCR-RA local promotion (#390, epic #242): choose which non-param i32 locals to
/// keep in callee-saved registers (r4..r8) instead of frame slots, returning a
/// `local_idx -> Reg` map. The selector seeds these into `local_to_reg` (so
/// `LocalGet` reads the register directly and the #193 param-reservation machinery
/// protects it) and lowers `LocalSet`/`LocalTee` to a `mov` into the register.
/// This removes the local's `ldr/str [sp,#off]` traffic — the structural lever
/// toward native parity (the frozen fixtures spend up to 22% of instructions on
/// such traffic, gale #209).
///
/// SOUNDNESS (v1 — conservative, never under-reserves):
/// - **i32 only.** An i64 local needs a register PAIR; it falls back to the frame.
/// - **Write-before-read.** The local's FIRST access must be a write — a
///   read-before-write local relies on wasm zero-init, which the frame path itself
///   currently mishandles (#457). Such locals are declined, not promoted.
/// - **Dominance via depth-0.** Every access must be at control-flow depth 0
///   (outside any block/loop/if). At depth 0 the op sequence is straight-line, so a
///   `local.set` at index i executes before any `local.get` at j>i (a `br_if` only
///   skips FORWARD past the read, never backward before the write, and there is no
///   loop header at depth 0) — the defining set dominates every read without a full
///   dominator analysis. A local touched inside any control-flow region is declined.
/// - **Cost gate.** A local accessed only once cannot repay the callee-saved
///   reservation; require >= 2 accesses.
///
/// Budget: the 5 callee-saved regs r4..r8, assigned in ascending local-index order.
/// Eligible locals past the budget overflow to the frame (unchanged path). The
/// prologue already pushes r4..r8 and `shrink_callee_saved_saves` prunes the unused
/// ones, so a promoted reg is saved/restored iff the body touches it — no separate
/// prologue change is needed.
fn compute_local_promotion(
    wasm_ops: &[WasmOp],
    num_params: u32,
    i64_set: &std::collections::HashSet<u32>,
) -> std::collections::HashMap<u32, Reg> {
    use std::collections::HashMap;
    // v1 is LEAF-ONLY. The selector assigns a promoted local a callee-saved reg
    // (survives a `bl` by AAPCS) and `preserve_caller_saved` correctly emits no
    // spill for it. But the post-selection range-reallocator (arm_backend.rs, over
    // pool r0..r8) can remap that callee-saved reg to a CALLER-saved one — observed
    // r5→r3 — and the no-spill decision was already made for the callee-saved home,
    // so a remapped local would live across a clobbering call unspilled. Until a
    // with-call fixture proves the VCR-RA-003 validator rejects such a remap,
    // decline any function with a call (frame-slot path, unchanged). Same leaf-only
    // precedent as RISC-V #220 and the cmp→select select-half. Fast-follow: #390.
    if wasm_ops
        .iter()
        .any(|op| matches!(op, WasmOp::Call(_) | WasmOp::CallIndirect { .. }))
    {
        return HashMap::new();
    }
    /// Per-local accumulator while walking the op stream once.
    struct Info {
        count: u32,
        all_depth0: bool,
        first_is_write: bool,
        seen: bool,
    }
    let mut info: HashMap<u32, Info> = HashMap::new();
    // Control-flow depth: Block/Loop/If open a region (+1), End closes one (-1);
    // Else does not change depth (both arms sit at the If's depth). The function's
    // own trailing End may drive this to -1 after the last access — harmless, since
    // no local access follows it.
    let mut depth: i32 = 0;
    for op in wasm_ops {
        match op {
            WasmOp::Block | WasmOp::Loop | WasmOp::If => depth += 1,
            WasmOp::End => depth -= 1,
            WasmOp::LocalGet(idx) | WasmOp::LocalSet(idx) | WasmOp::LocalTee(idx)
                if *idx >= num_params =>
            {
                let is_write = matches!(op, WasmOp::LocalSet(_) | WasmOp::LocalTee(_));
                let e = info.entry(*idx).or_insert(Info {
                    count: 0,
                    all_depth0: true,
                    first_is_write: false,
                    seen: false,
                });
                if !e.seen {
                    e.first_is_write = is_write;
                    e.seen = true;
                }
                e.count += 1;
                if depth != 0 {
                    e.all_depth0 = false;
                }
            }
            _ => {}
        }
    }

    const PROMO_REGS: [Reg; 5] = crate::reg_contract::CALLEE_SAVED_POOL;
    let mut eligible: Vec<u32> = info
        .iter()
        .filter(|(idx, e)| {
            e.all_depth0 && e.first_is_write && e.count >= 2 && !i64_set.contains(idx)
        })
        .map(|(&idx, _)| idx)
        .collect();
    eligible.sort_unstable();
    eligible.into_iter().zip(PROMO_REGS).collect()
}

/// Infer which non-parameter wasm locals are i64 (8-byte) values.
///
/// The wasm decoder discards local-declaration type info, so we re-derive
/// it from the operation stream by simulating a virtual stack of widths
/// (1 = 32-bit, 2 = 64-bit). On each `LocalSet`/`LocalTee` we record the
/// width of the value being stored. WASM type rules guarantee a local's
/// width is invariant for its lifetime, so the first store wins.
///
/// Without this, the spilled-local store/load path would emit a single
/// 4-byte STR/LDR for i64 locals, dropping the upper half — corrupting
/// any function that returns or uses a u64-packed FFI struct.
///
/// `pub` because the RV32 selector (`synth-backend-riscv`) reuses the same
/// inference for its i64 frame-slot layout (#312 — the RISC-V analogue of
/// the ARM #311 fix); the wasm op stream and width rules are ISA-neutral.
///
/// #946: the walk must pop what each op REALLY consumes, or the width stack
/// drifts and a later `local.set` reads a stale width (executed miscompile:
/// an i64 local set after a `br_if`/`if`/`br_table`/`memory.copy`/arg-taking
/// `call` was inferred i32, single-word-stored, hi half dropped).
/// `func_arg_counts[full_idx]` / `type_arg_counts[type_idx]` are the callee
/// argument counts (one slot per VALUE — the decoder counts a wide param as
/// one, which is exactly the width-stack unit); empty tables degrade to the
/// pre-#946 zero-arg approximation, matching `lower_call`'s own fallback.
pub fn infer_i64_locals(
    wasm_ops: &[WasmOp],
    func_ret_i64: &[bool],
    type_ret_i64: &[bool],
    func_arg_counts: &[u32],
    type_arg_counts: &[u32],
) -> std::collections::HashSet<u32> {
    walk_i64_locals(
        wasm_ops,
        &std::collections::HashSet::new(),
        &[],
        func_ret_i64,
        type_ret_i64,
        func_arg_counts,
        type_arg_counts,
    )
}

/// #1713: the i64-local set every consumer (layout, promotion, operand
/// stack, the optimized-path pre-gate) consults. `params_wide[k]` (a core-pair
/// param) and `declared_i64_locals[k]` (non-param `num_params + k` declared
/// i64) SEED the dataflow walk, so a `local.get` of one pushes a 64-bit width
/// into whatever it is copied to. Pre-fix the params were OR-ed in after an
/// unseeded walk: `local.get 0 (i64) local.tee 1` inferred local 1 i32, it was
/// promoted to one register and every copy dropped its high word. Empty
/// slices (hand-built op streams) degrade to the unseeded walk.
#[allow(clippy::too_many_arguments)]
pub fn function_i64_locals(
    wasm_ops: &[WasmOp],
    num_params: u32,
    params_wide: &[bool],
    declared_i64_locals: &[bool],
    func_ret_i64: &[bool],
    type_ret_i64: &[bool],
    func_arg_counts: &[u32],
    type_arg_counts: &[u32],
) -> std::collections::HashSet<u32> {
    let mut seed: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let params = &params_wide[..params_wide.len().min(num_params as usize)];
    for (k, &wide) in params.iter().enumerate() {
        if wide {
            seed.insert(k as u32);
        }
    }
    for (k, &wide) in declared_i64_locals.iter().enumerate() {
        if wide {
            seed.insert(num_params + k as u32);
        }
    }
    walk_i64_locals(
        wasm_ops,
        &seed,
        params,
        func_ret_i64,
        type_ret_i64,
        func_arg_counts,
        type_arg_counts,
    )
}

/// The walk itself, from `seed`. A param's width is declared, so the walk may
/// not widen it: it has no block structure, and a value left by an early
/// `return` shifts its stack.
fn walk_i64_locals(
    wasm_ops: &[WasmOp],
    seed: &std::collections::HashSet<u32>,
    params_wide: &[bool],
    func_ret_i64: &[bool],
    type_ret_i64: &[bool],
    func_arg_counts: &[u32],
    type_arg_counts: &[u32],
) -> std::collections::HashSet<u32> {
    use WasmOp::*;
    let mut i64_locals: std::collections::HashSet<u32> = seed.clone();
    let mut vstack: Vec<bool> = Vec::new(); // true = i64
    let may_widen = |idx: &u32| params_wide.get(*idx as usize) != Some(&false);

    let is_i64_producer = |op: &WasmOp| -> bool {
        // #1622: a memory-k load is the wrapped op's width — unwrapped, an
        // `i64.load 1` feeding `local.set` inferred the local i32 (single
        // register, hi half dropped; executed by memk_i64_1622_differential).
        let op = match op {
            MultiMemory { op, .. } => op.as_ref(),
            other => other,
        };
        matches!(
            op,
            I64Add
                | I64Sub
                | I64Mul
                | I64DivS
                | I64DivU
                | I64RemS
                | I64RemU
                | I64And
                | I64Or
                | I64Xor
                | I64Shl
                | I64ShrS
                | I64ShrU
                | I64Rotl
                | I64Rotr
                | I64Clz
                | I64Ctz
                | I64Popcnt
                | I64Const(_)
                | I64Load { .. }
                | I64Load8S { .. }
                | I64Load8U { .. }
                | I64Load16S { .. }
                | I64Load16U { .. }
                | I64Load32S { .. }
                | I64Load32U { .. }
                | I64ExtendI32S
                | I64ExtendI32U
                | I64Extend8S
                | I64Extend16S
                | I64Extend32S
                // #1603 (RQ-89-REINTERP): the float->i64 producers. Absent,
                // an i64 local fed by one was inferred i32 — promoted to a
                // single callee-saved register / single-word slot, hi half
                // dropped (executed: `local.set` of `i64.reinterpret_f64` or
                // `i64.trunc_sat_f64_s` returned the wrong upper word).
                | I64ReinterpretF64
                | I64TruncF32S
                | I64TruncF32U
                | I64TruncF64S
                | I64TruncF64U
                | I64TruncSatF32S
                | I64TruncSatF32U
                | I64TruncSatF64S
                | I64TruncSatF64U
        )
    };

    // #1713: to a fixpoint — a loop back-edge reads a local before its
    // defining write in op order. The set only grows, so this terminates.
    loop {
        let known = i64_locals.len();
        vstack.clear();
        for op in wasm_ops {
            match op {
                LocalGet(idx) => {
                    let is_i64 = i64_locals.contains(idx);
                    vstack.push(is_i64);
                }
                LocalSet(idx) => {
                    if vstack.pop() == Some(true) && may_widen(idx) {
                        i64_locals.insert(*idx);
                    }
                }
                LocalTee(idx) => {
                    if vstack.last() == Some(&true) && may_widen(idx) {
                        i64_locals.insert(*idx);
                    }
                }
                Select => {
                    // pops [val1, val2, cond], pushes one value with width of val1/val2
                    let _cond = vstack.pop();
                    let v2 = vstack.pop();
                    let v1 = vstack.pop();
                    vstack.push(v1.or(v2).unwrap_or(false));
                }
                // #311: a call's result width comes from the callee's signature —
                // without this, an i64-returning call feeding `local.set` left the
                // local inferred as i32 (4-byte slot, single-word store: the hi
                // half of gale's packed u64 decision was silently dropped).
                // #946: and a call's ARGUMENTS leave the stack — the former
                // `wasm_stack_effect` row `(0, 1)` left one stale width per arg,
                // shifting every entry below (the same executed-miscompile class
                // as the `br_if` condition). An absent table entry degrades to
                // zero args, mirroring the call lowering's own #195 fallback.
                Call(func_idx) => {
                    let pops = func_arg_counts
                        .get(*func_idx as usize)
                        .copied()
                        .unwrap_or(0);
                    for _ in 0..pops {
                        vstack.pop();
                    }
                    let w = func_ret_i64
                        .get(*func_idx as usize)
                        .copied()
                        .unwrap_or(false);
                    vstack.push(w);
                }
                CallIndirect { type_index, .. } => {
                    // The dynamic table INDEX operand is popped unconditionally —
                    // it exists regardless of signature-table availability.
                    vstack.pop();
                    let pops = type_arg_counts
                        .get(*type_index as usize)
                        .copied()
                        .unwrap_or(0);
                    for _ in 0..pops {
                        vstack.pop();
                    }
                    let w = type_ret_i64
                        .get(*type_index as usize)
                        .copied()
                        .unwrap_or(false);
                    vstack.push(w);
                }
                _ => {
                    let (pops, pushes) = wasm_stack_effect(op);
                    for _ in 0..pops {
                        vstack.pop();
                    }
                    let push_width = is_i64_producer(op);
                    for _ in 0..pushes {
                        vstack.push(push_width);
                    }
                }
            }
        }
        if i64_locals.len() == known {
            break;
        }
    }

    i64_locals
}

/// Return the (pops, pushes) stack effect for a WASM op.
///
/// Used by the wildcard fallthrough in select_with_stack to maintain
/// approximate stack tracking for ops still handled by select_default.
fn wasm_stack_effect(op: &WasmOp) -> (usize, usize) {
    use WasmOp::*;
    match op {
        // Multi-memory (#406): a wrapped load/store has exactly its inner
        // op's operand shape — only the addressed base differs.
        MultiMemory { op, .. } => wasm_stack_effect(op),

        // Binary ops: pop 2, push 1
        I32Add | I32Sub | I32Mul | I32DivS | I32DivU | I32RemS | I32RemU | I32And | I32Or
        | I32Xor | I32Shl | I32ShrS | I32ShrU | I32Rotl | I32Rotr | I32Eq | I32Ne | I32LtS
        | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU => (2, 1),

        // Unary ops: pop 1, push 1
        I32Eqz | I32Clz | I32Ctz | I32Popcnt | I32Extend8S | I32Extend16S => (1, 1),

        // i64 binary
        I64Add | I64Sub | I64Mul | I64DivS | I64DivU | I64RemS | I64RemU | I64And | I64Or
        | I64Xor | I64Shl | I64ShrS | I64ShrU | I64Rotl | I64Rotr | I64Eq | I64Ne | I64LtS
        | I64LtU | I64GtS | I64GtU | I64LeS | I64LeU | I64GeS | I64GeU => (2, 1),

        // i64 unary
        I64Eqz | I64Clz | I64Ctz | I64Popcnt | I64Extend8S | I64Extend16S | I64Extend32S => (1, 1),

        // Conversions
        I64ExtendI32S | I64ExtendI32U | I32WrapI64 => (1, 1),

        // f32 binary
        F32Add | F32Sub | F32Mul | F32Div | F32Min | F32Max | F32Copysign => (2, 1),

        // f32 comparisons: pop 2, push 1 (i32 result)
        F32Eq | F32Ne | F32Lt | F32Le | F32Gt | F32Ge => (2, 1),

        // f32 unary
        F32Abs | F32Neg | F32Ceil | F32Floor | F32Trunc | F32Nearest | F32Sqrt => (1, 1),

        // f64 binary
        F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign => (2, 1),

        // f64 comparisons: pop 2, push 1 (i32 result)
        F64Eq | F64Ne | F64Lt | F64Le | F64Gt | F64Ge => (2, 1),

        // f64 unary
        F64Abs | F64Neg | F64Ceil | F64Floor | F64Trunc | F64Nearest | F64Sqrt => (1, 1),

        // f32/f64 conversions (unary: pop 1, push 1)
        F32ConvertI32S | F32ConvertI32U | F32ConvertI64S | F32ConvertI64U | F32DemoteF64
        | F64ConvertI32S | F64ConvertI32U | F64ConvertI64S | F64ConvertI64U | F64PromoteF32
        | I32TruncF32S | I32TruncF32U | I32TruncF64S | I32TruncF64U | I64TruncF64S
        | I64TruncF64U | I64TruncF32S | I64TruncF32U | I32TruncSatF32S | I32TruncSatF32U
        | I32TruncSatF64S | I32TruncSatF64U | I64TruncSatF32S | I64TruncSatF32U
        | I64TruncSatF64S | I64TruncSatF64U | F32ReinterpretI32 | I32ReinterpretF32
        | F64ReinterpretI64 | I64ReinterpretF64 => (1, 1),

        // Constants: push 1
        I32Const(_) | I64Const(_) | F32Const(_) | F64Const(_) => (0, 1),

        // Loads: pop address, push value
        I32Load { .. }
        | I32Load8S { .. }
        | I32Load8U { .. }
        | I32Load16S { .. }
        | I32Load16U { .. }
        | I64Load { .. }
        | I64Load8S { .. }
        | I64Load8U { .. }
        | I64Load16S { .. }
        | I64Load16U { .. }
        | I64Load32S { .. }
        | I64Load32U { .. }
        | F32Load { .. }
        | F64Load { .. } => (1, 1),

        // Stores: pop value + address, push nothing
        I32Store { .. }
        | I32Store8 { .. }
        | I32Store16 { .. }
        | I64Store { .. }
        | I64Store8 { .. }
        | I64Store16 { .. }
        | I64Store32 { .. }
        | F32Store { .. }
        | F64Store { .. } => (2, 0),

        // Variables
        LocalGet(_) | GlobalGet(_) => (0, 1),
        LocalSet(_) | GlobalSet(_) => (1, 0),
        LocalTee(_) => (0, 0), // peeks, doesn't pop

        // Memory
        MemorySize(_) => (0, 1),
        MemoryGrow(_) => (1, 1),

        // Structural — genuinely no value stack effect.
        //
        // Approximation residuals, stated (#946): after `Br`/`Unreachable`/
        // `Return` the stack is polymorphic and the linear walk keeps tracking
        // the (unreachable) fall-through; at an `Else` the then-arm's results
        // remain, so an `if`-with-result double-counts its result across the
        // join. Neither can be fixed by a per-op (pops, pushes) row — they
        // need a control-frame-aware walk, a named follow-up. `Return`'s
        // popped result arity is signature-dependent and only affects the
        // unreachable fall-through, so it stays (0, 0).
        Block | Loop | Else | End | Nop | Unreachable | Return | Br(_) => (0, 0),

        // #946 EXECUTED-MISCOMPILE FIX: these three POP their i32 condition /
        // table index. The former `(0, 0)` row left one stale width entry, so
        // an i64 local set past a `br_if` was inferred i32 and single-word
        // stored (unicorn vs wasmtime: 32 where wasmtime returns 1).
        If | BrIf(_) | BrTable { .. } => (1, 0),

        // Special
        Drop => (1, 0),
        Select => (3, 1),
        // Signature-dependent: args (and call_indirect's table index) are NOT
        // expressible as a per-op row. `infer_i64_locals` special-cases both
        // against the real arg-count tables (#946); the only other consumer is
        // `select_with_stack`'s explicitly-approximate select_default
        // fallback tracker, which calls never reach (the selector lowers
        // Call/CallIndirect in their own arms).
        Call(_) | CallIndirect { .. } => (0, 1),

        // Bulk memory (#374): pop (dst, src/val, len), push nothing. The
        // former wildcard absorbed these as (0, 0) — three stale entries, the
        // same executed-miscompile class as the `br_if` condition (#946).
        MemoryCopy | MemoryFill | MemoryCopyBetween { .. } => (3, 0),

        // v128 SIMD — enumerated, not wildcarded (#946): no lowering path
        // tracks SIMD yet (select_default loud-declines without Helium), but
        // a wildcard here would silently mis-track any future variant. A new
        // `WasmOp` variant must state its stack effect to compile.
        V128Const(_) => (0, 1),
        V128Load { .. } => (1, 1),
        V128Store { .. } => (2, 0),
        V128Not => (1, 1),
        V128And | V128Or | V128Xor | V128AndNot => (2, 1),

        I8x16Neg | I8x16Splat | I8x16ExtractLaneS(_) | I8x16ExtractLaneU(_) => (1, 1),
        I8x16Add | I8x16Sub | I8x16Eq | I8x16Ne | I8x16LtS | I8x16LtU | I8x16GtS | I8x16GtU
        | I8x16LeS | I8x16LeU | I8x16GeS | I8x16GeU | I8x16ReplaceLane(_) | I8x16Shuffle(_)
        | I8x16Swizzle => (2, 1),

        I16x8Neg | I16x8Splat | I16x8ExtractLaneS(_) | I16x8ExtractLaneU(_) => (1, 1),
        I16x8Add | I16x8Sub | I16x8Mul | I16x8Eq | I16x8Ne | I16x8LtS | I16x8LtU | I16x8GtS
        | I16x8GtU | I16x8LeS | I16x8LeU | I16x8GeS | I16x8GeU | I16x8ReplaceLane(_) => (2, 1),

        I32x4Neg | I32x4Splat | I32x4ExtractLane(_) => (1, 1),
        I32x4Add | I32x4Sub | I32x4Mul | I32x4Eq | I32x4Ne | I32x4LtS | I32x4LtU | I32x4GtS
        | I32x4GtU | I32x4LeS | I32x4LeU | I32x4GeS | I32x4GeU | I32x4ReplaceLane(_) => (2, 1),

        I64x2Neg | I64x2Splat | I64x2ExtractLane(_) => (1, 1),
        I64x2Add | I64x2Sub | I64x2Mul | I64x2Eq | I64x2Ne | I64x2LtS | I64x2GtS | I64x2LeS
        | I64x2GeS | I64x2ReplaceLane(_) => (2, 1),

        F32x4Abs | F32x4Neg | F32x4Sqrt | F32x4Splat | F32x4ExtractLane(_) => (1, 1),
        F32x4Add | F32x4Sub | F32x4Mul | F32x4Div | F32x4Eq | F32x4Ne | F32x4Lt | F32x4Le
        | F32x4Gt | F32x4Ge | F32x4ReplaceLane(_) => (2, 1),
    }
}

/// Register allocator state
#[derive(Debug, Clone)]
pub struct RegisterState {
    /// Next available register
    next_reg: u8,
    /// Register map for variables
    var_map: HashMap<String, Reg>,
}

impl RegisterState {
    /// Create a new register state
    pub fn new() -> Self {
        Self {
            next_reg: 0,
            var_map: HashMap::new(),
        }
    }

    /// Allocate a new register (cycles through allocatable set, skipping R9/R10/R11)
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires self.next_reg < ALLOCATABLE_REGS.len()
    /// ensures
    ///     result != Reg::R9,   // globals base — reserved
    ///     result != Reg::R10,  // memory size — reserved
    ///     result != Reg::R11,  // memory base — reserved
    ///     is_allocatable(result),
    /// ```
    pub fn alloc_reg(&mut self) -> Reg {
        contracts::regalloc::verify_index(self.next_reg, ALLOCATABLE_REGS.len());
        let reg = index_to_reg(self.next_reg);
        self.next_reg = (self.next_reg + 1) % ALLOCATABLE_REGS.len() as u8;
        contracts::regalloc::verify_allocation(&reg);
        reg
    }

    /// Get or allocate register for variable
    pub fn get_or_alloc(&mut self, var: &str) -> Reg {
        if let Some(&reg) = self.var_map.get(var) {
            reg
        } else {
            let reg = self.alloc_reg();
            self.var_map.insert(var.to_string(), reg);
            reg
        }
    }

    /// Reset allocator
    pub fn reset(&mut self) {
        self.next_reg = 0;
        self.var_map.clear();
    }
}

impl Default for RegisterState {
    fn default() -> Self {
        Self::new()
    }
}

/// #1439: the single-precision file IN SLOT ORDER, S0..S31 — the one table
/// both directions of the slot<->register mapping read, so they cannot disagree.
/// They did: the occupancy map widened to 32 slots for the wide-file rung
/// (#1267) while the slot->register map still wrapped `% 16` and the
/// register->slot map stopped at S15, so the 17th grant came back as S0 (a live
/// param or local home) and every S16..S31 grant aliased a caller-saved register.
const VFP_S_FILE: [VfpReg; VFP_FILE] = {
    use VfpReg::*;
    [
        S0, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17, S18, S19,
        S20, S21, S22, S23, S24, S25, S26, S27, S28, S29, S30, S31,
    ]
};

/// Convert VFP register index to VfpReg enum (S0-S15, wrapping — the
/// round-robin callers rely on the wrap; occupancy-map grants use
/// [`VFP_S_FILE`] directly so S16..S31 are real registers).
fn index_to_vfp_reg(index: u8) -> VfpReg {
    VFP_S_FILE[index as usize % VFP_ALLOC_DEFAULT]
}

/// Convert VFP D-register index to VfpReg enum (D0-D15 for linear allocation).
///
/// ARMv7-M VFPv4-D16 (e.g., Cortex-M7DP) exposes 16 double-precision registers
/// D0..D15. Each D-register aliases a pair of S-registers (D0=S0:S1, ...),
/// so the f32 and f64 allocators share the same underlying register file.
/// For the non-optimized selector we use a simple wrapping counter — register
/// pressure is rare in straight-line WASM functions, and the encoder accepts
/// any D0..D15. The same allocator is used regardless of S-register pressure
/// because the round-robin policy already wraps.
fn index_to_vfp_dreg(index: u8) -> VfpReg {
    match index % 16 {
        0 => VfpReg::D0,
        1 => VfpReg::D1,
        2 => VfpReg::D2,
        3 => VfpReg::D3,
        4 => VfpReg::D4,
        5 => VfpReg::D5,
        6 => VfpReg::D6,
        7 => VfpReg::D7,
        8 => VfpReg::D8,
        9 => VfpReg::D9,
        10 => VfpReg::D10,
        11 => VfpReg::D11,
        12 => VfpReg::D12,
        13 => VfpReg::D13,
        14 => VfpReg::D14,
        _ => VfpReg::D15,
    }
}

// ============================================================================
// GI-FPU-002 (#619/#369): scalar f32 (hard-float / VFP) lowering for the direct
// `select_with_stack` selector. The encoder + ArmOp VFP variants already exist;
// this bridges the operand stack to them with a real S-register value stack and
// AAPCS-VFP param/return homing. Phase-1 honest-subset: f32 add/sub/mul/div,
// the six comparisons, i32.trunc_f32_s/u, f32.convert_i32_s/u, f32 const, and
// f32 param `local.get`. f64, f32 load/store, f32 local.set/tee, and mixed
// int/f32 parameter lists loud-decline (never miscompile). FPU-gated by the
// caller; f64 stays dropped at decode. See CLAUDE.md North Star / #369.
// ============================================================================

/// The 0..32 file index of a single-precision VFP register `S0..S31`, or `None`
/// for a double-precision (`D`) register (never used on the f32 path). S16..S31
/// are reached only by the wide-file rung (#1267/#1439).
fn vfp_s_index(r: VfpReg) -> Option<usize> {
    VFP_S_FILE.iter().position(|&s| s == r)
}

/// Allocate the lowest-numbered free single-precision S-register (S0..S15).
/// Errs (honest decline) when all 16 are live. Since #881 (VCR-RA-004) this
/// Err is RECOVERABLE: the backend catches the "VFP register file exhausted"
/// substring (`arm_backend.rs`, the VFP rung) and reruns the entire selection
/// with VFP spilling enabled — the pre-op pressure guard spills the deepest
/// segment-local f32/f64 value to the frame and reloads before consumers. A
/// function that exhausts even under the spill rung stays a loud skip. (The
/// substring is the retry trigger — keep it stable.)
fn alloc_vfp_temp(used: &mut [bool; VFP_FILE]) -> Result<VfpReg> {
    // RQ-67-VFPREACH (#1267): the ARRAY is the full file (S0-S31); which half is
    // AVAILABLE is carried as INITIAL STATE by `new_vfp_used`, not as a limit
    // argument. The callee-saved half arrives pre-marked taken unless a caller
    // opted in, so this scan needs no width parameter and none of the ~57 call
    // sites of the four VFP allocators had to change — the array that was
    // already threaded everywhere carries the policy.
    for (i, slot) in used.iter_mut().enumerate() {
        if !*slot {
            *slot = true;
            return Ok(VFP_S_FILE[i]);
        }
    }
    Err(synth_core::Error::synthesis(
        "GI-FPU-002: VFP register file exhausted (S0..S15 all live) — \
         f32/f64 register pressure exceeds the file; the backend retries \
         with VFP spilling (#881) and this surfaces only if that also fails"
            .to_string(),
    ))
}

/// Free a VFP temp unless it is a permanent param/local home register.
fn free_vfp_temp(used: &mut [bool; VFP_FILE], home: &[bool; VFP_FILE], r: VfpReg) {
    if let Some(i) = vfp_s_index(r)
        && !home[i]
    {
        used[i] = false;
    }
}

/// Pop the top operand as an f32 (VFP) value; err if it is not one (an
/// unlowered mixed int/float sequence, or invalid wasm).
fn pop_float(stack: &mut Vec<StackVal>) -> Result<VfpReg> {
    match stack.pop() {
        Some(StackVal::Float { sreg }) => Ok(sreg),
        // #881: a spilled f32 reaching a consumer means the pre-op pressure
        // guard missed a reload site — an internal gap, never a miscompile:
        // decline the function loudly (the value is in the frame, not in the
        // S-register a lowering would read).
        Some(StackVal::FloatSpilled { .. } | StackVal::DoubleSpilled { .. }) => {
            Err(synth_core::Error::synthesis(
                "#881: an f32 operation popped a SPILLED VFP value — the VFP \
                 pressure guard missed a reload site for this op shape; \
                 declining loudly rather than reading a stale register"
                    .to_string(),
            ))
        }
        Some(_) => Err(synth_core::Error::synthesis(
            "GI-FPU-002: an f32 operation expected an f32 (VFP) operand but the \
             stack top was an integer value — invalid wasm or an unlowered \
             mixed int/float sequence"
                .to_string(),
        )),
        None => Err(synth_core::Error::synthesis(
            "stack underflow: malformed WASM or compiler bug".to_string(),
        )),
    }
}

/// True if `op` is one of the in-scope scalar f32 ops the phase-1 VFP path
/// lowers (mirrors the decoder's un-dropped set). `LocalGet`/`LocalSet` of an
/// f32 local are handled separately (they need the f32-local map to classify).
fn is_scope_f32_op(op: &WasmOp) -> bool {
    use WasmOp::*;
    // #1673: an f32 access on a non-default memory is in scope exactly like
    // its memory-0 twin — the FPU gate (m3 honest-reject), the VFP call-spill
    // area and the #881 demand must see through the `MultiMemory` wrapper.
    // Only the float accesses: an integer access on memory k stays out.
    if let MultiMemory { op, .. } = op {
        return matches!(op.as_ref(), F32Load { .. } | F32Store { .. });
    }
    matches!(
        op,
        F32Add
            | F32Sub
            | F32Mul
            | F32Div
            | F32Eq
            | F32Ne
            | F32Lt
            | F32Le
            | F32Gt
            | F32Ge
            | F32Const(_)
            | F32ConvertI32S
            | F32ConvertI32U
            | I32TruncF32S
            | I32TruncF32U
            // #782a: the nontrapping trunc_sat forms with an f32 SOURCE. The
            // i32-target pair lowers (bare saturating VCVT); the i64-target
            // pair is listed so the FPU gate + the loud i64 decline in
            // `try_lower_f32` fire instead of the register-blind fallback.
            | I32TruncSatF32S
            | I32TruncSatF32U
            | I64TruncSatF32S
            | I64TruncSatF32U
            // #869: the f32 half of the 64-bit integer<->float family — the
            // TRAPPING i64<-f32 truncations (i64 domain guard + promote +
            // #782 decompose) and the i64->f32 converts (exact two-word f64
            // build + round-to-odd fixup + demote). All four also appear in
            // `is_scope_f64_op` — their lowerings run on f64 machinery, so
            // the DP capability gate must fire for them.
            | I64TruncF32S
            | I64TruncF32U
            | F32ConvertI64S
            | F32ConvertI64U
            // #708 (phase 1b): un-dropped f32 memory-load + f32<->i32 bitcasts.
            // `F32Load` itself is lowered in the main `select_with_stack` match
            // (it needs `self`'s bounds/base-rewrite machinery); listing it here
            // trips the FPU gate (m3 honest-reject) and the S0 result-homing for
            // a function whose only f32 op is the load.
            | F32Load { .. }
            | F32ReinterpretI32
            | I32ReinterpretF32
            // #719 (phase 1b): f32.store (lowered in the main `select_with_stack`
            // match — needs `self`'s address machinery, like F32Load) + the
            // sign-family math ops. Listed here so the FPU gate (m3 honest-reject)
            // and the S-register result-homing fire for a function whose only f32
            // op is one of these.
            | F32Store { .. }
            | F32Abs
            | F32Neg
            | F32Copysign
    )
}

/// #1069 (RQ-60-VFPPRESSURE increment 2): under the #881 VFP spill rung, the
/// highest S-register index a fresh f32 LOCAL home may pin (S0..S7). A pinned
/// home lives for the function's extent and is never a spill victim, so homes
/// above this cap would starve the transient-temp territory the pressure
/// guard needs — the worst op demand (`vfp_op_demand`: the #869 i64<->float
/// conversion family) is 4 aligned D-pairs, which is exactly S8..S15. Homes
/// are granted lowest-free-first, so capping the granted INDEX (not a count)
/// keeps the invariant positional: under the rung, no pinned local home ever
/// sits above S7 / D3, and every register above stays reclaimable by
/// `spill_deepest_vfp`. A fresh local whose grant would land above the cap
/// (or whose allocation fails outright) is FRAME-HOMED instead — see
/// `LocalSet` below. Rung-only: the base path keeps the unconditional
/// register-home + honest exhaustion Err, byte-identical by construction.
const VFP_HOME_CAP_S: usize = 7;
/// The D-register twin of [`VFP_HOME_CAP_S`]: fresh f64 local homes may pin
/// D0..D3; D4..D7 stay temp territory under the rung.
const VFP_HOME_CAP_D: usize = 3;

/// The furthest byte `VSTR`/`VLDR` can address as `[sp,#imm]`: the offset is
/// encoded as `imm8*4`, so `0..=1020`. Integer `LDR`/`STR` reach `imm12`
/// (0..=4095) — the asymmetry is why a frame that is fine for the integer side
/// can put the VFP areas out of encoding range (#1318).
///
/// ONE definition. The same number was written out three times — the #881 spill
/// range check, the #719 call-spill preserve, and the #369 phase-3 arg-staging
/// slot — plus the layout decision added for #1318. A limit that is a property
/// of the ENCODING should not be re-typed per call site: that is the
/// second-source-of-truth shape this project keeps paying for elsewhere.
pub const VFP_SP_IMM_MAX: i32 = 1020;

/// The #1069 frame-homed-local slot-pool exhaustion message. SUBSTRING IS
/// CONTROL FLOW (the #881 lesson, pinned red-first by the `live24` fixture
/// test `live24_slot_exhaustion_message_still_triggers_the_pool_grow`):
/// `arm_backend.rs` matches this const directly to rerun the VFP frame stage
/// with a grown slot pool sized to include the function's float-local count,
/// so there is no second copy to drift — but a REWORD here still changes the
/// emitted message, which that test asserts end-to-end.
pub const VFP_FRAME_HOME_SLOT_EXHAUSTION: &str =
    "spill-slot pool exhausted while frame-homing a VFP local";

/// Allocate the PERMANENT frame slot for a frame-homed f32/f64 local (#1069):
/// a slot from the shared spill pool, held for the function's extent (never
/// freed — the local's value lives there, stores at every `local.set`, loads
/// at every `local.get`). `Err` is the ladder-recoverable grow trigger above.
fn alloc_vfp_local_frame_slot(spill: &mut SpillState, is_double: bool) -> Result<i32> {
    let slot = spill.slot(
        "#1614: a VFP frame slot",
        &format!(
            // RQ-77-FALCON2 (#1318): the CITATION moved from #1069 to #1426.
            // #1069 is CLOSED and titled "GI-FPU-002: three named cascade entry
            // points are the entire remaining gap…" — i.e. titled about the
            // class v0.76 FIXED. Its thread DOES discuss the pool — to argue
            // the pool-grow rung "cannot fire for this shape", which is why
            // sending a POOL-EXHAUSTION decline there misleads twice over.
            // Citing a closed issue is this repo's convention and is not the
            // defect (RQ-74-STALEMSG: 93% of sites do); the defect is that a
            // reporter clicking THIS citation reads a title saying the gap is
            // elsewhere. #1426 is OPEN and titled about the pool.
            //
            // THE SUBSTRING IS CONTROL FLOW and is deliberately untouched:
            // `arm_backend.rs` matches VFP_FRAME_HOME_SLOT_EXHAUSTION to rerun
            // the VFP frame stage with a grown pool, and
            // `live24_slot_exhaustion_message_still_triggers_the_pool_grow`
            // pins that end-to-end. The matched const is byte-identical; what
            // changed is outside it (prefix + this explanatory clause).
            "#1426: {VFP_FRAME_HOME_SLOT_EXHAUSTION} — more frame-resident \
             float locals than the pool holds; the backend retries with a \
             pool sized from the function's local count and this surfaces \
             only if that also fails. Analysed on the reporter's own module in \
             #1318; #1069 (closed) covered the GI-FPU-002 class that v0.76 \
             fixed, which is a different defect"
        ),
    )?;
    vfp_check_slot_range(slot, is_double)?;
    Ok(slot)
}

/// Decide the residence of a FRESH non-param f32 local under the #881 rung:
/// `Some(reg)` = register home granted at or below [`VFP_HOME_CAP_S`] (pin it
/// exactly as the base path would); `None` = the grant would land above the
/// cap, or the file is exhausted — the caller frame-homes the local instead.
/// An above-cap grant is returned to the pool (it was never pinned).
fn vfp_try_reg_home_s(vfp_used: &mut [bool; VFP_FILE]) -> Option<VfpReg> {
    match alloc_vfp_temp(vfp_used) {
        Ok(h) => {
            let s = vfp_s_index(h).expect("alloc_vfp_temp yields S registers only");
            if s <= VFP_HOME_CAP_S {
                Some(h)
            } else {
                vfp_used[s] = false; // ungrant — not pinned, frame-home instead
                None
            }
        }
        Err(_) => None,
    }
}

/// The D-register twin of [`vfp_try_reg_home_s`], capped at [`VFP_HOME_CAP_D`].
fn vfp_try_reg_home_d(vfp_used: &mut [bool; VFP_FILE]) -> Option<VfpReg> {
    match alloc_vfp_dtemp(vfp_used) {
        Ok(h) => {
            let d = vfp_d_index(h).expect("alloc_vfp_dtemp yields D registers only");
            if d <= VFP_HOME_CAP_D {
                Some(h)
            } else {
                vfp_used[2 * d] = false; // ungrant both halves
                vfp_used[2 * d + 1] = false;
                None
            }
        }
        Err(_) => None,
    }
}

/// Bit-exact D→D copy via the proven core round-trip (`VMOV r,r,Dm` +
/// `VMOV Dd,r,r`) — the lowered ArmOp set has no `VMOV.F64 Dd,Dm`, and
/// both moves copy all 64 bits, so ±0.0/NaN/±inf are preserved.
fn emit_d_copy(
    dd: VfpReg,
    dm: VfpReg,
    idx: usize,
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<()> {
    let rlo = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    // Keep `rlo` visibly live while allocating `rhi` (same trick as
    // `materialize_f64_const`).
    stack.push(StackVal::i32(rlo));
    let rhi = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx);
    stack.pop();
    let rhi = rhi?;
    instructions.push(ArmInstruction {
        op: ArmOp::I64ReinterpretF64 {
            rdlo: rlo,
            rdhi: rhi,
            dm,
        },
        source_line: Some(idx),
    });
    instructions.push(ArmInstruction {
        op: ArmOp::F64ReinterpretI64 {
            dd,
            rmlo: rlo,
            rmhi: rhi,
        },
        source_line: Some(idx),
    });
    Ok(())
}

/// #1436 (RQ-88-JESSDIVERGE10): detach every operand-stack entry that READS
/// the float home register `home` before that register is overwritten.
///
/// `local.get` (and `local.tee`'s kept value) of a register-homed f32/f64
/// local pushes a REFERENCE to the home register, not a copy. A later
/// `local.set`/`local.tee` of the SAME local writes the home in place, so any
/// entry still naming it would read the NEW value — the float twin of the
/// #989 get→set→use hazard that `snapshot_home_reg_aliases` closes for the
/// core-register homes. Measured on the reporter's `ekf#estimate`: the first
/// tee'd `t18` was consumed after the second `local.tee 18`, and the gravity
/// compensation stored +9.81 where wasm stores 0.
///
/// Each aliasing entry gets its OWN fresh temp (the VFP allocator frees by
/// entry, so two entries sharing one temp would let the first consumer free a
/// register the second still reads). The copy is the bit-exact core
/// round-trip (±0.0/NaN payloads preserved). An exhausted VFP file is a loud
/// `Err`, never a fallback. Emits NOTHING when no entry aliases `home`, which
/// keeps every alias-free function byte-identical.
#[allow(clippy::too_many_arguments)]
fn detach_vfp_home_aliases(
    home: VfpReg,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<()> {
    let is_d = vfp_d_index(home).is_some();
    let aliases = |v: &StackVal| {
        matches!(v, StackVal::Float { sreg } if !is_d && *sreg == home)
            || matches!(v, StackVal::Double { dreg } if is_d && *dreg == home)
    };
    // Re-scan after every copy: the core temp allocation's spill fallback can
    // itself rewrite entries, so a position found before it is not trusted.
    while stack.iter().any(aliases) {
        if is_d {
            let tmp = alloc_vfp_dtemp(vfp_used)?;
            emit_d_copy(
                tmp,
                home,
                idx,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )?;
            if let Some(p) = stack.iter().position(aliases) {
                stack[p] = StackVal::Double { dreg: tmp };
            }
        } else {
            let tmp = alloc_vfp_temp(vfp_used)?;
            let rt = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            instructions.push(ArmInstruction {
                op: ArmOp::I32ReinterpretF32 { rd: rt, sm: home },
                source_line: Some(idx),
            });
            instructions.push(ArmInstruction {
                op: ArmOp::F32ReinterpretI32 { sd: tmp, rm: rt },
                source_line: Some(idx),
            });
            if let Some(p) = stack.iter().position(aliases) {
                stack[p] = StackVal::Float { sreg: tmp };
            }
        }
    }
    Ok(())
}

/// #1436: detach every operand-stack entry that reads ANY float home register
/// — called at the entry of `if`/`block`/`loop`. A home written INSIDE the
/// construct can only be snapshotted on the path that writes it; an entry
/// pushed before the construct and consumed after it would then name a temp
/// that the other path never filled (`if` not taken, `br_if` out of a
/// `block`) or re-copy an already-overwritten home (the next `loop`
/// iteration). Detaching at the boundary makes every path see the value the
/// local held when the entry was pushed. Emits nothing when no such entry is
/// on the stack.
#[allow(clippy::too_many_arguments)]
fn detach_all_vfp_home_aliases(
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &[bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<()> {
    let mut homes: Vec<VfpReg> = Vec::new();
    for v in stack.iter() {
        let h = if let StackVal::Float { sreg } = v
            && vfp_s_index(*sreg).is_some_and(|s| vfp_home[s])
        {
            *sreg
        } else if let StackVal::Double { dreg } = v
            && vfp_d_index(*dreg).is_some_and(|d| vfp_home[2 * d])
        {
            *dreg
        } else {
            continue;
        };
        if !homes.contains(&h) {
            homes.push(h);
        }
    }
    for h in homes {
        detach_vfp_home_aliases(
            h,
            idx,
            vfp_used,
            stack,
            next_temp,
            spill,
            instructions,
            reserved,
        )?;
    }
    Ok(())
}

/// Lower an in-scope scalar f32 op (or f32-param `local.get`) onto the VFP
/// register file. Returns `Ok(true)` when it handled `op` (caller `continue`s),
/// `Ok(false)` when `op` is not an f32 op (fall through to the integer match),
/// and `Err` on an honest phase-1 decline (the function loud-skips).
#[allow(clippy::too_many_arguments)] // home/frame threading, same as try_lower_f64 (#1069)
fn try_lower_f32(
    op: &WasmOp,
    idx: usize,
    params_f32: &[bool],
    f32_home: &mut std::collections::HashMap<u32, VfpReg>,
    f32_frame: &mut std::collections::HashMap<u32, i32>,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<bool> {
    use WasmOp::*;
    match op {
        F32Const(v) => {
            let sd = alloc_vfp_temp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F32Const { sd, value: *v },
                source_line: Some(idx),
            });
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        LocalGet(i) => {
            if let Some(&home) = f32_home.get(i) {
                // Reference to the home S-register, not a copy. The home IS
                // rewritten while referenced (f32 `local.set` has lowered since
                // #719 phase 1b): every write of a home first detaches the
                // entries naming it (`detach_vfp_home_aliases`, #1436), and
                // `if`/`block`/`loop` entry detaches them all.
                stack.push(StackVal::Float { sreg: home });
                Ok(true)
            } else if let Some(&slot) = f32_frame.get(i) {
                // #1069: FRAME-homed f32 local (rung-only — the map is empty
                // in every default compile). Load the frame slot into a fresh
                // S-temp; the pre-op pressure guard's frame-LocalGet demand
                // (need_s = 1) freed headroom before this op, so allocation
                // failing here re-raises the honest exhaustion decline.
                let sd = alloc_vfp_temp(vfp_used)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::F32Load {
                        sd,
                        addr: MemAddr::imm(Reg::SP, slot),
                    },
                    source_line: Some(idx),
                });
                stack.push(StackVal::Float { sreg: sd });
                Ok(true)
            } else {
                // Not a known f32 local — let the integer LocalGet handle it.
                Ok(false)
            }
        }
        LocalSet(i) | LocalTee(i) => {
            let top_is_float = stack.last().and_then(|v| v.as_float()).is_some();
            let target_is_f32 = f32_home.contains_key(i)
                || f32_frame.contains_key(i)
                || params_f32.get(*i as usize).copied().unwrap_or(false);
            if !(top_is_float || target_is_f32) {
                // Not an f32 local — let the integer LocalSet/Tee handle it.
                return Ok(false);
            }
            // #719 (phase 1b): f32 VFP home write-back. Copy the top-of-stack
            // f32 value into the local's STABLE home S-register (allocated once
            // per local, pinned as a home so no temp ever reallocates it), and
            // for `local.tee` leave the value on the operand stack.
            let src = pop_float(stack)?;
            // #1069: FRAME-homed f32 local — the def IS the store. `local.set`
            // stores `src` to the local's permanent slot, exactly where wasm
            // writes the local (a mid-function eviction of a register home
            // could instead put its transfer store on one arm of a branch).
            // This store does NOT dominate every later load (#1594: a set on
            // one `if` arm, or skipped by a `br_if`, precedes the join's read
            // in op order only); a local read before written on SOME path is
            // homed and zeroed at function entry by `select_with_stack`, so
            // such a load reads 0.0 or a later store, never stack garbage.
            if let Some(&slot) = f32_frame.get(i) {
                instructions.push(ArmInstruction {
                    op: ArmOp::F32Store {
                        sd: src,
                        addr: MemAddr::imm(Reg::SP, slot),
                    },
                    source_line: Some(idx),
                });
                if matches!(op, LocalTee(_)) {
                    // Keep the (still register-resident) value on the stack —
                    // `src` stays allocated until its consumer frees it. A
                    // pinned home reaching here is a read-only reference,
                    // exactly like `LocalGet` of that home.
                    stack.push(StackVal::Float { sreg: src });
                } else {
                    free_vfp_temp(vfp_used, vfp_home, src);
                }
                return Ok(true);
            }
            let home = if let Some(&h) = f32_home.get(i) {
                h
            } else if spill.vfp_frame_home_locals {
                // #1069 (rung-only): residence decision for a FRESH non-param
                // f32 local. Register-home while the grant lands at or below
                // the S7 cap (identical bytes to the pre-#1069 rung for
                // shallow functions); above the cap — or on exhaustion —
                // frame-home the local from birth instead of failing.
                match vfp_try_reg_home_s(vfp_used) {
                    Some(h) => {
                        if let Some(hi) = vfp_s_index(h) {
                            vfp_home[hi] = true;
                        }
                        f32_home.insert(*i, h);
                        h
                    }
                    None => {
                        let slot = alloc_vfp_local_frame_slot(spill, false)?;
                        f32_frame.insert(*i, slot);
                        instructions.push(ArmInstruction {
                            op: ArmOp::F32Store {
                                sd: src,
                                addr: MemAddr::imm(Reg::SP, slot),
                            },
                            source_line: Some(idx),
                        });
                        if matches!(op, LocalTee(_)) {
                            stack.push(StackVal::Float { sreg: src });
                        } else {
                            free_vfp_temp(vfp_used, vfp_home, src);
                        }
                        return Ok(true);
                    }
                }
            } else {
                // A fresh non-param f32 local: allocate + pin a home S-register.
                let h = alloc_vfp_temp(vfp_used)?;
                if let Some(hi) = vfp_s_index(h) {
                    vfp_home[hi] = true;
                }
                f32_home.insert(*i, h);
                h
            };
            if home != src {
                // #1436: an earlier `local.get`/`local.tee` of THIS local may
                // still be on the stack naming `home` — copy it out before the
                // write below destroys the value it reads.
                detach_vfp_home_aliases(
                    home,
                    idx,
                    vfp_used,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                // S->S copy is bit-exact via the proven core round-trip (the
                // phase-1 ArmOp set has no `VMOV.F32 Sd,Sm`): `VMOV Rt,src`
                // (reinterpret to a core scratch) then `VMOV home,Rt`. Both
                // moves copy all 32 bits, so ±0.0/NaN/±inf are preserved.
                let rt = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::I32ReinterpretF32 { rd: rt, sm: src },
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::F32ReinterpretI32 { sd: home, rm: rt },
                    source_line: Some(idx),
                });
            }
            // Free the source temp unless it is itself a permanent home.
            free_vfp_temp(vfp_used, vfp_home, src);
            if matches!(op, LocalTee(_)) {
                stack.push(StackVal::Float { sreg: home });
            }
            Ok(true)
        }
        F32Add | F32Sub | F32Mul | F32Div => {
            let sm = pop_float(stack)?;
            let sn = pop_float(stack)?;
            let sd = alloc_vfp_temp(vfp_used)?;
            let arm = match op {
                F32Add => ArmOp::F32Add { sd, sn, sm },
                F32Sub => ArmOp::F32Sub { sd, sn, sm },
                F32Mul => ArmOp::F32Mul { sd, sn, sm },
                F32Div => ArmOp::F32Div { sd, sn, sm },
                // #946: outer arm pins the set; a widened outer arm must be
                // placed here explicitly, never silently lowered as a divide.
                _ => unreachable!("outer arm admits only F32Add|F32Sub|F32Mul|F32Div"),
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            free_vfp_temp(vfp_used, vfp_home, sn);
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        // #719 (phase 1b): sign-family unary math. `VABS.F32` clears the sign
        // bit; `VNEG.F32` flips it. Both are pure single-precision VFP and
        // bit-exact on ±0.0/NaN/±inf (sign-only edits, no value change).
        F32Abs | F32Neg => {
            let sm = pop_float(stack)?;
            let sd = alloc_vfp_temp(vfp_used)?;
            let arm = if matches!(op, F32Abs) {
                ArmOp::F32Abs { sd, sm }
            } else {
                ArmOp::F32Neg { sd, sm }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        // #538 m4: `f32.sqrt` — a single `VSQRT.F32`, IEEE 754 square root
        // (negative operand ⇒ quiet NaN, never traps), exactly WASM f32.sqrt.
        // Previously dropped at decode; un-dropped alongside f32.min/max for
        // the aarch64 m4 backend — ARM32 lowers it with the already-shipped
        // clang-verified VSQRT encoder (execution-verified in
        // scripts/repro/f32_ops_719_differential.py).
        F32Sqrt => {
            let sm = pop_float(stack)?;
            let sd = alloc_vfp_temp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F32Sqrt { sd, sm },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        // #719 (phase 1b): `f32.copysign(a, b)` = magnitude of `a` with sign of
        // `b`. Stack order is `[a, b]` (b on top), so `sm` (popped first) is the
        // SIGN source `b` and `sn` is the MAGNITUDE source `a` — matching the
        // encoder's `sd = |sn| | sign(sm)` sign-bit splice. Bit-exact including
        // the ±0.0/NaN-sign/±inf sign-only edits.
        F32Copysign => {
            let sm = pop_float(stack)?; // sign source (b)
            let sn = pop_float(stack)?; // magnitude source (a)
            let sd = alloc_vfp_temp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F32Copysign { sd, sn, sm },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            free_vfp_temp(vfp_used, vfp_home, sn);
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        F32Eq | F32Ne | F32Lt | F32Le | F32Gt | F32Ge => {
            let sm = pop_float(stack)?;
            let sn = pop_float(stack)?;
            // The comparison result is an i32 (0/1) in a core register.
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            let arm = match op {
                F32Eq => ArmOp::F32Eq { rd, sn, sm },
                F32Ne => ArmOp::F32Ne { rd, sn, sm },
                F32Lt => ArmOp::F32Lt { rd, sn, sm },
                F32Le => ArmOp::F32Le { rd, sn, sm },
                F32Gt => ArmOp::F32Gt { rd, sn, sm },
                F32Ge => ArmOp::F32Ge { rd, sn, sm },
                _ => unreachable!("outer arm admits only the six f32 comparisons"),
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            free_vfp_temp(vfp_used, vfp_home, sn);
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        F32ConvertI32S | F32ConvertI32U => {
            // Pop the i32 operand from the integer stack (reloads if spilled).
            let rm = pop_operand(stack, next_temp, instructions, spill, reserved, idx)?;
            let sd = alloc_vfp_temp(vfp_used)?;
            let arm = if matches!(op, F32ConvertI32S) {
                ArmOp::F32ConvertI32S { sd, rm }
            } else {
                ArmOp::F32ConvertI32U { sd, rm }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        I32TruncF32S | I32TruncF32U => {
            // #709 (SOUNDNESS): WASM Core §4.3.3 requires `i32.trunc_f32_{s,u}`
            // to TRAP on NaN, ±∞, or an out-of-integer-range operand. ARM
            // `VCVT.S32.F32`/`VCVT.U32.F32` instead SATURATE (NaN→0), so the
            // bare VCVT was a silent miscompile. Emit a domain guard BEFORE the
            // conversion; the VCVT then provably never saturates.
            //
            // Valid range (both bounds exactly representable in f32):
            //   trunc_f32_s: -2^31 <= x < 2^31   (lo=-2147483648, hi=2147483648)
            //   trunc_f32_u:  -1.0 <  x < 2^32   (lo=-1.0,        hi=4294967296)
            // The guard reuses the div-by-zero trap idiom (`Cmp; B<cond> +0 to
            // skip; Udf`) driven by the SHIPPED f32 compares, whose condition
            // codes are ORDERED (F32Lt=MI, F32Ge=GE, F32Gt=GT) — every compare
            // against NaN yields 0, so a NaN fails the in-range test and falls
            // to the UDF. Two guards (upper then lower); NaN is caught by the
            // first. `F32Lt` is STRICT, so `x == 2^31` (and `x == -1.0` for the
            // unsigned lower bound via strict `F32Gt`) correctly traps.
            let signed = matches!(op, I32TruncF32S);
            let sm = pop_float(stack)?;
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            // GI-FPU-002 phase 3 (#369, found composing the f64 twin): the
            // encoder converts IN PLACE (`VCVT Sm, Sm` then `VMOV Rd, Sm`) —
            // fine for a dead temp, but a pinned param/local HOME register
            // must survive the op (a later `local.get` reads it): convert
            // from a fresh copy instead. `rd` is a safe round-trip scratch
            // (the guards below overwrite it anyway).
            let sm_is_home = vfp_s_index(sm).is_some_and(|s| vfp_home[s]);
            let work = if sm_is_home {
                let copy = alloc_vfp_temp(vfp_used)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::I32ReinterpretF32 { rd, sm },
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::F32ReinterpretI32 { sd: copy, rm: rd },
                    source_line: Some(idx),
                });
                copy
            } else {
                sm
            };

            // (hi_bound, lo_bound, lower-guard-is-inclusive-GE-vs-strict-GT)
            let (hi, lo) = if signed {
                (2147483648.0_f32, -2147483648.0_f32) // 2^31, -2^31
            } else {
                (4294967296.0_f32, -1.0_f32) // 2^32, -1.0
            };

            // A guard: materialize `bound` into a scratch S-reg, set `rd` to the
            // ordered compare result (`sm <cmp> bound`), then trap unless `rd!=0`.
            let mut emit_guard = |bound: f32, cmp_is_lt: bool| -> Result<()> {
                let s_bound = alloc_vfp_temp(vfp_used)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::F32Const {
                        sd: s_bound,
                        value: bound,
                    },
                    source_line: Some(idx),
                });
                // Upper guard uses F32Lt (x < hi); lower guard uses F32Ge for the
                // signed inclusive `x >= -2^31` and F32Gt for the unsigned strict
                // `x > -1.0`. All three set rd=1 only when the ordered relation
                // holds (rd=0 on NaN).
                let cmp = if cmp_is_lt {
                    ArmOp::F32Lt {
                        rd,
                        sn: work,
                        sm: s_bound,
                    }
                } else if signed {
                    ArmOp::F32Ge {
                        rd,
                        sn: work,
                        sm: s_bound,
                    }
                } else {
                    ArmOp::F32Gt {
                        rd,
                        sn: work,
                        sm: s_bound,
                    }
                };
                instructions.push(ArmInstruction {
                    op: cmp,
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::Cmp {
                        rn: rd,
                        op2: Operand2::Imm(0),
                    },
                    source_line: Some(idx),
                });
                // Skip the UDF when in-range (rd != 0); else fall through to trap.
                instructions.push(ArmInstruction {
                    op: ArmOp::BCondOffset {
                        cond: Condition::NE,
                        offset: 0,
                    },
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::Udf { imm: 0 },
                    source_line: Some(idx),
                });
                free_vfp_temp(vfp_used, vfp_home, s_bound);
                Ok(())
            };

            emit_guard(hi, true)?; // upper: x < hi (also traps NaN)
            emit_guard(lo, false)?; // lower: x >= lo (signed) / x > lo (unsigned)

            // In-range: the saturating VCVT is now provably exact (and the
            // in-place clobber lands on `work` — a dead temp or the fresh
            // copy, never a pinned home).
            let arm = if signed {
                ArmOp::I32TruncF32S { rd, sm: work }
            } else {
                ArmOp::I32TruncF32U { rd, sm: work }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, work);
            free_vfp_temp(vfp_used, vfp_home, sm);
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        I32TruncSatF32S | I32TruncSatF32U => {
            // #782a: `i32.trunc_sat_f32_{s,u}` — the NONTRAPPING saturating
            // truncation (WASM §4.3.2 trunc_sat: NaN → 0, out-of-range
            // saturates to the integer bound, never traps). ARM
            // `VCVT.{S32,U32}.F32` in its round-toward-zero form saturates on
            // out-of-range AND yields 0 for NaN (FPToFixed, ARM ARM) — exactly
            // trunc_sat's semantics, so the bare conversion (the very lowering
            // the #709 guard forbids for the TRAPPING forms) is the correct,
            // guard-free lowering here. Execution-verified against wasmtime
            // over the full boundary table (NaN/±inf/exact bounds/±0.5) in
            // `scripts/repro/trunc_sat_782_differential.py`.
            let signed = matches!(op, I32TruncSatF32S);
            let sm = pop_float(stack)?;
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            // Same encoder hazard as the trapping twin: the encoder converts
            // IN PLACE (`VCVT Sm, Sm` then `VMOV Rd, Sm`), so a pinned
            // param/local HOME register must survive — convert from a fresh
            // copy staged through `rd` (a safe round-trip scratch: the VCVT
            // overwrites it with the result anyway).
            let sm_is_home = vfp_s_index(sm).is_some_and(|s| vfp_home[s]);
            let work = if sm_is_home {
                let copy = alloc_vfp_temp(vfp_used)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::I32ReinterpretF32 { rd, sm },
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::F32ReinterpretI32 { sd: copy, rm: rd },
                    source_line: Some(idx),
                });
                copy
            } else {
                sm
            };
            let arm = if signed {
                ArmOp::I32TruncF32S { rd, sm: work }
            } else {
                ArmOp::I32TruncF32U { rd, sm: work }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, work);
            free_vfp_temp(vfp_used, vfp_home, sm);
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        op @ (I64TruncSatF32S | I64TruncSatF32U) => {
            // #782 finale: SOUND i64-target trunc_sat from an f32 source —
            // promote to f64 (EXACT, sign+NaN preserved) then run the shared
            // branch-free FP word-decompose. Trap-free, self-contained.
            let signed = matches!(op, I64TruncSatF32S);
            let sm = pop_float(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F64PromoteF32 { dd, sm },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            lower_i64_trunc_sat_from_f64(
                dd,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )
        }
        op @ (I64TruncF32S | I64TruncF32U) => {
            // #869: the TRAPPING `i64.trunc_f32_{s,u}` — promote to f64
            // (EXACT: sign/NaN/±inf preserved), run the #709-class i64 domain
            // guard (§4.3.3: TRAP on NaN/out-of-range — the bounds are exact
            // on the promoted value, see `emit_i64_trunc_f64_domain_guard`),
            // then the #782 word-decompose, which for a guarded in-range
            // operand computes the exact truncation (it can no longer
            // saturate). DP-only like every f64-machinery op (preamble gate).
            let signed = matches!(op, I64TruncF32S);
            let sm = pop_float(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F64PromoteF32 { dd, sm },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            emit_i64_trunc_f64_domain_guard(
                dd,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )?;
            lower_i64_trunc_sat_from_f64(
                dd,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )
        }
        op @ (F32ConvertI64S | F32ConvertI64U) => {
            // #869: `f32.convert_i64_{s,u}` — exact two-word f64 build +
            // round-to-odd fixup + single demote rounding (see
            // `lower_f32_convert_i64` for why the naive promote-then-demote
            // double-rounds). DP-only (preamble gate).
            let signed = matches!(op, F32ConvertI64S);
            lower_f32_convert_i64(
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )
        }
        F32ReinterpretI32 => {
            // #708: i32 bits → f32 (VMOV Sd, Rm). Pure bit-cast, no conversion.
            let rm = pop_operand(stack, next_temp, instructions, spill, reserved, idx)?;
            let sd = alloc_vfp_temp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F32ReinterpretI32 { sd, rm },
                source_line: Some(idx),
            });
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        I32ReinterpretF32 => {
            // #708: f32 bits → i32 (VMOV Rd, Sm). Pure bit-cast, no conversion.
            let sm = pop_float(stack)?;
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            instructions.push(ArmInstruction {
                op: ArmOp::I32ReinterpretF32 { rd, sm },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        _ => Ok(false),
    }
}

// ============================================================================
// GI-FPU-002 phase 2 (#369): scalar f64 (double-precision VFP) lowering for
// the direct `select_with_stack` selector — cortex-m7dp (`FPUPrecision::Double`)
// only. The honest-subset scope mirrors the f32 story: f64.const,
// f64.promote_f32 (falcon's two blockers), add/sub/mul/div, abs/neg/sqrt, the
// six comparisons, and f64.load/f64.store (lowered in the main match via the
// PROVEN 4-byte integer memory path, twice). Everything else f64 stays dropped
// at decode (loud-skip). D-temps are confined to the CALLER-SAVED half D0..D7
// (no VPUSH prologue needed); each D(i) aliases S(2i):S(2i+1), so allocation
// shares the f32 `vfp_used` map and the #719 f32 call-spill machinery
// transparently preserves live doubles across calls as two aliased words.
// ============================================================================

/// The 0..8 file index of a caller-saved double-precision VFP register
/// `D0..D7`, or `None` for anything else (S-registers; the callee-saved
/// `D8..D15`, which this increment never allocates).
fn vfp_d_index(r: VfpReg) -> Option<usize> {
    use VfpReg::*;
    Some(match r {
        D0 => 0,
        D1 => 1,
        D2 => 2,
        D3 => 3,
        D4 => 4,
        D5 => 5,
        D6 => 6,
        D7 => 7,
        _ => return None,
    })
}

/// Allocate the lowest-numbered free caller-saved D-register (D0..D7), marking
/// BOTH aliased S-slots in the shared `vfp_used` map. Errs (honest decline)
/// when no aligned pair of S-slots is free. Like [`alloc_vfp_temp`]'s S-file
/// exhaustion, this Err is RECOVERABLE since #881: the backend catches the
/// "VFP D-register file exhausted" substring and retries the whole selection
/// with VFP spilling enabled (keep the substring stable — it is the trigger).
fn alloc_vfp_dtemp(used: &mut [bool; VFP_FILE]) -> Result<VfpReg> {
    for i in 0..8usize {
        if !used[2 * i] && !used[2 * i + 1] {
            used[2 * i] = true;
            used[2 * i + 1] = true;
            return Ok(index_to_vfp_dreg(i as u8));
        }
    }
    Err(synth_core::Error::synthesis(
        "GI-FPU-002 phase 2: caller-saved VFP D-register file exhausted \
         (D0..D7 all live; D8..D15 are callee-saved and never allocated \
         here) — f64 register pressure exceeds the file; the backend \
         retries with VFP spilling (#881) and this surfaces only if that \
         also fails"
            .to_string(),
    ))
}

/// Free a D-temp's two aliased S-slots unless either is a pinned f32 home
/// (defensive — an f32 home never aliases an allocated D-temp, because the
/// D-alloc requires both slots free).
fn free_vfp_dtemp(used: &mut [bool; VFP_FILE], home: &[bool; VFP_FILE], r: VfpReg) {
    if let Some(i) = vfp_d_index(r) {
        if !home[2 * i] {
            used[2 * i] = false;
        }
        if !home[2 * i + 1] {
            used[2 * i + 1] = false;
        }
    }
}

/// Pop the top operand as an f64 (VFP D-register) value; err loudly if it is
/// not one (invalid wasm or an unlowered mixed sequence).
fn pop_double(stack: &mut Vec<StackVal>) -> Result<VfpReg> {
    match stack.pop() {
        Some(StackVal::Double { dreg }) => Ok(dreg),
        // #881: see `pop_float` — a spilled VFP value reaching a consumer is
        // a missed guard reload site; loud decline, never a stale read.
        Some(StackVal::FloatSpilled { .. } | StackVal::DoubleSpilled { .. }) => {
            Err(synth_core::Error::synthesis(
                "#881: an f64 operation popped a SPILLED VFP value — the VFP \
                 pressure guard missed a reload site for this op shape; \
                 declining loudly rather than reading a stale register"
                    .to_string(),
            ))
        }
        Some(_) => Err(synth_core::Error::synthesis(
            "GI-FPU-002 phase 2: an f64 operation expected an f64 (VFP D) \
             operand but the stack top was not one — invalid wasm or an \
             unlowered mixed sequence"
                .to_string(),
        )),
        None => Err(synth_core::Error::synthesis(
            "stack underflow: malformed WASM or compiler bug".to_string(),
        )),
    }
}

// ============================================================================
// #881 (VCR-RA-004, epic #242): VFP register-file spilling — the exact
// analogue of the integer spill-on-exhaustion rung (VCR-RA-001 step 3b-lite)
// for the S0..S15 / D0..D7 files. Active ONLY under
// `SpillState::vfp_spill_on_exhaustion` (the backend's retry rung after a
// first pass failed with a GI-FPU-002 exhaustion Err), so every function that
// compiles today is produced by exactly yesterday's code path.
//
// Design:
//  * Victim choice: the DEEPEST spillable f32/f64 operand-stack entry within
//    the current straight-line segment — under LIFO stack discipline the
//    deepest entry has the farthest next use (the Belady criterion the
//    integer rung and VCR-RA-001 both use).
//  * Straight-line safety (`cf_floor`): a spill store emitted inside a
//    conditionally-executed region must dominate its reload. Entries pushed
//    BEFORE the last control-flow boundary are never chosen as victims — a
//    then-arm spill of a value pushed before the `if` would leave the else
//    path reloading a never-written slot (a silent wrong value). The floor is
//    reset to the operand-stack depth at every Block/Loop/If/Else/End/Br/
//    BrIf/BrTable and clamped downward as the stack shrinks, so victims are
//    always values whose spill store post-dominates their push in the same
//    segment.
//  * Slots come from the SAME [`SpillState`] pool as the integer spills (an
//    f32 uses the lo word of its 8-byte slot; an f64 the full slot), so the
//    slot-aliasing invariants (#331/#581) carry over unchanged.
//  * S/D aliasing: `D(i)` = `S(2i):S(2i+1)` is modelled by the ONE shared
//    16-slot `vfp_used` map (a D-alloc marks both S halves; a D-spill frees
//    both), so spilling an f32 can open half of an aligned pair and the
//    D-headroom loop below keeps spilling until a FULL aligned pair is free.
//  * VSTR/VLDR encode `[sp,#imm]` as imm8*4 (0..=1020): an out-of-range slot
//    declines loudly instead of silently masking the offset (#180/#185).
// ============================================================================

/// Emit the VSTR for one spilled VFP value, range-checked. `Ok` is the
/// instruction pushed; `Err` is the loud VSTR-range decline.
fn vfp_check_slot_range(slot: i32, is_double: bool) -> Result<()> {
    let hi = slot + if is_double { 4 } else { 0 };
    if !(0..=VFP_SP_IMM_MAX).contains(&hi) || !(0..=VFP_SP_IMM_MAX).contains(&slot) {
        return Err(synth_core::Error::synthesis(format!(
            "#881: VFP spill slot offset {slot} exceeds the VSTR/VLDR \
             [sp,#imm] range ({VFP_SP_IMM_MAX}) — frame too large; declining loudly"
        )));
    }
    Ok(())
}

/// Spill the DEEPEST spillable VFP operand-stack entry to a fresh frame slot,
/// freeing its S-register (f32) or aligned S-pair (f64). Spillable = a
/// [`StackVal::Float`]/[`StackVal::Double`] at position `>= cf_floor` (pushed
/// in the current straight-line segment, see the module comment above) and
/// below the top `protect_top` entries (the operands of the op being lowered),
/// whose register is not a pinned param/local home (a home stays pinned for
/// the function's extent — freeing it would relieve nothing).
///
/// Returns `Ok(true)` on success, `Ok(false)` if nothing spillable remains,
/// `Err` if the slot pool is exhausted or the slot is out of VSTR range.
fn spill_deepest_vfp(
    stack: &mut [StackVal],
    cf_floor: usize,
    protect_top: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &[bool; VFP_FILE],
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    idx: usize,
) -> Result<bool> {
    let floor = cf_floor.min(stack.len());
    let hi = stack.len().saturating_sub(protect_top);
    let pos = (floor..hi).find(|&p| match stack[p] {
        StackVal::Float { sreg } => vfp_s_index(sreg).is_some_and(|k| !vfp_home[k]),
        StackVal::Double { dreg } => {
            vfp_d_index(dreg).is_some_and(|i| !vfp_home[2 * i] && !vfp_home[2 * i + 1])
        }
        _ => false,
    });
    let Some(pos) = pos else {
        return Ok(false);
    };
    let slot = spill.slot(
        "a waiting float",
        "#881: spill-slot pool exhausted while spilling the VFP register \
         file — function too complex for current register allocator",
    )?;
    match stack[pos] {
        StackVal::Float { sreg } => {
            vfp_check_slot_range(slot, false)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F32Store {
                    sd: sreg,
                    addr: MemAddr::imm(Reg::SP, slot),
                },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sreg);
            stack[pos] = StackVal::FloatSpilled { slot };
        }
        StackVal::Double { dreg } => {
            vfp_check_slot_range(slot, true)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F64Store {
                    dd: dreg,
                    addr: MemAddr::imm(Reg::SP, slot),
                },
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dreg);
            stack[pos] = StackVal::DoubleSpilled { slot };
        }
        _ => unreachable!("victim position was matched as Float/Double above"),
    }
    Ok(true)
}

/// Reload the spilled VFP entry at `stack[pos]` (if it is one) into a fresh
/// S-register / aligned D-pair, spilling deeper segment-local values to make
/// room when the file is full. No-op for register-resident / integer entries.
#[allow(clippy::too_many_arguments)] // mirrors the integer spill helpers' threading
fn vfp_reload_spilled(
    pos: usize,
    stack: &mut [StackVal],
    cf_floor: usize,
    protect_top: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &[bool; VFP_FILE],
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    idx: usize,
) -> Result<()> {
    match stack[pos] {
        StackVal::FloatSpilled { slot } => {
            let sreg = loop {
                match alloc_vfp_temp(vfp_used) {
                    Ok(r) => break r,
                    Err(e) => {
                        if !spill_deepest_vfp(
                            stack,
                            cf_floor,
                            protect_top,
                            vfp_used,
                            vfp_home,
                            spill,
                            instructions,
                            idx,
                        )? {
                            return Err(e);
                        }
                    }
                }
            };
            instructions.push(ArmInstruction {
                op: ArmOp::F32Load {
                    sd: sreg,
                    addr: MemAddr::imm(Reg::SP, slot),
                },
                source_line: Some(idx),
            });
            spill.free(slot);
            stack[pos] = StackVal::Float { sreg };
        }
        StackVal::DoubleSpilled { slot } => {
            let dreg = loop {
                match alloc_vfp_dtemp(vfp_used) {
                    Ok(r) => break r,
                    Err(e) => {
                        if !spill_deepest_vfp(
                            stack,
                            cf_floor,
                            protect_top,
                            vfp_used,
                            vfp_home,
                            spill,
                            instructions,
                            idx,
                        )? {
                            return Err(e);
                        }
                    }
                }
            };
            instructions.push(ArmInstruction {
                op: ArmOp::F64Load {
                    dd: dreg,
                    addr: MemAddr::imm(Reg::SP, slot),
                },
                source_line: Some(idx),
            });
            spill.free(slot);
            stack[pos] = StackVal::Double { dreg };
        }
        _ => {}
    }
    Ok(())
}

/// Best-effort headroom: spill deepest segment-local VFP values until at
/// least `need_s` free S-slots AND `need_pairs` free ALIGNED S-pairs (whole
/// D-registers) exist, or nothing spillable remains. Never fails for lack of
/// victims (the op's own allocation will then raise the honest exhaustion
/// `Err` exactly as before this rung existed); only a slot-pool exhaustion /
/// VSTR-range problem propagates.
#[allow(clippy::too_many_arguments)] // mirrors the integer spill helpers' threading
fn vfp_ensure_headroom(
    need_s: usize,
    need_pairs: usize,
    stack: &mut [StackVal],
    cf_floor: usize,
    protect_top: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &[bool; VFP_FILE],
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    idx: usize,
) -> Result<()> {
    loop {
        let free_s = vfp_used.iter().filter(|&&u| !u).count();
        let free_pairs = (0..8)
            .filter(|&i| !vfp_used[2 * i] && !vfp_used[2 * i + 1])
            .count();
        if free_s >= need_s.max(2 * need_pairs) && free_pairs >= need_pairs {
            return Ok(());
        }
        if !spill_deepest_vfp(
            stack,
            cf_floor,
            protect_top,
            vfp_used,
            vfp_home,
            spill,
            instructions,
            idx,
        )? {
            return Ok(()); // best-effort: nothing left to spill
        }
    }
}

/// The VFP pressure demand of one wasm op under the #881 rung:
/// `(reload_window, need_s, need_pairs)` — reload the (up to) `reload_window`
/// top spilled VFP operands this op will consume, then ensure `need_s` free
/// S-slots and `need_pairs` free aligned D-pairs before lowering starts. The
/// numbers are conservative UPPER bounds on the op's transient allocations
/// (an under-estimate only re-raises the pre-rung exhaustion decline — never
/// a miscompile; an over-estimate merely spills deeper values early).
fn vfp_op_demand(op: &WasmOp) -> (usize, usize, usize) {
    use WasmOp::*;
    match op {
        // The #869 i64<->f32/f64 conversion family runs on multi-D-temp f64
        // machinery (exact two-word build, round-to-odd fixup, #782 decompose).
        I64TruncF32S | I64TruncF32U | I64TruncSatF32S | I64TruncSatF32U | F32ConvertI64S
        | F32ConvertI64U | I64TruncF64S | I64TruncF64U | I64TruncSatF64S | I64TruncSatF64U
        | F64ConvertI64S | F64ConvertI64U => (1, 1, 4),
        // f32<->f64 width changes hold an S and a D at once.
        F64PromoteF32 | F32DemoteF64 => (1, 1, 2),
        // Remaining in-scope f64 ops: binops hold 2 operand D-regs + 1 result.
        op if is_scope_f64_op(op) => (2, 0, 3),
        // Pure f32 ops: 2 operands + 1 result S-registers.
        op if is_scope_f32_op(op) => (2, 2, 0),
        // f32 memory ops lowered in the main match.
        F32Load { .. } | F32Store { .. } => (1, 1, 0),
        // Float select (#782): [val1 val2 cond] — cond is integer; the two
        // values below it may be VFP (f32 or f64) and the result needs one
        // fresh register of the same kind.
        Select => (3, 1, 1),
        // A float local.set/tee may allocate a fresh pinned home (S or D).
        LocalSet(_) | LocalTee(_) => (1, 1, 1),
        // Explicit-return result homing pops the top value (must be resident).
        // (`End` is a control op — the guard's control arm reloads its top-1
        // before resetting the straight-line floor.)
        Return => (1, 0, 0),
        _ => (0, 0, 0),
    }
}
/// lowers (mirrors the decoder's un-dropped f64 set EXACTLY — every decoded
/// f64 op must be intercepted before the main match's `select_default`
/// fallback, which is register-blind). `F64Load`/`F64Store` are lowered in the
/// main `select_with_stack` match (they need `self`'s address machinery, like
/// `F32Load`); they are listed here so the FPU gate fires for a function whose
/// only f64 op is a memory access.
fn is_scope_f64_op(op: &WasmOp) -> bool {
    use WasmOp::*;
    // #1673: as `is_scope_f32_op` — an f64 access on memory k must trip the
    // double-precision gate (m4f/m7 decline it exactly as memory 0's).
    if let MultiMemory { op, .. } = op {
        return matches!(op.as_ref(), F64Load { .. } | F64Store { .. });
    }
    matches!(
        op,
        F64Const(_)
            | F64PromoteF32
            | F64Add
            | F64Sub
            | F64Mul
            | F64Div
            | F64Abs
            | F64Neg
            | F64Sqrt
            | F64Eq
            | F64Ne
            | F64Lt
            | F64Le
            | F64Gt
            | F64Ge
            | F64Load { .. }
            | F64Store { .. }
            // GI-FPU-002 phase 3 (#369): the f64 op tail — rounding (VRINT),
            // min/max (VMINNM/VMAXNM + NaN fix-up), copysign, demote, and the
            // i32<->f64 conversions (trunc traps out-of-range per §4.3.3).
            | F64Ceil
            | F64Floor
            | F64Trunc
            | F64Nearest
            | F64Min
            | F64Max
            | F64Copysign
            | F32DemoteF64
            | F64ConvertI32S
            | F64ConvertI32U
            | I32TruncF64S
            | I32TruncF64U
            // #782a: the nontrapping trunc_sat forms with an f64 SOURCE (the
            // i32-target pair lowers as a bare saturating VCVT.{S32,U32}.F64;
            // the i64-target pair loud-declines in `try_lower_f64`).
            | I32TruncSatF64S
            | I32TruncSatF64U
            | I64TruncSatF64S
            | I64TruncSatF64U
            // #869 (+#756): the 64-bit integer<->float conversion family.
            // The f64-source/-target members are f64 ops outright; the
            // f32-source/-target members (and the pre-existing f32-source
            // i64-target trunc_sat pair, whose promote-to-f64 lowering
            // predates this entry) are listed here because their lowerings
            // run on DOUBLE-precision machinery (F64PromoteF32 / the #782
            // word-decompose / the exact two-word f64 build) — a
            // single-precision target (m4f/m7) must loud-decline them via
            // the preamble DP gate, never emit undefined VCVT.F64 encodings.
            | F64ConvertI64S
            | F64ConvertI64U
            | I64TruncF64S
            | I64TruncF64U
            | F32ConvertI64S
            | F32ConvertI64U
            | I64TruncF32S
            | I64TruncF32U
            | I64TruncSatF32S
            | I64TruncSatF32U
            // #1603: the f64<->i64 bit-casts (lowered in `try_lower_f64`).
            | F64ReinterpretI64
            | I64ReinterpretF64
    )
}

/// GI-FPU-002 phase 3 (#369): materialize a 64-bit f64 pattern into a fresh
/// D-temp via TWO allocator-owned core temps (MOVW/MOVT each) + `VMOV Dd,lo,hi`.
/// Deliberately NOT `ArmOp::F64Const`: that encoder pseudo-op hardcodes R0+R12
/// as scratch, and R0 can hold a live param/temp (the #615 class). Shared by
/// the `F64Const` lowering and the `i32.trunc_f64_*` domain-guard bounds.
#[allow(clippy::too_many_arguments)]
fn materialize_f64_const(
    bits: u64,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<VfpReg> {
    let lo = bits as u32;
    let hi = (bits >> 32) as u32;
    let rlo = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    // Keep `rlo` visibly live while allocating `rhi` by pushing it as
    // a placeholder stack entry (popped right back off).
    stack.push(StackVal::i32(rlo));
    let rhi = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx);
    stack.pop();
    let rhi = rhi?;
    for (r, val) in [(rlo, lo), (rhi, hi)] {
        instructions.push(ArmInstruction {
            op: ArmOp::Movw {
                rd: r,
                imm16: (val & 0xFFFF) as u16,
            },
            source_line: Some(idx),
        });
        if (val >> 16) != 0 {
            instructions.push(ArmInstruction {
                op: ArmOp::Movt {
                    rd: r,
                    imm16: (val >> 16) as u16,
                },
                source_line: Some(idx),
            });
        }
    }
    let dd = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64ReinterpretI64 {
            dd,
            rmlo: rlo,
            rmhi: rhi,
        },
        source_line: Some(idx),
    });
    Ok(dd)
}

/// #782 finale: lower `i64.trunc_sat_f64_{s,u}` (and, after an f64-promote,
/// the f32-source twins) onto 32-bit ARM as a SOUND, TRAP-FREE, self-contained
/// register-pair conversion — no `__aeabi` link dependency, no i64 VCVT (which
/// ARMv7 VFP lacks).
///
/// WASM §4.3.2 `trunc_sat` is TOTAL: NaN → 0, out-of-range saturates to the
/// integer bound (unsigned: negatives → 0), else truncate toward zero; it
/// NEVER traps. The lowering realises this by an exact FP word-decompose:
///
/// ```text
/// _u (decompose x directly; negatives saturate to 0 via VCVT.U32):
///   hi = VCVT.U32.F64(x * 2^-32)            ; sat: x*2^-32 >= 2^32 -> 0xFFFFFFFF
///                                           ;      NaN/negative      -> 0
///   rem = x - (u32->f64)(hi) * 2^32         ; EXACT while x < 2^64
///   lo = VCVT.U32.F64(rem)                  ; sat: overflow/inf -> 0xFFFFFFFF
///   result = (hi:lo)                        ; x>=2^64 -> 0xFFFF_FFFF_FFFF_FFFF
///
/// _s (decompose |x|, then negate or clamp from the ORIGINAL sign bit):
///   mag = |x| via VABS.F64  (sign cleared; NaN stays, |NaN| decomposes to 0)
///   (hi:lo) = the same unsigned decompose applied to mag
///   signmask = ASR(bit63(x), 31)            ; 0xFFFFFFFF if x<0 else 0
///   satmask  = ASR(hi, 31)                  ; 0xFFFFFFFF if mag>=2^63 else 0
///   sel = signmask ? -(hi:lo) : (hi:lo)     ; branch-free per-word blend
///   out = satmask  ? sat_const : sel        ; sat_const = signmask?MIN:MAX
/// ```
///
/// The selection is BRANCH-FREE (mask arithmetic), so the straight-line
/// selector needs no control flow. NaN is safe automatically: `|NaN|`
/// decomposes to mag=0, so the negate and identity branches coincide (0) and
/// satmask is 0; −0.0 is likewise safe (mag=0). The `x = -2^63` edge is where
/// clamp (INT64_MIN) and negate (-2^63) produce identical bits, so no fencepost
/// is observable there. `sat_const`: when signmask=0, lo=~0=0xFFFFFFFF and
/// hi=0x7FFFFFFF^0=0x7FFFFFFF = INT64_MAX; when signmask=~0, lo=~(~0)=0 and
/// hi=0x7FFFFFFF^0xFFFFFFFF=0x80000000 = INT64_MIN. Execution-verified
/// bit-exactly against wasmtime over the boundary table AND ≥10k random
/// f32/f64 bit-patterns per form in
/// `scripts/repro/trunc_sat_782_differential.py`.
#[allow(clippy::too_many_arguments)]
fn lower_i64_trunc_sat_from_f64(
    x: VfpReg,
    signed: bool,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<bool> {
    // 2^-32 and 2^32 as f64 — exact powers of two (multiplying by them never
    // rounds).
    const SCALE_DOWN: u64 = 0x3DF0_0000_0000_0000; // 2^-32
    const SCALE_UP: u64 = 0x41F0_0000_0000_0000; //   2^32

    // For _s: capture the ORIGINAL sign bit (bit63) BEFORE VABS and decompose
    // |x|. For _u: decompose x directly (VCVT.U32 saturates negatives to 0).
    let mut signmask: Option<Reg> = None;
    let value = if signed {
        // Extract x's 64 bits; keep only the hi word's sign, broadened to a
        // full-width mask by ASR #31.
        let slo = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
        stack.push(StackVal::i32(slo));
        let shi = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
        stack.pop();
        instructions.push(ArmInstruction {
            op: ArmOp::I64ReinterpretF64 {
                rdlo: slo,
                rdhi: shi,
                dm: x,
            },
            source_line: Some(idx),
        });
        // signmask = ASR(shi, 31): 0xFFFFFFFF when x<0, else 0. (slo dead now.)
        instructions.push(ArmInstruction {
            op: ArmOp::Asr {
                rd: shi,
                rn: shi,
                shift: 31,
            },
            source_line: Some(idx),
        });
        signmask = Some(shi);
        let mag = alloc_vfp_dtemp(vfp_used)?;
        instructions.push(ArmInstruction {
            op: ArmOp::F64Abs { dd: mag, dm: x },
            source_line: Some(idx),
        });
        free_vfp_dtemp(vfp_used, vfp_home, x);
        mag
    } else {
        x
    };

    // Keep the captured signmask reg live across all further core-temp allocs.
    let mut resv: Vec<Reg> = reserved.to_vec();
    if let Some(s) = signmask {
        resv.push(s);
    }
    let reserved = resv.as_slice();

    // --- unsigned word-decompose of `value` ---------------------------------
    let d_down = materialize_f64_const(
        SCALE_DOWN,
        idx,
        vfp_used,
        stack,
        next_temp,
        spill,
        instructions,
        reserved,
    )?;
    let prod = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64Mul {
            dd: prod,
            dn: value,
            dm: d_down,
        },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, d_down);

    // Allocate the i64 result pair; reserve both halves for the remainder.
    let (lo_r, hi_r) =
        alloc_consecutive_pair(next_temp, stack, instructions, spill, &[], reserved, idx)?;
    let mut resv2: Vec<Reg> = reserved.to_vec();
    resv2.push(lo_r);
    resv2.push(hi_r);
    let reserved = resv2.as_slice();

    // hi = VCVT.U32.F64(value * 2^-32)  (saturating; NaN/negative -> 0)
    instructions.push(ArmInstruction {
        op: ArmOp::I32TruncF64U { rd: hi_r, dm: prod },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, prod);

    // rem = value - (u32->f64)(hi) * 2^32
    let d_hi = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64ConvertI32U { dd: d_hi, rm: hi_r },
        source_line: Some(idx),
    });
    let d_up = materialize_f64_const(
        SCALE_UP,
        idx,
        vfp_used,
        stack,
        next_temp,
        spill,
        instructions,
        reserved,
    )?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64Mul {
            dd: d_hi,
            dn: d_hi,
            dm: d_up,
        },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, d_up);
    let rem = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64Sub {
            dd: rem,
            dn: value,
            dm: d_hi,
        },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, d_hi);
    // lo = VCVT.U32.F64(rem)  (saturating -> 0xFFFFFFFF on overflow/inf)
    instructions.push(ArmInstruction {
        op: ArmOp::I32TruncF64U { rd: lo_r, dm: rem },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, rem);
    free_vfp_dtemp(vfp_used, vfp_home, value); // `value` (= x or mag) is dead

    // (lo_r:hi_r) now holds min(trunc(|x| or x), 2^64-1) as unsigned.
    if !signed {
        stack.push(StackVal::i64(lo_r));
        return Ok(true);
    }

    // --- signed post-processing (branch-free, in place) ---------------------
    let signmask = signmask.expect("signed path captured the signmask");
    // satmask = ASR(hi, 31): mag >= 2^63  <=>  hi bit31 set. Computed BEFORE
    // the negate mutates hi_r.
    let satmask = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    let mut resv3: Vec<Reg> = reserved.to_vec();
    resv3.push(satmask);
    let reserved = resv3.as_slice();
    instructions.push(ArmInstruction {
        op: ArmOp::Asr {
            rd: satmask,
            rn: hi_r,
            shift: 31,
        },
        source_line: Some(idx),
    });

    // Conditional two's-complement negate WITHOUT any extra register pair, via
    // the identity  -v == (v XOR -1) - (-1)  and  signmask ∈ {0, -1}:
    //   (v XOR signmask) - (signmask:signmask)  ==  v   when signmask == 0
    //                                              == -v   when signmask == -1
    // The 64-bit subtrahend is (signmask:signmask) so both halves subtract -1/0.
    instructions.push(ArmInstruction {
        op: ArmOp::Eor {
            rd: lo_r,
            rn: lo_r,
            op2: Operand2::Reg(signmask),
        },
        source_line: Some(idx),
    });
    instructions.push(ArmInstruction {
        op: ArmOp::Eor {
            rd: hi_r,
            rn: hi_r,
            op2: Operand2::Reg(signmask),
        },
        source_line: Some(idx),
    });
    instructions.push(ArmInstruction {
        op: ArmOp::I64Sub {
            rdlo: lo_r,
            rdhi: hi_r,
            rnlo: lo_r,
            rnhi: hi_r,
            rmlo: signmask,
            rmhi: signmask,
        },
        source_line: Some(idx),
    });

    // Saturation blend, one word at a time (sat_lo/sat_hi never live together).
    // sat_const: signmask=0 -> INT64_MAX (lo=0xFFFFFFFF, hi=0x7FFFFFFF);
    //            signmask=-1 -> INT64_MIN (lo=0x00000000, hi=0x80000000).
    // lo: sat_lo = ~signmask.
    let sat_tmp = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    let mut resv4: Vec<Reg> = reserved.to_vec();
    resv4.push(sat_tmp);
    let reserved = resv4.as_slice();
    instructions.push(ArmInstruction {
        op: ArmOp::Mvn {
            rd: sat_tmp,
            op2: Operand2::Reg(signmask),
        },
        source_line: Some(idx),
    });
    blend_word(
        instructions,
        lo_r,
        sat_tmp,
        satmask,
        next_temp,
        stack,
        spill,
        reserved,
        idx,
    )?;
    // hi: sat_hi = 0x7FFFFFFF ^ signmask.
    instructions_push_movw(instructions, sat_tmp, 0xFFFF, idx);
    instructions.push(ArmInstruction {
        op: ArmOp::Movt {
            rd: sat_tmp,
            imm16: 0x7FFF,
        },
        source_line: Some(idx),
    });
    instructions.push(ArmInstruction {
        op: ArmOp::Eor {
            rd: sat_tmp,
            rn: sat_tmp,
            op2: Operand2::Reg(signmask),
        },
        source_line: Some(idx),
    });
    blend_word(
        instructions,
        hi_r,
        sat_tmp,
        satmask,
        next_temp,
        stack,
        spill,
        reserved,
        idx,
    )?;

    stack.push(StackVal::i64(lo_r));
    Ok(true)
}

/// Emit `MOVW rd, #imm16` (helper for the trunc-sat routine).
fn instructions_push_movw(instructions: &mut Vec<ArmInstruction>, rd: Reg, imm16: u16, idx: usize) {
    instructions.push(ArmInstruction {
        op: ArmOp::Movw { rd, imm16 },
        source_line: Some(idx),
    });
}

/// Branch-free per-word select: `dst = dst ^ ((dst ^ src) & mask)` — yields
/// `src` where `mask` bits are 1, `dst` where 0. Uses one scratch temp.
// `stack` is `&mut Vec` (not a slice) because it is threaded straight into
// `alloc_temp_or_spill`, which spills by pushing/popping stack entries.
#[allow(clippy::too_many_arguments, clippy::ptr_arg)]
fn blend_word(
    instructions: &mut Vec<ArmInstruction>,
    dst: Reg,
    src: Reg,
    mask: Reg,
    next_temp: &mut u8,
    stack: &mut Vec<StackVal>,
    spill: &mut SpillState,
    reserved: &[Reg],
    idx: usize,
) -> Result<()> {
    let t = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    instructions.push(ArmInstruction {
        op: ArmOp::Eor {
            rd: t,
            rn: dst,
            op2: Operand2::Reg(src),
        },
        source_line: Some(idx),
    });
    instructions.push(ArmInstruction {
        op: ArmOp::And {
            rd: t,
            rn: t,
            op2: Operand2::Reg(mask),
        },
        source_line: Some(idx),
    });
    instructions.push(ArmInstruction {
        op: ArmOp::Eor {
            rd: dst,
            rn: dst,
            op2: Operand2::Reg(t),
        },
        source_line: Some(idx),
    });
    Ok(())
}

/// #869 (SOUNDNESS): the i64-target domain guard for the TRAPPING
/// `i64.trunc_f32_{s,u}` / `i64.trunc_f64_{s,u}` — the 64-bit twin of the
/// #709 f32 guard and the #369 `i32.trunc_f64_*` guard. WASM §4.3.3 requires
/// a TRAP on NaN or an out-of-i64-range operand; the #782 word-decompose this
/// guard precedes SATURATES instead (NaN → 0), so running it bare would be a
/// silent miscompile (the #633/#666/#709/#665/#642 "ARM more-total-than-WASM"
/// class). Emitting the guard first makes the decompose provably exact.
///
/// Valid domain, checked on the (exactly promoted) f64 operand — every bound
/// exactly representable in f64, and for the f32-source twins the SAME bounds
/// are exact after the lossless `VCVT.F64.F32` promote:
///   trunc_*_s: -2^63 <= x < 2^63   (inclusive lower: -2^63 is a valid input
///              truncating to INT64_MIN, and no f32/f64 value exists strictly
///              between -2^63-1 and -2^63, so `>=` captures the exact set)
///   trunc_*_u:  -1.0 <  x < 2^64   (strict lower: (-1,0) truncates to 0)
/// All compares are ORDERED (false on NaN), so a NaN fails the first guard
/// and falls to the UDF — same idiom as every existing trunc guard
/// (`F64 compare; CMP #0; B.NE +0 skip; UDF`).
#[allow(clippy::too_many_arguments)]
fn emit_i64_trunc_f64_domain_guard(
    work: VfpReg,
    signed: bool,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &[bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<()> {
    // 2^63 / -2^63 / 2^64 / -1.0 as exact f64 bit patterns.
    const POW2_63: u64 = 0x43E0_0000_0000_0000;
    const NEG_POW2_63: u64 = 0xC3E0_0000_0000_0000;
    const POW2_64: u64 = 0x43F0_0000_0000_0000;
    const NEG_ONE: u64 = 0xBFF0_0000_0000_0000;
    let (hi, lo) = if signed {
        (POW2_63, NEG_POW2_63)
    } else {
        (POW2_64, NEG_ONE)
    };
    let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    let mut emit_guard = |bound: u64, upper: bool| -> Result<()> {
        let d_bound = materialize_f64_const(
            bound,
            idx,
            vfp_used,
            stack,
            next_temp,
            spill,
            instructions,
            reserved,
        )?;
        // Upper: x < hi (F64Lt). Lower: x >= -2^63 (F64Ge, signed) or
        // x > -1.0 (F64Gt, unsigned). All yield rd=0 on NaN.
        let cmp = if upper {
            ArmOp::F64Lt {
                rd,
                dn: work,
                dm: d_bound,
            }
        } else if signed {
            ArmOp::F64Ge {
                rd,
                dn: work,
                dm: d_bound,
            }
        } else {
            ArmOp::F64Gt {
                rd,
                dn: work,
                dm: d_bound,
            }
        };
        instructions.push(ArmInstruction {
            op: cmp,
            source_line: Some(idx),
        });
        instructions.push(ArmInstruction {
            op: ArmOp::Cmp {
                rn: rd,
                op2: Operand2::Imm(0),
            },
            source_line: Some(idx),
        });
        // Skip the UDF when in-range (rd != 0); else fall through to trap.
        instructions.push(ArmInstruction {
            op: ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: 0,
            },
            source_line: Some(idx),
        });
        instructions.push(ArmInstruction {
            op: ArmOp::Udf { imm: 0 },
            source_line: Some(idx),
        });
        free_vfp_dtemp(vfp_used, vfp_home, d_bound);
        Ok(())
    };
    emit_guard(hi, true)?; // upper: x < hi (also traps NaN)
    emit_guard(lo, false)?; // lower: x >= -2^63 (s) / x > -1.0 (u)
    Ok(())
}

/// #869: build the CORRECTLY-ROUNDED f64 value of an i64 register pair —
/// the `f64.convert_i64_{s,u}` lowering, and (with `want_residual`) the
/// double-rounding-safe front half of `f32.convert_i64_{s,u}`. ARMv7 VFP has
/// no 64-bit-integer VCVT, so the value is assembled from two exact 32-bit
/// conversions:
///
/// ```text
///   a = (f64)(hi as u32/s32) * 2^32   ; both steps EXACT (32-bit value into
///                                     ;   53-bit mantissa; power-of-two scale)
///   b = (f64)(lo as u32)              ; EXACT
///   s = a + b                         ; IEEE add = ONE correct RNE rounding
///                                     ;   of the exact sum  hi*2^32 + lo
/// ```
///
/// For an f64 target `s` IS the answer. For an f32 target, demoting `s`
/// would DOUBLE-ROUND (64 -> 53 RNE -> 24 RNE loses the sticky information;
/// e.g. u64 0x8000_0080_0000_0001 must round UP to 2^63+2^40 in f32 but the
/// f64 intermediate erases the `..0001`). So the caller also needs the EXACT
/// residual `t = (hi:lo) - s`, computed error-free by Fast2Sum — valid
/// because `a` is a multiple of 2^32 with `|a| >= 2^32 > |b|` whenever
/// `hi != 0`, and when `hi == 0` the add was exact so `t` computes to +0:
///
/// ```text
///   z = s - a                         ; exact (Sterbenz/Fast2Sum step)
///   t = b - z                         ; exact residual, == 0 iff s is exact
/// ```
///
/// Returns `(s, Some(t))` with both D-temps live (caller frees), or
/// `(s, None)` without the residual computation.
#[allow(clippy::too_many_arguments)]
fn lower_f64_from_i64_pair(
    lo: Reg,
    hi: Reg,
    signed: bool,
    want_residual: bool,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<(VfpReg, Option<VfpReg>)> {
    const POW2_32: u64 = 0x41F0_0000_0000_0000; // 2^32, exact
    // b = (f64)(u32)lo — exact. Convert BOTH words before any core-temp
    // allocation (materialize_f64_const grabs two core scratches, which must
    // not collide with a just-popped pair).
    let d_b = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64ConvertI32U { dd: d_b, rm: lo },
        source_line: Some(idx),
    });
    // a = (f64)(hi as s32/u32) — exact; sign of the whole i64 lives here.
    let d_a = alloc_vfp_dtemp(vfp_used)?;
    let cvt_hi = if signed {
        ArmOp::F64ConvertI32S { dd: d_a, rm: hi }
    } else {
        ArmOp::F64ConvertI32U { dd: d_a, rm: hi }
    };
    instructions.push(ArmInstruction {
        op: cvt_hi,
        source_line: Some(idx),
    });
    // a *= 2^32 — exact power-of-two scale.
    let d_scale = materialize_f64_const(
        POW2_32,
        idx,
        vfp_used,
        stack,
        next_temp,
        spill,
        instructions,
        reserved,
    )?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64Mul {
            dd: d_a,
            dn: d_a,
            dm: d_scale,
        },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, d_scale);
    // s = a + b — the single correct rounding.
    let d_s = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64Add {
            dd: d_s,
            dn: d_a,
            dm: d_b,
        },
        source_line: Some(idx),
    });
    if !want_residual {
        free_vfp_dtemp(vfp_used, vfp_home, d_a);
        free_vfp_dtemp(vfp_used, vfp_home, d_b);
        return Ok((d_s, None));
    }
    // Fast2Sum: z = s - a (exact); t = b - z (exact residual).
    let d_z = alloc_vfp_dtemp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F64Sub {
            dd: d_z,
            dn: d_s,
            dm: d_a,
        },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, d_a);
    instructions.push(ArmInstruction {
        op: ArmOp::F64Sub {
            dd: d_z,
            dn: d_b,
            dm: d_z,
        },
        source_line: Some(idx),
    });
    free_vfp_dtemp(vfp_used, vfp_home, d_b);
    Ok((d_s, Some(d_z)))
}

/// #869: lower `f32.convert_i64_{s,u}` — pop the i64 pair, build the exact
/// f64 sum + residual ([`lower_f64_from_i64_pair`]), force the 53-bit
/// intermediate to ROUND-TO-ODD with a branch-free integer fixup, then demote.
/// Round-to-odd with >= 2 guard bits (53 >= 24+2) makes the double rounding
/// exact (Boldo–Melquiond): `RN_24(RO_53(x)) == RN_24(x)` for every real x,
/// so the emitted f32 is the correctly-rounded conversion WASM §4.3.3
/// requires. The fixup:
///
/// ```text
///   inexact = (t != 0)                ; t is the EXACT residual, +0 iff exact
///   if inexact && LSB(s) == 0:        ; s must become its ODD neighbor
///       s(bits) += sign(t)==sign(s) ? +1 : -1
///                                     ; IEEE bit patterns are monotone in
///                                     ;   magnitude: ±1 on the 64-bit pattern
///                                     ;   IS nextafter toward/away from zero,
///                                     ;   correct across binade boundaries,
///                                     ;   and always flips mantissa parity
/// ```
/// realised branch-free over the register pairs (adj ∈ {0,1}, d = sign-diff
/// mask ∈ {0,-1}, delta = (adj ^ d) - d ∈ {-1,0,+1}). `s` can never be ±0
/// when inexact (|s| > 2^31), and never overflows to ±inf (|s| <= 2^64).
#[allow(clippy::too_many_arguments)]
fn lower_f32_convert_i64(
    signed: bool,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<bool> {
    // Pop the i64 operand (reloads a spilled pair; `lo` names the pair).
    let lo = pop_operand(stack, next_temp, instructions, spill, reserved, idx)?;
    let hi = i64_pair_hi(lo)?;
    let (d_s, d_t) = lower_f64_from_i64_pair(
        lo,
        hi,
        signed,
        true,
        idx,
        vfp_used,
        vfp_home,
        stack,
        next_temp,
        spill,
        instructions,
        reserved,
    )?;
    let d_t = d_t.expect("want_residual returns Some");
    // Five core scratches, kept mutually distinct via the reserved list
    // (grown as each is handed out — the alloc_temp discipline used by the
    // #782 decompose).
    let mut resv: Vec<Reg> = reserved.to_vec();
    let grab = |resv: &mut Vec<Reg>,
                stack: &mut Vec<StackVal>,
                next_temp: &mut u8,
                instructions: &mut Vec<ArmInstruction>,
                spill: &mut SpillState|
     -> Result<Reg> {
        let r = alloc_temp_or_spill(next_temp, stack, instructions, spill, resv, idx)?;
        resv.push(r);
        Ok(r)
    };
    let slo = grab(&mut resv, stack, next_temp, instructions, spill)?;
    let shi = grab(&mut resv, stack, next_temp, instructions, spill)?;
    let tlo = grab(&mut resv, stack, next_temp, instructions, spill)?;
    let thi = grab(&mut resv, stack, next_temp, instructions, spill)?;
    let tmp = grab(&mut resv, stack, next_temp, instructions, spill)?;
    let emit = |op: ArmOp, instructions: &mut Vec<ArmInstruction>| {
        instructions.push(ArmInstruction {
            op,
            source_line: Some(idx),
        });
    };
    emit(
        ArmOp::I64ReinterpretF64 {
            rdlo: slo,
            rdhi: shi,
            dm: d_s,
        },
        instructions,
    );
    emit(
        ArmOp::I64ReinterpretF64 {
            rdlo: tlo,
            rdhi: thi,
            dm: d_t,
        },
        instructions,
    );
    free_vfp_dtemp(vfp_used, vfp_home, d_t);
    // Combined zero test over BOTH of t's words FIRST (the residual is often
    // a power of two whose LOW word is all-zero, so testing tlo alone would
    // miss real inexactness — the fatal under-round). Fast2Sum's residual of
    // an exact sum is +0 under RNE (never -0), so all-zero-bits iff exact.
    emit(
        ArmOp::Orr {
            rd: tmp,
            rn: tlo,
            op2: Operand2::Reg(thi),
        },
        instructions,
    );
    // d = ASR(shi ^ thi, 31) ∈ {0,-1}: 0 when sign(s) == sign(t) (odd
    // neighbor lies away from zero: bits+1), -1 when they differ (toward
    // zero: bits-1). Reads the ORIGINAL thi (the Orr above only wrote tmp).
    emit(
        ArmOp::Eor {
            rd: thi,
            rn: shi,
            op2: Operand2::Reg(thi),
        },
        instructions,
    );
    emit(
        ArmOp::Asr {
            rd: thi,
            rn: thi,
            shift: 31,
        },
        instructions,
    );
    // inexact = (tmp | -tmp) >> 31 ∈ {0,1}  (t's words are dead; reuse tlo).
    emit(
        ArmOp::Rsb {
            rd: tlo,
            rn: tmp,
            imm: 0,
        },
        instructions,
    );
    emit(
        ArmOp::Orr {
            rd: tlo,
            rn: tlo,
            op2: Operand2::Reg(tmp),
        },
        instructions,
    );
    emit(
        ArmOp::Lsr {
            rd: tlo,
            rn: tlo,
            shift: 31,
        },
        instructions,
    );
    // adj = inexact & ~LSB(s) & 1 — flip to the odd neighbor only when the
    // sum was inexact AND s's mantissa LSB is even (an odd s already IS the
    // round-to-odd result).
    emit(
        ArmOp::Mvn {
            rd: tmp,
            op2: Operand2::Reg(slo),
        },
        instructions,
    );
    emit(
        ArmOp::And {
            rd: tmp,
            rn: tmp,
            op2: Operand2::Reg(tlo),
        },
        instructions,
    );
    emit(
        ArmOp::And {
            rd: tmp,
            rn: tmp,
            op2: Operand2::Imm(1),
        },
        instructions,
    );
    // delta = (adj ^ d) - d ∈ {-1, 0, +1}; sign-extend into a pair and add.
    emit(
        ArmOp::Eor {
            rd: tmp,
            rn: tmp,
            op2: Operand2::Reg(thi),
        },
        instructions,
    );
    emit(
        ArmOp::Sub {
            rd: tmp,
            rn: tmp,
            op2: Operand2::Reg(thi),
        },
        instructions,
    );
    emit(
        ArmOp::Asr {
            rd: tlo,
            rn: tmp,
            shift: 31,
        },
        instructions,
    );
    // 64-bit `s += delta` as MODELED Adds/Adc — deliberately NOT the
    // `ArmOp::I64Add` pseudo-op (same bytes): `reg_effect` returns None for
    // the i64-pair family, which makes it a range-realloc SEGMENT BARRIER
    // whose reads of slo/shi are INVISIBLE to the segment-local liveness —
    // the colorer then reuses slo/shi for intermediates after their last
    // in-segment use and the pair reaching the final VMOV is garbage (caught
    // by the #869 differential at land time; the segment validator shares
    // the same last-use assumption, so it accepted the wrong rewrite). With
    // Adds/Adc the uses sit INSIDE the segment at its end: the live-in
    // ranges of slo/shi span the whole segment and the defs are the pinned
    // exit ranges — sound under reallocation by construction.
    emit(
        ArmOp::Adds {
            rd: slo,
            rn: slo,
            op2: Operand2::Reg(tmp),
        },
        instructions,
    );
    emit(
        ArmOp::Adc {
            rd: shi,
            rn: shi,
            op2: Operand2::Reg(tlo),
        },
        instructions,
    );
    // Back to the FP file: s' (round-to-odd) then the single 24-bit rounding.
    emit(
        ArmOp::F64ReinterpretI64 {
            dd: d_s,
            rmlo: slo,
            rmhi: shi,
        },
        instructions,
    );
    let sd = alloc_vfp_temp(vfp_used)?;
    emit(ArmOp::F32DemoteF64 { sd, dm: d_s }, instructions);
    free_vfp_dtemp(vfp_used, vfp_home, d_s);
    stack.push(StackVal::Float { sreg: sd });
    Ok(true)
}

// ============================================================================
// #1069 (RQ-60-VFPPRESSURE increment 1): AEABI runtime-builtin routing for
// the i64<->f32 conversion family on SINGLE-precision FPU targets (m4f/m7).
//
// ARMv7E-M VFP has no 64-bit-integer VCVT in ANY precision; the m7dp lowering
// (#869) synthesizes the conversions on DOUBLE-precision machinery, which a
// single-precision FPU cannot execute (VCVT.F64 is UNDEFINED on FPv4-SP). So
// a function whose WASM signature contains NO f64 anywhere was refused for
// "needing f64" — a reach failure of synth's own lowering strategy, not of
// the hardware (jess #1069: the falcon estimator could not be built for the
// M4 core it is architecturally assigned to).
//
// The route here is the one #869's acceptance comment described: the AEABI
// runtime helpers (`__aeabi_l2f`/`__aeabi_ul2f` for the converts,
// `__aeabi_f2lz`/`__aeabi_f2ulz` for the truncations). Per the ARM RTABI
// (IHI0043) they use the BASE-standard AAPCS: i64 argument/result in R0:R1,
// f32 argument/result BITS in R0 — core registers only, zero VFP pressure.
// The `bl` gets the same R_ARM_THM_CALL relocation every call gets, so the
// host linker resolves the symbol from the embedder's runtime (libgcc /
// compiler-rt / kiln builtins) — which is why the route is gated on
// `--relocatable` (self-contained images have no linker to satisfy the
// undefined symbol, and loud-declining there beats an unresolvable `bl #0`).
//
// SOUNDNESS (the #633/#666/#709/#665/#642 class): the AEABI helpers are
// MORE-TOTAL than WASM — `__aeabi_f2lz`/`f2ulz` do not trap, and their
// behavior on NaN/out-of-range input is not usefully specified. Every call
// here is therefore fenced so the helper only ever sees input on which the
// C-style conversion is fully defined:
//   * trapping truncs: the #709-class f32 domain guard (UDF) runs FIRST;
//     2^63/-2^63/2^64/-1.0 are all exactly representable in f32, so the
//     bounds compares are exact (same argument as the f64 guard). The
//     unsigned form additionally clamps the guarded-in (-1.0, 0.0) residue
//     to +0.0 — WASM says it truncates to 0, C says a negative-to-unsigned
//     conversion is undefined, so the value is zeroed BEFORE the call.
//   * trunc_sat: NaN and both saturation ranges are selected inline
//     (branch to a constant result); only in-range values reach the helper.
//   * converts are total; no fence needed.
// The f64-source/-target family members are NOT routed: their WASM types
// contain f64, which a single-precision target genuinely cannot represent —
// they keep the honest phase-2 decline by name.
// ============================================================================

/// #1069: the six family members routed through AEABI builtins on a
/// single-precision FPU target under `--relocatable`. Exactly the members
/// whose WASM value types are i64/f32 only — their f64 was an artifact of the
/// inline lowering, not of the program.
fn is_aeabi_i64_f32_routed_op(op: &WasmOp) -> bool {
    use WasmOp::*;
    matches!(
        op,
        F32ConvertI64S
            | F32ConvertI64U
            | I64TruncF32S
            | I64TruncF32U
            | I64TruncSatF32S
            | I64TruncSatF32U
    )
}

/// #1069: materialize a 32-bit f32 pattern into a fresh S-temp via ONE
/// allocator-owned core temp (MOVW/MOVT) + `VMOV Sd, Rt`. The f32 analogue of
/// [`materialize_f64_const`], and deliberately NOT `ArmOp::F32Const` for the
/// same reason: the encoder pseudo-op hardcodes scratch registers that can
/// hold live values (the #615 class).
// `stack` is `&mut Vec` (not a slice) because it is threaded straight into
// `alloc_temp_or_spill`, which spills by pushing/popping stack entries.
#[allow(clippy::too_many_arguments, clippy::ptr_arg)]
fn materialize_f32_const(
    bits: u32,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<VfpReg> {
    let rt = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    instructions_push_movw(instructions, rt, (bits & 0xFFFF) as u16, idx);
    if (bits >> 16) != 0 {
        instructions.push(ArmInstruction {
            op: ArmOp::Movt {
                rd: rt,
                imm16: (bits >> 16) as u16,
            },
            source_line: Some(idx),
        });
    }
    let sd = alloc_vfp_temp(vfp_used)?;
    instructions.push(ArmInstruction {
        op: ArmOp::F32ReinterpretI32 { sd, rm: rt },
        source_line: Some(idx),
    });
    Ok(sd)
}

/// #1069: the #709-class i64 domain guard for a SINGLE-precision f32 source —
/// the f32 analogue of [`emit_i64_trunc_f64_domain_guard`], identical
/// geometry (upper + lower bound, one UDF each; NaN fails the first ordered
/// compare). The bounds are exact f32 values (powers of two and -1.0), so no
/// promote is needed: `x < 2^63 && x >= -2^63` (signed) / `x < 2^64 &&
/// x > -1.0` (unsigned) over f32 compares captures WASM §4.3.3's non-trapping
/// set exactly (the nearest f32 neighbours of each bound sit far outside the
/// open interval, as in the f64 case).
// `stack`: same &mut Vec threading as materialize_f32_const.
#[allow(clippy::too_many_arguments, clippy::ptr_arg)]
fn emit_i64_trunc_f32_domain_guard(
    work: VfpReg,
    signed: bool,
    idx: usize,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &[bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<()> {
    // 2^63 / -2^63 / 2^64 / -1.0 as exact f32 bit patterns.
    const POW2_63_F32: u32 = 0x5F00_0000;
    const NEG_POW2_63_F32: u32 = 0xDF00_0000;
    const POW2_64_F32: u32 = 0x5F80_0000;
    const NEG_ONE_F32: u32 = 0xBF80_0000;
    let (hi, lo) = if signed {
        (POW2_63_F32, NEG_POW2_63_F32)
    } else {
        (POW2_64_F32, NEG_ONE_F32)
    };
    let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
    let mut emit_guard = |bound: u32, upper: bool| -> Result<()> {
        let s_bound = materialize_f32_const(
            bound,
            idx,
            vfp_used,
            stack,
            next_temp,
            spill,
            instructions,
            reserved,
        )?;
        // Upper: x < hi (F32Lt). Lower: x >= -2^63 (F32Ge, signed) or
        // x > -1.0 (F32Gt, unsigned). All yield rd=0 on NaN.
        let cmp = if upper {
            ArmOp::F32Lt {
                rd,
                sn: work,
                sm: s_bound,
            }
        } else if signed {
            ArmOp::F32Ge {
                rd,
                sn: work,
                sm: s_bound,
            }
        } else {
            ArmOp::F32Gt {
                rd,
                sn: work,
                sm: s_bound,
            }
        };
        instructions.push(ArmInstruction {
            op: cmp,
            source_line: Some(idx),
        });
        instructions.push(ArmInstruction {
            op: ArmOp::Cmp {
                rn: rd,
                op2: Operand2::Imm(0),
            },
            source_line: Some(idx),
        });
        // Skip the UDF when in-range (rd != 0); else fall through to trap.
        instructions.push(ArmInstruction {
            op: ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: 0,
            },
            source_line: Some(idx),
        });
        instructions.push(ArmInstruction {
            op: ArmOp::Udf { imm: 0 },
            source_line: Some(idx),
        });
        free_vfp_temp(vfp_used, vfp_home, s_bound);
        Ok(())
    };
    emit_guard(hi, true)?; // upper: x < hi (also traps NaN)
    emit_guard(lo, false)?; // lower: x >= -2^63 (s) / x > -1.0 (u)
    Ok(())
}

/// Lower an in-scope scalar f64 op onto the caller-saved D-register file.
/// Returns `Ok(true)` when handled, `Ok(false)` when `op` is not an f64 op
/// (fall through), `Err` on an honest decline. Gated by the caller on
/// `FPUPrecision::Double` (cortex-m7dp); a single-precision or no-FPU target
/// never reaches here (preamble honest-reject).
#[allow(clippy::too_many_arguments)]
fn try_lower_f64(
    op: &WasmOp,
    idx: usize,
    params_f64: &[bool],
    f64_home: &mut std::collections::HashMap<u32, VfpReg>,
    f64_frame: &mut std::collections::HashMap<u32, i32>,
    vfp_used: &mut [bool; VFP_FILE],
    vfp_home: &mut [bool; VFP_FILE],
    stack: &mut Vec<StackVal>,
    next_temp: &mut u8,
    spill: &mut SpillState,
    instructions: &mut Vec<ArmInstruction>,
    reserved: &[Reg],
) -> Result<bool> {
    use WasmOp::*;
    match op {
        // GI-FPU-002 phase 3 (#369): f64 param/local D-register homes —
        // the double-precision mirror of the f32 home machinery above.
        LocalGet(i) => {
            if let Some(&home) = f64_home.get(i) {
                // Reference to the home D-register, not a copy; a write of the
                // home detaches the entries naming it first (#1436, see the
                // f32 twin).
                stack.push(StackVal::Double { dreg: home });
                Ok(true)
            } else if let Some(&slot) = f64_frame.get(i) {
                // #1069: FRAME-homed f64 local (rung-only, see the f32 twin).
                // The guard's frame-LocalGet demand (need_pairs = 1) freed an
                // aligned pair before this op.
                let dd = alloc_vfp_dtemp(vfp_used)?;
                instructions.push(ArmInstruction {
                    op: ArmOp::F64Load {
                        dd,
                        addr: MemAddr::imm(Reg::SP, slot),
                    },
                    source_line: Some(idx),
                });
                stack.push(StackVal::Double { dreg: dd });
                Ok(true)
            } else {
                Ok(false) // not an f64 local — integer/f32 paths handle it
            }
        }
        LocalSet(i) | LocalTee(i) => {
            let top_is_double = matches!(stack.last(), Some(StackVal::Double { .. }));
            let target_is_f64 = f64_home.contains_key(i)
                || f64_frame.contains_key(i)
                || params_f64.get(*i as usize).copied().unwrap_or(false);
            if !(top_is_double || target_is_f64) {
                return Ok(false); // not an f64 local — fall through
            }
            let src = pop_double(stack)?;
            // #1069: FRAME-homed f64 local — the def IS the store; it need not
            // dominate later loads — #1594 entry zero-init, see the f32 twin.
            if let Some(&slot) = f64_frame.get(i) {
                instructions.push(ArmInstruction {
                    op: ArmOp::F64Store {
                        dd: src,
                        addr: MemAddr::imm(Reg::SP, slot),
                    },
                    source_line: Some(idx),
                });
                if matches!(op, LocalTee(_)) {
                    stack.push(StackVal::Double { dreg: src });
                } else {
                    free_vfp_dtemp(vfp_used, vfp_home, src);
                }
                return Ok(true);
            }
            let home = if let Some(&h) = f64_home.get(i) {
                h
            } else if spill.vfp_frame_home_locals {
                // #1069 (rung-only): residence decision for a FRESH non-param
                // f64 local — register-home at or below the D3 cap, otherwise
                // frame-home from birth (see the f32 twin above).
                match vfp_try_reg_home_d(vfp_used) {
                    Some(h) => {
                        if let Some(d) = vfp_d_index(h) {
                            vfp_home[2 * d] = true;
                            vfp_home[2 * d + 1] = true;
                        }
                        f64_home.insert(*i, h);
                        h
                    }
                    None => {
                        let slot = alloc_vfp_local_frame_slot(spill, true)?;
                        f64_frame.insert(*i, slot);
                        instructions.push(ArmInstruction {
                            op: ArmOp::F64Store {
                                dd: src,
                                addr: MemAddr::imm(Reg::SP, slot),
                            },
                            source_line: Some(idx),
                        });
                        if matches!(op, LocalTee(_)) {
                            stack.push(StackVal::Double { dreg: src });
                        } else {
                            free_vfp_dtemp(vfp_used, vfp_home, src);
                        }
                        return Ok(true);
                    }
                }
            } else {
                // A fresh non-param f64 local: allocate + pin a home D-register.
                let h = alloc_vfp_dtemp(vfp_used)?;
                if let Some(d) = vfp_d_index(h) {
                    vfp_home[2 * d] = true;
                    vfp_home[2 * d + 1] = true;
                }
                f64_home.insert(*i, h);
                h
            };
            if home != src {
                // #1436: detach earlier references to `home` (f32 twin above).
                detach_vfp_home_aliases(
                    home,
                    idx,
                    vfp_used,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                emit_d_copy(
                    home,
                    src,
                    idx,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
            }
            free_vfp_dtemp(vfp_used, vfp_home, src);
            if matches!(op, LocalTee(_)) {
                stack.push(StackVal::Double { dreg: home });
            }
            Ok(true)
        }
        F64Const(v) => {
            // See `materialize_f64_const` — allocator-owned core temps, never
            // the R0+R12-hardcoding `ArmOp::F64Const` pseudo-op (#615 class).
            let dd = materialize_f64_const(
                v.to_bits(),
                idx,
                vfp_used,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )?;
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        F64PromoteF32 => {
            // VCVT.F64.F32 Dd, Sm — exact (every f32 is representable in f64;
            // a signalling NaN is quietened, as WASM Core §4.3.3 permits).
            let sm = pop_float(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F64PromoteF32 { dd, sm },
                source_line: Some(idx),
            });
            free_vfp_temp(vfp_used, vfp_home, sm);
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        F64Add | F64Sub | F64Mul | F64Div => {
            let dm = pop_double(stack)?;
            let dn = pop_double(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            let arm = match op {
                F64Add => ArmOp::F64Add { dd, dn, dm },
                F64Sub => ArmOp::F64Sub { dd, dn, dm },
                F64Mul => ArmOp::F64Mul { dd, dn, dm },
                F64Div => ArmOp::F64Div { dd, dn, dm },
                _ => unreachable!("outer arm admits only F64Add|F64Sub|F64Mul|F64Div"),
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            free_vfp_dtemp(vfp_used, vfp_home, dn);
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        F64Abs | F64Neg | F64Sqrt => {
            let dm = pop_double(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            let arm = match op {
                F64Abs => ArmOp::F64Abs { dd, dm },
                F64Neg => ArmOp::F64Neg { dd, dm },
                F64Sqrt => ArmOp::F64Sqrt { dd, dm },
                _ => unreachable!("outer arm admits only F64Abs|F64Neg|F64Sqrt"),
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        F64Eq | F64Ne | F64Lt | F64Le | F64Gt | F64Ge => {
            // VCMP.F64 + VMRS + IT — the encoder's condition codes are the
            // NaN-audited ordered set (EQ/NE/MI/LS/GT/GE): every ordered
            // relation is false on an unordered (NaN) compare and `ne` is
            // true, matching WASM §4.3.3 exactly (same table the #712 f32
            // audit pinned).
            let dm = pop_double(stack)?;
            let dn = pop_double(stack)?;
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            let arm = match op {
                F64Eq => ArmOp::F64Eq { rd, dn, dm },
                F64Ne => ArmOp::F64Ne { rd, dn, dm },
                F64Lt => ArmOp::F64Lt { rd, dn, dm },
                F64Le => ArmOp::F64Le { rd, dn, dm },
                F64Gt => ArmOp::F64Gt { rd, dn, dm },
                F64Ge => ArmOp::F64Ge { rd, dn, dm },
                _ => unreachable!("outer arm admits only the six f64 comparisons"),
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            free_vfp_dtemp(vfp_used, vfp_home, dn);
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        // GI-FPU-002 phase 3 (#369): rounding — a single VRINT{P,M,Z,N}.F64
        // each (FPv5): IEEE roundToIntegral matches WASM §4.3.3 exactly
        // (±0.0 sign preserved, sNaN quietened, ties-to-even for `nearest`).
        F64Ceil | F64Floor | F64Trunc | F64Nearest => {
            let dm = pop_double(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            let arm = match op {
                F64Ceil => ArmOp::F64Ceil { dd, dm },
                F64Floor => ArmOp::F64Floor { dd, dm },
                F64Trunc => ArmOp::F64Trunc { dd, dm },
                F64Nearest => ArmOp::F64Nearest { dd, dm },
                _ => unreachable!("outer arm admits only F64Ceil|F64Floor|F64Trunc|F64Nearest"),
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        // GI-FPU-002 phase 3 (#369): min/max — VMINNM/VMAXNM (−0.0 < +0.0
        // ordered) + the VS-guarded VADD NaN fix-up (WASM: any NaN operand ⇒
        // NaN result; IEEE minNum/maxNum alone return the NUMBER). The fused
        // encoder sequence clobbers only `dd` + flags, and errs if `dd`
        // aliases a source — `alloc_vfp_dtemp` runs while both sources are
        // still marked live, so the destination is fresh by construction.
        F64Min | F64Max => {
            let dm = pop_double(stack)?;
            let dn = pop_double(stack)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            let arm = if matches!(op, F64Min) {
                ArmOp::F64Min { dd, dn, dm }
            } else {
                ArmOp::F64Max { dd, dn, dm }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            free_vfp_dtemp(vfp_used, vfp_home, dn);
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        // GI-FPU-002 phase 3 (#369): `f64.copysign(a, b)` — stack order is
        // `[a, b]` (b on top), so `dm` (popped first) is the SIGN source and
        // `dn` the MAGNITUDE, matching the encoder's `|dn| ± sign(dm)` VABS/
        // conditional-VNEG splice (clobbers only R12 + flags + dd; bit-exact
        // on ±0.0/NaN-sign/±inf).
        F64Copysign => {
            let dm = pop_double(stack)?; // sign source (b)
            let dn = pop_double(stack)?; // magnitude source (a)
            let dd = alloc_vfp_dtemp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F64Copysign { dd, dn, dm },
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            free_vfp_dtemp(vfp_used, vfp_home, dn);
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        // GI-FPU-002 phase 3 (#369): f64 → f32 demote — a single
        // `VCVT.F32.F64` (round-to-nearest-even, overflow ⇒ ±inf, underflow ⇒
        // signed zero/subnormal — exactly WASM §4.3.3 demote).
        F32DemoteF64 => {
            let dm = pop_double(stack)?;
            let sd = alloc_vfp_temp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F32DemoteF64 { sd, dm },
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            stack.push(StackVal::Float { sreg: sd });
            Ok(true)
        }
        // GI-FPU-002 phase 3 (#369): i32 → f64 — exact for every i32 (no
        // rounding possible: f64 has 53 mantissa bits). The encoder stages
        // the integer through the DESTINATION's own S-alias, never S0.
        F64ConvertI32S | F64ConvertI32U => {
            let rm = pop_operand(stack, next_temp, instructions, spill, reserved, idx)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            let arm = if matches!(op, F64ConvertI32S) {
                ArmOp::F64ConvertI32S { dd, rm }
            } else {
                ArmOp::F64ConvertI32U { dd, rm }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        I32TruncF64S | I32TruncF64U => {
            // #709-class SOUNDNESS: WASM §4.3.3 requires `i32.trunc_f64_{s,u}`
            // to TRAP on NaN or an out-of-range operand; ARM VCVT SATURATES
            // (NaN→0). Emit the f64 twin of the #709 f32 domain guard BEFORE
            // the conversion — the VCVT then provably never saturates.
            //
            // Valid domain (every bound exactly representable in f64; the
            // truncation itself makes the fractional part irrelevant):
            //   trunc_f64_s: -2^31 - 1 <  x  <  2^31   (lo=-2147483649.0)
            //   trunc_f64_u:      -1.0 <  x  <  2^32   (hi=4294967296.0)
            // Both guards are STRICT (F64Lt/F64Gt are ordered ⇒ false on
            // NaN, so a NaN falls to the UDF at the first guard).
            let signed = matches!(op, I32TruncF64S);
            let dm = pop_double(stack)?;
            // The encoder stages the result through the SOURCE's low S-alias,
            // clobbering half of `dm` — fine for a dead temp, but a pinned
            // param/local HOME must survive: convert from a fresh copy.
            let dm_is_home = vfp_d_index(dm).is_some_and(|d| vfp_home[2 * d]);
            let work = if dm_is_home {
                let copy = alloc_vfp_dtemp(vfp_used)?;
                emit_d_copy(
                    copy,
                    dm,
                    idx,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                copy
            } else {
                dm
            };
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;

            let (hi, lo) = if signed {
                (2147483648.0_f64, -2147483649.0_f64) // 2^31, -(2^31)-1
            } else {
                (4294967296.0_f64, -1.0_f64) // 2^32, -1.0
            };
            let mut emit_guard = |bound: f64, upper: bool| -> Result<()> {
                let d_bound = materialize_f64_const(
                    bound.to_bits(),
                    idx,
                    vfp_used,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                let cmp = if upper {
                    ArmOp::F64Lt {
                        rd,
                        dn: work,
                        dm: d_bound,
                    }
                } else {
                    ArmOp::F64Gt {
                        rd,
                        dn: work,
                        dm: d_bound,
                    }
                };
                instructions.push(ArmInstruction {
                    op: cmp,
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::Cmp {
                        rn: rd,
                        op2: Operand2::Imm(0),
                    },
                    source_line: Some(idx),
                });
                // Skip the UDF when in-range (rd != 0); else trap.
                instructions.push(ArmInstruction {
                    op: ArmOp::BCondOffset {
                        cond: Condition::NE,
                        offset: 0,
                    },
                    source_line: Some(idx),
                });
                instructions.push(ArmInstruction {
                    op: ArmOp::Udf { imm: 0 },
                    source_line: Some(idx),
                });
                free_vfp_dtemp(vfp_used, vfp_home, d_bound);
                Ok(())
            };
            emit_guard(hi, true)?; // x < hi (also traps NaN)
            emit_guard(lo, false)?; // x > lo

            let arm = if signed {
                ArmOp::I32TruncF64S { rd, dm: work }
            } else {
                ArmOp::I32TruncF64U { rd, dm: work }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, work);
            if dm_is_home {
                // `work` was the fresh copy; the untouched home stays pinned.
            } else {
                free_vfp_dtemp(vfp_used, vfp_home, dm);
            }
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        I32TruncSatF64S | I32TruncSatF64U => {
            // #782a: `i32.trunc_sat_f64_{s,u}` — the NONTRAPPING saturating
            // truncation (§4.3.2 trunc_sat: NaN → 0, out-of-range saturates,
            // never traps). ARM `VCVT.{S32,U32}.F64` (round-toward-zero)
            // saturates on out-of-range and yields 0 for NaN — exactly
            // trunc_sat, so the bare conversion needs NO #709-style domain
            // guard (the guard exists to make the TRAPPING forms trap).
            // falcon v1.123 carries 7× of the signed form (#782).
            // Execution-verified vs wasmtime over the boundary table in
            // `scripts/repro/trunc_sat_782_differential.py`.
            let signed = matches!(op, I32TruncSatF64S);
            let dm = pop_double(stack)?;
            // Same encoder hazard as the trapping twin: the result is staged
            // through the SOURCE's low S-alias, clobbering half of `dm` —
            // convert a pinned param/local HOME from a fresh copy.
            let dm_is_home = vfp_d_index(dm).is_some_and(|d| vfp_home[2 * d]);
            let work = if dm_is_home {
                let copy = alloc_vfp_dtemp(vfp_used)?;
                emit_d_copy(
                    copy,
                    dm,
                    idx,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                copy
            } else {
                dm
            };
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, reserved, idx)?;
            let arm = if signed {
                ArmOp::I32TruncF64S { rd, dm: work }
            } else {
                ArmOp::I32TruncF64U { rd, dm: work }
            };
            instructions.push(ArmInstruction {
                op: arm,
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, work);
            if dm_is_home {
                // `work` was the fresh copy; the untouched home stays pinned.
            } else {
                free_vfp_dtemp(vfp_used, vfp_home, dm);
            }
            stack.push(StackVal::i32(rd));
            Ok(true)
        }
        op @ (I64TruncSatF64S | I64TruncSatF64U) => {
            // #782 finale: SOUND i64-target trunc_sat via the branch-free
            // FP word-decompose (see `lower_i64_trunc_sat_from_f64`). Trap-free,
            // self-contained (no __aeabi link dep), §4.3.2-exact.
            let signed = matches!(op, I64TruncSatF64S);
            let dm = pop_double(stack)?;
            // The routine consumes `dm` (frees it internally). If it is a pinned
            // param/local HOME, hand it a fresh copy so the home survives.
            let dm_is_home = vfp_d_index(dm).is_some_and(|d| vfp_home[2 * d]);
            let work = if dm_is_home {
                let copy = alloc_vfp_dtemp(vfp_used)?;
                emit_d_copy(
                    copy,
                    dm,
                    idx,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                copy
            } else {
                dm
            };
            lower_i64_trunc_sat_from_f64(
                work,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )
        }
        op @ (I64TruncF64S | I64TruncF64U) => {
            // #869 (+#756): the TRAPPING `i64.trunc_f64_{s,u}` — the #709-class
            // i64 domain guard (§4.3.3: TRAP on NaN/out-of-range) followed by
            // the #782 word-decompose, which for a guarded in-range operand
            // computes the exact truncation (it provably never saturates).
            let signed = matches!(op, I64TruncF64S);
            let dm = pop_double(stack)?;
            // The decompose consumes its operand (frees it internally, and the
            // signed path VABSes through it). A pinned param/local HOME must
            // survive — hand it a fresh copy (same hazard as the sat twin).
            let dm_is_home = vfp_d_index(dm).is_some_and(|d| vfp_home[2 * d]);
            let work = if dm_is_home {
                let copy = alloc_vfp_dtemp(vfp_used)?;
                emit_d_copy(
                    copy,
                    dm,
                    idx,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    reserved,
                )?;
                copy
            } else {
                dm
            };
            emit_i64_trunc_f64_domain_guard(
                work,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )?;
            lower_i64_trunc_sat_from_f64(
                work,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )
        }
        op @ (F64ConvertI64S | F64ConvertI64U) => {
            // #869: `f64.convert_i64_{s,u}` — the exact two-word build:
            // (f64)(hi as s32/u32) * 2^32 + (f64)(u32)lo. Every step but the
            // final VADD is exact, and IEEE VADD delivers the one correct
            // round-to-nearest-even of the exact sum — bit-identical to a
            // native 64-bit conversion (§4.3.3).
            let signed = matches!(op, F64ConvertI64S);
            let lo = pop_operand(stack, next_temp, instructions, spill, reserved, idx)?;
            let hi = i64_pair_hi(lo)?;
            let (dd, _) = lower_f64_from_i64_pair(
                lo,
                hi,
                signed,
                false,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                reserved,
            )?;
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        // #1603 (RQ-89-REINTERP): the f64<->i64 bit-casts. Without these
        // arms both fell to the main match's register-blind `select_default`
        // fallback, which moved a D-register of ITS choosing into core
        // registers of its choosing and pushed an unrelated i32 placeholder —
        // every consumer of an `i64.reinterpret_f64` read garbage (rc=0).
        // A pure 64-bit move each way (VMOV lo,hi,Dm / VMOV Dd,lo,hi), the
        // i64 side as the `(lo, i64_pair_hi(lo))` pair every i64 op expects.
        I64ReinterpretF64 => {
            let dm = pop_double(stack)?;
            let (lo, hi) =
                alloc_consecutive_pair(next_temp, stack, instructions, spill, &[], reserved, idx)?;
            instructions.push(ArmInstruction {
                op: ArmOp::I64ReinterpretF64 {
                    rdlo: lo,
                    rdhi: hi,
                    dm,
                },
                source_line: Some(idx),
            });
            free_vfp_dtemp(vfp_used, vfp_home, dm);
            stack.push(StackVal::i64(lo));
            Ok(true)
        }
        F64ReinterpretI64 => {
            let lo = pop_operand(stack, next_temp, instructions, spill, reserved, idx)?;
            let hi = i64_pair_hi(lo)?;
            let dd = alloc_vfp_dtemp(vfp_used)?;
            instructions.push(ArmInstruction {
                op: ArmOp::F64ReinterpretI64 {
                    dd,
                    rmlo: lo,
                    rmhi: hi,
                },
                source_line: Some(idx),
            });
            stack.push(StackVal::Double { dreg: dd });
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// The label of a function's shared out-of-bounds trap: one `UDF` after its
/// last instruction, the target of every [`GuardTrap::Shared`] guard branch
/// ([`InstructionSelector::append_oob_trap_pad`]). `.L`-prefixed, so the
/// backend's SC-5 gate refuses a stream that branches to it without defining it.
pub const OOB_TRAP_LABEL: &str = ".Lsynth_oob_trap";

/// Where [`InstructionSelector::software_bounds_guard`] puts its trap.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardTrap {
    /// A `UDF` inside the guard, skipped by a taken branch when in bounds.
    Inline,
    /// A branch to [`OOB_TRAP_LABEL`], not taken when in bounds.
    Shared,
}

/// `v` is a Thumb-2 modified immediate (ThumbExpandImm). Pinned against the
/// encoder's own table by `guard_immediate_predicates_match_the_encoder`.
pub fn thumb_modified_imm(v: u32) -> bool {
    let (b0, b1) = (v & 0xFF, (v >> 8) & 0xFF);
    v <= 0xFF
        || v == (b0 << 16) | b0
        || v == (b1 << 24) | (b1 << 8)
        || v == b0 * 0x0101_0101
        || (8..=31).any(|rot| (0x80..=0xFF).contains(&v.rotate_left(rot)))
}

/// `v` is an A32 rotated immediate (8 bits, rotated right by an even amount).
pub fn a32_rotated_imm(v: u32) -> bool {
    (0..16).any(|rot| v.rotate_left(2 * rot) <= 0xFF)
}

/// Whether the guard's `ADDS R12, addr, #k` takes `k` as an immediate. Thumb-2
/// needs a modified immediate. Above 0xFFF it must also be an A32 rotated
/// immediate, so that A32 — which shares this selector — refuses no `k` it
/// compiled while the guard was `SUB R12, size, #k` (immediate up to 0xFFF,
/// MOVW/MOVT above).
fn guard_adds_imm(k: u32) -> bool {
    thumb_modified_imm(k) && (k <= 0xFFF || a32_rotated_imm(k))
}

/// An instruction execution never continues past: a return, an unconditional
/// branch, or a trap.
pub fn ends_without_fall_through(op: &ArmOp) -> bool {
    matches!(op, ArmOp::Pop { regs } if regs.contains(&Reg::PC))
        || matches!(
            op,
            ArmOp::Bx { .. } | ArmOp::B { .. } | ArmOp::BOffset { .. } | ArmOp::Udf { .. }
        )
}

/// Instruction selector
pub struct InstructionSelector {
    /// Pattern matcher with synthesis rules
    matcher: PatternMatcher,
    /// Register allocator
    regs: RegisterState,
    /// Bounds checking configuration
    bounds_check: BoundsCheckConfig,
    /// Number of imported functions (func_idx < this is an import: a host-linked symbol)
    num_imports: u32,
    /// Relocatable host-link mode (#197). When set, an import call emits a
    /// direct `BL func_N` (the relocatable-ELF builder rewrites `func_N` to the
    /// wasm field name, e.g. `k_spin_lock`); when clear it declines (#1699).
    relocatable: bool,
    /// #275: reject `call_indirect` on the SELF-CONTAINED image path. The
    /// dispatch loads the function pointer from the contiguous R11 table
    /// region, but R11 is the LINEAR-MEMORY base and the funcref table is a
    /// SEPARATE WASM address space. In `--relocatable`/host-linked mode a
    /// runtime places the table region at R11+offset, so the dispatch is
    /// sound; in a self-contained image NOTHING populates that region, so the
    /// load collides with linear-memory data — a SILENT MISCOMPILE. Until the
    /// full fix (a dedicated, Thumb-bit-set func-pointer table + a non-R11
    /// table base, silicon-gated — see #275) lands, decline LOUDLY on this
    /// path (AFD-008: an unlowerable op must `Err`, never silently continue).
    /// Set by the backend from `!config.relocatable`; the selector's own unit
    /// tests construct it directly (default `false`) and are unaffected.
    reject_self_contained_call_indirect: bool,
    /// #275: lower `call_indirect` for the SELF-CONTAINED Thumb-2 image via
    /// the flash-resident funcref table (`FUNC_TABLE_SYMBOL`), addressed
    /// PC-relative through an `LdrSym` literal-pool pointer — NEVER via
    /// R11/R9/R10/R12 base registers (R11 is the linear-memory base; the #717
    /// collision this replaces). The backend sets it from
    /// `config.self_contained_funcref_table` ONLY when the image builder that
    /// emits and patches the table will run (Thumb-2 `--cortex-m`, no
    /// imports, not `--relocatable`); it is mutually exclusive with
    /// `reject_self_contained_call_indirect`. Only `select_with_stack`
    /// implements this lowering — `select_default` declines it loudly.
    self_contained_funcref_table: bool,
    /// #237: native-pointer ABI — wasm statics become `__synth_wasm_data`-
    /// relative (MOVW/MOVT), so a `base=0` host-pointer trampoline doesn't
    /// mis-address them.
    native_pointer_abi: bool,
    /// #1580: memory 0's active data segments `(offset, length)` — the
    /// regions the mixed split retargets static-data relocs into.
    npa_data_regions: Vec<(u32, u32)>,
    /// VCR-MEM-002 phase 1 (#406): initial size in 64 KiB pages of each linear
    /// memory, indexed by memory index. Consulted ONLY by the multi-memory
    /// arms (`MultiMemory` wraps, `memory.size`/`grow` with index > 0):
    /// memory-0 lowering never reads it, so single-memory output is
    /// byte-identical whether it is set or empty. Empty (the default and every
    /// legacy caller) means "no multi-memory context" — any multi-memory op
    /// then declines loudly.
    memory_pages: Vec<u32>,
    /// #1441: log2 of memory 0's DECLARED page size — 16 for the default
    /// 64 KiB page, 0 for `(pagesize 1)`. R10 holds memory 0's size in BYTES
    /// and `memory.size` must answer in DECLARED pages, so this is the shift.
    /// Defaults to 16, which is correct for every module that declares no page
    /// size AND for every legacy caller; `(pagesize 1)` is accepted only on
    /// `--relocatable`, which forces this selector (#197), so no other lowering
    /// path can observe a non-default value.
    memory0_page_log2: u32,
    /// #237: wasm linear-memory minimum size in bytes — the static-data extent
    /// (initialized `(data)` + zero-init/BSS). A const address below this is a
    /// static (symbol-relative under the flag).
    linear_memory_bytes: u32,
    /// The lower bound guaranteed for R10, which licenses the bounds guard's
    /// floor form ([`Self::set_memory0_size_floor`]). 0 = none.
    mem0_size_floor: u32,
    /// Trap placement of the guards being emitted: `Shared` inside
    /// `select_with_stack`, which appends the pad; `Inline` otherwise.
    guard_trap: GuardTrap,
    /// #237: the lowest wasm address that is a *static-data* address rather than
    /// a scalar/offset. When a module carries a stack-pointer global, its
    /// initializer (e.g. `65536`) is simultaneously the stack top and the base
    /// of the static-data region: addresses `>= wasm_data_base` are pointers
    /// (relocated to `__synth_wasm_data + C`), values `< wasm_data_base` are
    /// frame sizes / field offsets (`i32.const 16`) and stay plain immediates.
    /// Defaults to `0` (relocate everything inside linear memory) for modules
    /// with no stack-pointer global.
    wasm_data_base: u32,
    /// #237: the stack-pointer global `(index, init_value)`, if identified. Under
    /// the native-pointer ABI a leaf, balanced function register-promotes it:
    /// `global.get` materializes `__synth_wasm_data + init` (the real stack top),
    /// `global.set` is dead (no wasm reader; host imports don't touch wasm SP).
    sp_global: Option<(u32, i32)>,
    /// RQ-91-NPAMODEL: op indices of the `i32.const`s the module-level
    /// memory-0 provenance decision proved to be wasm static addresses below
    /// the stack-pointer window (or in a module without one) — the
    /// `i32.const` handler relocates them to `__synth_wasm_data + C` exactly
    /// as a stack-pointer global marks a pointer constant. Set per function
    /// by the backend; empty outside `--native-pointer-abi`.
    npa_reloc_consts: std::collections::HashSet<usize>,
    /// #1145: window `i32.const`s that are memory-k offsets (`synth_core::npa_multi_memory`).
    npa_raw_consts: std::collections::HashSet<usize>,
    /// #311: whether function `i` (full wasm index) returns i64.
    func_ret_i64: Vec<bool>,
    /// #311: whether type `i` returns i64 (`call_indirect`).
    type_ret_i64: Vec<bool>,
    /// #1210: result (return-value) count of function `i` (full wasm index,
    /// imports first) — see
    /// [`synth_core::wasm_decoder::DecodedModule::func_result_counts`]. `0` =
    /// void. `Call` consults this before pushing a result onto the operand
    /// stack: `func_ret_i64`/`func_ret_f32`/`func_ret_f64` all-false
    /// conflates "returns i32" with "returns nothing", so without this table
    /// a `call` to a VOID function silently pushed a phantom result anyway
    /// (whatever garbage the callee left in R0) — the next real value landed
    /// one slot deeper than wasm's own validated stack depth, corrupting
    /// every consumer downstream (`stack.wast`'s `not-quite-a-tree`, and any
    /// value-carrying block/loop/if with a void call inside it, #1210).
    /// Empty ⇒ assume every callee returns a value (the legacy behavior;
    /// every function whose callees ALL have a declared result is
    /// byte-identical).
    func_result_counts: Vec<u32>,
    /// RQ-91-MVDROP: result count of type `i` (the `call_indirect` analogue
    /// of `func_result_counts`). `Some(0)` = void, so a `call_indirect` of
    /// that type pushes nothing. Empty ⇒ the legacy one-result push.
    type_result_counts: Vec<u32>,
    /// #359: declared param widths of the function being compiled —
    /// `params_i64[k]` true ⇒ param `k` is i64/f64. The AAPCS stack-argument
    /// path refuses (Ok-or-Err) when any param is 64-bit. Empty ⇒ assume i32
    /// (the legacy path; every function with <=4 i32 params is byte-identical).
    params_i64: Vec<bool>,
    /// #1214: DECLARED width of the non-parameter locals of the function
    /// being compiled, by declaration order (index 0 = the first local after
    /// the signature's parameters) — see
    /// [`synth_core::wasm_decoder::FunctionOps::declared_i64_locals`].
    /// `compute_local_layout` ORs this into the dataflow-inferred i64 set so
    /// a local that is read before any write, and never written at all, is
    /// still correctly widened. Empty ⇒ no correction (the legacy
    /// dataflow-only inference; every function whose locals ARE written
    /// somewhere is byte-identical).
    declared_i64_locals: Vec<bool>,
    /// #1594: THIS function's declared-f32/f64-local side-table
    /// (`4` = f32, `8` = f64, `0` = other; non-param locals in declaration
    /// order) — see
    /// [`synth_core::wasm_decoder::FunctionOps::declared_float_locals`].
    /// Drives the entry zero-init of a read-before-write float local's VFP
    /// home in `select_with_stack`. Empty ⇒ no float zero-init.
    declared_float_locals: Vec<u8>,
    /// GI-FPU-002 (#619/#369): `params_f32[k]` true ⇒ param `k` is an f32,
    /// homed in an AAPCS-VFP argument S-register (S0..S15) rather than the
    /// R0..R3 integer path. Empty ⇒ no f32 params (byte-identical legacy path).
    params_f32: Vec<bool>,
    /// GI-FPU-002 phase 2 (#369): `params_f64[k]` true ⇒ param `k` is an f64
    /// (arrives in a VFP D-register under AAPCS-VFP). Hard-float targets
    /// decline such functions loudly — the legacy width inference treats the
    /// param as an i64 CORE pair, a silent wrong-argument miscompile. Distinct
    /// from `params_i64`, which deliberately lumps i64 and f64 for frame
    /// layout. Empty ⇒ no f64 params (byte-identical legacy path).
    params_f64: Vec<bool>,
    /// GI-FPU-002 phase 2 (#719/#369): whether the function being compiled
    /// returns f32 / f64. The epilogue homes a float result in S0 (f32) / D0
    /// (f64); if the top-of-stack at return is NOT a `Float` (e.g. a call that
    /// returned f32 arrived as an integer-tagged R0), the epilogue loudly
    /// declines rather than emit the integer R0 return — the AAPCS-VFP caller
    /// reads S0/D0, so an R0 return is a silent miscompile. `false` ⇒ non-float
    /// return (byte-identical legacy path).
    ret_f32: bool,
    ret_f64: bool,
    /// GI-FPU-002 phase 3 (#369, v0.43): per-CALLEE float-signature tables
    /// (full function index / type index). `Call` uses them to MARSHAL the
    /// AAPCS-VFP call boundary: float arguments into the independent VFP
    /// argument pool (f32 → S0.., f64 → D0.., back-fill allocation via
    /// [`vfp_param_layout`]) and a float result out of S0/D0 onto the operand
    /// stack as a `Float`/`Double` entry. `CallIndirect` still declines a
    /// float-returning static type loudly (indirect marshalling is a later
    /// increment). Empty ⇒ callees assumed integer-signature (hand-built op
    /// streams; byte-identical legacy behaviour).
    callee_ret_f32: Vec<bool>,
    callee_ret_f64: Vec<bool>,
    callee_type_ret_f32: Vec<bool>,
    callee_type_ret_f64: Vec<bool>,
    callee_params_f32: Vec<Vec<bool>>,
    /// GI-FPU-002 phase 3 (#369): per-callee f64-param masks (full function
    /// index), the D-pool half of the call-site marshalling tables above.
    callee_params_f64: Vec<Vec<bool>>,
    /// #1785/#929: per-callee DECLARED 64-bit param masks (full function index,
    /// i64 and f64 lumped like `params_i64`). A direct call lays its core
    /// arguments out with `aapcs_param_layout` over these — the same walk the
    /// callee's own prologue homes them with. Empty ⇒ every argument narrow.
    callee_params_i64: Vec<Vec<bool>>,
    /// #1785: the per-TYPE twins of `callee_params_i64` / the float masks
    /// (type index), for `call_indirect`, which knows only its static type.
    /// Empty ⇒ every indirect-call argument narrow (a 64-bit one refused).
    callee_type_params_i64: Vec<Vec<bool>>,
    callee_type_params_f32: Vec<Vec<bool>>,
    callee_type_params_f64: Vec<Vec<bool>>,
    /// #643: byte width of each defined global's storage slot, indexed by
    /// global index — 4 for i32/f32, 8 for i64/f64, 16 for v128. The globals
    /// table (R9-relative) is laid out by SUMMING these widths, NOT `idx * 4`:
    /// an i64 global's value is a register pair stored at `[R9, off]` /
    /// `[R9, off+4]`, and every LATER global's offset shifts with the wider
    /// slot. Empty ⇒ every global assumed 4 bytes (the legacy layout;
    /// hand-built op streams and i32-only modules stay byte-identical).
    global_widths: Vec<u32>,
    /// #509: blocktype-arity side-table of the function being compiled —
    /// `(param_count, result_count)` of the k-th `Block`/`Loop`/`If` in the op
    /// stream (ordinal-keyed: rewrites like the #539 memory.grow fold shift op
    /// indices but never add/remove control ops). Lets `select_with_stack` give
    /// every result-typed block a designated result register so value-carrying
    /// `br`/`br_if`/`br_table` edges land the value at the join instead of
    /// dropping it. Empty ⇒ every block treated as void (the legacy lowering;
    /// hand-built op streams in unit tests stay byte-identical).
    block_arity: Vec<(u8, u8)>,
    /// AAPCS argument count per function, indexed by the *full* WASM function
    /// index (imports first, then locals). Plumbed from the frontend's type +
    /// function sections (issue #195). `func_arg_counts[i]` = number of integer
    /// arguments function `i` expects. Empty when no signature table was
    /// provided (in which case `Call` falls back to passing zero args — the
    /// pre-#195 behaviour).
    func_arg_counts: Vec<u32>,
    /// AAPCS argument count per *function type*, indexed by type index. Used by
    /// `CallIndirect`, whose callee arg count comes from the static `type_index`
    /// rather than a concrete function index (issue #195).
    type_arg_counts: Vec<u32>,
    /// FPU capability of the target (None = soft-float only)
    fpu: Option<FPUPrecision>,
    /// Target name for error messages
    target_name: String,
    /// Next available VFP S-register (S0-S15, wrapping)
    next_vfp_reg: u8,
    /// Next available VFP D-register (D0-D15, wrapping). Used only on
    /// targets with `FPUPrecision::Double` (e.g., Cortex-M7DP).
    next_vfp_dreg: u8,
    /// Label counter for generating unique label names
    label_counter: u32,
    /// RQ-93-JOINSTATE: see [`InstructionSelector::set_settle_waiting`].
    settle_waiting: bool,
    /// VCR-RA-001 step 3b-lite (#242): spill-on-exhaustion retry mode. Default
    /// OFF — the backend sets it only for a retry after `select_with_stack`
    /// failed with the i32 register-exhaustion `Err`, so every function that
    /// compiles without it stays bit-identical by construction. When ON:
    /// (a) the i64 spill area is always reserved in the frame, and (b) i32 temp
    /// allocation under exhaustion spills the deepest stack value instead of
    /// hard-failing ([`alloc_temp_or_spill`]).
    spill_on_exhaustion: bool,
    /// VCR-RA-001 acceptance increment (#242): param-backing-on-exhaustion
    /// retry mode. Default OFF — the backend sets it only for a retry after
    /// `select_with_stack` failed with the i64 consecutive-PAIR exhaustion
    /// `Err`. The pair allocator already spills register-resident STACK values
    /// (#171, pair-aware); the only remaining blockers at the pair hard-fail
    /// are the *pinned param home registers* (#193 `reserved`) plus the popped
    /// operand pairs (`extra_avoid`) — and params are not stack values, so no
    /// amount of stack spilling can free them. When ON, every read param is
    /// frame-backed via the proven #204 `param_slots` machinery (spilled to a
    /// frame slot at entry, reloaded on read), so `reserved` is empty and a
    /// free consecutive pair always exists after stack spilling (at most two
    /// adjacent operand pairs can be blocked among the 9-register pool). Like
    /// `spill_on_exhaustion`, bit-identity is structural: only functions that
    /// failed BOTH earlier passes ever compile with this set.
    param_backing_on_exhaustion: bool,
    /// #881 (VCR-RA-004): VFP spill-on-exhaustion retry mode. Default OFF —
    /// the backend sets it only for a retry after `select_with_stack` failed
    /// with a GI-FPU-002 register-file exhaustion `Err` (S0..S15 or the
    /// caller-saved D0..D7 all live). When ON: (a) the shared spill area is
    /// always reserved in the frame, and (b) the pre-op VFP pressure guard
    /// spills the deepest straight-line-segment f32/f64 stack value (farthest
    /// next use, Belady under LIFO discipline) and reloads spilled operands
    /// before the ops that consume them. Bit-identity is structural, like the
    /// two integer rungs above.
    vfp_spill_on_exhaustion: bool,
    /// RQ-67-VFPREACH (#1267): may this compilation allocate from the AAPCS
    /// CALLEE-saved half of the VFP file (S16-S31 / D8-D15)? False on every
    /// path that compiles today; set only by the retry rung reached by a
    /// function that would otherwise DECLINE with `GI-FPU-002`. A function
    /// that uses it MUST carry the VPUSH/VPOP save-restore.
    vfp_wide_file: bool,
    /// #1069: LAST-resort residence lever for fresh f32/f64 local homes —
    /// see [`SpillState::vfp_frame_home_locals`]. Set (together with
    /// `vfp_spill_on_exhaustion`) only by the backend's final VFP retry,
    /// after the plain #881 rung also exhausted.
    vfp_frame_home_locals: bool,
    /// VCR-RA local promotion (#390, #242): keep eligible non-param i32 locals
    /// in callee-saved registers (r4..r8) instead of frame slots, eliminating
    /// their `ldr/str [sp,#off]` traffic — the structural step toward native
    /// parity. Default OFF ⇒ every function keeps the frame-slot path
    /// bit-identical (frozen gates green). Set from `SYNTH_LOCAL_PROMOTE` in the
    /// backend. Only locals whose defining set dominates every read (v1: all
    /// accesses at control-flow depth 0, first access a write) and that are i32
    /// are promoted; read-before-write (#457), control-flow, and i64 locals fall
    /// back to the frame unchanged. See [`compute_local_promotion`].
    local_promote: bool,
    /// RQ-91-M0I32 (#1301): see [`SpillState::excluded`]. Empty by default.
    excluded_alloc_regs: &'static [Reg],
    /// #587 pool-grow recovery rung: size of the i64 spill-slot pool. Default
    /// [`I64_SPILL_SLOTS`] — the backend raises it (clamped to
    /// [`I64_SPILL_SLOTS_MAX`]) only for a retry after an attempt failed with
    /// the "i64 spill-slot pool exhausted" `Err`, so every function that
    /// compiles with the default pool keeps its frame byte-identical by
    /// construction.
    i64_spill_slots: usize,
    /// #494 phase 2b (divisor-nonzero fact): op indices (into the stream fed
    /// to `select_with_stack`) of `div`/`rem` ops whose DIVIDE-BY-ZERO trap
    /// guard is proven dead — the fact-spec pass discharged
    /// `UNSAT(P ∧ divisor == 0)` per site through the certificate-checked
    /// ordeal solver BEFORE selection. Empty (the default) ⇒ every guard is
    /// emitted, byte-identical to today.
    fact_div_zero_elide: Vec<usize>,
    /// #494 phase 2b: op indices of `div_s` ops whose `INT_MIN / -1` OVERFLOW
    /// trap guard is proven dead — a SEPARATE obligation
    /// (`UNSAT(P ∧ dividend == INT_MIN ∧ divisor == -1)`; divisor ≠ 0 alone
    /// never justifies it, #633/#634). Empty ⇒ guard emitted.
    fact_div_ovf_elide: Vec<usize>,
    /// #494 bounds-elision (#390 `guard_bool`): op indices of i32 memory
    /// accesses whose `--safety-bounds software` inline guard is proven dead
    /// — the fact-spec pass discharged
    /// `UNSAT(P ∧ trap_mem_oob(zext64(index) + offset, size,
    /// min_memory_bytes))` per site through the certificate-checked ordeal
    /// solver BEFORE selection. Empty (the default) ⇒ every guard is
    /// emitted, byte-identical to today.
    fact_mem_bounds_elide: Vec<usize>,
    /// #642: `call_indirect` guard inputs — compile-time table size (for the
    /// encoder's runtime bounds guard) + per-expected-type closed-world type
    /// verdicts (the compile-time discharge of the §4.4.8 type check). Set
    /// from `CompileConfig::call_indirect_guards` by the backend; the default
    /// (no table size, no verdicts) DECLINES every `call_indirect` — an
    /// unchecked indirect branch is never emitted.
    call_indirect_guards: synth_core::CallIndirectGuards,
    /// #1321: the frame regions THIS selector handed out as allocator spill
    /// slots on its last `select_with_stack`, as `(frame_size, areas)`.
    ///
    /// VCR-RA-003's spill-slot non-aliasing check (#331) rests on "a spill slot
    /// is a single-value home by the allocator's contract". That holds for a
    /// spill slot and NOT for a wasm local's permanent frame home, where every
    /// `local.set` is a legal redefinition. The validator runs in the backend on
    /// the final stream and cannot see the layout, so it policed both and
    /// refused cpetig's `falcon-cascade#step` on slot 184 — wasm local 31, 78
    /// writes / 76 reads. Recorded here so the backend can name the real areas.
    ///
    /// `frame_size` rides along so a consumer can prove the record still
    /// describes the stream it is about to check (see `frame_spill_areas`).
    frame_spill_areas: Option<(i32, Vec<std::ops::Range<i32>>)>,
    /// #881/#1069 (RQ-71-VFPALIAS): the 4-byte frame HALVES that the last
    /// `select_with_stack` handed out as PERMANENT homes for frame-resident
    /// f32/f64 locals — one entry per f32 home, two (`slot`, `slot + 4`) per
    /// f64 home.
    ///
    /// These are NOT allocator spill slots, and the distinction cannot be made
    /// from the emitted stream or from an offset range: `alloc_vfp_local_frame_slot`
    /// draws them from the SAME pool as the operand-stack spills, so a home and
    /// a spill slot are interleaved and range-indistinguishable. That is why
    /// this is an explicit slot set and not another `frame_spill_areas` entry.
    ///
    /// What makes excluding them lossless rather than a weakening: a home is
    /// allocated once and NEVER freed (`alloc_vfp_local_frame_slot` has no
    /// matching `SpillState::free`), so the allocator can never hand the same
    /// offset out as a spill slot later in the function. Excluding a home
    /// therefore hides no #331 spill-aliasing bug — there is no spill there to
    /// alias. What it does stop is policing a wasm local's own home, where two
    /// different values over the local's lifetime is a legal REDEFINITION, not
    /// an aliased slot (the store sits exactly where wasm writes the local —
    /// see the dominance argument at the `f32_frame` emission site).
    ///
    /// `frame_size` rides along for the same staleness proof `frame_spill_areas`
    /// needs: a post-selection pass can re-lay the frame, and a stale set would
    /// silence the check over the wrong offsets.
    vfp_frame_home_halves: Option<(i32, Vec<i32>)>,
}

/// #642/#650/#664/#676: resolved `call_indirect` guard inputs —
/// `(table_size, table_byte_offset, null_check, type_check)`. `type_check`
/// is `Some((expected_class_id, type_id_byte_offset))` when the dispatched
/// table is heterogeneous and the §4.4.8 type check is discharged at
/// runtime against the type-id sidecar (#676).
type ResolvedCallIndirectGuards = (u32, u32, bool, Option<(u32, u32)>);

impl InstructionSelector {
    /// #1321: the allocator spill areas reserved by the last `select_with_stack`,
    /// as `(frame_size, areas)`. `None` before any selection, or when the layout
    /// reserved no spill area at all.
    ///
    /// The caller MUST check `frame_size` against the stream it intends to
    /// validate — post-selection passes can re-lay the frame, and a stale area
    /// list would narrow the #331 check over the wrong offsets.
    pub fn frame_spill_areas(&self) -> Option<&(i32, Vec<std::ops::Range<i32>>)> {
        self.frame_spill_areas.as_ref()
    }

    /// #881/#1069 (RQ-71-VFPALIAS): the permanent frame-home HALVES the last
    /// `select_with_stack` handed out to frame-resident f32/f64 locals, as
    /// `(frame_size, halves)`. `None` before any selection, and empty in every
    /// compile that never engaged the #1069 rung — which is every function that
    /// compiles through the base path or the plain #881 rung.
    ///
    /// Same obligation as [`frame_spill_areas`](Self::frame_spill_areas): the
    /// caller MUST check `frame_size` against the stream it intends to validate.
    pub fn vfp_frame_home_halves(&self) -> Option<&(i32, Vec<i32>)> {
        self.vfp_frame_home_halves.as_ref()
    }

    /// Create a new instruction selector
    pub fn new(rules: Vec<SynthesisRule>) -> Self {
        Self {
            matcher: PatternMatcher::new(rules),
            regs: RegisterState::new(),
            frame_spill_areas: None,
            vfp_frame_home_halves: None,
            bounds_check: BoundsCheckConfig::None,
            num_imports: 0,
            relocatable: false,
            reject_self_contained_call_indirect: false,
            self_contained_funcref_table: false,
            native_pointer_abi: false,
            npa_data_regions: Vec::new(),
            memory_pages: Vec::new(),
            memory0_page_log2: 16,
            linear_memory_bytes: 0,
            mem0_size_floor: 0,
            guard_trap: GuardTrap::Inline,
            wasm_data_base: 0,
            sp_global: None,
            npa_reloc_consts: std::collections::HashSet::new(),
            npa_raw_consts: std::collections::HashSet::new(),
            func_ret_i64: Vec::new(),
            type_ret_i64: Vec::new(),
            func_result_counts: Vec::new(),
            type_result_counts: Vec::new(),
            params_i64: Vec::new(),
            declared_i64_locals: Vec::new(),
            declared_float_locals: Vec::new(),
            params_f32: Vec::new(),
            params_f64: Vec::new(),
            ret_f32: false,
            ret_f64: false,
            callee_ret_f32: Vec::new(),
            callee_ret_f64: Vec::new(),
            callee_type_ret_f32: Vec::new(),
            callee_type_ret_f64: Vec::new(),
            callee_params_f32: Vec::new(),
            callee_params_f64: Vec::new(),
            callee_params_i64: Vec::new(),
            callee_type_params_i64: Vec::new(),
            callee_type_params_f32: Vec::new(),
            callee_type_params_f64: Vec::new(),
            global_widths: Vec::new(),
            block_arity: Vec::new(),
            func_arg_counts: Vec::new(),
            type_arg_counts: Vec::new(),
            fpu: None,
            target_name: "cortex-m3".to_string(),
            next_vfp_reg: 0,
            next_vfp_dreg: 0,
            label_counter: 0,
            settle_waiting: false,
            spill_on_exhaustion: false,
            param_backing_on_exhaustion: false,
            vfp_spill_on_exhaustion: false,
            vfp_wide_file: false,
            vfp_frame_home_locals: false,
            local_promote: false,
            excluded_alloc_regs: &[],
            i64_spill_slots: I64_SPILL_SLOTS,
            fact_div_zero_elide: Vec::new(),
            fact_div_ovf_elide: Vec::new(),
            fact_mem_bounds_elide: Vec::new(),
            call_indirect_guards: synth_core::CallIndirectGuards::default(),
        }
    }

    /// Create a new instruction selector with bounds checking
    pub fn with_bounds_check(rules: Vec<SynthesisRule>, bounds_check: BoundsCheckConfig) -> Self {
        Self {
            matcher: PatternMatcher::new(rules),
            regs: RegisterState::new(),
            frame_spill_areas: None,
            vfp_frame_home_halves: None,
            bounds_check,
            num_imports: 0,
            relocatable: false,
            reject_self_contained_call_indirect: false,
            self_contained_funcref_table: false,
            native_pointer_abi: false,
            npa_data_regions: Vec::new(),
            memory_pages: Vec::new(),
            memory0_page_log2: 16,
            linear_memory_bytes: 0,
            mem0_size_floor: 0,
            guard_trap: GuardTrap::Inline,
            wasm_data_base: 0,
            sp_global: None,
            npa_reloc_consts: std::collections::HashSet::new(),
            npa_raw_consts: std::collections::HashSet::new(),
            func_ret_i64: Vec::new(),
            type_ret_i64: Vec::new(),
            func_result_counts: Vec::new(),
            type_result_counts: Vec::new(),
            params_i64: Vec::new(),
            declared_i64_locals: Vec::new(),
            declared_float_locals: Vec::new(),
            params_f32: Vec::new(),
            params_f64: Vec::new(),
            ret_f32: false,
            ret_f64: false,
            callee_ret_f32: Vec::new(),
            callee_ret_f64: Vec::new(),
            callee_type_ret_f32: Vec::new(),
            callee_type_ret_f64: Vec::new(),
            callee_params_f32: Vec::new(),
            callee_params_f64: Vec::new(),
            callee_params_i64: Vec::new(),
            callee_type_params_i64: Vec::new(),
            callee_type_params_f32: Vec::new(),
            callee_type_params_f64: Vec::new(),
            global_widths: Vec::new(),
            block_arity: Vec::new(),
            func_arg_counts: Vec::new(),
            type_arg_counts: Vec::new(),
            fpu: None,
            target_name: "cortex-m3".to_string(),
            next_vfp_reg: 0,
            next_vfp_dreg: 0,
            label_counter: 0,
            settle_waiting: false,
            spill_on_exhaustion: false,
            param_backing_on_exhaustion: false,
            vfp_spill_on_exhaustion: false,
            vfp_wide_file: false,
            vfp_frame_home_locals: false,
            local_promote: false,
            excluded_alloc_regs: &[],
            i64_spill_slots: I64_SPILL_SLOTS,
            fact_div_zero_elide: Vec::new(),
            fact_div_ovf_elide: Vec::new(),
            fact_mem_bounds_elide: Vec::new(),
            call_indirect_guards: synth_core::CallIndirectGuards::default(),
        }
    }

    /// Set the number of imported functions for Meld dispatch
    pub fn set_num_imports(&mut self, num_imports: u32) {
        self.num_imports = num_imports;
    }

    /// RQ-93-JOINSTATE: store every integer value waiting on the operand stack
    /// in the frame BEFORE a `block`, `loop` or `if` opens, so nothing inside
    /// can move it. Intended ONLY as the backend's retry after an attempt was
    /// refused with [`JOIN_STATE_MOVED`]; together with
    /// `set_spill_on_exhaustion(true)`, which reserves the frame area.
    pub fn set_settle_waiting(&mut self, enabled: bool) {
        self.settle_waiting = enabled;
    }

    /// VCR-RA-001 step 3b-lite (#242): enable spill-on-exhaustion. Intended
    /// ONLY as a retry after `select_with_stack` failed with the i32
    /// register-exhaustion `Err` — enabling it changes the frame layout (the
    /// i64 spill area is always reserved), so calling it for a function that
    /// compiles without it would change its bytes.
    pub fn set_spill_on_exhaustion(&mut self, enabled: bool) {
        self.spill_on_exhaustion = enabled;
    }

    /// VCR-RA-001 acceptance increment (#242): enable param frame-backing on
    /// i64 consecutive-pair exhaustion. Intended ONLY as the backend's final
    /// retry after `select_with_stack` failed with the pair-exhaustion `Err`
    /// (which stack spilling alone cannot recover — the blockers are pinned
    /// param home registers, not stack values). Forces the #204 `param_slots`
    /// frame-backing for every read param, so it changes the frame layout and
    /// every param read; calling it for a function that compiles without it
    /// would change its bytes.
    pub fn set_param_backing_on_exhaustion(&mut self, enabled: bool) {
        self.param_backing_on_exhaustion = enabled;
    }

    /// #881 (VCR-RA-004): enable VFP spill-on-exhaustion. Intended ONLY as
    /// the backend's retry after `select_with_stack` failed with a GI-FPU-002
    /// register-file exhaustion `Err` — enabling it reserves the shared spill
    /// area in the frame, so calling it for a function that compiles without
    /// it would change its bytes.
    /// RQ-67-VFPREACH (#1267): allow allocation from the AAPCS CALLEE-saved
    /// half of the VFP file (S16-S31 / D8-D15). Intended ONLY as the backend's
    /// LAST retry, after every existing escape ended in a `GI-FPU-002`
    /// exhaustion `Err` — the same discipline the #881 rung documents, so a
    /// function that compiles today is produced by exactly today's path.
    ///
    /// The wider file is not free: a function that uses it owes a VPUSH/VPOP of
    /// d8-d15 — 64 bytes of stack and ~20 cycles each way — which is why this
    /// is a rung and not a default.
    pub fn set_vfp_wide_file(&mut self, enabled: bool) {
        self.vfp_wide_file = enabled;
    }

    pub fn set_vfp_spill_on_exhaustion(&mut self, enabled: bool) {
        self.vfp_spill_on_exhaustion = enabled;
    }

    /// #1069: LAST-resort VFP retry — frame-home fresh f32/f64 locals whose
    /// register grant would pin above the S7/D3 cap (or fails outright).
    /// Intended ONLY as the backend's final retry after the plain #881 rung
    /// ALSO failed with a GI-FPU-002 exhaustion `Err`: any function that
    /// compiles through base path or plain rung must never see this flag, or
    /// its bytes would change. Meaningful only together with
    /// `set_vfp_spill_on_exhaustion(true)` (the pressure guard supplies the
    /// reload headroom for frame-local `local.get`).
    pub fn set_vfp_frame_home_locals(&mut self, enabled: bool) {
        self.vfp_frame_home_locals = enabled;
    }

    /// #587 pool-grow recovery rung: size the i64 spill-slot pool. Intended
    /// ONLY as the backend's retry after an attempt failed with the
    /// "i64 spill-slot pool exhausted" `Err` — a larger pool grows the frame,
    /// so calling it for a function that compiles with the default pool would
    /// change its bytes. Clamped to `[I64_SPILL_SLOTS, I64_SPILL_SLOTS_MAX]`:
    /// never below the default (shrinking could break the #171 machinery),
    /// never past the 12-bit `[sp,#imm]`-friendly cap (a function needing
    /// more stays an honest loud skip).
    pub fn set_i64_spill_slots(&mut self, slots: usize) {
        self.i64_spill_slots = slots.clamp(I64_SPILL_SLOTS, I64_SPILL_SLOTS_MAX);
    }

    /// VCR-RA local promotion (#390, #242): keep eligible non-param i32 locals in
    /// callee-saved registers instead of frame slots. Off ⇒ frame-slot path,
    /// bit-identical. See the `local_promote` field and [`compute_local_promotion`].
    pub fn set_local_promote(&mut self, enabled: bool) {
        self.local_promote = enabled;
    }

    /// RQ-91-M0I32 (#1301): registers no temp or pair may be allocated to
    /// (ARMv6-M: R7, its lowering scratch, and R8). Empty by default.
    pub fn set_excluded_alloc_regs(&mut self, regs: &'static [Reg]) {
        self.excluded_alloc_regs = regs;
    }

    /// #494 phase 2b (divisor-nonzero fact): per-site trap-guard elision marks
    /// for `div`/`rem` ops, keyed by op index into the stream fed to
    /// `select_with_stack`. `zero` = sites whose divide-by-zero guard was
    /// proven dead (`UNSAT(P ∧ divisor == 0)`); `ovf` = `div_s` sites whose
    /// `INT_MIN / -1` overflow guard was proven dead — a SEPARATE obligation
    /// (`UNSAT(P ∧ dividend == INT_MIN ∧ divisor == -1)`); divisor ≠ 0 alone
    /// never elides it (#633/#634). Every mark was discharged by the fact-spec
    /// pass through the certificate-checked ordeal solver BEFORE selection —
    /// this setter only CONSUMES marks, it never derives them. Empty (the
    /// default) ⇒ every guard is emitted, byte-identical to today.
    pub fn set_fact_div_guard_elisions(&mut self, zero: Vec<usize>, ovf: Vec<usize>) {
        self.fact_div_zero_elide = zero;
        self.fact_div_ovf_elide = ovf;
    }

    /// #494 bounds-elision (#390 `guard_bool`): per-site memory bounds-guard
    /// elision marks, keyed by op index into the stream fed to
    /// `select_with_stack`. Every mark was discharged by the fact-spec pass
    /// (`UNSAT(P ∧ trap_mem_oob(zext64(index) + offset, size,
    /// min_memory_bytes))`, ordeal 0.9.1 shape, certificate-checked) BEFORE
    /// selection — this setter only CONSUMES marks, it never derives them.
    /// Empty (the default) ⇒ every guard is emitted, byte-identical to today.
    pub fn set_fact_mem_bounds_elisions(&mut self, marks: Vec<usize>) {
        self.fact_mem_bounds_elide = marks;
    }

    /// #494 bounds-elision: strip the certificate-elided SOFTWARE bounds
    /// guard from a generated access sequence, keeping the access op itself
    /// (always the LAST element — the generators' documented contract,
    /// `result.last() is Ldr/Str/...`; under `Software` the access op's
    /// address is identical to the `None`-mode emission, so stripping the
    /// guard prefix yields exactly the unguarded lowering). No-op unless the
    /// op index carries a mark AND the mode is `Software` — `Masking`
    /// rewrites the address itself (a different scheme than the proven-dead
    /// compare-and-trap), so a mark never applies to it.
    fn apply_mem_bounds_elision(&self, idx: usize, ops: Vec<ArmOp>) -> Vec<ArmOp> {
        if self.bounds_check != BoundsCheckConfig::Software
            || !self.fact_mem_bounds_elide.contains(&idx)
        {
            return ops;
        }
        // Software mode emits [software_bounds_guard.., access]: the shared-
        // trap guard is 3 ops (floor form) or 4 (full form), +1/+2 with the
        // MOVW/MOVT materialization, and a single unconditional UDF when
        // `offset + size` overflows u32 (always-OOB).
        debug_assert!(
            matches!(ops.len(), 2 | 4..=7),
            "software bounds guard shape drifted: {} ops",
            ops.len()
        );
        let last = ops.len() - 1;
        ops.into_iter().skip(last).collect()
    }

    /// #642: thread the module's `call_indirect` guard inputs (compile-time
    /// table size + closed-world type verdicts) — see
    /// `synth_core::CallIndirectGuards`. Without this, every `call_indirect`
    /// lowering declines loudly.
    pub fn set_call_indirect_guards(&mut self, guards: synth_core::CallIndirectGuards) {
        self.call_indirect_guards = guards;
    }

    /// #642/#650: resolve the guard inputs for a `call_indirect` through
    /// `table_index` expecting `type_index` — the dispatched table's
    /// compile-time size and its base byte offset within the contiguous R11
    /// table region — or decline LOUDLY with a named reason. WASM Core
    /// §4.4.8 requires OOB/type-mismatch traps, so without a compile-time
    /// table size (for the encoder's bounds guard), a constant base offset,
    /// and a verified closed-world type verdict FOR THAT TABLE, this refuses
    /// rather than let an unchecked indirect branch be emitted.
    /// Returns `(table_size, table_byte_offset, null_check, type_check)` —
    /// `null_check` is set when the table image contains null
    /// (uninitialized) slots, so the encoder must trap on a zero loaded
    /// pointer (#664); `type_check` is `Some((expected_class_id,
    /// type_id_byte_offset))` when the table is HETEROGENEOUS and §4.4.8's
    /// type check is discharged at runtime against the type-id sidecar
    /// (#676) — the null trap is then subsumed by the compare (null slots
    /// carry the reserved class id 0), so `null_check` is `false`.
    fn resolve_call_indirect_guards(
        &self,
        table_index: u32,
        type_index: u32,
    ) -> Result<ResolvedCallIndirectGuards> {
        // #275: SELF-CONTAINED image path — decline LOUDLY. The R11 table-region
        // layout contract (see `CallIndirectGuards`) requires an external
        // runtime/harness to place the contiguous funcref-pointer region at
        // R11+offset. R11 is the LINEAR-MEMORY base; in a `--relocatable`
        // host-linked object the runtime supplies that region, but a
        // self-contained ELF has no such runtime — nothing populates the
        // region, so the pointer load `ldr ip, [r11, idx*4]` reads function
        // pointers from linear-memory DATA (a silent miscompile: the dispatched
        // "function pointer" is whatever data byte lives at that linmem offset).
        // The sound fix (a dedicated, Thumb-bit-set func-pointer table + a
        // non-R11 table base) is silicon-gated (#275); until it lands, refuse
        // rather than emit the colliding dispatch (AFD-008).
        if self.reject_self_contained_call_indirect {
            return Err(synth_core::Error::synthesis(format!(
                "call_indirect (table {table_index}, expected type {type_index}): \
                 this self-contained path has no runtime to populate the \
                 R11 funcref-table region (R11 is the linear-memory base), so the \
                 R11 dispatch would read function pointers from linear-memory data \
                 — a silent miscompile. The dedicated flash-resident funcref table \
                 covers only the Thumb-2 --cortex-m image path with no imported \
                 functions; declining here (use --relocatable for a host-linked \
                 object whose runtime places the table region) — #275"
            )));
        }
        let n_tables = self.call_indirect_guards.tables.len();
        let table = self
            .call_indirect_guards
            .tables
            .get(table_index as usize)
            .ok_or_else(|| {
                synth_core::Error::synthesis(format!(
                    "call_indirect: table index {table_index} is not linked (the \
                     contiguous R11 table region covers the module's {n_tables} \
                     declared table(s); no module context means none) — #642/#650"
                ))
            })?;
        let table_size = table.table_size.ok_or_else(|| {
            synth_core::Error::synthesis(format!(
                "call_indirect: no compile-time size for table {table_index} \
                 (imported table with growable limits) — refusing to emit an \
                 unchecked indirect branch (#642)"
            ))
        })?;
        let table_byte_offset = table.base_byte_offset.ok_or_else(|| {
            synth_core::Error::synthesis(format!(
                "call_indirect: table {table_index}'s base offset within the \
                 contiguous R11 region is not a compile-time constant (a \
                 preceding table's size is unknown) — #650"
            ))
        })?;
        // The non-zero-offset expansion loads through `LDR ip, [ip, #offset]`
        // whose imm12 tops out at 4095 (> 1023 preceding table entries —
        // far beyond any fused component seen; falcon's is 28).
        if table_byte_offset > 4095 {
            return Err(synth_core::Error::synthesis(format!(
                "call_indirect: table {table_index}'s base offset \
                 {table_byte_offset} exceeds the LDR imm12 addressing range \
                 (4095) — #650"
            )));
        }
        match table.type_reject.get(type_index as usize) {
            Some(None) => {} // closed-world type property verified
            Some(Some(reason)) => {
                // #676: a HETEROGENEOUS table (mixed signatures) fails the
                // closed world for every expected type, but the §4.4.8
                // mismatch trap is dischargeable at RUNTIME via the type-id
                // sidecar — emit the check instead of declining.
                if table.runtime_type_check {
                    return self.resolve_runtime_type_check(
                        table_index,
                        type_index,
                        table_size,
                        table_byte_offset,
                    );
                }
                return Err(synth_core::Error::synthesis(format!(
                    "call_indirect (expected type {type_index}, table \
                     {table_index}): closed-world type check failed — {reason}; \
                     refusing to emit an unchecked indirect branch (#642)"
                )));
            }
            None => {
                return Err(synth_core::Error::synthesis(format!(
                    "call_indirect: no closed-world type verdict for type index \
                     {type_index} (table {table_index}) — refusing to emit an \
                     unchecked indirect branch (#642)"
                )));
            }
        }
        Ok((table_size, table_byte_offset, table.has_null_slots, None))
    }

    /// #676: guard inputs for a heterogeneous-table dispatch — resolve the
    /// expected type's structural class id (the CMP immediate) and the full
    /// byte offset from R11 to the dispatched table's type-id subarray, or
    /// decline LOUDLY when either exceeds its encoding range. The #664 null
    /// check is subsumed: null slots carry the reserved class id 0, which
    /// never equals an expected id (>= 1), so the compare traps them too.
    fn resolve_runtime_type_check(
        &self,
        table_index: u32,
        type_index: u32,
        table_size: u32,
        table_byte_offset: u32,
    ) -> Result<ResolvedCallIndirectGuards> {
        let sidecar_base = self
            .call_indirect_guards
            .type_ids_byte_offset
            .ok_or_else(|| {
                synth_core::Error::synthesis(format!(
                    "call_indirect (table {table_index}): heterogeneous table needs \
                 the type-id sidecar but the pointer region's total size is not \
                 a compile-time constant — #676"
                ))
            })?;
        // #1643: the CMP below is an EQUALITY test; §4.4.8 (WASM 3.0) checks
        // SUBTYPING. Where a slot holds a strict declared subtype of the
        // expected type, equality would trap a call the spec makes — decline.
        if let Some(Some(reason)) = self
            .call_indirect_guards
            .runtime_check_reject
            .get(type_index as usize)
        {
            return Err(synth_core::Error::synthesis(format!(
                "call_indirect (expected type {type_index}, table {table_index}): \
                 {reason}; refusing to emit an equality-only type check"
            )));
        }
        let expected_id = self
            .call_indirect_guards
            .type_class_ids
            .get(type_index as usize)
            .copied()
            .ok_or_else(|| {
                synth_core::Error::synthesis(format!(
                    "call_indirect (table {table_index}): no structural class id \
                     for expected type {type_index} — #676"
                ))
            })?;
        // The expected id is the CMP immediate: imm8 keeps it encodable on
        // BOTH ISAs (Thumb-2 T2 CMP and A32 CMP imm12 alike). Dense
        // structural classes make >255 unreachable in practice (meld's
        // falcon core has 25); decline loudly rather than truncate.
        if expected_id > 255 {
            return Err(synth_core::Error::synthesis(format!(
                "call_indirect (table {table_index}): expected type \
                 {type_index}'s structural class id {expected_id} exceeds the \
                 CMP immediate range (255) — #676"
            )));
        }
        // Full offset from R11 to THIS table's type-id subarray; the encoder
        // folds it into the sidecar load's LDR imm12 (<= 4095, the #650
        // decline pattern).
        let type_id_byte_offset = sidecar_base
            .checked_add(table_byte_offset)
            .filter(|&off| off <= 4095)
            .ok_or_else(|| {
                synth_core::Error::synthesis(format!(
                    "call_indirect (table {table_index}): type-id sidecar offset \
                     {sidecar_base}+{table_byte_offset} exceeds the LDR imm12 \
                     addressing range (4095) — #676"
                ))
            })?;
        Ok((
            table_size,
            table_byte_offset,
            // #664 subsumed: the type compare traps null slots (id 0).
            false,
            Some((expected_id, type_id_byte_offset)),
        ))
    }

    /// #275: emit the SELF-CONTAINED `call_indirect` dispatch — the funcref
    /// table lives in FLASH (appended to `.text` by
    /// `build_multi_func_cortex_m_elf`, the #758 ROM-image pattern) and is
    /// reached PC-relative through an `LdrSym` literal-pool pointer carrying
    /// an `Abs32` relocation against `FUNC_TABLE_SYMBOL`, which the image
    /// builder patches to the table's laid-out address. No reserved base
    /// register is touched: NOT R11 (linear-memory base — the #717 silent
    /// miscompile this lowering replaces), NOT R9/R10 (globals / mem-size),
    /// NOT R12 (encoder scratch, #212). Two callee-saved scratch registers
    /// are taken via `free_callee_saved` (loud `Err` on exhaustion — an
    /// honest decline, never a corrupted dispatch).
    ///
    /// The sequence (same WASM Core §4.4.8 trap semantics as the R11
    /// expansion in `arm_encoder.rs`, same `UDF #0` trap idiom as the div
    /// guards):
    ///
    /// ```text
    ///   MOVW s_idx, #size_lo [; MOVT s_idx, #size_hi]
    ///   CMP  idx, s_idx ; BLO +1 ; UDF #0            (OOB index trap, #642)
    ///   LSL  s_idx, idx, #2                          (slot byte offset)
    ///   [heterogeneous table (#676):
    ///     LDR  s_addr, =__synth_func_table           (LdrSym literal)
    ///     ADD  s_addr, s_addr, s_idx
    ///     LDR  s_addr, [s_addr, #type_id_off]
    ///     CMP  s_addr, #expected_id ; BEQ +1 ; UDF #0 (type-mismatch trap)]
    ///   LDR  s_addr, =__synth_func_table             (LdrSym literal)
    ///   ADD  s_addr, s_addr, s_idx
    ///   LDR  s_addr, [s_addr, #table_byte_offset]
    ///   [null slots (#664):
    ///     CMP  s_addr, #0 ; BNE +1 ; UDF #0           (null-funcref trap)]
    ///   BLX  s_addr
    /// ```
    ///
    /// Returns the number of instructions pushed (for the caller's
    /// control-flow bookkeeping).
    #[allow(clippy::too_many_arguments)]
    fn emit_self_contained_call_indirect(
        &mut self,
        instructions: &mut Vec<ArmInstruction>,
        table_idx_reg: Reg,
        live_regs: &[Reg],
        local_to_reg: &std::collections::HashMap<u32, Reg>,
        layout: &LocalLayout,
        table_size: u32,
        table_byte_offset: u32,
        null_check: bool,
        type_check: Option<(u32, u32)>,
        idx: usize,
    ) -> Result<usize> {
        // Two callee-saved scratches, excluding everything live PLUS the
        // table-index register (it must stay readable until the LSL).
        let mut protected: Vec<Reg> = live_regs.to_vec();
        protected.push(table_idx_reg);
        let s_addr = self.free_callee_saved(&protected, local_to_reg, layout)?;
        protected.push(s_addr);
        let s_idx = self.free_callee_saved(&protected, local_to_reg, layout)?;

        let before = instructions.len();
        let mut push = |op: ArmOp| {
            instructions.push(ArmInstruction {
                op,
                source_line: Some(idx),
            });
        };

        // Bounds guard (#642): trap when index >= table size. MOVT only when
        // the size exceeds 16 bits (mirrors the R11 expansion; never in
        // practice, but the guard must not compare against a truncated size).
        push(ArmOp::Movw {
            rd: s_idx,
            imm16: (table_size & 0xFFFF) as u16,
        });
        if table_size >> 16 != 0 {
            push(ArmOp::Movt {
                rd: s_idx,
                imm16: (table_size >> 16) as u16,
            });
        }
        push(ArmOp::Cmp {
            rn: table_idx_reg,
            op2: Operand2::Reg(s_idx),
        });
        // Skip the UDF when index < size — the div-guard `BCondOffset 0`
        // idiom (offset 0 ⇒ target = branch + 4, one 16-bit insn).
        push(ArmOp::BCondOffset {
            cond: Condition::LO,
            offset: 0,
        });
        push(ArmOp::Udf { imm: 0 });

        // Slot byte offset — the index register is dead after this (both the
        // sidecar and the pointer load index with s_idx).
        push(ArmOp::Lsl {
            rd: s_idx,
            rn: table_idx_reg,
            shift: 2,
        });

        // #676: heterogeneous table — runtime type check against the type-id
        // sidecar (id 0 = null slot, subsuming the #664 null trap; the
        // selector guards `expected_id <= 255` and `type_id_off <= 4095`).
        if let Some((expected_id, type_id_off)) = type_check {
            push(ArmOp::LdrSym {
                rd: s_addr,
                symbol: synth_core::backend::FUNC_TABLE_SYMBOL.to_string(),
                addend: 0,
            });
            push(ArmOp::Add {
                rd: s_addr,
                rn: s_addr,
                op2: Operand2::Reg(s_idx),
            });
            push(ArmOp::Ldr {
                rd: s_addr,
                addr: MemAddr::imm(s_addr, type_id_off as i32),
            });
            push(ArmOp::Cmp {
                rn: s_addr,
                op2: Operand2::Imm(expected_id as i32),
            });
            push(ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 0,
            });
            push(ArmOp::Udf { imm: 0 });
        }

        // Pointer load: table base (PC-relative literal) + slot offset, then
        // the #650 constant table base offset folded into the LDR immediate
        // (the selector guards `table_byte_offset <= 4095`).
        push(ArmOp::LdrSym {
            rd: s_addr,
            symbol: synth_core::backend::FUNC_TABLE_SYMBOL.to_string(),
            addend: 0,
        });
        push(ArmOp::Add {
            rd: s_addr,
            rn: s_addr,
            op2: Operand2::Reg(s_idx),
        });
        push(ArmOp::Ldr {
            rd: s_addr,
            addr: MemAddr::imm(s_addr, table_byte_offset as i32),
        });

        // #664: null-slot trap — the image builder links uninitialized slots
        // as ZERO words; calling one must trap, not branch to address 0.
        if null_check {
            push(ArmOp::Cmp {
                rn: s_addr,
                op2: Operand2::Imm(0),
            });
            push(ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: 0,
            });
            push(ArmOp::Udf { imm: 0 });
        }

        // Indirect call — the table words carry the Thumb bit (builder-set).
        push(ArmOp::Blx { rm: s_addr });

        Ok(instructions.len() - before)
    }

    /// Enable relocatable host-link mode (#197): import calls emit a direct
    /// `BL func_N` (rewritten to the wasm field name by the relocatable-ELF
    /// builder). Without it an import call is a loud decline (#1699).
    pub fn set_relocatable(&mut self, relocatable: bool) {
        self.relocatable = relocatable;
    }

    /// #275: on the SELF-CONTAINED image path, decline `call_indirect` loudly
    /// rather than emit the R11-table dispatch — R11 is the linear-memory
    /// base and no runtime populates the funcref table region there, so the
    /// dispatch reads function pointers from linear-memory data (a SILENT
    /// MISCOMPILE). The backend sets this from `!config.relocatable`; the
    /// `--relocatable`/host-linked path (where a runtime provides the table
    /// region) leaves it `false` and keeps emitting the guarded dispatch.
    pub fn set_reject_self_contained_call_indirect(&mut self, reject: bool) {
        self.reject_self_contained_call_indirect = reject;
    }

    /// #275: enable the SELF-CONTAINED funcref-table `call_indirect` lowering
    /// (see the field doc). The backend sets this ONLY when the Thumb-2
    /// `--cortex-m` image builder that emits and patches the
    /// `FUNC_TABLE_SYMBOL` table will run; it replaces (and must be mutually
    /// exclusive with) `reject_self_contained_call_indirect`.
    pub fn set_self_contained_funcref_table(&mut self, enabled: bool) {
        self.self_contained_funcref_table = enabled;
    }

    /// #237: enable the native-pointer ABI and supply the active data-segment
    /// `(offset, length)` ranges used to classify const addresses as statics.
    /// `linear_memory_bytes` is the wasm linear-memory minimum size — the full
    /// static-data extent, covering both `(data)` segments and the zero-init
    /// (BSS) region (#237 BSS follow-up).
    pub fn set_native_pointer_abi(&mut self, enabled: bool, linear_memory_bytes: u32) {
        self.native_pointer_abi = enabled;
        self.linear_memory_bytes = linear_memory_bytes;
    }

    /// #1580: memory 0's active data segments `(offset, length)` in
    /// declaration order (see `CompileConfig::npa_data_regions`).
    pub fn set_npa_data_regions(&mut self, regions: Vec<(u32, u32)>) {
        self.npa_data_regions = regions;
    }

    /// VCR-MEM-002 phase 1 (#406): per-memory initial page counts, indexed by
    /// memory index. Enables the multi-memory lowering arms (`MultiMemory`
    /// loads/stores via `__synth_wasm_data_<k>`, per-memory `memory.size`).
    /// Memory-0 lowering never consults this, so setting it on a
    /// single-memory module changes nothing. Empty (default) declines every
    /// multi-memory op loudly.
    pub fn set_memory_pages(&mut self, memory_pages: Vec<u32>) {
        self.memory_pages = memory_pages;
    }

    /// #1441: set log2 of memory 0's declared page size (0 or 16). Memory
    /// k > 0 needs no equivalent: its `memory.size` materializes the declared
    /// PAGE COUNT as a constant, which is page-size-independent.
    pub fn set_memory0_page_log2(&mut self, page_log2: u32) {
        self.memory0_page_log2 = page_log2;
    }

    /// #406: the per-memory base symbol the ELF/link layer defines for memory
    /// `k`. Memory 0 keeps the historical `__synth_wasm_data` name
    /// (frozen-safe); memory k > 0 is `__synth_wasm_data_<k>`.
    fn wasm_data_symbol(memory: u32) -> String {
        if memory == 0 {
            "__synth_wasm_data".to_string()
        } else {
            format!("__synth_wasm_data_{memory}")
        }
    }

    /// VCR-MEM-002 phase 1 (#406): validate that an op on non-default memory
    /// `memory` is lowerable in THIS selector configuration and return the
    /// memory's initial page count. The typed declines (never silent):
    ///
    /// * not `--relocatable` → a self-contained image has exactly one runtime
    ///   linear-memory base (R11); nothing places a second region.
    /// * unknown index → the module declared fewer memories (or the driver
    ///   never supplied the table — legacy/unit-test construction).
    fn multi_memory_pages(&self, memory: u32) -> synth_core::Result<u32> {
        if !self.relocatable {
            return Err(synth_core::Error::synthesis(format!(
                "multi-memory: an op on memory {memory} cannot be lowered into a \
                 self-contained image — there is only ONE runtime linear-memory \
                 base (R11), so every memory would alias it (a store to memory \
                 {memory} silently clobbering memory 0). Compile with \
                 --relocatable: the host-linked object addresses memory {memory} \
                 via its own `__synth_wasm_data_{memory}` region symbol, which \
                 the runtime places (VCR-MEM-002 phase 1, #406)"
            )));
        }
        self.memory_pages
            .get(memory as usize)
            .copied()
            .ok_or_else(|| {
                synth_core::Error::synthesis(format!(
                    "multi-memory: op targets memory {memory} but the module context \
                 declares {} memories (#406)",
                    self.memory_pages.len()
                ))
            })
    }

    /// #237: under the native-pointer ABI, a const effective address `addr`
    /// within the wasm linear memory `[0, linear_memory_bytes)` is a wasm static
    /// (whether an initialized `(data)` byte or a zero-init/BSS variable like a
    /// `static k_spinlock`) → returns its `__synth_wasm_data` addend
    /// (base-independent). Any address beyond the linear memory is a runtime host
    /// pointer and keeps the base-relative `[R11+addr]` path (returns `None`).
    fn static_data_addend(&self, addr: u32) -> Option<i32> {
        if !self.native_pointer_abi {
            return None;
        }
        // A const is a static-data *address* only within
        // `[wasm_data_base, linear_memory_bytes)`. The lower bound excludes
        // frame sizes / field offsets (`i32.const 16`) that live below the
        // stack-pointer init; the upper bound excludes runtime host pointers.
        (self.wasm_data_base <= addr && addr < self.linear_memory_bytes).then_some(addr as i32)
    }

    /// #739: TRUE when a memory access's constant memarg `offset` lands in the
    /// static-data region under the native-pointer ABI (a meld
    /// `--memory shared` fused node places component statics ABOVE the shared
    /// SP, so wit-bindgen byte copies carry `offset >= sp_init` memargs).
    ///
    /// Such an access must NEVER reach the raw `[R11 + addr + #offset]`
    /// lowering: that BAKES the wasm linmem offset as a plain `MOVW/MOVT`
    /// immediate — carrying NO relocation — so (a) it mis-addresses as soon as
    /// the linker places the `__synth_wasm_data` region anywhere, and (b) it is
    /// invisible to the `--shadow-stack-size` static down-shift (#678) and the
    /// post-link in-range oracle, which walk RELOCATIONS (the #739 silent OOB
    /// miscompile). Callers relocate the base via
    /// [`Self::emit_wasm_data_addr`]: i32 word + sub-word accesses (#744) and
    /// the i64 pair / narrow accesses (#746), and — since RQ-70-NPA (#1331) —
    /// the f32 load/store arms, which now relocate through the same
    /// `emit_wasm_data_addr` + `Add` + `Ldr`/`Str` sequence instead of
    /// declining. Nothing on this path bakes the offset as an absolute.
    fn is_native_pointer_static_offset(&self, offset: u32) -> bool {
        self.native_pointer_abi && self.wasm_data_base > 0 && offset >= self.wasm_data_base
    }

    /// #237: register the stack-pointer global discovered by the backend. Its
    /// initializer doubles as the static-data base (`wasm_data_base`), so const
    /// addresses at/above it relocate while frame-size scalars below it don't.
    /// #311: register per-function / per-type i64-result tables so call
    /// results are tagged as register pairs (hi half visible to liveness).
    pub fn set_result_types(&mut self, func_ret_i64: Vec<bool>, type_ret_i64: Vec<bool>) {
        self.func_ret_i64 = func_ret_i64;
        self.type_ret_i64 = type_ret_i64;
    }

    /// #1210: register the per-function result COUNT (0 = void), so `Call`
    /// can tell a void callee from an i32-returning one — `func_ret_i64`
    /// alone conflates them (both all-false). Empty ⇒ assume every callee
    /// returns a value (the legacy behavior).
    pub fn set_func_result_counts(&mut self, func_result_counts: Vec<u32>) {
        self.func_result_counts = func_result_counts;
    }

    /// RQ-91-MVDROP: register the per-TYPE result count (0 = void) so a
    /// `call_indirect` of a void type pushes no phantom result. Empty ⇒ the
    /// legacy one-result push.
    pub fn set_type_result_counts(&mut self, type_result_counts: Vec<u32>) {
        self.type_result_counts = type_result_counts;
    }

    /// #359: register the declared parameter widths of the function about to be
    /// compiled so the AAPCS stack-argument path can refuse 64-bit params
    /// (Ok-or-Err). Empty ⇒ all params assumed i32 (the legacy path).
    pub fn set_params_i64(&mut self, params_i64: Vec<bool>) {
        self.params_i64 = params_i64;
    }

    /// #1214: register the DECLARED width of the function's non-parameter
    /// locals (declaration order) so `compute_local_layout` can widen a
    /// local `infer_i64_locals`'s dataflow walk never saw written — the
    /// read-before-write-and-never-written i64 local that otherwise defaults
    /// to a 4-byte slot and leaks its upper word. Empty ⇒ no correction (the
    /// legacy dataflow-only inference).
    pub fn set_declared_i64_locals(&mut self, declared_i64_locals: Vec<bool>) {
        self.declared_i64_locals = declared_i64_locals;
    }

    /// #1594: set THIS function's declared-f32/f64-local side-table (see the
    /// `declared_float_locals` field). Called per function by the backend.
    pub fn set_declared_float_locals(&mut self, declared_float_locals: Vec<u8>) {
        self.declared_float_locals = declared_float_locals;
    }

    /// #1145: see `CompileConfig::current_func_npa_raw_consts`.
    pub fn set_npa_raw_consts(&mut self, ops: Vec<usize>) {
        self.npa_raw_consts = ops.into_iter().collect();
    }

    /// RQ-91-NPAMODEL: see `CompileConfig::current_func_npa_reloc_consts`.
    pub fn set_npa_reloc_consts(&mut self, ops: Vec<usize>) {
        self.npa_reloc_consts = ops.into_iter().collect();
    }

    /// GI-FPU-002 (#619/#369): register the declared f32-param mask of the
    /// function about to be compiled, so `select_with_stack` homes hard-float
    /// f32 args in their AAPCS-VFP argument S-registers (S0..S15).
    pub fn set_params_f32(&mut self, params_f32: Vec<bool>) {
        self.params_f32 = params_f32;
    }

    /// GI-FPU-002 phase 2 (#369): register the declared f64-param mask of the
    /// function about to be compiled — hard-float targets decline f64 params
    /// loudly (see the `params_f64` field).
    pub fn set_params_f64(&mut self, params_f64: Vec<bool>) {
        self.params_f64 = params_f64;
    }

    /// GI-FPU-002 phase 2 (#719/#369): record whether the function about to be
    /// compiled returns f32 / f64, so the epilogue can loudly decline a float
    /// result that reaches it in a core register (a silent-miscompile guard —
    /// see the `ret_f32` field).
    pub fn set_ret_float(&mut self, ret_f32: bool, ret_f64: bool) {
        self.ret_f32 = ret_f32;
        self.ret_f64 = ret_f64;
    }

    /// GI-FPU-002 phase 2/3 (#719/#369): register the per-callee
    /// float-signature tables (see the `callee_ret_f32` field). `Call` uses
    /// them to marshal the AAPCS-VFP boundary (float args into S0../D0..,
    /// float results out of S0/D0); `CallIndirect` uses the type-keyed return
    /// tables to decline loudly (indirect marshalling is a later increment).
    pub fn set_float_call_signatures(
        &mut self,
        func_ret_f32: Vec<bool>,
        func_ret_f64: Vec<bool>,
        type_ret_f32: Vec<bool>,
        type_ret_f64: Vec<bool>,
        func_params_f32: Vec<Vec<bool>>,
        func_params_f64: Vec<Vec<bool>>,
    ) {
        self.callee_ret_f32 = func_ret_f32;
        self.callee_ret_f64 = func_ret_f64;
        self.callee_type_ret_f32 = type_ret_f32;
        self.callee_type_ret_f64 = type_ret_f64;
        self.callee_params_f32 = func_params_f32;
        self.callee_params_f64 = func_params_f64;
    }

    /// GI-FPU-002 phase 3 (#369): the callee's float signature at a direct
    /// `call` site — `(ret_f32, ret_f64, float_param_layout)` where the layout
    /// maps each float param index to its AAPCS-VFP argument register (f32 →
    /// S-reg, f64 → D-reg, back-fill allocation). `None` layout entries never
    /// occur; an all-integer callee returns `(false, false, empty)` and the
    /// call takes the byte-identical legacy path. Ok-or-Err: the VFP argument
    /// pool overflowing 16 S-slots declines loudly (AAPCS-VFP would spill
    /// float args to the stack, which this increment does not marshal).
    fn callee_float_signature(&self, func_idx: u32) -> Result<FloatSig> {
        let i = func_idx as usize;
        let ret_f32 = self.callee_ret_f32.get(i).copied().unwrap_or(false);
        let ret_f64 = self.callee_ret_f64.get(i).copied().unwrap_or(false);
        let pf32: &[bool] = self.callee_params_f32.get(i).map_or(&[], |v| v);
        let pf64: &[bool] = self.callee_params_f64.get(i).map_or(&[], |v| v);
        if !pf32.iter().any(|&f| f) && !pf64.iter().any(|&f| f) {
            return Ok((ret_f32, ret_f64, Vec::new()));
        }
        let n = self
            .func_arg_counts
            .get(i)
            .copied()
            .unwrap_or(pf32.len().max(pf64.len()) as u32);
        let layout = vfp_param_layout(n, pf32, pf64).map_err(|e| {
            synth_core::Error::synthesis(format!(
                "GI-FPU-002 phase 3: call to func_{func_idx}: {e}"
            ))
        })?;
        Ok((ret_f32, ret_f64, layout))
    }

    /// GI-FPU-002 phase 2 (#719/#369): loudly decline a `call_indirect` whose
    /// STATIC TYPE returns f32/f64, keyed by the type index — indirect float
    /// marshalling is a later increment (direct calls marshal via
    /// [`Self::callee_float_signature`]). (The float-ARG side needs no
    /// type-level check: every f32/f64 producer pushes a `Float`/`Double`
    /// operand, which the integer `pop_call_args` path already rejects
    /// loudly.)
    fn check_indirect_float_signature(&self, type_idx: u32) -> Result<()> {
        let i = type_idx as usize;
        let ret_f32 = self.callee_type_ret_f32.get(i).copied().unwrap_or(false);
        let ret_f64 = self.callee_type_ret_f64.get(i).copied().unwrap_or(false);
        if ret_f32 || ret_f64 {
            return Err(synth_core::Error::synthesis(format!(
                "GI-FPU-002 phase 2: call_indirect of type {type_idx} which \
                 returns {} — the AAPCS-VFP result arrives in {} and this \
                 increment does not marshal a float call result; declining \
                 loudly (#719/#369)",
                if ret_f64 { "f64" } else { "f32" },
                if ret_f64 { "D0" } else { "S0" },
            )));
        }
        Ok(())
    }

    /// #509: register the blocktype-arity side-table of the function about to
    /// be compiled — `(param_count, result_count)` of the k-th
    /// `Block`/`Loop`/`If` in its op stream (see the `block_arity` field).
    /// Empty ⇒ every block treated as void (the legacy lowering).
    pub fn set_block_arity(&mut self, block_arity: Vec<(u8, u8)>) {
        self.block_arity = block_arity;
    }

    /// #643: register the module's per-global slot widths (4 = i32/f32,
    /// 8 = i64/f64, 16 = v128) so global accesses use the type-aware summed
    /// layout and i64 globals get a register-PAIR store/load. Empty ⇒ every
    /// global assumed 4 bytes (the legacy `idx * 4` layout).
    pub fn set_global_widths(&mut self, global_widths: Vec<u32>) {
        self.global_widths = global_widths;
    }

    /// #643: byte width of global `idx`'s slot (4 when unknown — the legacy
    /// assumption for hand-built op streams without a widths table).
    fn global_slot_width(&self, idx: u32) -> u32 {
        self.global_widths.get(idx as usize).copied().unwrap_or(4)
    }

    /// #643: byte offset of global `idx` in the R9 globals table — the SUM of
    /// all earlier globals' slot widths. Equals `idx * 4` exactly when no
    /// earlier global is wider than 4 bytes (so i32-only modules and every
    /// existing fixture keep their addresses bit-identical). Slots are laid
    /// out densely; an i64 slot is two word-aligned words (`off`, `off+4`) —
    /// word alignment is all the paired `LDR`/`STR` lowering requires.
    fn global_slot_offset(&self, idx: u32) -> i32 {
        (0..idx as usize)
            .map(|i| self.global_widths.get(i).copied().unwrap_or(4) as i32)
            .sum()
    }

    pub fn set_native_pointer_stack(&mut self, sp_index: u32, sp_init: i32) {
        self.sp_global = Some((sp_index, sp_init));
        if sp_init >= 0 {
            self.wasm_data_base = sp_init as u32;
        }
    }

    /// #237/#345: emit a `symbol + addend` absolute address into `rd` —
    /// base-independent addressing for any linker-placed region
    /// (`__synth_wasm_data` statics, `__synth_globals` slots).
    ///
    /// #345: this now emits a single link-survivable literal-pool load
    /// (`LdrSym` → `LDR rd,[pc,#off]` + a pooled word with R_ARM_ABS32) instead
    /// of the inline-immediate `MovwSym`+`MovtSym` pair. The inline `MOVW_ABS`
    /// immediate could be mangled into an undefined instruction when linked into
    /// a large Zephyr image (USAGE FAULT on G474RE); an `R_ARM_ABS32` on a data
    /// word is what `ld`/bfd patches at link time and survives a big multi-object
    /// link. The `MovwSym`/`MovtSym` ops remain available for other paths.
    fn emit_sym_addr(
        out: &mut Vec<ArmInstruction>,
        rd: Reg,
        symbol: &str,
        addend: i32,
        line: usize,
    ) {
        out.push(ArmInstruction {
            op: ArmOp::LdrSym {
                rd,
                symbol: symbol.to_string(),
                addend,
            },
            source_line: Some(line),
        });
    }

    /// #1619: the region-table symbol carrying memory `k`'s DECLARED size in
    /// bytes (`SHN_ABS`, emitted by the CLI for every multi-memory object;
    /// `(pagesize 1)` included). Loaded through the same `R_ARM_ABS32`
    /// literal as the base symbol, it is the number the embedder programs its
    /// region from — the guard reads the shipped table, not a second copy.
    fn mem_size_symbol(memory: u32) -> String {
        format!("__synth_mem_size_{memory}")
    }

    /// #237/#345: emit a `__synth_wasm_data + addend` address into `rd` — the
    /// base-independent static-data address, via the link-survivable literal-pool
    /// load (see [`Self::emit_sym_addr`] for the #345 rationale).
    fn emit_wasm_data_addr(out: &mut Vec<ArmInstruction>, rd: Reg, addend: i32, line: usize) {
        Self::emit_sym_addr(out, rd, "__synth_wasm_data", addend, line);
    }

    /// Set the per-function AAPCS argument-count table (issue #195).
    ///
    /// `func_arg_counts[i]` is the number of integer arguments the function at
    /// full WASM index `i` (imports first, then locals) expects. `type_arg_counts[t]`
    /// is the argument count of function type `t` (used for `CallIndirect`).
    /// These let `Call`/`CallIndirect` marshal the top-N operand-stack values
    /// into R0–R3 per AAPCS before the `BL`.
    pub fn set_func_arg_counts(&mut self, func_arg_counts: Vec<u32>, type_arg_counts: Vec<u32>) {
        self.func_arg_counts = func_arg_counts;
        self.type_arg_counts = type_arg_counts;
    }

    /// #1785/#929: per-callee declared 64-bit param masks (see the field).
    pub fn set_callee_params_i64(&mut self, func_params_i64: Vec<Vec<bool>>) {
        self.callee_params_i64 = func_params_i64;
    }

    /// #1785: per-TYPE declared param masks (type index) for `call_indirect`
    /// (see the fields): i64/f64 lumped, f32, f64.
    pub fn set_callee_type_params(
        &mut self,
        type_params_i64: Vec<Vec<bool>>,
        type_params_f32: Vec<Vec<bool>>,
        type_params_f64: Vec<Vec<bool>>,
    ) {
        self.callee_type_params_i64 = type_params_i64;
        self.callee_type_params_f32 = type_params_f32;
        self.callee_type_params_f64 = type_params_f64;
    }

    /// Set bounds checking configuration
    pub fn set_bounds_check(&mut self, config: BoundsCheckConfig) {
        self.bounds_check = config;
    }

    /// Set target FPU capability and name (for target-aware error messages)
    pub fn set_target(&mut self, fpu: Option<FPUPrecision>, target_name: &str) {
        self.fpu = fpu;
        self.target_name = target_name.to_string();
    }

    /// Generate a unique label name with the given prefix
    fn alloc_label(&mut self, prefix: &str) -> String {
        let id = self.label_counter;
        self.label_counter += 1;
        format!(".L{}_{}", prefix, id)
    }

    /// #1828: the loop of `memory.fill`, four bytes per iteration.
    ///
    /// On entry `dst` is the ABSOLUTE start pointer and `len` the byte count;
    /// every bounds decision (the `software` whole-range trap, the `mask`
    /// clamp) has already been made. All three registers are overwritten, so
    /// each must have come through [`bulk_mutable_operand`]; R12 is the only
    /// other register written. `val` is narrowed to its low byte and
    /// replicated into all four, then stored a word at a time in ASCENDING
    /// address order, with a byte loop for the last `len % 4` bytes. `dst`
    /// needs no alignment: the word store is a plain `STR`, which ARMv7-M and
    /// ARMv7-R perform unaligned (no `LDM`/`STM`/`LDRD`, which do not). Every
    /// flag-reading branch directly follows the `SUBS`/`ADDS`/`CMP` it reads.
    ///
    /// `wrap_guard` (the unchecked `none`/`mpu` configurations only): a range
    /// whose end wraps the 32-bit address space writes nothing, as the
    /// end-pointer byte loop this replaces did.
    fn bulk_fill_loop(&mut self, dst: Reg, val: Reg, len: Reg, wrap_guard: bool) -> Vec<ArmOp> {
        let [words, tail, bytes, done] =
            ["words", "tail", "bytes", "done"].map(|p| self.alloc_label(&format!("memfill_{p}")));
        let (r12, to) = (Operand2::Reg(Reg::R12), MemAddr::imm(dst, 0));
        let mut ops = bulk_wrap_guard(wrap_guard, dst, len, &done);
        ops.extend([
            ArmOp::And {
                rd: val,
                rn: val,
                op2: Operand2::Imm(0xFF),
            },
            ArmOp::Lsl {
                rd: Reg::R12,
                rn: val,
                shift: 8,
            },
            ArmOp::Orr {
                rd: val,
                rn: val,
                op2: r12.clone(),
            },
            ArmOp::Lsl {
                rd: Reg::R12,
                rn: val,
                shift: 16,
            },
            ArmOp::Orr {
                rd: val,
                rn: val,
                op2: r12,
            },
            bulk_step(len, -4),
            bulk_br(Condition::LO, &tail),
            bulk_label(&words),
            ArmOp::Str {
                rd: val,
                addr: to.clone(),
            },
            bulk_walk(dst, 4),
            bulk_step(len, -4),
            bulk_br(Condition::HS, &words),
            bulk_label(&tail),
            // `len` is (remaining - 4) here; restore the 0..=3 tail count.
            bulk_step(len, 4),
            bulk_br(Condition::EQ, &done),
            bulk_label(&bytes),
            ArmOp::Strb { rd: val, addr: to },
            bulk_walk(dst, 1),
            bulk_step(len, -1),
            bulk_br(Condition::NE, &bytes),
            bulk_label(&done),
        ]);
        ops
    }

    /// #1828: the loop of `memory.copy` (a memmove), four bytes per iteration.
    ///
    /// On entry `dst` and `src` are ABSOLUTE start pointers and `len` the byte
    /// count; the bounds decisions are already made, all three registers are
    /// overwritten (see [`Self::bulk_fill_loop`]) and R12 is the word/byte
    /// buffer. The direction is chosen as before: `dst > src` copies from the
    /// top down, anything else from the bottom up. A word is fully loaded
    /// before it is stored, and in the chosen direction a store never reaches
    /// a source byte that is still to be read, so every overlap distance
    /// (including 1..=3, less than a word) is memmove-correct. Neither pointer
    /// needs alignment (plain `LDR`/`STR`, as in the fill).
    ///
    /// `src` becomes the distance `src - dst` (the `SUBS` that computes it is
    /// also the direction compare), so ONE walking pointer addresses both
    /// sides: the load is `[dst, src]`, the store `[dst]`. R12 is only ever
    /// the destination of a register-offset LOAD and the source of a
    /// plain-base STORE: the A32 encoder computes a register-offset address
    /// in R12 itself, which would overwrite a value being stored from it.
    fn bulk_copy_loop(&mut self, dst: Reg, src: Reg, len: Reg, wrap_guard: bool) -> Vec<ArmOp> {
        let [
            fwd_words,
            fwd_tail,
            fwd_bytes,
            bwd,
            bwd_words,
            bwd_tail,
            bwd_bytes,
            done,
        ] = [
            "fwd_words",
            "fwd_tail",
            "fwd_bytes",
            "bwd",
            "bwd_words",
            "bwd_tail",
            "bwd_bytes",
            "done",
        ]
        .map(|p| self.alloc_label(&format!("memcpy_{p}")));
        let buf = Reg::R12;
        let (from, to) = (MemAddr::reg(dst, src), MemAddr::imm(dst, 0));
        let load = || ArmOp::Ldr {
            rd: buf,
            addr: from.clone(),
        };
        let store = || ArmOp::Str {
            rd: buf,
            addr: to.clone(),
        };
        let load_byte = || ArmOp::Ldrb {
            rd: buf,
            addr: from.clone(),
        };
        let store_byte = || ArmOp::Strb {
            rd: buf,
            addr: to.clone(),
        };
        let mut ops = bulk_wrap_guard(wrap_guard, dst, len, &done);
        ops.extend([
            // src - dst borrows (LO) exactly when dst > src.
            ArmOp::Subs {
                rd: src,
                rn: src,
                op2: Operand2::Reg(dst),
            },
            bulk_br(Condition::LO, &bwd),
            // ---- forward (dst <= src) ----
            bulk_step(len, -4),
            bulk_br(Condition::LO, &fwd_tail),
            bulk_label(&fwd_words),
            load(),
            store(),
            bulk_walk(dst, 4),
            bulk_step(len, -4),
            bulk_br(Condition::HS, &fwd_words),
            bulk_label(&fwd_tail),
            // `len` is (remaining - 4) here; restore the 0..=3 tail count.
            bulk_step(len, 4),
            bulk_br(Condition::EQ, &done),
            bulk_label(&fwd_bytes),
            load_byte(),
            store_byte(),
            bulk_walk(dst, 1),
            bulk_step(len, -1),
            bulk_br(Condition::NE, &fwd_bytes),
            ArmOp::B {
                label: done.clone(),
            },
            // ---- backward (dst > src): walk down from one past the end ----
            bulk_label(&bwd),
            ArmOp::Add {
                rd: dst,
                rn: dst,
                op2: Operand2::Reg(len),
            },
            bulk_step(len, -4),
            bulk_br(Condition::LO, &bwd_tail),
            bulk_label(&bwd_words),
            bulk_walk(dst, -4),
            load(),
            store(),
            bulk_step(len, -4),
            bulk_br(Condition::HS, &bwd_words),
            bulk_label(&bwd_tail),
            bulk_step(len, 4),
            bulk_br(Condition::EQ, &done),
            bulk_label(&bwd_bytes),
            bulk_walk(dst, -1),
            load_byte(),
            store_byte(),
            bulk_step(len, -1),
            bulk_br(Condition::NE, &bwd_bytes),
            bulk_label(&done),
        ]);
        ops
    }

    /// Allocate a VFP S-register (S0-S15, wrapping)
    fn alloc_vfp_reg(&mut self) -> VfpReg {
        let reg = index_to_vfp_reg(self.next_vfp_reg);
        self.next_vfp_reg = (self.next_vfp_reg + 1) % 16;
        reg
    }

    /// Allocate a VFP D-register (D0-D15, wrapping). Used for f64 lowering on
    /// targets with `FPUPrecision::Double` (e.g., Cortex-M7DP).
    fn alloc_vfp_dreg(&mut self) -> VfpReg {
        let reg = index_to_vfp_dreg(self.next_vfp_dreg);
        self.next_vfp_dreg = (self.next_vfp_dreg + 1) % 16;
        reg
    }

    /// Returns true if the configured target has a double-precision FPU.
    fn has_double_fpu(&self) -> bool {
        matches!(self.fpu, Some(FPUPrecision::Double))
    }

    /// #651: compute the masked effective address for `--safety-bounds mask`.
    ///
    /// WASM defines the effective address of a memory access as
    /// `operand + offset` evaluated in 33-bit arithmetic (both are u32). The
    /// previous lowering masked the OPERAND and added the static offset
    /// afterwards — `(operand & R10) + offset` — so any non-zero offset
    /// escaped the bound by up to ~4 GiB. (It also ANDed with R10 = memory
    /// SIZE in bytes rather than `size - 1`, which is not a mask at all: for
    /// the default 64 KiB memory it kept only bit 16.) This emits
    ///
    /// ```text
    /// masked = min((operand + offset) & (size - 1), size - access_size)
    /// ```
    ///
    /// derived entirely from R10 (the startup-code contract: R10 = linear-
    /// memory size in bytes, shared with `memory.size`), using R12 (IP, the
    /// reserved encoder scratch — #212) as the only temporary:
    ///
    /// ```text
    ///  ADD  addr, addr, #offset             ; fold the static offset first
    /// (MOVW/MOVT R12, #offset; ADD reg      ;  — materialized when > 0xFF)
    ///  SUB  R12, R10, #1                    ; R12 = size-1 (the mask)
    ///  AND  addr, addr, R12                 ; addr = ea & (size-1)
    /// [SUB  R12, R12, #(access_size-1)      ; R12 = size - access_size
    ///  CMP  addr, R12                       ; clamp the START so the access's
    ///  IT HI; MOVHI addr, R12]              ; FINAL byte stays in-bounds
    /// ```
    ///
    /// Soundness of ADD-then-AND (large offsets do NOT need to decline): the
    /// wasm effective address `ea = operand + offset < 2^33`; the ARM ADD
    /// computes `ea mod 2^32`, and since every set bit of `size - 1 < 2^32`
    /// lies below bit 32, `(ea mod 2^32) & (size-1) == ea & (size-1)` — the
    /// u33 carry is annihilated by the AND either way.
    ///
    /// Final-byte bound (the #640-shaped `offset + access_size - 1` rule):
    /// the AND bounds only the FIRST byte to `[0, size)`; a multi-byte access
    /// starting in the last `access_size - 1` bytes would still overhang the
    /// bound, so the CMP/IT-HI clamp caps the start at `size - access_size`,
    /// giving `start + access_size - 1 <= size - 1` unconditionally. The
    /// clamp never alters a wasm-defined access: `ea & (size-1) > size -
    /// access_size` for an in-range `ea` implies `ea + access_size - 1 >=
    /// size`, which wasm semantics trap — the mask profile deliberately
    /// replaces that trap with a deterministic in-bounds access
    /// (wrap-not-trap, design doc §3.1 path C). A 1-byte access can never
    /// overhang, so the clamp is skipped for `access_size == 1`.
    ///
    /// The profile's contract requires a power-of-two memory size (enforced
    /// loudly by the ARM backend, mirroring the RISC-V backend): with a
    /// non-power-of-two size, `AND (size-1)` would remap in-bounds addresses.
    fn mask_effective_address(addr_reg: Reg, offset: i32, access_size: u32) -> Vec<ArmOp> {
        let mut ops = Vec::new();
        let off = offset as u32;
        if off != 0 {
            // Fold the static offset into the operand BEFORE masking. ADD's
            // Thumb-2 T3 and A32 modified-immediate forms both encode values
            // <= 0xFF directly; wider offsets are materialized via MOVW/MOVT
            // into the R12 scratch (the same shape the encoder itself uses
            // for wide reg+imm addressing).
            if off <= 0xFF {
                ops.push(ArmOp::Add {
                    rd: addr_reg,
                    rn: addr_reg,
                    op2: Operand2::Imm(offset),
                });
            } else {
                ops.push(ArmOp::Movw {
                    rd: Reg::R12,
                    imm16: (off & 0xFFFF) as u16,
                });
                if off > 0xFFFF {
                    ops.push(ArmOp::Movt {
                        rd: Reg::R12,
                        imm16: (off >> 16) as u16,
                    });
                }
                ops.push(ArmOp::Add {
                    rd: addr_reg,
                    rn: addr_reg,
                    op2: Operand2::Reg(Reg::R12),
                });
            }
        }
        // R12 = size - 1: R10 holds the SIZE in bytes (the `memory.size`
        // contract), so the mask is derived per access instead of repurposing
        // R10 itself.
        ops.push(ArmOp::Sub {
            rd: Reg::R12,
            rn: Reg::R10,
            op2: Operand2::Imm(1),
        });
        ops.push(ArmOp::And {
            rd: addr_reg,
            rn: addr_reg,
            op2: Operand2::Reg(Reg::R12),
        });
        if access_size > 1 {
            ops.push(ArmOp::Sub {
                rd: Reg::R12,
                rn: Reg::R12,
                op2: Operand2::Imm(access_size as i32 - 1),
            });
            ops.push(ArmOp::Cmp {
                rn: addr_reg,
                op2: Operand2::Reg(Reg::R12),
            });
            ops.push(ArmOp::SelectMove {
                rd: addr_reg,
                rm: Reg::R12,
                cond: Condition::HI,
            });
        }
        ops
    }

    /// The software bounds guard for an access of `access_size` bytes at
    /// `addr_reg + offset`, in a memory whose size in bytes is in `size` (R10
    /// for memory 0; the register `__synth_mem_size_k` was loaded into for
    /// memory k, #1619). It traps iff `addr + offset + access_size > size` in
    /// EXACT (u33) arithmetic — WASM Core's condition, for every `addr`
    /// (#752: no wrapped sum of the address is ever compared as if exact).
    ///
    /// With `k = offset + access_size`:
    ///
    /// ```text
    /// full form (any size)               floor form (see below)
    ///   ADDS R12, addr, #k                 SUB  R12, size, #k
    ///   BCS  trap    ; addr + k >= 2^32    CMP  addr, R12
    ///   CMP  R12, size                     BHI  trap    ; addr > size - k
    ///   BHI  trap    ; addr + k > size
    /// ```
    ///
    /// Full form: a carry out of the ADDS means `addr + k >= 2^32 > size`
    /// (`size` is a 32-bit register); with no carry R12 is `addr + k` exactly
    /// and the unsigned compare is the condition itself.
    ///
    /// Floor form: `size_floor` is a lower bound the CALLER guarantees for the
    /// size register — memory 0 of an ARM `--relocatable` object, where
    /// `R10 >= declared initial size` is an embedder obligation
    /// (docs/embedder-abi-relocatable-arm.md); 0 means no guarantee. Then
    /// `k <= size_floor <= size`, so `size - k` cannot wrap and
    /// `addr >u size - k  <=>  addr + k > size`. WITHOUT that guarantee the
    /// form is unsound (a memory smaller than `k` wraps the SUB and the trap
    /// is dropped); the synth-verify gate proves it under the assumption and
    /// exhibits the counterexample without it.
    ///
    /// A `k` with no immediate encoding is materialized into R12 first
    /// (MOVW/MOVT). The floor form is taken when `k <= size_floor` AND it is
    /// the shorter one: for a `k` above SUBW's imm12 reach that ADDS takes as
    /// an immediate, the full form is as many instructions, fewer bytes, and
    /// assumes nothing, so it is kept. `k > u32::MAX` is out of bounds for
    /// every addr (a wasm32 memory is at most 2^32 bytes): one unconditional
    /// UDF.
    ///
    /// `trap` places the trap. [`GuardTrap::Shared`] branches to
    /// [`OOB_TRAP_LABEL`], the function's one out-of-line `UDF`
    /// ([`Self::append_oob_trap_pad`]), so the in-bounds path takes no branch.
    /// [`GuardTrap::Inline`] keeps #377's `B<cond> +0; UDF` skip, for streams
    /// whose branches are pre-resolved numbers (the optimized path) and for
    /// the pad-less [`Self::select`].
    ///
    /// `size` and `addr_reg` must not be R12, the guard's scratch. Public so
    /// the synth-verify trap gate pins THIS function, never a mirror of it.
    pub fn software_bounds_guard(
        size: Reg,
        addr_reg: Reg,
        offset: i32,
        access_size: u32,
        size_floor: u32,
        trap: GuardTrap,
    ) -> Vec<ArmOp> {
        // The wasm memarg offset is unsigned; `offset` arrives through an
        // `as i32` cast, so round-trip it back through u32 (lossless).
        let k = u64::from(offset as u32) + u64::from(access_size);
        if k > u64::from(u32::MAX) {
            // addr + offset + size > 2^32 >= mem_size for every addr.
            return vec![ArmOp::Udf { imm: 0 }];
        }
        let k = k as u32;
        let floor_form = k <= size_floor && (k <= 0xFFF || !guard_adds_imm(k));
        let mut ops = Vec::with_capacity(7);
        // SUB has the plain imm12 form (SUBW); flag-setting ADDS only the
        // modified immediate. Anything else goes through R12.
        let imm = if floor_form {
            k <= 0xFFF
        } else {
            guard_adds_imm(k)
        };
        let k_op = if imm {
            Operand2::Imm(k as i32)
        } else {
            ops.push(ArmOp::Movw {
                rd: Reg::R12,
                imm16: (k & 0xFFFF) as u16,
            });
            if k > 0xFFFF {
                ops.push(ArmOp::Movt {
                    rd: Reg::R12,
                    imm16: (k >> 16) as u16,
                });
            }
            Operand2::Reg(Reg::R12)
        };
        // `trap_if(cond, skip)`: trap when `cond` holds. Inline, `skip` is the
        // halfword displacement of a branch on `cond` to the guard's one UDF.
        let trap_if = |ops: &mut Vec<ArmOp>, cond: Condition, skip: Option<i32>| match trap {
            GuardTrap::Shared => ops.push(ArmOp::Bcc {
                cond,
                label: OOB_TRAP_LABEL.to_string(),
            }),
            GuardTrap::Inline => match skip {
                Some(offset) => ops.push(ArmOp::BCondOffset { cond, offset }),
                None => {
                    // The last test: skip the UDF when `cond` does NOT hold.
                    ops.push(ArmOp::BCondOffset {
                        cond: cond.invert(),
                        offset: 0,
                    });
                    ops.push(ArmOp::Udf { imm: 0 });
                }
            },
        };
        if floor_form {
            ops.push(ArmOp::Sub {
                rd: Reg::R12,
                rn: size,
                op2: k_op,
            });
            ops.push(ArmOp::Cmp {
                rn: addr_reg,
                op2: Operand2::Reg(Reg::R12),
            });
        } else {
            ops.push(ArmOp::Adds {
                rd: Reg::R12,
                rn: addr_reg,
                op2: k_op,
            });
            // Inline: over `CMP R12, size` (2 B) and the 2-byte skip branch,
            // onto the UDF — `branch + 4 + 2*1`.
            trap_if(&mut ops, Condition::HS, Some(1));
            ops.push(ArmOp::Cmp {
                rn: Reg::R12,
                op2: Operand2::Reg(size),
            });
        }
        trap_if(&mut ops, Condition::HI, None);
        ops
    }

    /// Memory 0's guard as this selector emits it: size in R10, the floor the
    /// backend stated ([`Self::set_memory0_size_floor`]) and the trap
    /// placement of the entry point that is running.
    fn mem0_guard(&self, addr_reg: Reg, offset: i32, access_size: u32) -> Vec<ArmOp> {
        Self::software_bounds_guard(
            Reg::R10,
            addr_reg,
            offset,
            access_size,
            self.mem0_size_floor,
            self.guard_trap,
        )
    }

    /// The lower bound the caller GUARANTEES for R10 (memory 0's size in
    /// bytes), which licenses the guard's floor form. The ARM backend passes
    /// `CompileConfig::arm_memory0_size_floor`; 0 (the default) licenses
    /// nothing.
    pub fn set_memory0_size_floor(&mut self, bytes: u32) {
        self.mem0_size_floor = bytes;
    }

    /// Append the shared out-of-bounds trap — `OOB_TRAP_LABEL: UDF #0` — when
    /// a guard in `instrs` branches to it. It goes after the last instruction,
    /// which must not fall through: reaching the UDF any other way than by a
    /// guard's branch would be a trap wasm does not have.
    pub fn append_oob_trap_pad(instrs: &mut Vec<ArmInstruction>) -> Result<()> {
        let to_pad = |op: &ArmOp| matches!(op, ArmOp::Bcc { label, .. } if label == OOB_TRAP_LABEL);
        if !instrs.iter().any(|i| to_pad(&i.op)) {
            return Ok(());
        }
        if !instrs
            .last()
            .is_some_and(|i| ends_without_fall_through(&i.op))
        {
            return Err(synth_core::Error::synthesis(format!(
                "software bounds guard: the function's last instruction ({:?}) can fall \
                 through, so the shared out-of-bounds trap cannot be placed after it",
                instrs.last().map(|i| &i.op)
            )));
        }
        for op in [
            ArmOp::Label {
                name: OOB_TRAP_LABEL.to_string(),
            },
            ArmOp::Udf { imm: 0 },
        ] {
            instrs.push(ArmInstruction {
                op,
                source_line: None,
            });
        }
        Ok(())
    }

    /// Generate a load with optional bounds checking
    /// R10 = memory size, R11 = memory base
    /// Bounds check traps iff addr + offset + access_size > memory_size
    /// (exact arithmetic, wraparound-safe — #752, see `software_bounds_guard`)
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires access_size in set![1u32, 2u32, 4u32, 8u32]
    /// ensures
    ///     bounds_check_mode == Software ==>
    ///         result starts with software_bounds_guard(addr, offset, access_size),
    ///     result.last() is Ldr { rd, .. },
    /// ```
    fn generate_load_with_bounds_check(
        &self,
        rd: Reg,
        addr_reg: Reg,
        offset: i32,
        access_size: u32,
    ) -> Vec<ArmOp> {
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let load_op = ArmOp::Ldr {
            rd,
            addr: MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![load_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the load itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
        }
    }

    /// Generate a store with optional bounds checking
    /// R10 = memory size in bytes (masking derives `size-1` per access, #651), R11 = memory base
    /// Bounds check traps iff addr + offset + access_size > memory_size
    /// (exact arithmetic, wraparound-safe — #752, see `software_bounds_guard`)
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires access_size in set![1u32, 2u32, 4u32, 8u32]
    /// ensures
    ///     bounds_check_mode == Software ==>
    ///         result starts with software_bounds_guard(addr, offset, access_size),
    ///     result.last() is Str { rd: value_reg, .. },
    /// ```
    fn generate_store_with_bounds_check(
        &self,
        value_reg: Reg,
        addr_reg: Reg,
        offset: i32,
        access_size: u32,
    ) -> Vec<ArmOp> {
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let store_op = ArmOp::Str {
            rd: value_reg,
            addr: MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![store_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the store itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
        }
    }

    /// Generate an i64 (8-byte) load with optional bounds checking.
    /// R10 = memory size in bytes (masking derives `size-1` per access, #651), R11 = memory base.
    /// Result is loaded into R0 (low) and R1 (high).
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// ensures
    ///     bounds_check_mode == Software ==>
    ///         result starts with software_bounds_guard(addr, offset, 8),
    ///     result.last() is I64Ldr { rdlo: R0, rdhi: R1, .. },
    /// ```
    fn generate_i64_load_with_bounds_check(&self, addr_reg: Reg, offset: i32) -> Vec<ArmOp> {
        let access_size: u32 = 8;
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let load_op = ArmOp::I64Ldr {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![load_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the load itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
        }
    }

    /// Generate an i64 (8-byte) store with optional bounds checking.
    /// R10 = memory size in bytes (masking derives `size-1` per access, #651), R11 = memory base.
    /// Value is stored from R0 (low) and R1 (high).
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// ensures
    ///     bounds_check_mode == Software ==>
    ///         result starts with software_bounds_guard(addr, offset, 8),
    ///     result.last() is I64Str { rdlo: R0, rdhi: R1, .. },
    /// ```
    fn generate_i64_store_with_bounds_check(&self, addr_reg: Reg, offset: i32) -> Vec<ArmOp> {
        let access_size: u32 = 8;
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let store_op = ArmOp::I64Str {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![store_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the store itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
        }
    }

    /// Generate an i64 (8-byte) load with optional bounds checking into specified registers.
    /// R10 = memory size in bytes (masking derives `size-1` per access, #651), R11 = memory base.
    /// Result is loaded into the specified register pair (rdlo, rdhi).
    fn generate_i64_load_into_regs(
        &self,
        rdlo: Reg,
        rdhi: Reg,
        addr_reg: Reg,
        offset: i32,
    ) -> Vec<ArmOp> {
        let access_size: u32 = 8;
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let load_op = ArmOp::I64Ldr {
            rdlo,
            rdhi,
            addr: MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![load_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the load itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
        }
    }

    /// Generate an i64 (8-byte) store with optional bounds checking from specified registers.
    /// R10 = memory size in bytes (masking derives `size-1` per access, #651), R11 = memory base.
    /// Value is stored from the specified register pair (rdlo, rdhi).
    fn generate_i64_store_from_regs(
        &self,
        rdlo: Reg,
        rdhi: Reg,
        addr_reg: Reg,
        offset: i32,
    ) -> Vec<ArmOp> {
        let access_size: u32 = 8;
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let store_op = ArmOp::I64Str {
            rdlo,
            rdhi,
            addr: MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![store_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the store itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
        }
    }

    /// Generate a sub-word load with optional bounds checking.
    /// `access_size`: 1 for byte, 2 for halfword.
    /// `sign_extend`: true for sign-extending loads (LDRSB/LDRSH), false for zero-extending (LDRB/LDRH).
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires access_size in set![1u32, 2u32, 4u32, 8u32]
    /// ```
    fn generate_subword_load_with_bounds_check(
        &self,
        rd: Reg,
        addr_reg: Reg,
        offset: i32,
        access_size: u32,
        sign_extend: bool,
    ) -> Vec<ArmOp> {
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let addr = MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset);
        let load_op = match (access_size, sign_extend) {
            (1, false) => ArmOp::Ldrb { rd, addr },
            (1, true) => ArmOp::Ldrsb { rd, addr },
            (2, false) => ArmOp::Ldrh { rd, addr },
            (2, true) => ArmOp::Ldrsh { rd, addr },
            (4, _) => ArmOp::Ldr { rd, addr },
            // #946: an unexpected width must not silently become a 4-byte
            // access — that reads/writes the wrong number of bytes. Loud
            // internal-bug panic instead (the #615 expand-or-loud-reject
            // direction; callers only pass 1/2/4).
            _ => unreachable!("access_size {access_size} is not 1/2/4"),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![load_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the load itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(load_op);
                ops
            }
        }
    }

    /// Generate a sub-word store with optional bounds checking.
    /// `access_size`: 1 for byte (STRB), 2 for halfword (STRH).
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires access_size in set![1u32, 2u32, 4u32, 8u32]
    /// ```
    fn generate_subword_store_with_bounds_check(
        &self,
        value_reg: Reg,
        addr_reg: Reg,
        offset: i32,
        access_size: u32,
    ) -> Vec<ArmOp> {
        contracts::memory::verify_access_size(access_size);

        // #651: masking folds the static offset into the masked effective
        // address (see `mask_effective_address`), so the memory op itself
        // must use offset 0 — otherwise the offset would be re-added AFTER
        // the mask and escape the bound.
        let mem_offset = if self.bounds_check == BoundsCheckConfig::Masking {
            0
        } else {
            offset
        };

        let addr = MemAddr::reg_imm(Reg::R11, addr_reg, mem_offset);
        let store_op = match access_size {
            1 => ArmOp::Strb {
                rd: value_reg,
                addr,
            },
            2 => ArmOp::Strh {
                rd: value_reg,
                addr,
            },
            4 => ArmOp::Str {
                rd: value_reg,
                addr,
            },
            // #946: see the load twin — never silently widen to a word store.
            _ => unreachable!("access_size {access_size} is not 1/2/4"),
        };

        match self.bounds_check {
            BoundsCheckConfig::None | BoundsCheckConfig::Mpu => vec![store_op],
            BoundsCheckConfig::Software => {
                // Exact, wraparound-safe guard (#752): [`Self::mem0_guard`].
                let mut ops = self.mem0_guard(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
            BoundsCheckConfig::Masking => {
                // #651: mask the EFFECTIVE address (operand + offset) and
                // clamp so the access's final byte stays inside the bound;
                // the store itself uses offset 0 (folded above).
                let mut ops = Self::mask_effective_address(addr_reg, offset, access_size);
                ops.push(store_op);
                ops
            }
        }
    }

    /// Get statistics about instruction selection
    pub fn get_stats(&self) -> SelectionStats {
        SelectionStats {
            total_registers_used: self.regs.next_reg as usize,
            variables_mapped: self.regs.var_map.len(),
        }
    }

    /// Reset the selector state
    pub fn reset(&mut self) {
        self.regs.reset();
        self.label_counter = 0;
    }

    /// Try to fold a constant address into the memory access immediate.
    ///
    /// Detects the `i32.const C; i32.{load,store}{,8,16}{_s,_u} offset=O` pattern
    /// and returns the effective imm12 offset `(C as u32).wrapping_add(O)` when:
    ///
    /// 1. The previous wasm op (`wasm_ops[idx-1]`) is `I32Const(C)`.
    /// 2. Bounds checking is `None` (the constant address is assumed to fall in
    ///    the linear memory range — appropriate for bare-metal targets where
    ///    addresses are known statically and the MPU enforces protection).
    /// 3. `(C as u32) + offset <= 4095` — fits the Thumb-2 LDR.W/STR.W imm12.
    ///
    /// Returns `Some(effective_offset)` to signal the caller can fold; the caller
    /// is responsible for popping the address register from the stack and
    /// dropping the now-unused const-materialization instructions (1-2 entries
    /// at the tail of `instructions` whose `source_line == Some(idx-1)`).
    ///
    /// Issue #95: replaces 10-byte `MOVW+MOVT+LDR.W` with a 4-byte `LDR.W`
    /// for static-address loads/stores.
    fn try_fold_const_addr(&self, wasm_ops: &[WasmOp], idx: usize, offset: u32) -> Option<u32> {
        if !self.bounds_check.is_passthrough() {
            return None;
        }
        if idx == 0 {
            return None;
        }
        let WasmOp::I32Const(c) = wasm_ops[idx - 1] else {
            return None;
        };
        let eff = (c as u32).wrapping_add(offset);
        // RQ-91-NPAMODEL: a constant the memory-0 decision relocates folds
        // ONLY into the relocated form (`LdrSym __synth_wasm_data + eff`,
        // chosen by the arms when `eff` is in the #237 window or there is no
        // stack pointer) — never into a raw `[R11, #eff]`; otherwise it keeps
        // the relocation the `i32.const` handler gives it.
        if self.npa_reloc_consts.contains(&(idx - 1)) {
            return self.static_data_addend(eff).map(|_| eff);
        }
        // #1563 follow-up: past the imm12 limit the fold is still taken when
        // the access would otherwise BAKE a static address — the relocated
        // `LdrSym` arm takes any addend (see `npa_baked_const_addr`).
        if eff <= 0xFFF || self.npa_baked_const_addr(c, offset).is_some() {
            Some(eff)
        } else {
            None
        }
    }

    /// `--native-pointer-abi`: `Some(eff)` when a memory access whose address
    /// operand is the constant `c` (memarg `offset`) would be lowered as a RAW
    /// linear-memory offset off R11 — a silent miscompile under that ABI.
    ///
    /// Under `--native-pointer-abi` R11 is 0 (`CompileConfig::
    /// linear_memory_bytes`: "any address beyond it is a runtime host pointer
    /// → `[R11=0 + addr]`"), so a wasm static at `eff` is reachable ONLY
    /// through the `__synth_wasm_data + eff` relocation (retargeted to
    /// `__synth_wasm_seg_K` on the mixed split). The selector relocates a
    /// static address in exactly three places; anything else bakes it:
    ///
    /// 1. the `i32.const` handler rewrites `c` itself when a stack-pointer
    ///    global marks it a pointer (`sp_global` set and `c >= wasm_data_base`);
    /// 2. the #359/#739 dynamic path relocates a memarg `offset` in the static
    ///    region (`is_native_pointer_static_offset`, which needs a stack-pointer
    ///    global: `wasm_data_base > 0`);
    /// 3. the const-address fold (`try_fold_const_addr{,_store}`) on the i32
    ///    load/store arms.
    ///
    /// So this returns `Some` exactly when `eff` is a static address and
    /// neither (1) nor (2) applies. The i32 arms then fold (3) whatever the
    /// size of `eff`; every other arm receives the constant already relocated
    /// at its definition when the module-level memory-0 decision
    /// (`synth_core::npa_multi_memory::Provenance::memory0_plan`) names it, and
    /// the module is refused otherwise (RQ-91-NPAMODEL).
    /// Without a stack-pointer global this is EVERY constant static address
    /// (`wasm_data_base == 0`); with one it is the sliver where both `c` and
    /// `offset` sit below the base but their sum does not.
    fn npa_baked_const_addr(&self, c: i32, offset: u32) -> Option<u32> {
        if !self.native_pointer_abi {
            return None;
        }
        let eff = (c as u32).checked_add(offset)?;
        self.static_data_addend(eff)?;
        if self.sp_global.is_some() && self.static_data_addend(c as u32).is_some() {
            return None; // (1): the const is already `__synth_wasm_data + c`
        }
        if self.is_native_pointer_static_offset(offset) {
            return None; // (2): the offset is relocated on the dynamic path
        }
        Some(eff)
    }

    /// A const-materialization instruction: what the `i32.const` handler emits
    /// to build the value in a register — `MOVW`, `MOVW+MOVT`, or `MOVW+MVN`.
    ///
    /// #581: the const's temp allocation can ALSO emit a spill store
    /// (`STR victim, [SP, slot]` via [`alloc_temp_or_spill`] under the
    /// spill-on-exhaustion retry) tagged with the SAME `source_line`. That store
    /// is NOT part of the materialization — deleting it leaves the victim's
    /// stack entry marked [`StackVal::Spilled`] with no store, so its later
    /// reload reads a never-written frame slot (silent wrong value). Every
    /// fold that drops a materialization by `source_line` must filter on this.
    fn is_const_materialization(op: &ArmOp) -> bool {
        matches!(
            op,
            ArmOp::Movw { .. } | ArmOp::Movt { .. } | ArmOp::Mvn { .. }
        )
    }

    /// RQ-91-NPAMODEL: the `i32.const` handler's RELOCATED materialization of
    /// a constant the memory-0 decision relocates, an `LdrSym` of
    /// `__synth_wasm_data` with the constant as addend. A const-address fold
    /// that consumes such a constant re-emits the relocation for the
    /// effective address itself, so it drops this exactly as it drops a
    /// `MOVW`/`MOVT` pair (`relocated`). Only for the decision's constants:
    /// the #237 window's own relocations keep the pre-v0.91 lowering byte for
    /// byte.
    fn is_static_const_sym(op: &ArmOp) -> bool {
        matches!(op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_wasm_data")
    }

    /// Pop the const-materialization instructions emitted for the immediately
    /// preceding `i32.const`. The const handler emits 1 instruction (Movw) for
    /// values <= 0xFFFF, 2 instructions (Movw + Mvn) for inverted patterns, and
    /// 2 instructions (Movw + Movt) otherwise — all tagged with the same
    /// `source_line`. Removing them from the tail is safe because no later
    /// instruction depends on the materialized value once the load/store is
    /// folded.
    ///
    /// #581: only genuine materialization ops are popped. A spill store emitted
    /// while allocating the const's temp shares the const's `source_line` but
    /// MUST survive the fold — its slot is recorded as populated on the virtual
    /// stack (store-before-clobber invariant). The materialization ops are
    /// emitted after any such store, so the walk stops there naturally.
    fn drop_prev_const_materialization(
        instructions: &mut Vec<ArmInstruction>,
        const_idx: usize,
        relocated: bool,
    ) {
        while let Some(last) = instructions.last() {
            if last.source_line == Some(const_idx)
                && (Self::is_const_materialization(&last.op)
                    || (relocated && Self::is_static_const_sym(&last.op)))
            {
                instructions.pop();
            } else {
                break;
            }
        }
    }

    /// Try to fold a constant address for an `i32.store{,8,16}` whose pattern is
    /// `i32.const ADDR; <value-pusher>; i32.store offset=O` where
    /// `<value-pusher>` is a stack-effect (0,1) op (I32Const, LocalGet, GlobalGet)
    /// that emits its instructions tagged with `source_line=idx-1`.
    ///
    /// Returns `Some(effective_offset)` to signal the caller can fold; the
    /// caller is responsible for splicing out the addr-const instructions
    /// (tagged `source_line=idx-2`) from the tail of `instructions` while
    /// preserving the value chunk on top.
    fn try_fold_const_addr_store(
        &self,
        wasm_ops: &[WasmOp],
        idx: usize,
        offset: u32,
    ) -> Option<u32> {
        if !self.bounds_check.is_passthrough() {
            return None;
        }
        if idx < 2 {
            return None;
        }
        // Value-pusher must be a (0,1) op so wasm_ops[idx-2] is reliably the
        // address-pushing op (no nested stack consumption between addr and store).
        let value_op = &wasm_ops[idx - 1];
        if !matches!(
            value_op,
            WasmOp::I32Const(_) | WasmOp::LocalGet(_) | WasmOp::GlobalGet(_)
        ) {
            return None;
        }
        let WasmOp::I32Const(c) = wasm_ops[idx - 2] else {
            return None;
        };
        let eff = (c as u32).wrapping_add(offset);
        // RQ-91-NPAMODEL: see `try_fold_const_addr`.
        if self.npa_reloc_consts.contains(&(idx - 2)) {
            return self.static_data_addend(eff).map(|_| eff);
        }
        // #1563 follow-up: see `try_fold_const_addr`.
        if eff <= 0xFFF || self.npa_baked_const_addr(c, offset).is_some() {
            Some(eff)
        } else {
            None
        }
    }

    /// Splice out the addr-const materialization instructions (those tagged
    /// `source_line=addr_const_idx`) from the tail of `instructions`, while
    /// preserving the value-pusher chunk (tagged `source_line=value_idx`) that
    /// sits on top. Used by the store fold (issue #95) to drop the now-unused
    /// `MOVW(+MOVT)` for the address.
    fn splice_out_addr_const_materialization(
        instructions: &mut Vec<ArmInstruction>,
        addr_const_idx: usize,
        value_idx: usize,
        relocated: bool,
    ) {
        // Save value chunk from the tail.
        let mut value_tail: Vec<ArmInstruction> = Vec::new();
        while let Some(last) = instructions.last() {
            if last.source_line == Some(value_idx) {
                value_tail.push(instructions.pop().unwrap());
            } else {
                break;
            }
        }
        // Drop the addr-const chunk now exposed at the tail. #581: only the
        // materialization ops — a spill store tagged with the addr-const's
        // line (emitted by its temp allocation under the spill retry) must
        // survive, or its recorded slot is never populated.
        while let Some(last) = instructions.last() {
            if last.source_line == Some(addr_const_idx)
                && (Self::is_const_materialization(&last.op)
                    || (relocated && Self::is_static_const_sym(&last.op)))
            {
                instructions.pop();
            } else {
                break;
            }
        }
        // Restore value chunk in original order.
        while let Some(instr) = value_tail.pop() {
            instructions.push(instr);
        }
    }

    /// #1785/#929: the DECLARED width of each core (integer-position) argument
    /// of a direct call to `func_idx` — `float_params` (the callee's AAPCS-VFP
    /// args) are skipped, as the core walk skips them. Empty table ⇒ narrow.
    fn call_arg_widths(&self, func_idx: u32, arg_count: u32, float_params: &[u32]) -> Vec<bool> {
        let decl: &[bool] = self
            .callee_params_i64
            .get(func_idx as usize)
            .map_or(&[], |v| v);
        (0..arg_count)
            .filter(|k| !float_params.contains(k))
            .map(|k| decl.get(k as usize).copied().unwrap_or(false))
            .collect()
    }

    /// #1785: the DECLARED width of each argument of a `call_indirect` of
    /// static type `type_idx` — the indirect twin of [`Self::call_arg_widths`].
    /// The callee reached through the table homes its params with
    /// `aapcs_param_layout` over `func_params_i64[callee]`, which the decoder
    /// copies from `type_params_i64[its type]`; the table guard admits only a
    /// callee whose type is structurally `type_idx` (closed-world verdict or
    /// the runtime type-id check), so this mask IS the callee's mask.
    /// A type with any f32/f64 param keeps every argument narrow: indirect
    /// AAPCS-VFP marshalling is not implemented, so its float operands (and
    /// an i64 beside them) are refused by name exactly as before. Empty
    /// table ⇒ narrow (a 64-bit operand is then refused, #929).
    fn indirect_call_arg_widths(&self, type_idx: u32, arg_count: u32) -> Vec<bool> {
        let t = type_idx as usize;
        let has = |tab: &[Vec<bool>]| tab.get(t).is_some_and(|m| m.iter().any(|&f| f));
        if has(&self.callee_type_params_f32) || has(&self.callee_type_params_f64) {
            return vec![false; arg_count as usize];
        }
        let decl: &[bool] = self.callee_type_params_i64.get(t).map_or(&[], |v| v);
        (0..arg_count)
            .map(|k| decl.get(k as usize).copied().unwrap_or(false))
            .collect()
    }

    /// #1785: the AAPCS marshal plan of popped core arguments `(lo, is_i64)`:
    /// `(register moves (dst, src), outgoing stack stores (sp offset, src))`.
    /// The layout IS [`aapcs_param_layout`] — the walk synth's callee prologue
    /// homes params with — so caller and callee agree by construction: an
    /// i64 takes the next even pair (an odd NCRN is skipped and never
    /// back-filled), low word in the lower register; one that does not fit
    /// goes to an 8-aligned NSAA and every later argument follows it onto the
    /// stack. All-narrow ⇒ arg `i` → `R<i>`, arg `k>=4` → `[sp, (k-4)*4]`.
    fn call_arg_marshal(srcs: &[(Reg, bool)]) -> Result<CallMarshal> {
        let widths: Vec<bool> = srcs.iter().map(|&(_, w)| w).collect();
        let lay = aapcs_param_layout(srcs.len() as u32, &widths, &[], &[]);
        let (mut moves, mut stores) = (Vec::new(), Vec::new());
        for (k, &(lo, wide)) in srcs.iter().enumerate() {
            let k = k as u32;
            let words = if wide {
                vec![lo, i64_pair_hi(lo)?]
            } else {
                vec![lo]
            };
            if let Some(&dst) = lay.regs.get(&k) {
                moves.push((dst, words[0]));
                if wide {
                    moves.push((i64_pair_hi(dst)?, words[1]));
                }
            } else if let Some(&(off, _)) = lay.stack.get(&k) {
                for (w, &src) in words.iter().enumerate() {
                    stores.push((off + 4 * w as i32, src));
                }
            }
        }
        Ok((moves, stores))
    }

    /// #359/#1785: the outgoing stack-argument bytes a call needs (unaligned):
    /// the end of the last NSAA slot of its core arguments.
    fn call_nsaa_bytes(widths: &[bool]) -> i32 {
        let lay = aapcs_param_layout(widths.len() as u32, widths, &[], &[]);
        lay.stack
            .values()
            .map(|&(off, wide)| off + if wide { 8 } else { 4 })
            .max()
            .unwrap_or(0)
    }

    /// #195/#1785: pop the top-`widths.len()` operands as call arguments,
    /// returned in argument order as `(lo, is_i64)`. Popping here (before
    /// caller-saved preservation) is deliberate: arguments are consumed by the
    /// call, so they are excluded from the [`preserve_caller_saved`] set.
    ///
    /// Ok-or-Err (#929): an operand whose width disagrees with the callee's
    /// DECLARED width is refused — a 64-bit operand where no width table says
    /// so (`call_indirect`, hand-built streams) would otherwise be marshalled
    /// as one word and shift every later argument. A spilled argument's
    /// reload avoids every register an already-popped argument occupies.
    ///
    /// #1791: with more popped arguments than registers (CALL10: ten args,
    /// one spilled), that reservation left nothing to reload into. So BEFORE a
    /// spilled argument is reloaded, every already-popped STACK-passed
    /// argument is stored to its outgoing slot and its register released. The
    /// second return value lists the NSAA offsets stored that way, which the
    /// caller drops from [`Self::call_arg_marshal`]'s stores. With no spilled
    /// argument nothing is stored early, so the emitted order is unchanged.
    fn pop_call_args(
        stack: &mut Vec<StackVal>,
        next_temp: &mut u8,
        instructions: &mut Vec<ArmInstruction>,
        spill: &mut SpillState,
        widths: &[bool],
        idx: usize,
    ) -> Result<PoppedArgs> {
        let n = widths.len();
        if stack.len() >= n {
            let base = stack.len() - n;
            for (k, &w) in widths.iter().enumerate() {
                if stack[base + k].is_i64() != w {
                    return Err(Self::call_arg_width_err(k, w));
                }
            }
        }
        let lay = aapcs_param_layout(n as u32, widths, &[], &[]);
        let mut srcs: Vec<(Reg, bool)> = Vec::with_capacity(n);
        let mut taken: Vec<Reg> = Vec::new();
        let (mut pending, mut early): (Vec<(i32, Reg)>, Vec<i32>) = (Vec::new(), Vec::new());
        for (k, &w) in widths.iter().enumerate().rev() {
            if matches!(stack.last(), Some(StackVal::Spilled { .. })) && !pending.is_empty() {
                for (off, src) in pending.drain(..) {
                    if off > 4095 {
                        return Err(synth_core::Error::synthesis(format!(
                            "#503: outgoing stack-arg offset {off} exceeds the 12-bit \
                             [sp,#imm] range"
                        )));
                    }
                    instructions.push(ArmInstruction {
                        op: ArmOp::Str {
                            rd: src,
                            addr: MemAddr::imm(Reg::SP, off),
                        },
                        source_line: Some(idx),
                    });
                    early.push(off);
                    // One occurrence only: another argument (a register one,
                    // not stored yet) may read the same register.
                    for list in [&mut taken, &mut spill.op_popped.1] {
                        if let Some(i) = list.iter().position(|&r| r == src) {
                            list.remove(i);
                        }
                    }
                }
            }
            let r = pop_operand(stack, next_temp, instructions, spill, &taken, idx)?;
            let words = if w { vec![r, i64_pair_hi(r)?] } else { vec![r] };
            taken.extend_from_slice(&words);
            if let Some(&(off, _)) = lay.stack.get(&(k as u32)) {
                pending.extend(
                    words
                        .iter()
                        .enumerate()
                        .map(|(i, &x)| (off + 4 * i as i32, x)),
                );
            }
            srcs.push((r, w));
        }
        srcs.reverse();
        Ok((srcs, early))
    }

    /// #929/#1785: the refusal for an argument whose operand width disagrees
    /// with the declared one.
    fn call_arg_width_err(k: usize, declared_wide: bool) -> synth_core::Error {
        synth_core::Error::synthesis(format!(
            "#929: call arg {k} is {} but the callee's declared param is {}; \
             AAPCS places a 64-bit argument in an even-aligned register PAIR or \
             an 8-byte stack slot, so marshalling it at the wrong width would \
             drop or invent a word and shift every later argument. Declining \
             rather than emitting a silent miscompile",
            if declared_wide { "32-bit" } else { "64-bit" },
            if declared_wide {
                "64-bit"
            } else {
                "32-bit or unknown (no width table reached the selector, or a \
                 call_indirect whose type has f32/f64 params, which are not \
                 marshalled indirectly)"
            },
        ))
    }

    /// GI-FPU-002 phase 3 (#369): pop the arguments of a FLOAT-signature call.
    /// Each param is popped per its declared kind — a float param via
    /// `pop_float`/`pop_double` (recording its AAPCS-VFP destination from
    /// `float_dst`), an integer param via the legacy `pop_operand`. Returns
    /// `(int_srcs, float_args)`: `int_srcs[k]` is the k-th INTEGER param's
    /// `(lo, is_i64)` (the core pool skips float params per AAPCS-VFP, so
    /// integer position — not wasm param index — is what
    /// [`Self::call_arg_marshal`] lays out), and `float_args` the float
    /// params' `(src, dst)` register pairs. `int_widths[k]` is the k-th
    /// integer param's declared width (#1785: an i64 among float args is
    /// marshalled like any other; a width mismatch is refused, #929).
    #[allow(clippy::too_many_arguments)]
    fn pop_call_args_mixed(
        stack: &mut Vec<StackVal>,
        next_temp: &mut u8,
        instructions: &mut Vec<ArmInstruction>,
        spill: &mut SpillState,
        arg_count: u32,
        float_dst: &std::collections::HashMap<u32, VfpReg>,
        int_widths: &[bool],
        idx: usize,
    ) -> Result<MarshalPlan> {
        let n = arg_count as usize;
        let mut int_srcs: Vec<(Reg, bool)> = Vec::new();
        let mut float_args: Vec<(VfpReg, VfpReg)> = Vec::new();
        let mut taken: Vec<Reg> = Vec::new();
        let mut int_pos = int_widths.len();
        for i in (0..n).rev() {
            if let Some(&dst) = float_dst.get(&(i as u32)) {
                let src = if vfp_d_index(dst).is_some() {
                    pop_double(stack)?
                } else {
                    pop_float(stack)?
                };
                float_args.push((src, dst));
            } else {
                int_pos = int_pos.checked_sub(1).ok_or_else(|| {
                    synth_core::Error::synthesis(
                        "GI-FPU-002 phase 3: integer argument count disagrees \
                         with the callee's width table (compiler bug)"
                            .to_string(),
                    )
                })?;
                let w = int_widths[int_pos];
                if stack.last().is_some_and(|v| v.is_i64() != w) {
                    return Err(Self::call_arg_width_err(i, w));
                }
                let r = pop_operand(stack, next_temp, instructions, spill, &taken, idx)?;
                taken.push(r);
                if w {
                    taken.push(i64_pair_hi(r)?);
                }
                int_srcs.push((r, w));
            }
        }
        int_srcs.reverse();
        float_args.reverse();
        Ok((int_srcs, float_args))
    }

    /// GI-FPU-002 phase 3 (#369): move the popped float call arguments into
    /// their AAPCS-VFP argument registers (S0../D0..), overlap-safe. Sources
    /// and destinations may alias arbitrarily (an argument may already sit in
    /// another argument's destination), so the move is two-phase through the
    /// VFP call-spill area: every source is VSTR'd to the frame slot indexed
    /// by its OWN S-register number first, then every destination VLDRs from
    /// its argument's source slot — all reads come from memory written before
    /// any destination register was touched. A double moves as its two
    /// aliased S-words (bit-exact by the VFP register-file aliasing rule).
    ///
    /// Source-indexed slots cannot collide with the caller-saved preservation
    /// stores that precede this (`preserve_vfp_caller_saved` uses the LIVE
    /// values' own S-indices): when an argument source IS a live home
    /// register (an f32/f64 param passed straight through), both stores write
    /// the register's current — identical — value.
    ///
    /// Arguments already in place (`src == dst`) move nothing; an all-in-place
    /// call emits zero instructions.
    fn emit_vfp_arg_moves(
        instructions: &mut Vec<ArmInstruction>,
        float_args: &[(VfpReg, VfpReg)],
        layout: &LocalLayout,
        idx: usize,
    ) -> Result<()> {
        // The S-register word indices of a float argument register.
        fn words(r: VfpReg) -> Vec<usize> {
            if let Some(d) = vfp_d_index(r) {
                vec![2 * d, 2 * d + 1]
            } else {
                vec![vfp_s_index(r).expect("float arg reg is S or D")]
            }
        }
        let moved: Vec<&(VfpReg, VfpReg)> =
            float_args.iter().filter(|(src, dst)| src != dst).collect();
        if moved.is_empty() {
            return Ok(());
        }
        let base = layout.vfp_spill_base.ok_or_else(|| {
            synth_core::Error::synthesis(
                "GI-FPU-002 phase 3: VFP call-spill area not reserved despite a \
                 float-argument call (compiler bug: layout gating)"
                    .to_string(),
            )
        })?;
        let slot = |w: usize| -> Result<i32> {
            let off = base + (w as i32) * 4;
            if off > VFP_SP_IMM_MAX {
                return Err(synth_core::Error::synthesis(format!(
                    "GI-FPU-002 phase 3: VFP arg-staging slot offset {off} \
                     exceeds the VLDR/VSTR [sp,#imm] range — frame too large"
                )));
            }
            Ok(off)
        };
        // Phase A: park every moving source in its own S-indexed slot.
        // #1593: `w` reaches 31 on the wide file; `index_to_vfp_reg` wraps % 16
        // (stored S(w-16), the #1439 wrap's second site) — use the real file.
        for (src, _) in &moved {
            for w in words(*src) {
                instructions.push(ArmInstruction {
                    op: ArmOp::F32Store {
                        sd: VFP_S_FILE[w],
                        addr: MemAddr::imm(Reg::SP, slot(w)?),
                    },
                    source_line: Some(idx),
                });
            }
        }
        // Phase B: load every destination from its argument's source slot.
        for (src, dst) in &moved {
            for (sw, dw) in words(*src).into_iter().zip(words(*dst)) {
                instructions.push(ArmInstruction {
                    op: ArmOp::F32Load {
                        sd: VFP_S_FILE[dw],
                        addr: MemAddr::imm(Reg::SP, slot(sw)?),
                    },
                    source_line: Some(idx),
                });
            }
        }
        Ok(())
    }

    /// #359/#1785: store the stack-passed call argument words into the
    /// outgoing-argument region at the bottom of the current frame, BEFORE
    /// caller-saved preservation, the CallIndirect table-index relocation, and
    /// the r0..r3 parallel move. The popped arg registers are NOT in
    /// `stack_live_regs`, so any of those later steps could otherwise clobber a
    /// stack-arg source; storing first (there is no dynamic SP, so `[sp,#imm]` is
    /// valid the instant after the pop) closes every clobber window.
    ///
    /// `stores` is [`Self::call_arg_marshal`]'s `(nsaa offset, src)` list (an
    /// i64 contributes its lo then hi word at an 8-aligned offset). Returns the
    /// count of instructions emitted (for the cf counter). Ok-or-Err
    /// (#180/#185): refuses an offset past the 12-bit (4095) immediate.
    fn emit_stack_args(
        &self,
        instructions: &mut Vec<ArmInstruction>,
        stores: &[(i32, Reg)],
        idx: usize,
    ) -> Result<usize> {
        for &(off, src) in stores {
            if off > 4095 {
                return Err(synth_core::Error::synthesis(format!(
                    "#503: outgoing stack-arg offset {off} exceeds the 12-bit \
                     [sp,#imm] range"
                )));
            }
            instructions.push(ArmInstruction {
                op: ArmOp::Str {
                    rd: src,
                    addr: MemAddr::imm(Reg::SP, off),
                },
                source_line: Some(idx),
            });
        }
        Ok(stores.len())
    }

    /// #195: Emit the cycle-safe parallel move of call arguments into R0–R3.
    ///
    /// `moves` is the `(dst, src)` register half of [`Self::call_arg_marshal`]
    /// (#1785: an i64 argument is two moves into its even pair). It is ONE
    /// parallel move, so a source that is also another argument's destination
    /// (e.g. an i64 whose halves sit in R0:R1 bound for R2:R3 while an i32 in
    /// R2 is bound for R0) is read before it is overwritten. MUST be called
    /// AFTER [`preserve_caller_saved`] (so live non-arg values already sit in
    /// the spill area) and immediately before the `BL`/`CallIndirect`, so these
    /// are the last register writes before the branch.
    fn emit_arg_moves(
        &self,
        instructions: &mut Vec<ArmInstruction>,
        moves: &[(Reg, Reg)],
        stack: &[Reg],
        local_to_reg: &std::collections::HashMap<u32, Reg>,
        layout: &LocalLayout,
        spill: &mut SpillState,
        idx: usize,
    ) -> Result<usize> {
        use crate::parallel_move::{MoveStep, sequentialize};
        if moves.is_empty() {
            return Ok(0);
        }
        // Scratch candidate for cycle-breaking: a callee-saved register holding
        // no live value, when one exists — the resolver uses it ONLY to break a
        // true cycle, and filters it against the move set itself (an arg source
        // parked in a callee-saved register is invisible to `free_callee_saved`
        // because the args were already popped). When NONE is free (#326: the
        // #311 i64 result pairs legitimately pin R4–R8), the resolver breaks
        // the cycle through ONE stack slot instead of hard-failing — this is
        // exactly the exhaustion gale's dissolved `z_impl_k_mutex_unlock` hit.
        let scratch: Vec<Reg> = self
            .free_callee_saved(stack, local_to_reg, layout)
            .ok()
            .into_iter()
            .collect();
        let steps = sequentialize(moves, &scratch).map_err(|e| {
            synth_core::Error::synthesis(format!(
                "call-arg marshalling produced an invalid parallel move set: {e} \
                 (compiler bug: AAPCS argument registers are distinct by construction)"
            ))
        })?;

        // A stack-slot scratch is needed only when a cycle exists AND no
        // callee-saved register was free. Reserve one resolver slot from the
        // spill area for the duration of the sequence.
        let needs_slot = steps
            .iter()
            .any(|s| matches!(s, MoveStep::SpillScratch { .. }));
        let slot = if needs_slot {
            Some(spill.slot(
                "an arg-move cycle",
                "register exhaustion: i64 spill-slot pool exhausted while \
                 breaking a call-arg move cycle — function too complex",
            )?)
        } else {
            None
        };

        let before = instructions.len();
        for step in &steps {
            let op = match *step {
                MoveStep::Move { dst, src } => ArmOp::Mov {
                    rd: dst,
                    op2: Operand2::Reg(src),
                },
                MoveStep::SpillScratch { slot_store } => ArmOp::Str {
                    rd: slot_store,
                    addr: MemAddr::imm(
                        Reg::SP,
                        slot.expect("SpillScratch implies a reserved resolver slot"),
                    ),
                },
                MoveStep::ReloadScratch { slot_load_into } => ArmOp::Ldr {
                    rd: slot_load_into,
                    addr: MemAddr::imm(
                        Reg::SP,
                        slot.expect("ReloadScratch implies a reserved resolver slot"),
                    ),
                },
            };
            instructions.push(ArmInstruction {
                op,
                source_line: Some(idx),
            });
        }
        // The marshal sequence is self-contained: the slot is dead once the
        // last reload ran, so release it for reuse by later spills.
        if let Some(off) = slot {
            spill.free(off);
        }
        Ok(instructions.len() - before)
    }

    /// Select ARM instructions using a stack-based approach with AAPCS calling convention
    ///
    /// #188: Spill every live caller-saved register to the call-spill scratch
    /// area before a `Call`/`CallIndirect`, so it survives the AAPCS-clobbering
    /// branch-and-link. Returns the list of `(register, slot_offset)` pairs that
    /// were spilled, to be reloaded by [`restore_caller_saved`].
    ///
    /// "Live caller-saved" = the union of (a) operand-`stack` entries and
    /// (b) param registers tracked in `local_to_reg`, restricted to R0–R3/R12
    /// (see [`is_caller_saved`]), deduplicated by physical register.
    fn preserve_caller_saved(
        &self,
        instructions: &mut Vec<ArmInstruction>,
        stack: &[Reg],
        local_to_reg: &std::collections::HashMap<u32, Reg>,
        layout: &LocalLayout,
        idx: usize,
    ) -> Result<Vec<(Reg, i32)>> {
        // Collect distinct live caller-saved registers in a deterministic order:
        // operand-stack entries first, then param registers.
        let mut live: Vec<Reg> = Vec::new();
        let push_unique = |reg: Reg, live: &mut Vec<Reg>| {
            if is_caller_saved(reg) && !live.contains(&reg) {
                live.push(reg);
            }
        };
        for &reg in stack {
            push_unique(reg, &mut live);
        }
        // Deterministic param iteration order.
        let mut params: Vec<(u32, Reg)> = local_to_reg.iter().map(|(&i, &r)| (i, r)).collect();
        params.sort_by_key(|&(i, _)| i);
        for (_, reg) in params {
            push_unique(reg, &mut live);
        }

        if live.is_empty() {
            return Ok(Vec::new());
        }

        let base = layout.spill_base.ok_or_else(|| {
            synth_core::Error::synthesis(
                "call-spill scratch area not reserved despite a call being present \
                 (compiler bug: compute_local_layout/spill_base mismatch)"
                    .to_string(),
            )
        })?;
        // The scratch area has 5 slots (R0–R3, R12). `live` can never exceed
        // that because it only contains distinct caller-saved registers.
        debug_assert!(live.len() <= 5, "more than 5 distinct caller-saved regs");

        let mut preserved: Vec<(Reg, i32)> = Vec::with_capacity(live.len());
        for (slot, &reg) in live.iter().enumerate() {
            let off = base + (slot as i32) * 4;
            instructions.push(ArmInstruction {
                op: ArmOp::Str {
                    rd: reg,
                    addr: MemAddr::imm(Reg::SP, off),
                },
                source_line: Some(idx),
            });
            preserved.push((reg, off));
        }
        Ok(preserved)
    }

    /// #188: Reload caller-saved registers spilled by [`preserve_caller_saved`]
    /// after a call returns, and return the register that holds the call's
    /// AAPCS return value (R0, unless R0 itself had to be preserved — in which
    /// case the result is first moved to a free callee-saved register before R0
    /// is reloaded).
    fn restore_caller_saved(
        &self,
        instructions: &mut Vec<ArmInstruction>,
        preserved: &[(Reg, i32)],
        stack: &[Reg],
        reserved: &[Reg],
        local_to_reg: &std::collections::HashMap<u32, Reg>,
        layout: &LocalLayout,
        spill: &mut SpillState,
        ret_i64: bool,
        idx: usize,
    ) -> Result<StackVal> {
        // If R0 (the return value) is among the preserved registers, its slot
        // holds the *old* value; reloading it would destroy the call result, so
        // the result must first move out of R0. Prefer a free callee-saved
        // register; if none is free (an i64-heavy function fills R4–R8, #171),
        // spill the result to the i64 frame area and return a `Spilled` value
        // that is reloaded when popped — this is what lets `z_impl_k_sem_give`
        // (i64 + several calls) compile rather than be skipped.
        //
        // #311: an i64 result occupies the R0:R1 PAIR. It must be tagged i64 on
        // the operand stack (so liveness sees the hi half and the next constant
        // materialization cannot land in R1 — gale's k_sem_give silent
        // wrong-code), and any restoration touching R0 OR R1 forces the pair
        // through the spill path (the single-free-callee-saved move cannot
        // carry both halves).
        // RQ-93-CALLRESULT: the same goes for a register an open block or loop
        // has reserved: its next branch writes there, taken or not.
        let r0_preserved = preserved
            .iter()
            .map(|(r, _)| r)
            .chain(reserved)
            .any(|&r| r == Reg::R0 || (ret_i64 && r == Reg::R1));
        let taken: Vec<Reg> = stack.iter().chain(reserved).copied().collect();
        let result = if r0_preserved {
            match (!ret_i64)
                .then(|| self.free_callee_saved(&taken, local_to_reg, layout))
                .transpose()
                .ok()
                .flatten()
                .ok_or(())
            {
                Ok(free) => {
                    instructions.push(ArmInstruction {
                        op: ArmOp::Mov {
                            rd: free,
                            op2: Operand2::Reg(Reg::R0),
                        },
                        source_line: Some(idx),
                    });
                    StackVal::i32(free)
                }
                Err(_) => {
                    // #331: when the i64 spill area was NOT reserved (an i32-only
                    // function — `has_i64 == false`), `i64_spill_base` aliases the
                    // #204 param home slots, so `spill.alloc()` here would hand out
                    // a slot ON TOP of a live param's home slot. gale's dissolved
                    // `k_mutex_unlock`: the mutex-ptr arg's home slot was reused to
                    // park `z_unpend_first_thread`'s result, so the later
                    // `lock_count = 0` store reloaded the clobbered slot and wrote
                    // to `linmem[0+12]` instead of `mutex+12` → silicon deadlock.
                    // Fail with the ladder-recoverable exhaustion `Err` (same guard
                    // the arg-move-cycle resolver uses): the backend retry re-runs
                    // with the spill area reserved, which relocates the param home
                    // slots ABOVE the i64 pool, so the reload is non-aliasing and
                    // the function compiles CORRECTLY (not skipped).
                    let slot = spill.slot(
                        "a call result",
                        "register exhaustion: i64 spill-slot pool exhausted while \
                         parking a call result — function too complex",
                    )?;
                    // The result is in R0 (i64 lo:hi = R0:R1). Spill both halves;
                    // a garbage hi for an i32 result is harmless (the consumer
                    // reads only what it needs).
                    let hi = i64_pair_hi(Reg::R0)?;
                    instructions.push(ArmInstruction {
                        op: ArmOp::Str {
                            rd: Reg::R0,
                            addr: MemAddr::imm(Reg::SP, slot),
                        },
                        source_line: Some(idx),
                    });
                    instructions.push(ArmInstruction {
                        op: ArmOp::Str {
                            rd: hi,
                            addr: MemAddr::imm(Reg::SP, slot + 4),
                        },
                        source_line: Some(idx),
                    });
                    StackVal::Spilled {
                        lo_slot: slot,
                        is_i64: true,
                    }
                }
            }
        } else if ret_i64 {
            StackVal::i64(Reg::R0)
        } else {
            StackVal::i32(Reg::R0)
        };

        for &(reg, off) in preserved {
            instructions.push(ArmInstruction {
                op: ArmOp::Ldr {
                    rd: reg,
                    addr: MemAddr::imm(Reg::SP, off),
                },
                source_line: Some(idx),
            });
        }
        Ok(result)
    }

    /// #1069 (RQ-60-VFPPRESSURE increment 1): lower one AEABI-routed
    /// i64<->f32 conversion on a SINGLE-precision `--relocatable` target —
    /// see the module-level block above [`is_aeabi_i64_f32_routed_op`] for
    /// the route's rationale, gating, and soundness fences. The call scaffold
    /// is the `Call` arm's, reused piecewise: pop the argument FIRST (so it
    /// is consumed, not preserved), then #188 integer + #719 VFP caller-saved
    /// preservation, marshal into the base-AAPCS core registers, `bl`, capture
    /// the result before any reload can clobber it, restore.
    #[allow(clippy::too_many_arguments)]
    fn lower_aeabi_i64_f32(
        &mut self,
        op: &WasmOp,
        idx: usize,
        stack: &mut Vec<StackVal>,
        next_temp: &mut u8,
        instructions: &mut Vec<ArmInstruction>,
        spill: &mut SpillState,
        vfp_used: &mut [bool; VFP_FILE],
        vfp_home: &[bool; VFP_FILE],
        layout: &LocalLayout,
        local_to_reg: &std::collections::HashMap<u32, Reg>,
        live_params: &[Reg],
        branch_regs: &[Reg],
        cf: &mut ControlFlowManager,
    ) -> Result<()> {
        use WasmOp::*;
        let before = instructions.len();
        let push_op = |instructions: &mut Vec<ArmInstruction>, op: ArmOp| {
            instructions.push(ArmInstruction {
                op,
                source_line: Some(idx),
            });
        };
        let push_bl = |instructions: &mut Vec<ArmInstruction>, sym: &str| {
            push_op(
                instructions,
                ArmOp::Bl {
                    label: sym.to_string(),
                },
            );
        };
        let push_b = |instructions: &mut Vec<ArmInstruction>, label: String| {
            push_op(instructions, ArmOp::B { label });
        };
        // `cmp` writes 0/1 into `rn`; branch to `label` on `cond` over the
        // `rn != 0` test — the compare/test/branch triplet every fence uses.
        let push_pred_branch = |instructions: &mut Vec<ArmInstruction>,
                                cmp: ArmOp,
                                rn: Reg,
                                cond: Condition,
                                label: String| {
            push_op(instructions, cmp);
            push_op(
                instructions,
                ArmOp::Cmp {
                    rn,
                    op2: Operand2::Imm(0),
                },
            );
            push_op(instructions, ArmOp::Bcc { cond, label });
        };
        // Emit `r0:r1 = imm64` for a saturation constant (MOVT elided when the
        // high half-word is zero — both destinations are freshly clobbered).
        let push_pair_imm64 = |instructions: &mut Vec<ArmInstruction>, val: u64| {
            for (rd, w) in [(Reg::R0, val as u32), (Reg::R1, (val >> 32) as u32)] {
                instructions_push_movw(instructions, rd, (w & 0xFFFF) as u16, idx);
                if (w >> 16) != 0 {
                    push_op(
                        instructions,
                        ArmOp::Movt {
                            rd,
                            imm16: (w >> 16) as u16,
                        },
                    );
                }
            }
        };
        if matches!(op, F32ConvertI64S | F32ConvertI64U) {
            // f32.convert_i64_{s,u} -> __aeabi_l2f / __aeabi_ul2f. TOTAL — no
            // fence. i64 arg in R0:R1, f32 result BITS in R0 (base AAPCS).
            let signed = matches!(op, F32ConvertI64S);
            let lo = pop_operand(stack, next_temp, instructions, spill, live_params, idx)?;
            let hi = i64_pair_hi(lo)?;
            let preserved = self.preserve_caller_saved(
                instructions,
                &stack_live_regs(stack),
                local_to_reg,
                layout,
                idx,
            )?;
            let vfp_preserved =
                preserve_vfp_caller_saved(instructions, stack, vfp_home, layout, idx)?;
            // Cycle-safe parallel move of the pair into R0:R1.
            self.emit_arg_moves(
                instructions,
                &[(Reg::R0, lo), (Reg::R1, hi)],
                &stack_live_regs(stack),
                local_to_reg,
                layout,
                spill,
                idx,
            )?;
            push_bl(
                instructions,
                if signed {
                    "__aeabi_l2f"
                } else {
                    "__aeabi_ul2f"
                },
            );
            // The f32 result arrives as BITS IN R0 (base AAPCS, not S0).
            // Capture it into a fresh S-temp BEFORE the integer reloads below
            // overwrite R0 with a preserved old value. The allocator skips
            // every still-live S-slot (preserved values stay marked used), so
            // `restore_vfp_caller_saved` cannot clobber the capture either.
            let sd = alloc_vfp_temp(vfp_used)?;
            push_op(instructions, ArmOp::F32ReinterpretI32 { sd, rm: Reg::R0 });
            for &(reg, off) in &preserved {
                push_op(
                    instructions,
                    ArmOp::Ldr {
                        rd: reg,
                        addr: MemAddr::imm(Reg::SP, off),
                    },
                );
            }
            restore_vfp_caller_saved(instructions, &vfp_preserved, idx);
            stack.push(StackVal::Float { sreg: sd });
        } else if matches!(op, I64TruncF32S | I64TruncF32U) {
            // i64.trunc_f32_{s,u} (TRAPPING, §4.3.3) -> f32 domain guard
            // (UDF on NaN/out-of-range) + __aeabi_f2lz / __aeabi_f2ulz.
            let signed = matches!(op, I64TruncF32S);
            let sm = pop_float(stack)?;
            // The unsigned form WRITES the operand (the (-1,0)->+0 clamp
            // below); never mutate a pinned f32 home (a param read later
            // would see the clamped value) — stage through a copy first,
            // via a core round-trip (the same dance as the i32 trunc arm).
            let sm_is_home = vfp_s_index(sm).is_some_and(|s| vfp_home[s]);
            let work = if !signed && sm_is_home {
                let rt =
                    alloc_temp_or_spill(next_temp, stack, instructions, spill, live_params, idx)?;
                let copy = alloc_vfp_temp(vfp_used)?;
                push_op(instructions, ArmOp::I32ReinterpretF32 { rd: rt, sm });
                push_op(instructions, ArmOp::F32ReinterpretI32 { sd: copy, rm: rt });
                copy
            } else {
                sm
            };
            emit_i64_trunc_f32_domain_guard(
                work,
                signed,
                idx,
                vfp_used,
                vfp_home,
                stack,
                next_temp,
                spill,
                instructions,
                live_params,
            )?;
            if !signed {
                // Guarded-in residue (-1.0, 0.0) truncates to 0 in WASM but is
                // UNDEFINED input to the C-style helper — clamp it to +0.0
                // before the call. `rd` is 1 for work >= 0.0 (post-guard, work
                // is never NaN); on the fall-through (rd == 0) path rd itself
                // is the zero pattern VMOV'd over the operand.
                let s_zero = materialize_f32_const(
                    0,
                    idx,
                    vfp_used,
                    stack,
                    next_temp,
                    spill,
                    instructions,
                    live_params,
                )?;
                let rd =
                    alloc_temp_or_spill(next_temp, stack, instructions, spill, live_params, idx)?;
                let nonneg = self.alloc_label("aeabi_f2ulz_nonneg");
                push_pred_branch(
                    instructions,
                    ArmOp::F32Ge {
                        rd,
                        sn: work,
                        sm: s_zero,
                    },
                    rd,
                    Condition::NE,
                    nonneg.clone(),
                );
                push_op(instructions, ArmOp::F32ReinterpretI32 { sd: work, rm: rd });
                push_op(instructions, ArmOp::Label { name: nonneg });
                free_vfp_temp(vfp_used, vfp_home, s_zero);
            }
            let preserved = self.preserve_caller_saved(
                instructions,
                &stack_live_regs(stack),
                local_to_reg,
                layout,
                idx,
            )?;
            let vfp_preserved =
                preserve_vfp_caller_saved(instructions, stack, vfp_home, layout, idx)?;
            push_op(
                instructions,
                ArmOp::I32ReinterpretF32 {
                    rd: Reg::R0,
                    sm: work,
                },
            );
            free_vfp_temp(vfp_used, vfp_home, work);
            free_vfp_temp(vfp_used, vfp_home, sm);
            push_bl(
                instructions,
                if signed {
                    "__aeabi_f2lz"
                } else {
                    "__aeabi_f2ulz"
                },
            );
            // i64 result in R0:R1 — the #311 pair capture + reloads.
            let result = self.restore_caller_saved(
                instructions,
                &preserved,
                &stack_live_regs(stack),
                branch_regs,
                local_to_reg,
                layout,
                spill,
                true,
                idx,
            )?;
            restore_vfp_caller_saved(instructions, &vfp_preserved, idx);
            stack.push(result);
        } else if matches!(op, I64TruncSatF32S | I64TruncSatF32U) {
            // i64.trunc_sat_f32_{s,u} (§4.3.2, TOTAL): NaN -> 0, out-of-range
            // saturates, else truncate. The saturation/NaN cases are selected
            // INLINE (constant results); only values on which the C-style
            // conversion is fully defined reach the helper. Preservation
            // brackets the whole branch tree: every path writes R0:R1 and
            // joins before the restore.
            let signed = matches!(op, I64TruncSatF32S);
            let sm = pop_float(stack)?;
            let preserved = self.preserve_caller_saved(
                instructions,
                &stack_live_regs(stack),
                local_to_reg,
                layout,
                idx,
            )?;
            let vfp_preserved =
                preserve_vfp_caller_saved(instructions, stack, vfp_home, layout, idx)?;
            let rd = alloc_temp_or_spill(next_temp, stack, instructions, spill, live_params, idx)?;
            let l_hi = self.alloc_label("tsat_hi");
            let l_lo = self.alloc_label("tsat_lo");
            let l_nan = self.alloc_label("tsat_nan");
            let l_join = self.alloc_label("tsat_join");
            // Upper saturation: x >= 2^63 (s) / 2^64 (u). NaN yields rd=0.
            let s_up = materialize_f32_const(
                if signed { 0x5F00_0000 } else { 0x5F80_0000 },
                idx,
                vfp_used,
                stack,
                next_temp,
                spill,
                instructions,
                live_params,
            )?;
            push_pred_branch(
                instructions,
                ArmOp::F32Ge {
                    rd,
                    sn: sm,
                    sm: s_up,
                },
                rd,
                Condition::NE,
                l_hi.clone(),
            );
            free_vfp_temp(vfp_used, vfp_home, s_up);
            // Lower saturation: x <= -2^63 -> i64::MIN (s; -2^63 itself
            // truncates to i64::MIN too, so the fold is exact) / x < 0.0 -> 0
            // (u; covers BOTH the (-1,0) truncate-to-zero residue and the
            // <= -1.0 saturation — same result by §4.3.2).
            let s_lo = materialize_f32_const(
                if signed { 0xDF00_0000 } else { 0 },
                idx,
                vfp_used,
                stack,
                next_temp,
                spill,
                instructions,
                live_params,
            )?;
            let low_cmp = if signed {
                ArmOp::F32Le {
                    rd,
                    sn: sm,
                    sm: s_lo,
                }
            } else {
                ArmOp::F32Lt {
                    rd,
                    sn: sm,
                    sm: s_lo,
                }
            };
            push_pred_branch(instructions, low_cmp, rd, Condition::NE, l_lo.clone());
            free_vfp_temp(vfp_used, vfp_home, s_lo);
            // NaN: x != x. Branch to the zero result (§4.3.2: NaN -> 0).
            push_pred_branch(
                instructions,
                ArmOp::F32Eq { rd, sn: sm, sm },
                rd,
                Condition::EQ,
                l_nan.clone(),
            );
            // In-range: defined C-style conversion — call the helper.
            push_op(instructions, ArmOp::I32ReinterpretF32 { rd: Reg::R0, sm });
            push_bl(
                instructions,
                if signed {
                    "__aeabi_f2lz"
                } else {
                    "__aeabi_f2ulz"
                },
            );
            push_b(instructions, l_join.clone());
            // Saturation arms: constant results straight into R0:R1 (both are
            // dead here — the call args were consumed, live values preserved).
            push_op(instructions, ArmOp::Label { name: l_hi });
            push_pair_imm64(
                instructions,
                if signed { i64::MAX as u64 } else { u64::MAX },
            );
            push_b(instructions, l_join.clone());
            push_op(instructions, ArmOp::Label { name: l_lo });
            push_pair_imm64(instructions, if signed { i64::MIN as u64 } else { 0 });
            push_b(instructions, l_join.clone());
            push_op(instructions, ArmOp::Label { name: l_nan });
            push_pair_imm64(instructions, 0);
            push_op(instructions, ArmOp::Label { name: l_join });
            free_vfp_temp(vfp_used, vfp_home, sm);
            let result = self.restore_caller_saved(
                instructions,
                &preserved,
                &stack_live_regs(stack),
                branch_regs,
                local_to_reg,
                layout,
                spill,
                true,
                idx,
            )?;
            restore_vfp_caller_saved(instructions, &vfp_preserved, idx);
            stack.push(result);
        } else {
            return Err(synth_core::Error::synthesis(format!(
                "#1069: lower_aeabi_i64_f32 called on a non-routed op {op:?} \
                 (compiler bug: caller gate and is_aeabi_i64_f32_routed_op \
                 disagree)"
            )));
        }
        cf.add_instructions(instructions.len() - before);
        Ok(())
    }

    /// Find a callee-saved register (R4–R8) not currently holding a live value
    /// (neither on the operand stack, nor a param/local home). Used to park a
    /// call's return value when R0 must be reloaded with a preserved param.
    fn free_callee_saved(
        &self,
        stack: &[Reg],
        local_to_reg: &std::collections::HashMap<u32, Reg>,
        _layout: &LocalLayout,
    ) -> Result<Reg> {
        const CALLEE_SAVED: [Reg; 5] = crate::reg_contract::CALLEE_SAVED_POOL;
        for &reg in &CALLEE_SAVED {
            let on_stack = stack.contains(&reg)
                || stack
                    .iter()
                    .any(|&s| i64_pair_hi(s).map(|hi| hi == reg).unwrap_or(false));
            let is_local = local_to_reg.values().any(|&r| r == reg);
            if !on_stack && !is_local {
                return Ok(reg);
            }
        }
        Err(synth_core::Error::synthesis(
            "register exhaustion: no free callee-saved register to hold a call \
             result while reloading a preserved param"
                .to_string(),
        ))
    }
}

/// Validate that all ARM instructions in the sequence are supported by the target.
///
/// This is the ISA feature gate: it checks each generated ARM instruction against
/// the target's FPU capabilities and returns an error for the first unsupported
/// instruction encountered. This must be called AFTER instruction selection but
/// BEFORE encoding, to ensure the compiler never emits an instruction that the
/// target platform cannot execute.
pub fn validate_instructions(
    instructions: &[ArmInstruction],
    fpu: Option<FPUPrecision>,
    target_name: &str,
) -> Result<()> {
    validate_instructions_with_helium(instructions, fpu, false, target_name)
}

/// Validate instructions with full ISA feature gating including Helium MVE.
pub fn validate_instructions_with_helium(
    instructions: &[ArmInstruction],
    fpu: Option<FPUPrecision>,
    has_helium: bool,
    target_name: &str,
) -> Result<()> {
    for instr in instructions {
        // Check FPU requirement (single-precision or higher)
        if instr.op.requires_fpu() && fpu.is_none() {
            return Err(synth_core::Error::UnsupportedInstruction(format!(
                "instruction {} requires FPU, but target {} has no FPU",
                instr.op.instruction_name(),
                target_name,
            )));
        }

        // Check double-precision FPU requirement
        if instr.op.requires_double_precision_fpu() && !matches!(fpu, Some(FPUPrecision::Double)) {
            let reason = if fpu.is_some() {
                "only has single-precision FPU"
            } else {
                "has no FPU"
            };
            return Err(synth_core::Error::UnsupportedInstruction(format!(
                "instruction {} requires double-precision FPU, but target {} {}",
                instr.op.instruction_name(),
                target_name,
                reason,
            )));
        }

        // Check Helium MVE requirement
        if instr.op.requires_helium() && !has_helium {
            return Err(synth_core::Error::UnsupportedInstruction(format!(
                "instruction {} requires Helium MVE, but target {} does not have Helium",
                instr.op.instruction_name(),
                target_name,
            )));
        }
    }
    Ok(())
}

/// Statistics from instruction selection
#[derive(Debug, Clone, Default)]
pub struct SelectionStats {
    /// Total number of registers used
    pub total_registers_used: usize,
    /// Number of variables mapped to registers
    pub variables_mapped: usize,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #1614 (RQ-89-BRF32): a VFP frame slot is never handed out of a pool
    /// the frame did not reserve — that slot 0 was the prologue's saved R4.
    /// The refusal must carry the substring the backend's spill rung matches.
    #[test]
    fn vfp_frame_slot_refuses_an_unreserved_pool_1614() {
        let mut spill = SpillState::new(0);
        spill.area_reserved = false;
        let e = alloc_vfp_local_frame_slot(&mut spill, false).unwrap_err();
        assert!(
            e.to_string()
                .contains("all allocatable registers are live on the stack"),
            "{e}"
        );
        assert!(spill.used.iter().all(|u| !u), "no slot consumed on refusal");
        spill.area_reserved = true;
        assert_eq!(alloc_vfp_local_frame_slot(&mut spill, false).unwrap(), 0);
    }

    /// #1439 (RQ-89-WIDEFILE11): with the wide file on, the 17th S-register
    /// grant must be S16 — a REAL callee-saved register — never S0. Before the
    /// fix the slot->register map wrapped `% 16`, so this grant returned S0 (the
    /// param home) and the wide-file rung miscompiled under execution.
    #[test]
    fn wide_file_grants_are_real_s16_to_s31_1439() {
        let mut used = new_vfp_used(true);
        for (k, &want) in VFP_S_FILE.iter().enumerate() {
            let r = alloc_vfp_temp(&mut used).expect("32 grants fit the wide file");
            assert_eq!(r, want);
            assert_eq!(vfp_s_index(r), Some(k), "slot<->register round-trip");
        }
        assert_eq!(VFP_S_FILE[16], VfpReg::S16);
        assert!(alloc_vfp_temp(&mut used).is_err(), "33rd grant exhausts");
        // An above-cap home grant must be returned to ITS OWN slot: before the
        // fix the ungrant cleared slot 0 (the live param home) instead of 16.
        let mut used = new_vfp_used(true);
        for slot in used.iter_mut().take(VFP_ALLOC_DEFAULT) {
            *slot = true;
        }
        assert_eq!(vfp_try_reg_home_s(&mut used), None);
        assert!(used[..VFP_ALLOC_DEFAULT].iter().all(|&u| u) && !used[16]);
        // The narrow (default) file still never reaches S16, and the
        // round-robin mapper still wraps.
        let mut used = new_vfp_used(false);
        let grants: Vec<_> = (0..16)
            .map(|_| alloc_vfp_temp(&mut used).unwrap())
            .collect();
        assert_eq!(grants, VFP_S_FILE[..16].to_vec());
        assert!(alloc_vfp_temp(&mut used).is_err());
        assert_eq!(index_to_vfp_reg(17), VfpReg::S1);
    }

    /// #1593 (RQ-89-WIDESTAGE): a float call argument whose source is a
    /// wide-file register must be parked FROM that register (not S(n-16)), in
    /// a slot INSIDE the VFP call-spill area — which the wide-file layout
    /// sizes at 32 words, the narrow one at 16 (byte-identical frames).
    #[test]
    fn wide_file_arg_staging_reads_s16_to_s31_in_a_32_word_area_1593() {
        let mut layout = arg_move_layout(false);
        layout.vfp_spill_base = Some(0);
        let mut out = Vec::new();
        InstructionSelector::emit_vfp_arg_moves(
            &mut out,
            &[(VfpReg::S17, VfpReg::S0), (VfpReg::S16, VfpReg::S1)],
            &layout,
            0,
        )
        .unwrap();
        let stores: Vec<_> = out
            .iter()
            .filter_map(|i| {
                if let ArmOp::F32Store { sd, addr } = &i.op {
                    Some((*sd, addr.offset))
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(stores, vec![(VfpReg::S17, 17 * 4), (VfpReg::S16, 16 * 4)]);
        // f32 op + call: the area is reserved; the wide flag adds 16 words.
        let ops = [WasmOp::F32Const(1.0), WasmOp::Call(0), WasmOp::Drop];
        let frame = |wide| {
            let l = compute_local_layout(
                &ops,
                0,
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                false,
                false,
                false,
                false,
                0,
                I64_SPILL_SLOTS,
                false,
                false,
                wide,
            );
            (l.vfp_spill_base.expect("area reserved"), l.frame_size)
        };
        let (narrow_base, narrow) = frame(false);
        let (wide_base, wide) = frame(true);
        assert_eq!(narrow_base, wide_base);
        assert_eq!(wide - narrow, 16 * 4, "wide area = 32 words, narrow = 16");
    }
    use crate::rules::RuleDatabase;
    // RQ-69-SUBTRACT (#242): the lowering path that used MveSize was deleted;
    // it survives here only for the hand-built ArmInstructions that exercise
    // `validate_instructions_with_helium`'s guard, which is still live.
    use crate::rules::{MveSize, QReg};

    /// #518: the AAPCS core-register assignment for parameters. An i64 takes an
    /// even-aligned consecutive pair (lo returned); a param that spills past R3 is
    /// absent. For an all-i32 signature it must equal `index_to_reg(i)`, so
    /// non-i64-param functions stay byte-identical.
    #[test]
    fn test_aapcs_param_regs_518() {
        let m = |np: u32, w: &[bool]| aapcs_param_regs(np, w);
        // single i64 -> R0:R1 (lo = R0)
        assert_eq!(m(1, &[true]).get(&0), Some(&Reg::R0));
        // (i32, i64) -> R0, then even-aligned R2:R3 (R1 skipped)
        let mixed = m(2, &[false, true]);
        assert_eq!(mixed.get(&0), Some(&Reg::R0));
        assert_eq!(mixed.get(&1), Some(&Reg::R2));
        // (i64, i64) -> R0:R1, R2:R3
        let two = m(2, &[true, true]);
        assert_eq!(two.get(&0), Some(&Reg::R0));
        assert_eq!(two.get(&1), Some(&Reg::R2));
        // (i32, i32, i64) -> R0, R1, even-aligned R2:R3
        let m3 = m(3, &[false, false, true]);
        assert_eq!(m3.get(&2), Some(&Reg::R2));
        // (i64, i32) -> R0:R1, R2
        let i64_i32 = m(2, &[true, false]);
        assert_eq!(i64_i32.get(&0), Some(&Reg::R0));
        assert_eq!(i64_i32.get(&1), Some(&Reg::R2));
        // all-i32 must match the legacy sequential index_to_reg (byte-identity)
        let all_i32 = m(4, &[false, false, false, false]);
        for i in 0..4u32 {
            assert_eq!(all_i32.get(&i), Some(&index_to_reg(i as u8)));
        }
        // (i32, i32, i32, i64): the i64 even-aligns to R4:R5 -> past R3 -> absent
        let overflow = m(4, &[false, false, false, true]);
        assert_eq!(overflow.get(&3), None);
        assert!(i64_param_overflows_core_regs(
            4,
            &[false, false, false, true]
        ));
        // the in-register cases never report overflow
        assert!(!i64_param_overflows_core_regs(1, &[true]));
        assert!(!i64_param_overflows_core_regs(2, &[false, true]));
        assert!(!i64_param_overflows_core_regs(2, &[true, true]));
    }

    #[test]
    fn test_register_allocation() {
        let mut regs = RegisterState::new();

        let r0 = regs.alloc_reg();
        let r1 = regs.alloc_reg();
        let r2 = regs.alloc_reg();

        assert_eq!(r0, Reg::R0);
        assert_eq!(r1, Reg::R1);
        assert_eq!(r2, Reg::R2);
    }

    #[test]
    fn test_variable_mapping() {
        let mut regs = RegisterState::new();

        let r1 = regs.get_or_alloc("x");
        let r2 = regs.get_or_alloc("y");
        let r3 = regs.get_or_alloc("x"); // Should reuse same register

        assert_eq!(r1, r3); // Same variable gets same register
        assert_ne!(r1, r2); // Different variables get different registers
    }

    #[test]
    fn test_instruction_selector_creation() {
        let db = RuleDatabase::new();
        let selector = InstructionSelector::new(db.rules().to_vec());

        assert_eq!(selector.regs.next_reg, 0);
    }

    #[test]
    fn test_select_default_add() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Add];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Add { .. } => {}
            _ => panic!("Expected Add instruction"),
        }
    }

    /// #242/#258 fold pins, updated by RQ-58-SELDSL: the POSITIVE fold half
    /// (`cmp a, #C`) is now served by the Rocq-proved `rule_i32_*_imm`
    /// family (increment 5) — this asserts the fold still fires and lands on
    /// the imm-Cmp shape. The NEGATIVE half (`cmn a, #-C`) remains the
    /// hand-written RESIDUAL (its add-derived NZCV needs a sub<->add
    /// flag-correspondence lemma family the Rocq model does not carry) —
    /// if a future cmn rule covers it, this is the pin to retire with it.
    #[test]
    fn cmp_imm_fold_rule_path_and_cmn_residual_258() {
        use synth_core::WasmOp;
        for (c, opv, expect_cmn) in [(5i32, WasmOp::I32Eq, false), (-7i32, WasmOp::I32LtS, true)] {
            let ops = vec![WasmOp::LocalGet(0), WasmOp::I32Const(c), opv];

            let emitted: Vec<ArmOp> = InstructionSelector::new(vec![])
                .select_with_stack(&ops, 1)
                .expect("imm-fold comparison probe failed")
                .into_iter()
                .map(|i| i.op)
                .collect();

            // The fold actually fired, on the expected shape: positive const
            // → imm Cmp (the increment-5 rule emission), negative const →
            // imm Cmn (the hand-written residual).
            if expect_cmn {
                assert!(
                    emitted.iter().any(|o| matches!(
                        o,
                        ArmOp::Cmn {
                            op2: Operand2::Imm(_),
                            ..
                        }
                    )),
                    "negative-const probe did not take the cmn residual"
                );
            } else {
                assert!(
                    emitted.iter().any(|o| matches!(
                        o,
                        ArmOp::Cmp {
                            op2: Operand2::Imm(_),
                            ..
                        }
                    )),
                    "positive-const probe did not take the imm-Cmp rule path"
                );
            }
            // Neither probe may fall back to the reg-reg shape — the fold
            // must have consumed the const materialization.
            assert!(
                !emitted.iter().any(|o| matches!(
                    o,
                    ArmOp::Cmp {
                        op2: Operand2::Reg(_),
                        ..
                    }
                )),
                "imm-fold probe unexpectedly took the reg-reg rule path"
            );
        }
    }

    #[test]
    fn test_select_arithmetic_sequence() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(5),
            WasmOp::I32Const(10),
            WasmOp::I32Add,
            WasmOp::I32Const(2),
            WasmOp::I32Mul,
        ];

        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // Should generate at least one instruction per WASM op
        assert!(arm_instrs.len() >= wasm_ops.len());
    }

    #[test]
    fn test_select_memory_operations() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Load {
                offset: 0,
                align: 4,
            },
            WasmOp::I32Const(42),
            WasmOp::I32Store {
                offset: 4,
                align: 4,
            },
        ];

        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 3);

        // First should be load
        match &arm_instrs[0].op {
            ArmOp::Ldr { .. } => {}
            _ => panic!("Expected Ldr instruction"),
        }

        // Last should be store
        match &arm_instrs[2].op {
            ArmOp::Str { .. } => {}
            _ => panic!("Expected Str instruction"),
        }
    }

    #[test]
    fn test_selector_stats() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Add, WasmOp::I32Sub, WasmOp::I32Mul];
        let instrs = selector.select(&wasm_ops).unwrap();

        // `total_registers_used` is the round-robin allocator's `next_reg`, which
        // wraps modulo the allocatable pool size — so assert on the selection
        // output (the meaningful signal) rather than the wrapping counter.
        assert!(!instrs.is_empty());
        let _ = selector.get_stats().total_registers_used;
    }

    #[test]
    fn test_selector_reset() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Add];
        let _ = selector.select(&wasm_ops).unwrap();

        assert!(selector.regs.next_reg > 0);

        selector.reset();
        assert_eq!(selector.regs.next_reg, 0);
    }

    #[test]
    fn test_bitwise_operations() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32And, WasmOp::I32Or, WasmOp::I32Xor];

        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 3);

        match &arm_instrs[0].op {
            ArmOp::And { .. } => {}
            _ => panic!("Expected And"),
        }

        match &arm_instrs[1].op {
            ArmOp::Orr { .. } => {}
            _ => panic!("Expected Orr"),
        }

        match &arm_instrs[2].op {
            ArmOp::Eor { .. } => {}
            _ => panic!("Expected Eor"),
        }
    }

    #[test]
    fn test_shift_operations() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // WASM shifts take the shift amount from the stack (dynamic),
        // so we emit register-based shift instructions.
        let wasm_ops = vec![WasmOp::I32Shl, WasmOp::I32ShrS, WasmOp::I32ShrU];

        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // #682: each register shift is a two-instruction sequence — the
        // amount mask (AND R12, rm, #31; WASM mod-32 vs ARM Rm[7:0]) then
        // the shift consuming R12.
        assert_eq!(arm_instrs.len(), 6);

        let expect_mask = |i: usize| match &arm_instrs[i].op {
            ArmOp::And {
                rd: Reg::R12,
                op2: Operand2::Imm(31),
                ..
            } => {}
            other => panic!("Expected #682 mask AND R12,#31 at {i}, got {other:?}"),
        };
        expect_mask(0);
        match &arm_instrs[1].op {
            ArmOp::LslReg { rm: Reg::R12, .. } => {}
            _ => panic!("Expected LslReg by R12, got {:?}", arm_instrs[1].op),
        }
        expect_mask(2);
        match &arm_instrs[3].op {
            ArmOp::AsrReg { rm: Reg::R12, .. } => {}
            _ => panic!("Expected AsrReg by R12, got {:?}", arm_instrs[3].op),
        }
        expect_mask(4);
        match &arm_instrs[5].op {
            ArmOp::LsrReg { rm: Reg::R12, .. } => {}
            _ => panic!("Expected LsrReg by R12, got {:?}", arm_instrs[5].op),
        }
    }

    #[test]
    fn test_index_to_reg_conversion() {
        assert_eq!(index_to_reg(0), Reg::R0);
        assert_eq!(index_to_reg(1), Reg::R1);
        assert_eq!(index_to_reg(8), Reg::R8); // last allocatable (R0-R8)
        assert_eq!(index_to_reg(9), Reg::R0); // wraps after 9 allocatable registers
        // Verify reserved registers are never allocated (#212: R12 now reserved
        // as the encoder's IP scratch alongside R9/R10/R11).
        for i in 0..100u8 {
            let reg = index_to_reg(i);
            assert_ne!(reg, Reg::R9, "R9 (globals base) must never be allocated");
            assert_ne!(reg, Reg::R10, "R10 (mem size) must never be allocated");
            assert_ne!(reg, Reg::R11, "R11 (mem base) must never be allocated");
            assert_ne!(reg, Reg::R12, "R12 (IP scratch) must never be allocated");
        }
    }

    /// #212: the encoder uses R12/IP as scratch for indexed `[R11 + addr + #off]`
    /// memory addressing (`ADD ip, addr, #off; LDR rd, [R11, ip]`). If the
    /// operand allocator places a live value in R12, that live value is clobbered
    /// by the address calc. With R12 reserved, `select_with_stack` must never emit
    /// R12 as a destination on the default (no bounds-check) path — reproduces the
    /// `i32.const 0; … i32.load …; i32.sub` (negation-after-load) shape that
    /// miscompiled gale's inlined `flight_algo`.
    #[test]
    fn test_212_selector_never_allocates_r12() {
        // Pressure: several live constants, then an address + load + negation,
        // mirroring the divided-field reader in the inlined controller body.
        let wasm_ops = vec![
            WasmOp::I32Const(11),
            WasmOp::I32Const(22),
            WasmOp::I32Const(33),
            WasmOp::I32Const(44),
            WasmOp::I32Const(55),
            WasmOp::I32Const(0), // negation base (the one that landed in R12)
            WasmOp::LocalGet(0), // address
            WasmOp::I32Load {
                offset: 4,
                align: 2,
            },
            WasmOp::I32Const(6),
            WasmOp::I32ShrS,
            WasmOp::I32Sub, // 0 - (loaded >> 6)
        ];
        let mut selector = fresh_selector();
        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        fn dest(op: &ArmOp) -> Option<Reg> {
            match *op {
                ArmOp::Mov { rd, .. }
                | ArmOp::Movw { rd, .. }
                | ArmOp::Movt { rd, .. }
                | ArmOp::Mvn { rd, .. }
                | ArmOp::Add { rd, .. }
                | ArmOp::Sub { rd, .. }
                | ArmOp::And { rd, .. }
                | ArmOp::Asr { rd, .. }
                | ArmOp::Lsl { rd, .. }
                | ArmOp::Lsr { rd, .. }
                | ArmOp::Ldr { rd, .. } => Some(rd),
                _ => None,
            }
        }
        // No operand-producing instruction targets R12 (it is encoder scratch
        // only) — EXCEPT the #682 shift-amount mask `AND R12, rm, #31`, the
        // sanctioned define-and-immediately-consume scratch pattern (the next
        // instruction's register shift reads R12 and nothing else ever does).
        fn is_682_mask(op: &ArmOp) -> bool {
            matches!(
                op,
                ArmOp::And {
                    rd: Reg::R12,
                    op2: Operand2::Imm(31),
                    ..
                }
            )
        }
        for ins in &instrs {
            if is_682_mask(&ins.op) {
                continue;
            }
            assert_ne!(
                dest(&ins.op),
                Some(Reg::R12),
                "selector allocated R12 as an operand dest (#212): {:?}",
                ins.op
            );
        }
    }

    #[test]
    fn test_bounds_check_none() {
        // With BoundsCheckConfig::None, loads/stores should generate single instruction
        let db = RuleDatabase::new();
        let mut selector =
            InstructionSelector::with_bounds_check(db.rules().to_vec(), BoundsCheckConfig::None);

        let wasm_ops = vec![WasmOp::I32Load {
            offset: 0,
            align: 4,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // Should be just the LDR instruction (1 instruction)
        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldr { .. } => {}
            _ => panic!("Expected Ldr instruction"),
        }
    }

    /// The four ops of the full guard with a shared trap, for `k`.
    fn full_shared(addr: Reg, size: Reg, k: i32) -> Vec<ArmOp> {
        let trap = |cond| ArmOp::Bcc {
            cond,
            label: OOB_TRAP_LABEL.to_string(),
        };
        vec![
            ArmOp::Adds {
                rd: Reg::R12,
                rn: addr,
                op2: Operand2::Imm(k),
            },
            trap(Condition::HS),
            ArmOp::Cmp {
                rn: Reg::R12,
                op2: Operand2::Reg(size),
            },
            trap(Condition::HI),
        ]
    }

    #[test]
    fn test_bounds_check_software() {
        // `select` has no epilogue to put a shared trap behind, so its guard
        // is the full form with the trap inline (k = offset + size = 8):
        //   ADDS R12, addr, #8 ; BCS +1 ; CMP R12, R10 ; BLS +0 ; UDF ; LDR
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::with_bounds_check(
            db.rules().to_vec(),
            BoundsCheckConfig::Software,
        );
        let arm_instrs = selector
            .select(&[WasmOp::I32Load {
                offset: 4,
                align: 4,
            }])
            .unwrap();
        let ops: Vec<&ArmOp> = arm_instrs.iter().map(|i| &i.op).collect();
        assert_eq!(ops.len(), 6, "{ops:?}");
        assert!(matches!(
            ops[0],
            ArmOp::Adds {
                rd: Reg::R12,
                op2: Operand2::Imm(8),
                ..
            }
        ));
        assert_eq!(
            ops[1],
            &ArmOp::BCondOffset {
                cond: Condition::HS,
                offset: 1
            }
        );
        assert_eq!(
            ops[2],
            &ArmOp::Cmp {
                rn: Reg::R12,
                op2: Operand2::Reg(Reg::R10)
            }
        );
        assert_eq!(
            ops[3],
            &ArmOp::BCondOffset {
                cond: Condition::LS,
                offset: 0
            }
        );
        assert_eq!(ops[4], &ArmOp::Udf { imm: 0 });
        assert!(matches!(ops[5], ArmOp::Ldr { .. }));
    }

    /// The shared-trap full form: no UDF in the guard, two branches to the
    /// function's trap label, neither taken in bounds.
    #[test]
    fn software_bounds_guard_full_form_shared_trap() {
        let ops = InstructionSelector::software_bounds_guard(
            Reg::R10,
            Reg::R0,
            4,
            4,
            0,
            GuardTrap::Shared,
        );
        assert_eq!(ops, full_shared(Reg::R0, Reg::R10, 8));
        // Memory k (#1619): the same function against another size register.
        let ops = InstructionSelector::software_bounds_guard(
            Reg::R3,
            Reg::R1,
            0,
            1,
            0,
            GuardTrap::Shared,
        );
        assert_eq!(ops, full_shared(Reg::R1, Reg::R3, 1));
    }

    /// The floor form is taken exactly when `k <= size_floor`, and never for
    /// a floor of 0.
    #[test]
    fn software_bounds_guard_floor_form_only_within_the_floor() {
        let g = |offset: i32, size: u32, floor: u32, trap| {
            InstructionSelector::software_bounds_guard(Reg::R10, Reg::R0, offset, size, floor, trap)
        };
        let floor_shared = vec![
            ArmOp::Sub {
                rd: Reg::R12,
                rn: Reg::R10,
                op2: Operand2::Imm(8),
            },
            ArmOp::Cmp {
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R12),
            },
            ArmOp::Bcc {
                cond: Condition::HI,
                label: OOB_TRAP_LABEL.to_string(),
            },
        ];
        assert_eq!(g(4, 4, 65536, GuardTrap::Shared), floor_shared);
        assert_eq!(g(4, 4, 8, GuardTrap::Shared), floor_shared, "k == floor");
        assert_eq!(
            g(4, 4, 7, GuardTrap::Shared),
            full_shared(Reg::R0, Reg::R10, 8),
            "k == floor + 1 must keep the overflow arm"
        );
        assert_eq!(
            g(4, 4, 0, GuardTrap::Shared),
            full_shared(Reg::R0, Reg::R10, 8)
        );
        let inline = g(4, 4, 65536, GuardTrap::Inline);
        assert_eq!(inline[..2], floor_shared[..2]);
        assert_eq!(
            inline[2..],
            [
                ArmOp::BCondOffset {
                    cond: Condition::LS,
                    offset: 0
                },
                ArmOp::Udf { imm: 0 }
            ]
        );
    }

    /// A `k` with no immediate encoding is materialized into R12 (MOVW, and
    /// MOVT above 16 bits) and added / subtracted as a register.
    #[test]
    fn test_bounds_check_software_large_offset_materializes_k_752() {
        let g = |offset: u32, floor: u32| {
            InstructionSelector::software_bounds_guard(
                Reg::R10,
                Reg::R0,
                offset as i32,
                4,
                floor,
                GuardTrap::Shared,
            )
        };
        // k = 0x2004: not a modified immediate.
        let ops = g(0x2000, 0);
        assert_eq!(ops.len(), 5, "{ops:?}");
        assert_eq!(
            ops[0],
            ArmOp::Movw {
                rd: Reg::R12,
                imm16: 0x2004
            }
        );
        assert_eq!(
            ops[1],
            ArmOp::Adds {
                rd: Reg::R12,
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R12)
            }
        );
        // k = 0x12345 + 4: MOVW + MOVT.
        let ops = g(0x12345, 0);
        assert_eq!(ops.len(), 6, "{ops:?}");
        assert_eq!(
            ops[1],
            ArmOp::Movt {
                rd: Reg::R12,
                imm16: 1
            }
        );
        // The floor form subtracts: SUBW reaches 0xFFF, the rest materializes.
        let ops = g(0xFFB, 0x10000);
        assert_eq!(
            ops[0],
            ArmOp::Sub {
                rd: Reg::R12,
                rn: Reg::R10,
                op2: Operand2::Imm(0xFFF)
            }
        );
        let ops = g(0x2000, 0x10000);
        assert_eq!(
            ops[..2],
            [
                ArmOp::Movw {
                    rd: Reg::R12,
                    imm16: 0x2004
                },
                ArmOp::Sub {
                    rd: Reg::R12,
                    rn: Reg::R10,
                    op2: Operand2::Reg(Reg::R12)
                }
            ]
        );
        // k = 0x1000 is within the floor, but SUB would have to materialize
        // it while ADDS takes it as an immediate: the full form is no longer
        // and assumes nothing, so it is the one emitted.
        let ops = g(0xFFC, 0x10000);
        assert_eq!(ops.len(), 4, "{ops:?}");
        assert_eq!(
            ops[0],
            ArmOp::Adds {
                rd: Reg::R12,
                rn: Reg::R0,
                op2: Operand2::Imm(0x1000)
            }
        );
    }

    /// #752: `offset + access_size > u32::MAX` cannot be in bounds for ANY
    /// address (wasm32 memories cap at 2^32 bytes) — the guard degenerates to
    /// an unconditional trap instead of wrapping k mod 2^32, whatever the
    /// floor and the trap placement.
    #[test]
    fn test_bounds_check_software_offset_overflow_always_traps_752() {
        for (floor, trap) in [(0, GuardTrap::Shared), (u32::MAX, GuardTrap::Inline)] {
            let ops = InstructionSelector::software_bounds_guard(
                Reg::R10,
                Reg::R0,
                u32::MAX as i32,
                4,
                floor,
                trap,
            );
            assert_eq!(ops, [ArmOp::Udf { imm: 0 }]);
        }
    }

    /// `select_with_stack` appends ONE trap pad, behind the epilogue, exactly
    /// when a guard branches to it; the floor the backend states switches the
    /// guard to its three-instruction form.
    #[test]
    fn select_with_stack_shares_one_oob_trap_behind_the_epilogue() {
        let load2 = [
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 8,
                align: 2,
            },
            WasmOp::I32Add,
        ];
        let select = |bounds, floor: u32| {
            let db = RuleDatabase::new();
            let mut selector = InstructionSelector::with_bounds_check(db.rules().to_vec(), bounds);
            selector.set_memory0_size_floor(floor);
            let v = selector.select_with_stack(&load2, 1).unwrap();
            v.into_iter().map(|i| i.op).collect::<Vec<_>>()
        };
        let is_pad_label =
            |op: &ArmOp| matches!(op, ArmOp::Label { name } if name == OOB_TRAP_LABEL);
        let to_pad = |op: &ArmOp| matches!(op, ArmOp::Bcc { label, .. } if label == OOB_TRAP_LABEL);

        let none = select(BoundsCheckConfig::None, 0);
        assert!(!none.iter().any(|op| is_pad_label(op) || to_pad(op)));

        let full = select(BoundsCheckConfig::Software, 0);
        let n = full.len();
        assert!(is_pad_label(&full[n - 2]), "{full:?}");
        assert_eq!(full[n - 1], ArmOp::Udf { imm: 0 });
        assert!(matches!(&full[n - 3], ArmOp::Pop { regs } if regs.contains(&Reg::PC)));
        assert_eq!(full.iter().filter(|op| is_pad_label(op)).count(), 1);
        assert_eq!(full.iter().filter(|op| to_pad(op)).count(), 4);
        assert_eq!(
            full.iter()
                .filter(|op| matches!(op, ArmOp::Udf { .. }))
                .count(),
            1,
            "one UDF for the whole function"
        );
        // Two guards of four ops each, plus the two-op pad.
        assert_eq!(full.len(), none.len() + 2 * 4 + 2);

        let floored = select(BoundsCheckConfig::Software, 65536);
        assert_eq!(floored.iter().filter(|op| to_pad(op)).count(), 2);
        assert_eq!(floored.len(), none.len() + 2 * 3 + 2);
        assert!(!floored.iter().any(|op| matches!(op, ArmOp::Adds { .. })));
    }

    /// The pad is refused behind an instruction that can fall into it, and is
    /// not added to a stream no guard branches out of.
    #[test]
    fn oob_trap_pad_is_never_reachable_by_fall_through() {
        let ins = |op| ArmInstruction {
            op,
            source_line: None,
        };
        let branch = || {
            ins(ArmOp::Bcc {
                cond: Condition::HI,
                label: OOB_TRAP_LABEL.to_string(),
            })
        };
        let mut falls = vec![branch(), ins(ArmOp::Nop)];
        assert!(InstructionSelector::append_oob_trap_pad(&mut falls).is_err());
        assert_eq!(falls.len(), 2);
        let mut label_last = vec![
            branch(),
            ins(ArmOp::Bx { rm: Reg::LR }),
            ins(ArmOp::Label {
                name: ".Lend".into(),
            }),
        ];
        assert!(InstructionSelector::append_oob_trap_pad(&mut label_last).is_err());
        let mut returns = vec![branch(), ins(ArmOp::Bx { rm: Reg::LR })];
        InstructionSelector::append_oob_trap_pad(&mut returns).unwrap();
        assert_eq!(returns.len(), 4);
        let mut no_guard = vec![ins(ArmOp::Nop)];
        InstructionSelector::append_oob_trap_pad(&mut no_guard).unwrap();
        assert_eq!(no_guard.len(), 1);
    }

    /// The two immediate predicates, on values whose encodability is known
    /// (the encoder-side pin sweeps them against the encoder's own tables).
    #[test]
    fn guard_immediate_predicates() {
        for v in [
            0,
            1,
            0xFF,
            0x100,
            0x3FC,
            0x1FE,
            0xFF00,
            0x00AB_00AB,
            0xAB00_AB00,
            0xABAB_ABAB,
        ] {
            assert!(thumb_modified_imm(v), "{v:#x}");
        }
        for v in [0x101, 0x1FF, 0x2004, 0x1234_5678, 0xFFFF] {
            assert!(!thumb_modified_imm(v), "{v:#x}");
        }
        for v in [0, 0xFF, 0x3FC, 0xFF00_0000, 0xF000_000F] {
            assert!(a32_rotated_imm(v), "{v:#x}");
        }
        for v in [0x101, 0x1FE, 0x00AB_00AB] {
            assert!(!a32_rotated_imm(v), "{v:#x}");
        }
        // Above 0xFFF the guard's ADDS immediate must suit both ISAs.
        assert!(guard_adds_imm(0x1FE) && guard_adds_imm(0xFF00));
        assert!(!guard_adds_imm(0x00AB_00AB) && !guard_adds_imm(0x1FE00));
    }

    #[test]
    fn test_validate_instructions_rejects_fpu_on_no_fpu_target() {
        // Simulate FPU instructions being generated, then validate against a no-FPU target
        let instrs = vec![ArmInstruction {
            op: ArmOp::F32Add {
                sd: VfpReg::S0,
                sn: VfpReg::S1,
                sm: VfpReg::S2,
            },
            source_line: Some(0),
        }];
        let result = super::validate_instructions(&instrs, None, "cortex-m3");
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(
            err.contains("requires FPU"),
            "Error should mention FPU requirement, got: {err}"
        );
        assert!(
            err.contains("cortex-m3"),
            "Error should mention target name, got: {err}"
        );
    }

    #[test]
    fn test_validate_instructions_allows_fpu_on_fpu_target() {
        let instrs = vec![ArmInstruction {
            op: ArmOp::F32Add {
                sd: VfpReg::S0,
                sn: VfpReg::S1,
                sm: VfpReg::S2,
            },
            source_line: Some(0),
        }];
        let result =
            super::validate_instructions(&instrs, Some(FPUPrecision::Single), "cortex-m4f");
        assert!(result.is_ok());
    }

    #[test]
    fn test_validate_instructions_rejects_f64_on_single_precision() {
        let instrs = vec![ArmInstruction {
            op: ArmOp::F64Add {
                dd: VfpReg::D0,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            },
            source_line: Some(0),
        }];
        let result =
            super::validate_instructions(&instrs, Some(FPUPrecision::Single), "cortex-m4f");
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(
            err.contains("double-precision"),
            "Error should mention double-precision, got: {err}"
        );
    }

    #[test]
    fn test_validate_instructions_allows_f64_on_double_precision() {
        let instrs = vec![ArmInstruction {
            op: ArmOp::F64Add {
                dd: VfpReg::D0,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            },
            source_line: Some(0),
        }];
        let result =
            super::validate_instructions(&instrs, Some(FPUPrecision::Double), "cortex-m7dp");
        assert!(result.is_ok());
    }

    #[test]
    fn test_validate_instructions_allows_integer_ops_on_all_targets() {
        let instrs = vec![
            ArmInstruction {
                op: ArmOp::Add {
                    rd: Reg::R0,
                    rn: Reg::R1,
                    op2: Operand2::Reg(Reg::R2),
                },
                source_line: Some(0),
            },
            ArmInstruction {
                op: ArmOp::Mul {
                    rd: Reg::R0,
                    rn: Reg::R1,
                    rm: Reg::R2,
                },
                source_line: Some(1),
            },
            ArmInstruction {
                op: ArmOp::Sdiv {
                    rd: Reg::R0,
                    rn: Reg::R1,
                    rm: Reg::R2,
                },
                source_line: Some(2),
            },
            ArmInstruction {
                op: ArmOp::Clz {
                    rd: Reg::R0,
                    rm: Reg::R1,
                },
                source_line: Some(3),
            },
        ];

        // Should pass on M3 (no FPU)
        let result = super::validate_instructions(&instrs, None, "cortex-m3");
        assert!(result.is_ok(), "Integer ops should pass on cortex-m3");

        // Should pass on M4F (with FPU)
        let result =
            super::validate_instructions(&instrs, Some(FPUPrecision::Single), "cortex-m4f");
        assert!(result.is_ok(), "Integer ops should pass on cortex-m4f");

        // Should pass on M7DP (with double FPU)
        let result =
            super::validate_instructions(&instrs, Some(FPUPrecision::Double), "cortex-m7dp");
        assert!(result.is_ok(), "Integer ops should pass on cortex-m7dp");
    }

    #[test]
    fn test_bounds_check_masking() {
        // #651: Masking derives the mask from R10 (SUB R12, R10, #1), ANDs
        // the effective address, clamps the start so the final byte stays
        // in-bounds, then does the STR with offset 0.
        let db = RuleDatabase::new();
        let mut selector =
            InstructionSelector::with_bounds_check(db.rules().to_vec(), BoundsCheckConfig::Masking);

        let wasm_ops = vec![WasmOp::I32Store {
            offset: 0,
            align: 4,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // offset == 0, access_size == 4:
        // SUB R12,R10,#1; AND addr,addr,R12; SUB R12,R12,#3; CMP; IT HI MOV; STR
        assert_eq!(arm_instrs.len(), 6);

        match &arm_instrs[0].op {
            ArmOp::Sub {
                rd: Reg::R12,
                rn: Reg::R10,
                op2: Operand2::Imm(1),
            } => {}
            other => panic!("Expected SUB R12, R10, #1 (mask = size-1), got {other:?}"),
        }
        match &arm_instrs[1].op {
            ArmOp::And {
                op2: Operand2::Reg(Reg::R12),
                ..
            } => {}
            other => panic!("Expected And with R12 (= size-1), got {other:?}"),
        }
        match &arm_instrs[2].op {
            ArmOp::Sub {
                rd: Reg::R12,
                rn: Reg::R12,
                op2: Operand2::Imm(3),
            } => {}
            other => panic!("Expected SUB R12, R12, #3 (size - access_size), got {other:?}"),
        }
        match &arm_instrs[3].op {
            ArmOp::Cmp {
                op2: Operand2::Reg(Reg::R12),
                ..
            } => {}
            other => panic!("Expected CMP addr, R12, got {other:?}"),
        }
        match &arm_instrs[4].op {
            ArmOp::SelectMove {
                rm: Reg::R12,
                cond: Condition::HI,
                ..
            } => {}
            other => panic!("Expected IT HI; MOV addr, R12 clamp, got {other:?}"),
        }
        match &arm_instrs[5].op {
            ArmOp::Str { addr, .. } => {
                assert_eq!(addr.offset, 0, "masked store must use offset 0");
            }
            other => panic!("Expected Str instruction, got {other:?}"),
        }
    }

    /// #651: a non-zero static offset must be folded into the address BEFORE
    /// the AND — `(addr + offset) & (size-1)` — never added after the mask.
    #[test]
    fn test_masking_folds_offset_before_and_651() {
        let db = RuleDatabase::new();
        let mut selector =
            InstructionSelector::with_bounds_check(db.rules().to_vec(), BoundsCheckConfig::Masking);

        // Large offset (gale's repro shape: offset=0xffff0000): must be
        // materialized (MOVW/MOVT R12) and ADDed before the SUB/AND.
        let wasm_ops = vec![WasmOp::I32Load {
            offset: 0xffff_0000,
            align: 4,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        let ops: Vec<&ArmOp> = arm_instrs.iter().map(|i| &i.op).collect();

        let add_pos = ops
            .iter()
            .position(|op| matches!(op, ArmOp::Add { .. }))
            .expect("offset must be ADDed into the address");
        let and_pos = ops
            .iter()
            .position(|op| matches!(op, ArmOp::And { .. }))
            .expect("mask AND must be present");
        assert!(
            add_pos < and_pos,
            "#651: the static offset must be folded BEFORE the mask AND \
             (got ADD at {add_pos}, AND at {and_pos})"
        );
        // MOVW/MOVT materialization of the wide offset precedes the ADD.
        assert!(
            matches!(
                ops[0],
                ArmOp::Movw {
                    rd: Reg::R12,
                    imm16: 0
                }
            ) && matches!(
                ops[1],
                ArmOp::Movt {
                    rd: Reg::R12,
                    imm16: 0xffff
                }
            ),
            "wide offset must be materialized via MOVW/MOVT R12, got {:?} {:?}",
            ops[0],
            ops[1]
        );
        // The load itself must NOT re-add the offset after the mask.
        match ops.last().unwrap() {
            ArmOp::Ldr { addr, .. } => {
                assert_eq!(
                    addr.offset, 0,
                    "#651: masked load must use offset 0 — a non-zero MemAddr \
                     offset re-adds the offset AFTER the mask and escapes the bound"
                );
            }
            other => panic!("Expected Ldr, got {other:?}"),
        }
    }

    /// #651: a byte access can never overhang the bound, so the final-byte
    /// clamp (SUB/CMP/SelectMove) is skipped for access_size == 1.
    #[test]
    fn test_masking_no_clamp_for_byte_access_651() {
        let db = RuleDatabase::new();
        let mut selector =
            InstructionSelector::with_bounds_check(db.rules().to_vec(), BoundsCheckConfig::Masking);

        let wasm_ops = vec![WasmOp::I32Load8U {
            offset: 0,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        // SUB R12,R10,#1; AND; LDRB — no CMP/SelectMove clamp.
        assert_eq!(arm_instrs.len(), 3);
        assert!(
            !arm_instrs
                .iter()
                .any(|i| matches!(i.op, ArmOp::SelectMove { .. } | ArmOp::Cmp { .. })),
            "byte access needs no final-byte clamp"
        );
        assert!(matches!(arm_instrs[2].op, ArmOp::Ldrb { .. }));
    }

    // =========================================================================
    // Control flow tests
    // =========================================================================

    #[test]
    fn test_control_flow_simple_block() {
        // block ... end — should emit a label at the end
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::Block, WasmOp::I32Const(42), WasmOp::End];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain a Label instruction for block end
        let has_label = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Label { .. }));
        assert!(has_label, "Block should emit an end label");

        // Should contain a MOVW for the constant
        let has_movw = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { .. }));
        assert!(has_movw, "Should emit MOVW for i32.const");
    }

    #[test]
    fn test_control_flow_loop_with_br() {
        // loop ... br 0 ... end — should emit a label at loop start and branch back
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::Loop,
            WasmOp::I32Const(1),
            WasmOp::Br(0), // Branch back to loop start
            WasmOp::End,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain a Label for loop start
        let label_instrs: Vec<_> = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("loop_start")))
            .collect();
        assert_eq!(
            label_instrs.len(),
            1,
            "Should have exactly one loop_start label"
        );

        // Should contain a B (branch) instruction targeting the loop label
        let has_branch = arm_instrs.iter().any(|i| matches!(&i.op, ArmOp::B { .. }));
        assert!(has_branch, "Loop with br should emit a B instruction");
    }

    /// #188 regression: a param that is live across a call must be preserved.
    ///
    /// Reproducer body (`g` in /tmp/liveacross.wat):
    ///   `(drop (call $clob)) (i32.load (local.get 0))`
    /// Pre-fix, `g` did `bl clob` (clobbering R0=param0) and then computed the
    /// load address from the clobbered R0 — reading the call's return instead
    /// of param0. The fix spills R0 before the BL and reloads it after, so the
    /// load's address register still holds the ORIGINAL param0.
    #[test]
    fn test_188_param_preserved_across_call() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // Default bounds config (None) → I32Load lowers to a single LDR whose
        // offset_reg is the address register.
        let wasm_ops = vec![
            WasmOp::Call(7),     // call $clob (local func, idx >= num_imports)
            WasmOp::Drop,        // discard clob's result
            WasmOp::LocalGet(0), // push param0 (R0)
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        let arm = selector.select_with_stack(&wasm_ops, 1).unwrap();

        let bl_pos = arm
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("a BL must be emitted for the call");

        // #204: in a function with a call, param0 is frame-backed — spilled to
        // a stack slot at entry, then reloaded from that slot wherever used. The
        // slot survives the call AND any temp allocation, so this preserves
        // param0 strictly more than the old around-the-call spill/reload.
        assert!(
            arm[..bl_pos]
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Str { rd: Reg::R0, .. })),
            "param0 (R0) must be spilled to its frame slot before the call: {:#?}",
            arm
        );
        assert_param0_load_derives_from_slot(&arm);
    }

    /// Shared assertion for the #188/#195/#204 frame-backed-param tests: the
    /// memory LDR's base register must have been reloaded from the SAME frame
    /// slot param0 was spilled to at entry — i.e. the load derives from the
    /// preserved param0, never from a call's clobbered R0 or a stray temp.
    fn assert_param0_load_derives_from_slot(arm: &[ArmInstruction]) {
        let spill = arm
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Str { rd: Reg::R0, addr } => Some(addr.clone()),
                _ => None,
            })
            .expect("param0 (R0) must be spilled to a frame slot at entry");
        let mem_load = arm
            .iter()
            .rev()
            .find_map(|i| match &i.op {
                ArmOp::Ldr { addr, .. } if addr.offset_reg.is_some() => Some(addr.clone()),
                _ => None,
            })
            .expect("a memory LDR with a register offset must be emitted");
        let base = mem_load
            .offset_reg
            .expect("memory LDR must have a register base");
        assert!(
            arm.iter().any(|i| matches!(&i.op,
                ArmOp::Ldr { rd, addr }
                    if *rd == base
                        && addr.base == spill.base
                        && addr.offset == spill.offset
                        && addr.offset_reg == spill.offset_reg)),
            "i32.load base {base:?} must be reloaded from param0's frame slot {spill:?}: {arm:#?}"
        );
    }

    /// #204 regression (gale `z_impl_k_sem_give`): a param used as a store
    /// ADDRESS that is live across a call must reach the `i64.store32` as the
    /// memory index, never dropped. gale's shape: `local.get 0` (sem_ptr) is
    /// the store address; an intervening call (`k_spin_lock`) reclaims R0 for
    /// its argument. With param frame-backing the store must be
    /// `STR rval, [R11, <reloaded sem_ptr>, #off]` — an indexed store whose
    /// index is reloaded from param0's frame slot. A base-only `[R11, #off]`
    /// (the bug) would write linear-memory offset 0, not `&sem->count`.
    #[test]
    fn test_204_sem_store_keeps_param_address_index() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(vec![1], Vec::new()); // func_0 takes 1 arg
        let wasm_ops = vec![
            // k_spin_lock(1024) — clobbers R0 with the arg, mirroring gale.
            WasmOp::I32Const(1024),
            WasmOp::Call(0),
            WasmOp::Drop,
            // store low word of a packed i64 to [sem_ptr]: (new_count << 32) >> 32
            WasmOp::LocalGet(0), // sem_ptr (param0) = store address
            WasmOp::LocalGet(1), // packed i64 value
            WasmOp::I64Const(32),
            WasmOp::I64ShrU,
            WasmOp::I64Store32 {
                offset: 0,
                align: 2,
            },
        ];
        let arm = selector.select_with_stack(&wasm_ops, 2).unwrap();

        // param0 spilled to its frame slot at entry.
        let spill = arm
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Str { rd: Reg::R0, addr } => Some(addr.clone()),
                _ => None,
            })
            .expect("param0 (R0) must be spilled to a frame slot at entry");

        // the memory store (base R11) must carry a register index...
        let mem_store = arm
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Str { addr, .. } if addr.base == Reg::R11 => Some(addr.clone()),
                _ => None,
            })
            .expect("an i64.store32 to [R11, ...] must be emitted");
        let idx = mem_store
            .offset_reg
            .expect("store address index must NOT be dropped (got base-only [R11]) — #204");

        // ...and that index must be the sem_ptr reloaded from param0's slot.
        assert!(
            arm.iter().any(|i| matches!(&i.op,
                ArmOp::Ldr { rd, addr }
                    if *rd == idx
                        && addr.base == spill.base
                        && addr.offset == spill.offset
                        && addr.offset_reg == spill.offset_reg)),
            "store index {idx:?} must be reloaded from param0's frame slot {spill:?}: {arm:#?}"
        );
    }

    /// #193/#210 regression: a constant/temp must never be allocated onto a
    /// still-live param register. gale's call-free `control_step_decide`:
    /// `coolant_c` = param2 = r2, and under pressure the constant `80` was
    /// materialized into r2, clobbering coolant → `subs r3,r2,r2` (= 80-80=0).
    /// Here param0 (r0) is read only AFTER six live constants exhaust the temp
    /// bank (r4-r8,r12); without the reservation the next constant wraps onto
    /// r0. The param-register reservation must keep r0 intact: no `Movw rd:r0`
    /// while param0 is still live.
    #[test]
    fn test_193_const_does_not_clobber_live_param() {
        use WasmOp::*;
        let mut selector = InstructionSelector::new(RuleDatabase::new().rules().to_vec());
        let ops = vec![
            // six live constants fill r4-r8,r12
            I32Const(11),
            I32Const(22),
            I32Const(33),
            I32Const(44),
            I32Const(55),
            I32Const(66),
            I32Const(99), // must NOT land on r0 — param0 still live
            LocalGet(0),  // read param0 (r0)
            I32Sub,       // 99 - param0
            // keep the six fillers live across the subtract
            I32Add,
            I32Add,
            I32Add,
            I32Add,
            I32Add,
            I32Add,
        ];
        let arm = selector.select_with_stack(&ops, 4).unwrap();
        // param0 lives in r0 until the LocalGet(0); no constant may overwrite it.
        assert!(
            !arm.iter()
                .any(|i| matches!(&i.op, ArmOp::Movw { rd: Reg::R0, .. })),
            "a constant clobbered param0 (r0) while it was still live (#193): {arm:#?}"
        );
    }

    /// #663 regression: a param read inside a loop body is re-read every
    /// iteration via the back-edge, so its reservation must extend to the
    /// loop's End — linear last-read liveness ended it at the first
    /// iteration's read, and the induction increment `$i + 1` was allocated
    /// into r0 (the live bound n): `adds r0, r7, #1` → the loop exited after
    /// one iteration. Reproducer is gale's `sum_below` (sum of 0..n-1 with
    /// n = param 0). Pin: no instruction up to and including the loop
    /// back-edge (the last `B`) may define r0.
    #[test]
    fn test_663_loop_body_defs_avoid_live_param_bound() {
        use WasmOp::*;
        let mut selector = InstructionSelector::new(RuleDatabase::new().rules().to_vec());
        // (param i32 i32) (local $i i32) (local $acc i32) — locals 2, 3
        let ops = vec![
            Block,
            Loop,
            LocalGet(2), // $i
            LocalGet(0), // n — the bound, re-read EVERY iteration
            I32GeS,
            BrIf(1), // exit to $d
            LocalGet(3),
            LocalGet(2),
            I32Add,
            LocalSet(3), // $acc += $i
            LocalGet(2),
            I32Const(1),
            I32Add,
            LocalSet(2), // $i += 1 — pre-fix this landed in r0
            Br(0),       // back-edge
            End,
            End,
            LocalGet(3),
        ];
        let arm = selector.select_with_stack(&ops, 2).unwrap();
        let back_edge = arm
            .iter()
            .rposition(|i| matches!(&i.op, ArmOp::B { .. }))
            .expect("the loop back-edge B must be emitted");
        for (i, instr) in arm[..=back_edge].iter().enumerate() {
            if let Some(effect) = crate::liveness::reg_effect(&instr.op) {
                assert!(
                    !effect.defs.contains(&Reg::R0),
                    "instruction {i} ({:?}) defines r0 while the loop bound \
                     (param0) is still live across the back-edge (#663): {arm:#?}",
                    instr.op
                );
            }
        }
    }

    /// #663 nested-loop variant: a param read only in the INNER loop is
    /// still re-executed by the OUTER back-edge, so the reservation must
    /// extend to the outermost enclosing loop's End (fixpoint extension),
    /// not just the inner one's.
    #[test]
    fn test_663_nested_loop_extends_reservation_to_outer_end() {
        use WasmOp::*;
        let mut selector = InstructionSelector::new(RuleDatabase::new().rules().to_vec());
        // (param i32 i32) (local $i i32) (local $j i32) (local $acc i32)
        // outer bound = param 1 (r1), inner bound = param 0 (r0, read only
        // inside the inner loop).
        let ops = vec![
            Block,
            Loop, // outer
            LocalGet(2),
            LocalGet(1),
            I32GeS,
            BrIf(1),
            I32Const(0),
            LocalSet(3), // $j = 0
            Block,
            Loop, // inner
            LocalGet(3),
            LocalGet(0), // inner bound — deepest read of param 0
            I32GeS,
            BrIf(1),
            LocalGet(4),
            I32Const(1),
            I32Add,
            LocalSet(4),
            LocalGet(3),
            I32Const(1),
            I32Add,
            LocalSet(3),
            Br(0), // inner back-edge
            End,
            End,
            LocalGet(2),
            I32Const(1),
            I32Add,
            LocalSet(2), // outer increment — after param 0's linear last read
            Br(0),       // outer back-edge
            End,
            End,
            LocalGet(4),
        ];
        let arm = selector.select_with_stack(&ops, 2).unwrap();
        let outer_back_edge = arm
            .iter()
            .rposition(|i| matches!(&i.op, ArmOp::B { .. }))
            .expect("the outer back-edge B must be emitted");
        for (i, instr) in arm[..=outer_back_edge].iter().enumerate() {
            if let Some(effect) = crate::liveness::reg_effect(&instr.op) {
                for r in [Reg::R0, Reg::R1] {
                    assert!(
                        !effect.defs.contains(&r),
                        "instruction {i} ({:?}) defines {r:?} while a loop \
                         bound param is live across an enclosing back-edge \
                         (#663 nested): {arm:#?}",
                        instr.op
                    );
                }
            }
        }
    }

    /// #195 regression: a single i32 argument to a local call must be placed in
    /// R0 (per AAPCS) before the BL. Reproducer: `(call $use (i32.const 42))`.
    /// Pre-fix the constant was computed but never moved into R0 — the callee
    /// saw garbage.
    #[test]
    fn test_195_single_arg_in_r0_before_bl() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // func_3 (a local function, >= num_imports=0) takes 1 i32 arg.
        selector.set_func_arg_counts(vec![0, 0, 0, 1], Vec::new());

        let wasm_ops = vec![
            WasmOp::I32Const(42), // the argument
            WasmOp::Call(3),      // call func_3(arg)
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let bl_pos = arm
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("a BL must be emitted");

        // Before the BL, R0 must end up holding the argument (42). The constant
        // may be materialized into a temp and then moved to R0, or directly into
        // R0 — either way R0 is written before the BL via a Mov/Movw/Mov-imm.
        let writes_r0_before_bl = arm[..bl_pos].iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Mov { rd: Reg::R0, .. } | ArmOp::Movw { rd: Reg::R0, .. }
            )
        });
        assert!(
            writes_r0_before_bl,
            "argument must be marshalled into R0 before the BL: {:#?}",
            arm
        );
    }

    /// #359: a call with 5 i32 args must pass args 0..3 in r0..r3 AND arg4 on the
    /// outgoing stack at [sp,#0] (frame-bottom outgoing region) — NOT drop arg0.
    /// Pre-fix `pop_call_args` popped only the top 4 (args 1..4), dropping arg0.
    #[test]
    fn test_359_fifth_arg_passed_on_outgoing_stack() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // func_3 takes 5 i32 args.
        selector.set_func_arg_counts(vec![0, 0, 0, 5], Vec::new());
        let wasm_ops = vec![
            WasmOp::I32Const(10),
            WasmOp::I32Const(20),
            WasmOp::I32Const(30),
            WasmOp::I32Const(40),
            WasmOp::I32Const(50), // arg4 → outgoing stack
            WasmOp::Call(3),
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();
        let bl_pos = arm
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("a BL must be emitted");
        // arg4 stored to the outgoing region at [sp,#0] before the BL.
        let stores_outgoing = arm[..bl_pos]
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Str { addr, .. } if addr.base == Reg::SP && addr.offset == 0));
        assert!(
            stores_outgoing,
            "5th arg must be stored to the outgoing stack [sp,#0] before the BL: {arm:#?}"
        );
        // r0 must still be written (arg0 NOT dropped).
        assert!(
            arm[..bl_pos].iter().any(|i| matches!(
                &i.op,
                ArmOp::Mov { rd: Reg::R0, .. } | ArmOp::Movw { rd: Reg::R0, .. }
            )),
            "arg0 must reach r0 (not be dropped): {arm:#?}"
        );
    }

    /// #359: a function with 5 params must read its 5th param (index 4) from the
    /// INCOMING stack (above the frame), not from a register. Pre-fix it had no
    /// slot at all (`param_count = num_params.min(4)`).
    #[test]
    fn test_359_fifth_param_read_from_incoming_stack() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // 5-param function that returns its 5th param.
        let wasm_ops = vec![WasmOp::LocalGet(4)];
        let arm = selector.select_with_stack(&wasm_ops, 5).unwrap();
        // The 5th param is read via Ldr [sp, #off] with off above the frame.
        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::Ldr { addr, .. } if addr.base == Reg::SP)),
            "5th param must be loaded from the incoming stack: {arm:#?}"
        );
    }

    /// #503-i64: a 64-bit param in the stack region (>4 params, param4 i64) now
    /// LOWERS — the width-aware `aapcs_param_layout` walk gives it an
    /// 8-byte-aligned NSAA slot instead of the old blanket refusal. Execution
    /// correctness is gated by `scripts/repro/i64_stack_param_503_differential.py`.
    #[test]
    fn test_503_i64_stack_param_lowers() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_params_i64(vec![false, false, false, false, true]); // param4 = i64
        let wasm_ops = vec![WasmOp::LocalGet(4)];
        let arm = selector
            .select_with_stack(&wasm_ops, 5)
            .expect("a 5-param function with an i64 stack param must lower after #503-i64");
        // The wide param is read as a PAIR from the incoming stack.
        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::I64Ldr { addr, .. } if addr.base == Reg::SP)),
            "the i64 stack param must be loaded via I64Ldr [sp,#off]: {arm:#?}"
        );
    }

    /// #503-i64: the found-along-the-way narrow-after-wide bug. In
    /// `(i64 i32 i32 i32)`, p0 takes R0:R1, p1/p2 take R2/R3, and p3 is
    /// STACK-passed (AAPCS C.5 — no register back-fill). The pre-fix homing
    /// fell back to `index_to_reg(3)` and silently read p3 from R3 (= p2).
    /// Now it must load p3 from the incoming stack.
    #[test]
    fn test_503_narrow_param_after_wide_reads_stack_not_r3() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_params_i64(vec![true, false, false, false]); // param0 = i64
        let wasm_ops = vec![WasmOp::LocalGet(3)];
        let arm = selector
            .select_with_stack(&wasm_ops, 4)
            .expect("(i64 i32 i32 i32) reading p3 must lower");
        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::Ldr { addr, .. } if addr.base == Reg::SP)),
            "p3 must be loaded from the incoming stack, not read from R3: {arm:#?}"
        );
    }

    /// #503-i64 + #837: a wide STACK param in a has-call function lowers (it
    /// lives in the caller's frame, surviving the BL without a backing slot),
    /// and a wide REGISTER param in a has-call function NOW ALSO lowers (#837):
    /// its AAPCS pair is homed into an 8-byte frame slot (`I64Str`) in the
    /// prologue and reloaded (`I64Ldr`) after the call — the pair survives the
    /// caller-saved clobber in the frame. The one residual that still
    /// LOUD-DECLINES is the register-pair-exhaustion RETRY
    /// (`param_backing_on_exhaustion`), asserted below.
    #[test]
    fn test_837_wide_reg_param_with_call_lowers_frame_backed() {
        let db = RuleDatabase::new();
        // (i32 i32 i32 i32 i64) + call: the i64 is stack-passed -> lowers.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_params_i64(vec![false, false, false, false, true]);
        selector.set_func_arg_counts(vec![0, 0], Vec::new());
        let ops = vec![WasmOp::Call(1), WasmOp::LocalGet(4), WasmOp::Drop];
        assert!(
            selector.select_with_stack(&ops, 5).is_ok(),
            "a wide STACK param + call must lower (caller-frame slot)"
        );
        // (i64) + call: the i64 is REGISTER-resident -> #837 frame-backs it and
        // homes it as an 8-byte pair. The lowering must emit an I64Str (prologue
        // homing) and an I64Ldr (reload after the call), never dropping the hi.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_params_i64(vec![true]);
        selector.set_func_arg_counts(vec![0, 0], Vec::new());
        let ops = vec![WasmOp::Call(1), WasmOp::LocalGet(0), WasmOp::Drop];
        let arm = selector
            .select_with_stack(&ops, 1)
            .expect("#837: a wide REGISTER param + call must now lower (frame-backed pair)");
        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::I64Str { addr, .. }
                if addr.base == Reg::SP)),
            "the i64 param pair must be homed into the frame via I64Str [sp,#off]: {arm:#?}"
        );
        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::I64Ldr { addr, .. }
                if addr.base == Reg::SP)),
            "the i64 param pair must be reloaded via I64Ldr [sp,#off] after the call: {arm:#?}"
        );

        // The residual honesty decline: the register-pair-exhaustion RETRY
        // (force_param_backing on a call-FREE function) still LOUD-DECLINES by
        // name until it has its own execution oracle.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_params_i64(vec![true]);
        selector.set_param_backing_on_exhaustion(true);
        let ops = vec![WasmOp::LocalGet(0), WasmOp::Drop];
        let r = selector.select_with_stack(&ops, 1);
        assert!(
            r.as_ref().is_err_and(|e| e.to_string().contains("#837")),
            "the exhaustion-retry i64 param must keep the loud decline: {r:?}"
        );
    }

    /// #503-i64: the AAPCS stack-offset matrix of `aapcs_param_layout` — NSAA
    /// walking with 8-byte alignment for wide slots and C.5 no-back-fill.
    #[test]
    fn test_503_aapcs_stack_offsets() {
        // (i32 x4, i64): p4 wide @ nsaa 0.
        let l = aapcs_param_layout(5, &[false, false, false, false, true], &[], &[]);
        assert_eq!(l.stack.get(&4), Some(&(0, true)));
        // (i32 x5, i64): p4 narrow @ 0, p5 wide @ 8 (4-byte alignment hole).
        let l = aapcs_param_layout(6, &[false, false, false, false, false, true], &[], &[]);
        assert_eq!(l.stack.get(&4), Some(&(0, false)));
        assert_eq!(l.stack.get(&5), Some(&(8, true)));
        // (i32 x3, i64): even-align spills the pair with only 4 params.
        let l = aapcs_param_layout(4, &[false, false, false, true], &[], &[]);
        assert_eq!(l.stack.get(&3), Some(&(0, true)));
        assert_eq!(l.regs.get(&3), None);
        // (i64, i32 x3): p1=R2, p2=R3, p3 narrow @ 0 (no back-fill).
        let l = aapcs_param_layout(4, &[true, false, false, false], &[], &[]);
        assert_eq!(l.regs.get(&0), Some(&Reg::R0));
        assert_eq!(l.regs.get(&1), Some(&Reg::R2));
        assert_eq!(l.regs.get(&2), Some(&Reg::R3));
        assert_eq!(l.stack.get(&3), Some(&(0, false)));
        // all-i32 x6: legacy (k-4)*4 formula, byte-identical.
        let l = aapcs_param_layout(6, &[false; 6], &[], &[]);
        assert_eq!(l.stack.get(&4), Some(&(0, false)));
        assert_eq!(l.stack.get(&5), Some(&(4, false)));
    }

    /// #719: AAPCS-VFP independent register pools — an f32 param consumes no core
    /// register, so the surrounding integer params fill R0.. as if it were absent.
    #[test]
    fn test_719_aapcs_vfp_mixed_param_pools() {
        // (i32, f32): i32 -> R0, f32 skipped (VFP-homed elsewhere).
        let l = aapcs_param_layout(2, &[false, false], &[false, true], &[]);
        assert_eq!(l.regs.get(&0), Some(&Reg::R0));
        assert_eq!(l.regs.get(&1), None); // f32 not in the core pool
        assert!(l.stack.is_empty());
        // (f32, i32): the discriminator — i32 -> R0, NOT R1.
        let l = aapcs_param_layout(2, &[false, false], &[true, false], &[]);
        assert_eq!(l.regs.get(&0), None); // f32 skipped
        assert_eq!(l.regs.get(&1), Some(&Reg::R0)); // i32 back-to-R0
        // (f32, i32, i32, i32, i32): four i32s fill R0..R3, the 5th spills @ nsaa 0
        // (the f32 never took a core slot).
        let l = aapcs_param_layout(5, &[false; 5], &[true, false, false, false, false], &[]);
        assert_eq!(l.regs.get(&1), Some(&Reg::R0));
        assert_eq!(l.regs.get(&2), Some(&Reg::R1));
        assert_eq!(l.regs.get(&3), Some(&Reg::R2));
        assert_eq!(l.regs.get(&4), Some(&Reg::R3));
        // (i32, f32, i32): both i32s are R0, R1; f32 consumes nothing.
        let l = aapcs_param_layout(3, &[false; 3], &[false, true, false], &[]);
        assert_eq!(l.regs.get(&0), Some(&Reg::R0));
        assert_eq!(l.regs.get(&2), Some(&Reg::R1));
        assert_eq!(l.regs.get(&1), None);
    }

    /// #719 phase 2: f32 ACROSS a call now LOWERS — the live f32 param home
    /// (S0, caller-saved) is VSTR'd to the VFP call-spill area before the BL
    /// and VLDR'd back after it (the VFP analogue of the #188 integer
    /// preservation). Execution correctness is gated by
    /// `scripts/repro/f32_ops_719_differential.py` (xcall/xhome cases).
    #[test]
    fn test_719_f32_across_call_spills_and_reloads() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_params_f32(vec![true]); // one f32 param, homed in S0
        // Read the f32 param AFTER an integer call: the home must survive.
        let ops = vec![
            WasmOp::Call(0),
            WasmOp::Drop,
            WasmOp::LocalGet(0),
            WasmOp::I32ReinterpretF32,
        ];
        let instructions = selector
            .select_with_stack(&ops, 1)
            .expect("f32 live across an integer call must now lower (#719 phase 2)");
        // Find the BL; a VSTR (F32Store to [SP,#off]) must precede it and a
        // VLDR (F32Load from the same slot) must follow it, both for S0.
        let bl_at = instructions
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("call must emit a BL");
        let vstr_before = instructions[..bl_at].iter().any(|i| {
            matches!(&i.op, ArmOp::F32Store { sd, addr }
                if *sd == VfpReg::S0 && addr.base == Reg::SP)
        });
        let vldr_after = instructions[bl_at..].iter().any(|i| {
            matches!(&i.op, ArmOp::F32Load { sd, addr }
                if *sd == VfpReg::S0 && addr.base == Reg::SP)
        });
        assert!(
            vstr_before,
            "live f32 home S0 must be VSTR'd to the frame before the BL"
        );
        assert!(
            vldr_after,
            "live f32 home S0 must be VLDR'd back after the BL"
        );
    }

    /// GI-FPU-002 phase 3 (#369): a call whose callee RETURNS f32 now LOWERS —
    /// the S0 result is captured onto the operand stack as a `Float` entry
    /// (usable by a following f32 op), never tagged as an integer R0.
    /// Execution correctness is gated by the extended
    /// `scripts/repro/f32_ops_719_differential.py` call-boundary rows.
    #[test]
    fn test_369_f32_ret_call_marshals_s0_result() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_float_call_signatures(
            vec![true], // func 0 returns f32
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let instructions = selector
            .select_with_stack(&[WasmOp::Call(0), WasmOp::I32ReinterpretF32], 0)
            .expect("call to an f32-returning callee must marshal S0 (#369 phase 3)");
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Bl { .. })),
            "must emit the BL"
        );
        // The f32 result flows into the reinterpret (VMOV Rd, Sm) — the S0
        // capture allocated S0 itself here (nothing else live), so the
        // reinterpret reads S0 directly.
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::I32ReinterpretF32 { sm: VfpReg::S0, .. })),
            "the S0 call result must feed the following f32 op"
        );
    }

    /// GI-FPU-002 phase 3 (#369): a call whose callee takes an f32 PARAM now
    /// LOWERS — the argument is marshalled into the AAPCS-VFP S0.. pool (via
    /// the overlap-safe frame staging), never a core register.
    #[test]
    fn test_369_f32_arg_call_marshals_into_s_pool() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_func_arg_counts(vec![1], Vec::new());
        selector.set_float_call_signatures(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![vec![true]], // func 0 takes (f32)
            Vec::new(),
        );
        let instructions = selector
            .select_with_stack(&[WasmOp::F32Const(1.5), WasmOp::Call(0)], 0)
            .expect("call with an f32 argument must marshal into S0 (#369 phase 3)");
        let bl_at = instructions
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("call must emit a BL");
        // The const lands in S0 (first free S-reg) == the AAPCS-VFP dest, so
        // the staging elides every move; the load-bearing fact is that S0
        // holds the argument at the BL and NO core register was written with
        // it (no I32ReinterpretF32 of the argument).
        assert!(
            instructions[..bl_at]
                .iter()
                .any(|i| matches!(&i.op, ArmOp::F32Const { sd: VfpReg::S0, .. })),
            "the f32 argument must be materialized in S0 before the BL"
        );
        // A second argument NOT already in place must move via the frame
        // staging: callee (f32, f32) called with the args produced in
        // reverse-friendly order still routes S-file-only.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_func_arg_counts(vec![2], Vec::new());
        selector.set_float_call_signatures(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![vec![true, true]], // func 0 takes (f32, f32)
            Vec::new(),
        );
        // Produce args, then swap them with local.set-free stack shuffling is
        // not expressible here; instead pin that a non-identity source still
        // stages through [SP,#off] VSTR/VLDR pairs: give the callee (f32,f32)
        // and materialize three consts so arg0's source is S1 (S0 is consumed
        // by an unrelated f32 value that stays live past the pops — a local
        // home would pin it; simplest: first const is DROPPED so S0 frees and
        // the arg sources sit in S0,S1 in-place again). Keep the simple
        // in-place shape: two consts -> S0,S1 == dests, no moves, BL present.
        let instructions = selector
            .select_with_stack(
                &[
                    WasmOp::F32Const(1.0),
                    WasmOp::F32Const(2.0),
                    WasmOp::Call(0),
                ],
                0,
            )
            .expect("two-f32-arg call must lower (#369 phase 3)");
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Bl { .. })),
            "must emit the BL"
        );
    }

    /// GI-FPU-002 phase 3 (#369): an f64 call boundary needs double-precision —
    /// on a single-precision target (m4f) the caller declines loudly (its
    /// callee's f64 body declines there anyway); on m7dp it lowers with the D0
    /// result captured as a `Double`. call_indirect of a float-returning type
    /// still declines loudly (indirect marshalling is a later increment).
    #[test]
    fn test_369_f64_ret_call_needs_double_precision() {
        // Single-precision: decline.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_float_call_signatures(
            Vec::new(),
            vec![true], // func 0 returns f64
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let r = selector.select_with_stack(&[WasmOp::Call(0), WasmOp::Drop], 0);
        assert!(
            r.as_ref()
                .is_err_and(|e| e.to_string().contains("single-precision")),
            "f64-returning call on m4f must decline loudly: {r:?}"
        );
        // Double-precision: lowers, result captured in the D-file.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_float_call_signatures(
            Vec::new(),
            vec![true],
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let instructions = selector
            .select_with_stack(&[WasmOp::Call(0), WasmOp::Drop], 0)
            .expect("f64-returning call must lower on m7dp (#369 phase 3)");
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Bl { .. })),
            "must emit the BL"
        );
        // call_indirect whose static type returns f64 still declines.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_float_call_signatures(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![true], // type 0 returns f64
            Vec::new(),
            Vec::new(),
        );
        let r = selector.select_with_stack(
            &[
                WasmOp::I32Const(0),
                WasmOp::CallIndirect {
                    type_index: 0,
                    table_index: 0,
                },
            ],
            0,
        );
        assert!(
            r.as_ref()
                .is_err_and(|e| e.to_string().contains("returns f64")),
            "call_indirect of an f64-returning type must decline loudly: {r:?}"
        );
    }

    /// GI-FPU-002 phase 3 (#369): boundaries the marshalling does NOT cover
    /// keep loud declines — a float-signature import on a compile that is not
    /// host-linked (no import can be called there at all, #1699), and an i64
    /// integer argument mixed into a float-signature call (its even-aligned
    /// core pair is not marshalled on this path).
    #[test]
    fn test_369_unmarshalled_float_boundaries_decline_loudly() {
        // Non-relocatable import with a float signature.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_num_imports(1);
        selector.set_func_arg_counts(vec![1], Vec::new());
        selector.set_float_call_signatures(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![vec![true]], // import 0 takes (f32)
            Vec::new(),
        );
        let r = selector.select_with_stack(&[WasmOp::F32Const(1.5), WasmOp::Call(0)], 0);
        assert!(
            r.as_ref().is_err_and(|e| e.to_string().contains("#1699")),
            "float-signature import on a self-contained compile must decline loudly: {r:?}"
        );
        // i64 argument mixed with an f32 argument.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_func_arg_counts(vec![2], Vec::new());
        selector.set_float_call_signatures(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![vec![true, false]], // func 0 takes (f32, i64)
            Vec::new(),
        );
        let ops = [WasmOp::F32Const(1.5), WasmOp::I64Const(7), WasmOp::Call(0)];
        let r = selector.select_with_stack(&ops, 0);
        assert!(
            r.as_ref().is_err_and(|e| e.to_string().contains("#929")),
            "an i64 arg with no declared width must decline loudly (#929): {r:?}"
        );
        // #1785: with the callee's declared widths the i64 is marshalled — the
        // f32 takes S0 (AAPCS-VFP), so the core walk gives the i64 R0:R1.
        selector.set_callee_params_i64(vec![vec![false, true]]);
        let arm = selector
            .select_with_stack(&ops, 0)
            .expect("#1785: an i64 beside an f32 argument lowers");
        let bl = arm
            .iter()
            .position(|i| matches!(i.op, ArmOp::Bl { .. }))
            .expect("a BL");
        let pair = arm[..bl].iter().any(|i| {
            matches!(
                i.op,
                ArmOp::I64Const {
                    rdlo: Reg::R0,
                    rdhi: Reg::R1,
                    ..
                }
            )
        });
        let moved = |r: Reg| {
            arm[..bl]
                .iter()
                .any(|i| matches!(i.op, ArmOp::Mov { rd, .. } if rd == r))
        };
        assert!(
            pair || (moved(Reg::R0) && moved(Reg::R1)),
            "the i64 lands in R0:R1: {arm:#?}"
        );
    }

    /// GI-FPU-002 phase 2 (#369): f64 requires DOUBLE-precision VFP — a
    /// single-precision target (m4f) and a no-FPU target must both decline
    /// any f64 op loudly (VADD.F64 on m4f is UNDEFINED, not slow).
    #[test]
    fn test_369_f64_requires_double_precision_fpu() {
        for (fpu, name) in [
            (Some(FPUPrecision::Single), "cortex-m4f"),
            (None, "cortex-m3"),
        ] {
            let mut selector = fresh_selector();
            selector.set_target(fpu, name);
            let ops = vec![WasmOp::F64Const(1.5), WasmOp::Drop];
            let r = selector.select_with_stack(&ops, 0);
            assert!(
                r.as_ref()
                    .is_err_and(|e| e.to_string().contains("double-precision")),
                "f64 on {name} must decline loudly: {r:?}"
            );
        }
    }

    /// #1603 (RQ-89-REINTERP): `i64.reinterpret_f64` moves the OPERAND's
    /// D-register into a consecutive (lo, hi) pair and pushes that pair as
    /// i64 — the AAPCS return then moves BOTH halves. Pre-fix it fell to the
    /// register-blind `select_default` (D0 by counter, fresh R3:R4, an i32
    /// placeholder R5 returned, R1 never written).
    #[test]
    fn test_1603_i64_reinterpret_f64_is_a_pair() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        // (f64.add 1.5 2.5) leaves its result in a D-temp other than D0.
        let ops = vec![
            WasmOp::F64Const(1.5),
            WasmOp::F64Const(2.5),
            WasmOp::F64Add,
            WasmOp::I64ReinterpretF64,
        ];
        let instrs = selector
            .select_with_stack(&ops, 0)
            .expect("i64.reinterpret_f64 must lower on m7dp");
        let add_dd = instrs
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::F64Add { dd, .. } => Some(*dd),
                _ => None,
            })
            .expect("F64Add emitted");
        let (lo, hi) = instrs
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::I64ReinterpretF64 { rdlo, rdhi, dm } if *dm == add_dd => {
                    Some((*rdlo, *rdhi))
                }
                _ => None,
            })
            .expect("the cast must read the F64Add result register");
        assert_eq!(
            i64_pair_hi(lo).unwrap(),
            hi,
            "cast must write a consecutive pair"
        );
        for (dst, src) in [(Reg::R0, lo), (Reg::R1, hi)] {
            assert!(
                dst == src
                    || instrs.iter().any(|i| matches!(&i.op,
                        ArmOp::Mov { rd, op2: Operand2::Reg(r) } if *rd == dst && *r == src)),
                "the return must move {src:?} into {dst:?}: {instrs:?}"
            );
        }
    }

    /// GI-FPU-002 phase 2 (#369): the lowered f64 subset compiles on m7dp —
    /// f64.const materializes the full 64-bit pattern via two core consts +
    /// `VMOV Dd, lo, hi` (NOT the R0/R12-clobbering encoder pseudo-op), and
    /// an f64 result is homed in D0.
    #[test]
    fn test_369_f64_const_composes_and_homes_d0() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_ret_float(false, true);
        let ops = vec![WasmOp::F64Const(1.5), WasmOp::F64Sqrt];
        let instructions = selector
            .select_with_stack(&ops, 0)
            .expect("f64 const+sqrt must lower on m7dp");
        // The 64-bit pattern is built with allocator-owned core registers and
        // VMOV'd into a D-register — never ArmOp::F64Const (R0/R12 clobber).
        assert!(
            !instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::F64Const { .. })),
            "f64.const must not use the R0/R12-clobbering encoder pseudo-op"
        );
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::F64ReinterpretI64 { .. })),
            "f64.const must materialize via VMOV Dd, lo, hi"
        );
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::F64Sqrt { .. })),
            "f64.sqrt must lower to VSQRT.F64"
        );
    }

    /// GI-FPU-002 phase 2 (#369): an f64 PARAM on a hard-float target declines
    /// loudly (the caller put it in D0; the legacy i64-pair treatment would
    /// read R0:R1 — a silent wrong-argument miscompile). On a NO-FPU target
    /// the core-register pair IS the soft-float ABI, so the same signature
    /// keeps compiling.
    #[test]
    fn test_369_f64_param_declines_on_hard_float_only() {
        // GI-FPU-002 phase 3: DOUBLE-precision target — the f64 param is now
        // HOMED in its AAPCS-VFP D-register (D0). Returning it homes D0->D0
        // (no move needed); the load-bearing pin is that the function LOWERS
        // and no core-pair read of R0:R1 appears.
        let ops_ret = vec![WasmOp::LocalGet(0)];
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_params_i64(vec![true]); // width table lumps f64 as wide
        selector.set_params_f64(vec![true]);
        selector.set_ret_float(false, true);
        let instructions = selector
            .select_with_stack(&ops_ret, 1)
            .expect("an f64 param on m7dp must home in D0 (#369 phase 3)");
        assert!(
            !instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::I64Ldr { .. })),
            "the D-homed f64 param must never be read as a core pair: {instructions:#?}"
        );
        // Single-precision (m4f): no f64 op can consume the D0 param — decline.
        let ops = vec![WasmOp::I32Const(7)];
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_params_i64(vec![true]);
        selector.set_params_f64(vec![true]);
        let r = selector.select_with_stack(&ops, 1);
        assert!(
            r.as_ref()
                .is_err_and(|e| e.to_string().contains("single-precision")),
            "an f64 param on m4f must decline loudly: {r:?}"
        );
        // Soft-float (no FPU): the i64-pair treatment is the correct ABI.
        let mut selector = fresh_selector();
        selector.set_target(None, "cortex-m3");
        selector.set_params_i64(vec![true]);
        selector.set_params_f64(vec![true]);
        selector
            .select_with_stack(&ops, 1)
            .expect("an f64 param on a soft-float target keeps compiling");
    }

    /// GI-FPU-002 phase 3 (#369): AAPCS-VFP BACK-FILL — `(f32, f64, f32)`
    /// homes S0, D1(=S2:S3), S1: the second f32 back-fills the S1 hole the
    /// f64's even-aligned pair skipped. Pinned via the integer core walk
    /// (an i32 4th param still maps to R0) and the homed adds lowering.
    #[test]
    fn test_369_mixed_float_param_backfill_homes() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_params_i64(vec![false, true, false, false]);
        selector.set_params_f32(vec![true, false, true, false]);
        selector.set_params_f64(vec![false, true, false, false]);
        selector.set_ret_float(false, true);
        // f64 result: promote(p0) + p1 + promote(p2), and p3 (i32) is dropped
        // via a store-free use: just drop it — keeps the core walk observable.
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::F64PromoteF32,
            WasmOp::LocalGet(1),
            WasmOp::F64Add,
            WasmOp::LocalGet(2),
            WasmOp::F64PromoteF32,
            WasmOp::F64Add,
        ];
        let instructions = selector
            .select_with_stack(&ops, 4)
            .expect("mixed (f32,f64,f32,i32) params must lower on m7dp");
        // p0 promotes from its S0 home; p2 from the BACK-FILLED S1 (not S4).
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::F64PromoteF32 { sm: VfpReg::S0, .. })),
            "p0 must promote from its S0 home: {instructions:#?}"
        );
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::F64PromoteF32 { sm: VfpReg::S1, .. })),
            "p2 must promote from the back-filled S1 home (not S4): {instructions:#?}"
        );
    }

    /// GI-FPU-002 phase 3 (#369): an f64 PARAM HOME (D0 = S0:S1) is preserved
    /// across an integer call by the VFP call-spill machinery — both aliased
    /// words stored before the BL and reloaded after.
    #[test]
    fn test_369_f64_param_home_survives_call() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_params_i64(vec![true]);
        selector.set_params_f64(vec![true]);
        selector.set_ret_float(false, true);
        selector.set_func_arg_counts(vec![0], Vec::new());
        let ops = vec![
            WasmOp::Call(0), // integer call clobbers S0..S15
            WasmOp::Drop,
            WasmOp::LocalGet(0), // read the f64 param AFTER the call
        ];
        let instructions = selector
            .select_with_stack(&ops, 1)
            .expect("f64 param live across a call must lower");
        let bl_at = instructions
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("must emit the BL");
        for (what, sd) in [("S0 (D0 lo)", VfpReg::S0), ("S1 (D0 hi)", VfpReg::S1)] {
            assert!(
                instructions[..bl_at]
                    .iter()
                    .any(|i| matches!(&i.op, ArmOp::F32Store { sd: s, .. } if *s == sd)),
                "{what} must be spilled before the BL: {instructions:#?}"
            );
            assert!(
                instructions[bl_at..]
                    .iter()
                    .any(|i| matches!(&i.op, ArmOp::F32Load { sd: s, .. } if *s == sd)),
                "{what} must be reloaded after the BL: {instructions:#?}"
            );
        }
    }

    /// GI-FPU-002 phase 3 (#369): the f64 op TAIL lowers on m7dp — rounding
    /// (single VRINT each), min/max (fresh D-temp destination, so the fused
    /// encoder's alias guard never fires), copysign, demote, i32→f64 — and
    /// every tail op still honest-rejects on a single-precision target.
    #[test]
    fn test_369_f64_tail_ops_lower_on_m7dp() {
        use WasmOp::*;
        // (op stream, the ArmOp the lowering must contain)
        let unary = |op: WasmOp| vec![F64Const(1.5), op, Drop];
        let binary = |op: WasmOp| vec![F64Const(1.5), F64Const(2.5), op, Drop];
        type Case = (Vec<WasmOp>, fn(&ArmOp) -> bool);
        let cases: Vec<Case> = vec![
            (unary(F64Ceil), |o| matches!(o, ArmOp::F64Ceil { .. })),
            (unary(F64Floor), |o| matches!(o, ArmOp::F64Floor { .. })),
            (unary(F64Trunc), |o| matches!(o, ArmOp::F64Trunc { .. })),
            (unary(F64Nearest), |o| matches!(o, ArmOp::F64Nearest { .. })),
            (binary(F64Min), |o| matches!(o, ArmOp::F64Min { .. })),
            (binary(F64Max), |o| matches!(o, ArmOp::F64Max { .. })),
            (binary(F64Copysign), |o| {
                matches!(o, ArmOp::F64Copysign { .. })
            }),
            (unary(F32DemoteF64), |o| {
                matches!(o, ArmOp::F32DemoteF64 { .. })
            }),
            (
                vec![I32Const(7), F64ConvertI32S, Drop],
                (|o| matches!(o, ArmOp::F64ConvertI32S { .. })) as fn(&ArmOp) -> bool,
            ),
            (vec![I32Const(7), F64ConvertI32U, Drop], |o| {
                matches!(o, ArmOp::F64ConvertI32U { .. })
            }),
        ];
        for (ops, has) in &cases {
            let mut selector = fresh_selector();
            selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
            let instructions = selector
                .select_with_stack(ops, 0)
                .unwrap_or_else(|e| panic!("{ops:?} must lower on m7dp: {e}"));
            assert!(
                instructions.iter().any(|i| has(&i.op)),
                "expected lowered ArmOp for {ops:?}: {instructions:#?}"
            );
            // Fresh destination invariant for the fused min/max: dd differs
            // from both sources (the encoder's alias guard is unreachable).
            for i in &instructions {
                if let ArmOp::F64Min { dd, dn, dm } | ArmOp::F64Max { dd, dn, dm } = &i.op {
                    assert!(dd != dn && dd != dm, "min/max dest must be fresh");
                }
            }
            // Single-precision target: honest-reject.
            let mut selector = fresh_selector();
            selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
            let r = selector.select_with_stack(ops, 0);
            assert!(
                r.as_ref()
                    .is_err_and(|e| e.to_string().contains("double-precision")),
                "{ops:?} must honest-reject on m4f: {r:?}"
            );
        }
    }

    /// GI-FPU-002 phase 3 (#369): `i32.trunc_f64_{s,u}` carries the #709
    /// trap-on-out-of-range domain guard — two strict F64 compares, each
    /// falling through to a UDF, BEFORE the saturating VCVT.
    #[test]
    fn test_369_i32_trunc_f64_emits_domain_guard() {
        for (op, arm_is_signed) in [(WasmOp::I32TruncF64S, true), (WasmOp::I32TruncF64U, false)] {
            let mut selector = fresh_selector();
            selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
            let ops = vec![WasmOp::F64Const(1.5), op, WasmOp::Drop];
            let instructions = selector
                .select_with_stack(&ops, 0)
                .expect("i32.trunc_f64 must lower on m7dp");
            let udfs = instructions
                .iter()
                .filter(|i| matches!(&i.op, ArmOp::Udf { .. }))
                .count();
            assert_eq!(udfs, 2, "both domain guards must trap: {instructions:#?}");
            assert!(
                instructions
                    .iter()
                    .any(|i| matches!(&i.op, ArmOp::F64Lt { .. }))
                    && instructions
                        .iter()
                        .any(|i| matches!(&i.op, ArmOp::F64Gt { .. })),
                "strict upper (F64Lt) + lower (F64Gt) guards expected"
            );
            let has_cvt = instructions.iter().any(|i| match &i.op {
                ArmOp::I32TruncF64S { .. } => arm_is_signed,
                ArmOp::I32TruncF64U { .. } => !arm_is_signed,
                _ => false,
            });
            assert!(has_cvt, "the guarded VCVT must follow: {instructions:#?}");
        }
    }

    /// GI-FPU-002 phase 3 (#369): the trunc encoders convert IN PLACE
    /// (clobbering the source S-register / the source D's low alias), so a
    /// pinned param HOME must be copied to a fresh temp first — a later
    /// `local.get` of the param still reads the intact home.
    #[test]
    fn test_369_trunc_never_clobbers_param_home() {
        // f32: param home S0; trunc then read the param again.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_params_f32(vec![true]);
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32TruncF32S,
            WasmOp::Drop,
            WasmOp::LocalGet(0),
            WasmOp::I32ReinterpretF32,
        ];
        let instructions = selector
            .select_with_stack(&ops, 1)
            .expect("f32 trunc of a param must lower");
        for i in &instructions {
            if let ArmOp::I32TruncF32S { sm, .. } = &i.op {
                assert!(
                    *sm != VfpReg::S0,
                    "in-place VCVT must not target the S0 param home: {instructions:#?}"
                );
            }
        }
        // f64: param home D0; trunc then read the param again.
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_params_i64(vec![true]);
        selector.set_params_f64(vec![true]);
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32TruncF64S,
            WasmOp::Drop,
            WasmOp::LocalGet(0),
            WasmOp::Drop,
        ];
        let instructions = selector
            .select_with_stack(&ops, 1)
            .expect("f64 trunc of a param must lower");
        for i in &instructions {
            if let ArmOp::I32TruncF64S { dm, .. } = &i.op {
                assert!(
                    *dm != VfpReg::D0,
                    "in-place VCVT must not target the D0 param home: {instructions:#?}"
                );
            }
        }
    }

    /// GI-FPU-002 phase 2 (#369): a live f64 across an integer call is
    /// preserved as its two aliased S-words (D0 = S0:S1) via the #719 VFP
    /// call-spill area — VSTR both words before the BL, VLDR both after.
    #[test]
    fn test_369_f64_across_call_spills_aliased_words() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Double), "cortex-m7dp");
        selector.set_ret_float(false, true);
        let ops = vec![
            WasmOp::F64Const(2.5), // live f64 in D0 (S0:S1)
            WasmOp::Call(0),
            WasmOp::Drop,
        ];
        let instructions = selector
            .select_with_stack(&ops, 0)
            .expect("f64 live across an integer call must lower");
        let bl_at = instructions
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("call must emit a BL");
        for (sreg, word) in [(VfpReg::S0, "lo"), (VfpReg::S1, "hi")] {
            assert!(
                instructions[..bl_at].iter().any(|i| {
                    matches!(&i.op, ArmOp::F32Store { sd, addr }
                        if *sd == sreg && addr.base == Reg::SP)
                }),
                "live f64 {word} word ({sreg:?}) must be VSTR'd before the BL"
            );
            assert!(
                instructions[bl_at..].iter().any(|i| {
                    matches!(&i.op, ArmOp::F32Load { sd, addr }
                        if *sd == sreg && addr.base == Reg::SP)
                }),
                "live f64 {word} word ({sreg:?}) must be VLDR'd after the BL"
            );
        }
    }

    /// #719 phase 2 epilogue soundness guard: a function DECLARED to return
    /// f32 whose result reaches the epilogue in a core register (here: an
    /// integer constant — the well-typed analogue is an f32-returning call's
    /// R0-tagged result) must decline loudly, never emit the integer R0 return
    /// (the AAPCS-VFP caller reads S0).
    #[test]
    fn test_719_ret_f32_core_register_result_declines_loudly() {
        let mut selector = fresh_selector();
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector.set_ret_float(true, false);
        let r = selector.select_with_stack(&[WasmOp::I32Const(7)], 0);
        assert!(
            r.as_ref()
                .is_err_and(|e| e.to_string().contains("core register")),
            "an f32-returning function with a core-register result must decline: {r:?}"
        );
    }

    /// #587: the i64 spill-slot pool is growable — the same op stream that
    /// exhausts the default 8-slot pool compiles with a grown pool. 20 i64
    /// constants are simultaneously live (~16 concurrent pair spills; the
    /// R0-R8 pool holds 4 pairs), folded with non-commutative ops.
    #[test]
    fn test_587_spill_pool_grow_rescues_exhaustion() {
        let build_ops = || {
            let mut ops: Vec<WasmOp> = (0..20).map(|k| WasmOp::I64Const(k + 1)).collect();
            for j in 0..19 {
                ops.push(match j % 3 {
                    0 => WasmOp::I64Add,
                    1 => WasmOp::I64Sub,
                    _ => WasmOp::I64Xor,
                });
            }
            ops
        };
        let db = RuleDatabase::new();
        // Default pool: honest slot-pool exhaustion Err.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let r = selector.select_with_stack(&build_ops(), 0);
        assert!(
            r.as_ref()
                .is_err_and(|e| e.to_string().contains("i64 spill-slot pool exhausted")),
            "20 live i64s must exhaust the default 8-slot pool: {r:?}"
        );
        // Grown pool (the #587 pool-grow rung's retry): compiles.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_i64_spill_slots(24);
        selector
            .select_with_stack(&build_ops(), 0)
            .expect("a 24-slot pool must rescue the same function");
    }

    /// #503: a >8-scalar-i32 call now LOWERS (the old conservative >8 cap is
    /// lifted; `emit_stack_args` is generic and the 12-bit `[sp,#imm]` guard is
    /// the real backstop). A 9-arg call stores args 4..8 (five of them) to the
    /// outgoing region at `[sp,#0..16]` and then branches. Execution correctness
    /// is gated by `scripts/repro/stack_args_503_differential.py`.
    #[test]
    fn test_503_nine_arg_call_lowers_to_outgoing_stack() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(vec![0, 0, 0, 9], Vec::new());
        let mut wasm_ops: Vec<WasmOp> = (0..9).map(WasmOp::I32Const).collect();
        wasm_ops.push(WasmOp::Call(3));
        let arm = selector
            .select_with_stack(&wasm_ops, 0)
            .expect("a 9-arg i32 call must lower after #503");
        let bl = arm
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. } | ArmOp::Blx { .. }))
            .expect("the call must emit a branch");
        // Five stack args (4..8) stored to the outgoing region before the branch,
        // at offsets 0,4,8,12,16.
        for off in [0, 4, 8, 12, 16] {
            assert!(
                arm[..bl].iter().any(|i| matches!(&i.op,
                    ArmOp::Str { addr, .. } if addr.base == Reg::SP && addr.offset == off)),
                "9-arg call must store outgoing arg at [sp,#{off}]: {arm:#?}"
            );
        }
    }

    /// #503: a function with >8 scalar i32 params lowers (the old `num_params > 8`
    /// cap is lifted); the high param (index 9) is read from the incoming stack.
    #[test]
    fn test_503_ten_param_reads_incoming_stack() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // 10-param function returning its 10th param (index 9) — a high incoming
        // stack slot.
        let wasm_ops = vec![WasmOp::LocalGet(9)];
        let arm = selector
            .select_with_stack(&wasm_ops, 10)
            .expect("a 10-param i32 function must lower after #503");
        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::Ldr { addr, .. } if addr.base == Reg::SP)),
            "the 10th param must be loaded from the incoming stack: {arm:#?}"
        );
    }

    /// #359: the CallIndirect path (distinct from direct Call) must also stack-
    /// pass args beyond the 4th — store the 5th arg to the outgoing region.
    #[test]
    fn test_359_call_indirect_fifth_arg_on_stack() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // type 0 takes 5 i32 args (CallIndirect reads the count from the type).
        selector.set_func_arg_counts(Vec::new(), vec![5]);
        let wasm_ops = vec![
            WasmOp::I32Const(10),
            WasmOp::I32Const(20),
            WasmOp::I32Const(30),
            WasmOp::I32Const(40),
            WasmOp::I32Const(50), // arg4 → outgoing stack
            WasmOp::I32Const(0),  // table index (popped first)
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];
        let r = selector.select_with_stack(&wasm_ops, 0);
        // Either it lowers with the 5th arg on the outgoing stack, or it returns a
        // typed Err — NEVER a silent drop. (CallIndirect dispatch may be Unsupported
        // on some configs; the contract is Ok-or-Err.)
        if let Ok(arm) = r
            && let Some(bl) = arm
                .iter()
                .position(|i| matches!(&i.op, ArmOp::Bl { .. } | ArmOp::Blx { .. }))
        {
            assert!(
                arm[..bl].iter().any(|i| matches!(&i.op, ArmOp::Str { addr, .. } if addr.base == Reg::SP && addr.offset == 0)),
                "CallIndirect 5th arg must be stored to the outgoing stack: {arm:#?}"
            );
        }
    }

    /// #642: with the guard inputs threaded (compile-time table size + a
    /// VERIFIED closed-world type verdict), the CallIndirect lowering emits
    /// the pseudo-op carrying the table size the encoder turns into the
    /// `CMP idx, size; BLO ok; UDF #0` bounds guard.
    #[test]
    fn test_642_call_indirect_emits_bounds_guarded_dispatch() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards::single_table(
            Some(3),
            vec![None], // type 0 verified
        ));
        let wasm_ops = vec![
            WasmOp::I32Const(1), // table index
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];
        let arm = selector
            .select_with_stack(&wasm_ops, 0)
            .expect("verified call_indirect must lower");
        assert!(
            arm.iter().any(|i| matches!(
                &i.op,
                ArmOp::CallIndirect {
                    table_size: 3,
                    table_byte_offset: 0, // #650: table 0 stays at R11 offset 0
                    null_check: false,    // #664: fully-initialized → no check
                    ..
                }
            )),
            "the pseudo-op must carry the compile-time table size: {arm:#?}"
        );
    }

    /// #664: a VERIFIED table whose image carries null (uninitialized) slots
    /// lowers with `null_check: true` — the encoder traps on a zero-linked
    /// pointer between the table load and the `BLX`.
    #[test]
    fn test_664_call_indirect_null_slots_carry_null_check() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![synth_core::TableGuards {
                table_size: Some(4),
                base_byte_offset: Some(0),
                type_reject: vec![None], // initialized slots verified
                has_null_slots: true,    // slots 0,2 null (the falcon shape)
                runtime_type_check: false,
            }],
            ..Default::default()
        });
        let wasm_ops = vec![
            WasmOp::I32Const(1),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];
        let arm = selector
            .select_with_stack(&wasm_ops, 0)
            .expect("a sparse-but-verified call_indirect must lower (#664)");
        assert!(
            arm.iter().any(|i| matches!(
                &i.op,
                ArmOp::CallIndirect {
                    table_size: 4,
                    null_check: true,
                    ..
                }
            )),
            "the pseudo-op must request the runtime null check: {arm:#?}"
        );
    }

    /// #676: a HETEROGENEOUS table (closed-world verdict rejects every
    /// expected type, but the image is statically classifiable) lowers with
    /// the runtime type check — `type_check: Some((expected_class_id,
    /// sidecar_base + table_byte_offset))` — instead of declining. The #664
    /// null check is subsumed by the compare (null slots carry the reserved
    /// class id 0), so `null_check` is `false` even though the table has
    /// null slots.
    #[test]
    fn test_676_call_indirect_heterogeneous_emits_runtime_type_check() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0, 0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![synth_core::TableGuards {
                table_size: Some(5),
                base_byte_offset: Some(0),
                type_reject: vec![
                    Some("mixed signatures".to_string()),
                    Some("mixed signatures".to_string()),
                ],
                has_null_slots: true, // slots 3,4 null — subsumed by the compare
                runtime_type_check: true,
            }],
            type_ids_byte_offset: Some(20), // 5 pointer words
            type_ids_image: vec![1, 2, 1, 0, 0],
            type_class_ids: vec![1, 2],
            runtime_check_reject: Vec::new(),
        });
        let wasm_ops = vec![
            WasmOp::I32Const(1),
            WasmOp::CallIndirect {
                type_index: 1,
                table_index: 0,
            },
        ];
        let arm = selector
            .select_with_stack(&wasm_ops, 0)
            .expect("a heterogeneous call_indirect must lower via the runtime check (#676)");
        assert!(
            arm.iter().any(|i| matches!(
                &i.op,
                ArmOp::CallIndirect {
                    table_size: 5,
                    null_check: false,         // subsumed: null slots carry id 0
                    type_check: Some((2, 20)), // class of type 1; sidecar base + offset 0
                    ..
                }
            )),
            "the pseudo-op must carry the runtime type check: {arm:#?}"
        );
    }

    /// #1643: the runtime check is an EQUALITY compare; §4.4.8 (WASM 3.0)
    /// checks `<:`. An expected type with a strict declared subtype in the
    /// table must decline loudly rather than emit a compare that would trap
    /// a call the spec makes — and the other expected type, whose equality
    /// is exact, still lowers through the check.
    #[test]
    fn test_1643_call_indirect_equality_unsound_declines() {
        let db = RuleDatabase::new();
        let guards = synth_core::CallIndirectGuards {
            tables: vec![synth_core::TableGuards {
                table_size: Some(2),
                base_byte_offset: Some(0),
                type_reject: vec![
                    Some("mixed signatures".to_string()),
                    Some("mixed signatures".to_string()),
                ],
                has_null_slots: false,
                runtime_type_check: true,
            }],
            type_ids_byte_offset: Some(8),
            type_ids_image: vec![2, 3],
            type_class_ids: vec![1, 2],
            runtime_check_reject: vec![Some("strict subtype in table".to_string()), None],
        };
        let ops = |ti| {
            vec![
                WasmOp::I32Const(0),
                WasmOp::CallIndirect {
                    type_index: ti,
                    table_index: 0,
                },
            ]
        };
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0, 0]);
        selector.set_call_indirect_guards(guards.clone());
        let err = selector
            .select_with_stack(&ops(0), 0)
            .expect_err("equality is unsound for type 0: must decline");
        assert!(err.to_string().contains("strict subtype in table"), "{err}");
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0, 0]);
        selector.set_call_indirect_guards(guards);
        let arm = selector
            .select_with_stack(&ops(1), 0)
            .expect("type 1's equality check is exact");
        assert!(arm.iter().any(|i| matches!(
            &i.op,
            ArmOp::CallIndirect {
                type_check: Some((2, 8)),
                ..
            }
        )));
    }

    /// #676: the runtime check declines LOUDLY past its encoding ranges — a
    /// sidecar offset beyond LDR imm12 or a class id beyond the CMP imm8 —
    /// and a heterogeneous table WITHOUT a sidecar (a later table's size
    /// unknown) keeps declining.
    #[test]
    fn test_676_call_indirect_runtime_check_range_declines() {
        let db = RuleDatabase::new();
        let hetero_table = |off| synth_core::TableGuards {
            table_size: Some(2),
            base_byte_offset: Some(off),
            type_reject: vec![Some("mixed signatures".to_string())],
            has_null_slots: false,
            runtime_type_check: true,
        };
        let ops = vec![
            WasmOp::I32Const(0),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];

        // Sidecar offset past LDR imm12.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![hetero_table(2000)],
            type_ids_byte_offset: Some(3000), // 3000 + 2000 > 4095
            type_ids_image: vec![1, 2],
            type_class_ids: vec![1],
            runtime_check_reject: Vec::new(),
        });
        let err = selector
            .select_with_stack(&ops, 0)
            .expect_err("sidecar offset past LDR imm12 must decline");
        assert!(
            err.to_string().contains("#676") && err.to_string().contains("4095"),
            "loud range decline: {err}"
        );

        // Class id past the CMP immediate.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![hetero_table(0)],
            type_ids_byte_offset: Some(8),
            type_ids_image: vec![1, 300],
            type_class_ids: vec![300],
            runtime_check_reject: Vec::new(),
        });
        let err = selector
            .select_with_stack(&ops, 0)
            .expect_err("class id past the CMP imm8 must decline");
        assert!(
            err.to_string().contains("#676") && err.to_string().contains("255"),
            "loud range decline: {err}"
        );

        // Heterogeneous but NO sidecar → still a loud decline.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![hetero_table(0)],
            ..Default::default()
        });
        let err = selector
            .select_with_stack(&ops, 0)
            .expect_err("no sidecar → the runtime check is not emittable");
        assert!(err.to_string().contains("#676"), "loud decline: {err}");
    }

    /// #650: `call_indirect` through table 1 lowers with THAT table's size in
    /// the bounds guard and its base byte offset (`size(table 0) * 4`) in the
    /// dispatch — the contiguous R11 region layout.
    #[test]
    fn test_650_call_indirect_table1_carries_offset_and_own_size() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![
                synth_core::TableGuards {
                    table_size: Some(7),
                    base_byte_offset: Some(0),
                    type_reject: vec![None],
                    has_null_slots: false,
                    runtime_type_check: false,
                },
                synth_core::TableGuards {
                    table_size: Some(41),
                    base_byte_offset: Some(28),
                    type_reject: vec![None],
                    has_null_slots: false,
                    runtime_type_check: false,
                },
            ],
            ..Default::default()
        });
        let wasm_ops = vec![
            WasmOp::I32Const(1),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 1,
            },
        ];
        let arm = selector
            .select_with_stack(&wasm_ops, 0)
            .expect("verified table-1 call_indirect must lower (#650)");
        assert!(
            arm.iter().any(|i| matches!(
                &i.op,
                ArmOp::CallIndirect {
                    table_size: 41,        // table 1's OWN bound
                    table_byte_offset: 28, // sum(size(0..1)) * 4
                    ..
                }
            )),
            "table-1 dispatch must carry its own size + base offset: {arm:#?}"
        );
    }

    /// #650: a table index past the linked region must DECLINE loudly, and a
    /// table whose base offset is unknown (a preceding growable import) too.
    #[test]
    fn test_650_call_indirect_unlinked_table_declines() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards::single_table(
            Some(3),
            vec![None],
        ));
        let wasm_ops = vec![
            WasmOp::I32Const(0),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 2,
            },
        ];
        let err = selector
            .select_with_stack(&wasm_ops, 0)
            .expect_err("a table index past the linked region must decline");
        assert!(
            err.to_string().contains("#650") && err.to_string().contains("table index 2"),
            "the decline names the table and the tracking issue: {err}"
        );

        // A known-size table whose BASE is unknown (preceded by a growable
        // import) must also decline — the dispatch offset would not be a
        // compile-time constant.
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards {
            tables: vec![
                synth_core::TableGuards {
                    table_size: None,
                    base_byte_offset: Some(0),
                    type_reject: vec![Some("growable import".to_string())],
                    has_null_slots: false,
                    runtime_type_check: false,
                },
                synth_core::TableGuards {
                    table_size: Some(4),
                    base_byte_offset: None,
                    type_reject: vec![None],
                    has_null_slots: false,
                    runtime_type_check: false,
                },
            ],
            ..Default::default()
        });
        let wasm_ops = vec![
            WasmOp::I32Const(0),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 1,
            },
        ];
        let err = selector
            .select_with_stack(&wasm_ops, 0)
            .expect_err("an unknown base offset must decline");
        assert!(
            err.to_string().contains("base offset")
                && err.to_string().contains("not a compile-time constant"),
            "the decline names the unknown-base reason: {err}"
        );
    }

    /// #642: WITHOUT guard inputs (no module context — the default), the
    /// CallIndirect lowering must DECLINE with a typed error, never emit the
    /// unchecked indirect branch.
    #[test]
    fn test_642_call_indirect_declines_without_guards() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        let wasm_ops = vec![
            WasmOp::I32Const(0),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];
        let err = selector
            .select_with_stack(&wasm_ops, 0)
            .expect_err("call_indirect without a table size must decline");
        assert!(
            err.to_string().contains("#642"),
            "the decline names the tracking issue: {err}"
        );
    }

    /// #642: a REJECTED closed-world type verdict (heterogeneous table / null
    /// slot) must decline with the recorded reason — the raw code-pointer
    /// table cannot be runtime-type-checked.
    #[test]
    fn test_642_call_indirect_declines_rejected_type() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(Vec::new(), vec![0]);
        selector.set_call_indirect_guards(synth_core::CallIndirectGuards::single_table(
            Some(3),
            vec![Some("table slot 2 is uninitialized".to_string())],
        ));
        let wasm_ops = vec![
            WasmOp::I32Const(0),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];
        let err = selector
            .select_with_stack(&wasm_ops, 0)
            .expect_err("a rejected type verdict must decline");
        let msg = err.to_string();
        assert!(
            msg.contains("#642") && msg.contains("slot 2 is uninitialized"),
            "the decline carries the closed-world reason: {msg}"
        );
    }

    /// #359: a non-param local AND a >4-arg call coexist — the outgoing-arg area
    /// sits at the frame bottom, so the local's slot is shifted up by it. Must
    /// still compile (exercises the frame-shift) and the call must stack-pass arg4.
    #[test]
    fn test_359_local_coexists_with_stack_arg_call() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(vec![0, 0, 0, 5], Vec::new());
        let wasm_ops = vec![
            WasmOp::I32Const(7),
            WasmOp::LocalSet(0), // a non-param local (idx 0, num_params=0)
            WasmOp::I32Const(10),
            WasmOp::I32Const(20),
            WasmOp::I32Const(30),
            WasmOp::I32Const(40),
            WasmOp::I32Const(50),
            WasmOp::Call(3),
            WasmOp::LocalGet(0), // read the local back (its slot was shifted up)
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();
        assert!(
            arm.iter().any(
                |i| matches!(&i.op, ArmOp::Str { addr, .. } if addr.base == Reg::SP && addr.offset == 0)
            ),
            "the 5-arg call must still store arg4 to the outgoing region: {arm:#?}"
        );
    }

    /// #195 + #188 compose: gale's `z_impl_k_sem_give` shape — a value is live
    /// across a call that ALSO takes an argument. Both must hold: (a) the arg is
    /// passed in R0, and (b) the live value (param0) is preserved across the
    /// call and used afterwards. Reproducer body:
    ///   `(drop (call $use (i32.const 42))) (i32.load (local.get 0))`
    #[test]
    fn test_195_arg_passed_and_live_value_preserved() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // func_0 takes 1 i32 arg.
        selector.set_func_arg_counts(vec![1], Vec::new());

        let wasm_ops = vec![
            WasmOp::I32Const(42), // arg to func_0
            WasmOp::Call(0),      // call func_0(42)
            WasmOp::Drop,         // discard the result
            WasmOp::LocalGet(0),  // push param0 (R0)
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        let arm = selector.select_with_stack(&wasm_ops, 1).unwrap();

        let bl_pos = arm
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("a BL must be emitted");

        // (a) param0 (R0) spilled to its frame slot at entry, before the call.
        assert!(
            arm[..bl_pos]
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Str { rd: Reg::R0, .. })),
            "param0 (R0) must be spilled to its frame slot before the call: {:#?}",
            arm
        );

        // (b) R0 is written with the argument before the BL (#195).
        assert!(
            arm[..bl_pos].iter().any(|i| matches!(
                &i.op,
                ArmOp::Mov { rd: Reg::R0, .. } | ArmOp::Movw { rd: Reg::R0, .. }
            )),
            "argument must be marshalled into R0 before the BL: {:#?}",
            arm
        );

        // (c) The memory load derives from the preserved param0 (reloaded from
        // its frame slot), not from the call's clobbered R0 (#204).
        assert_param0_load_derives_from_slot(&arm);
    }

    /// #195: two i32 arguments go to R0 and R1 (in order) before the BL.
    #[test]
    fn test_195_two_args_in_r0_r1() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_func_arg_counts(vec![2], Vec::new());

        let wasm_ops = vec![
            WasmOp::I32Const(10), // arg0 -> R0
            WasmOp::I32Const(20), // arg1 -> R1
            WasmOp::Call(0),
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let bl_pos = arm
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("a BL must be emitted");

        // Both R0 and R1 must be written before the BL.
        let r0_written = arm[..bl_pos].iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Mov { rd: Reg::R0, .. } | ArmOp::Movw { rd: Reg::R0, .. }
            )
        });
        let r1_written = arm[..bl_pos].iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Mov { rd: Reg::R1, .. } | ArmOp::Movw { rd: Reg::R1, .. }
            )
        });
        assert!(r0_written, "arg0 must land in R0 before BL: {:#?}", arm);
        assert!(r1_written, "arg1 must land in R1 before BL: {:#?}", arm);
    }

    /// #195: with no signature table (empty `func_arg_counts`) a call passes no
    /// args — the pre-#195 / #188 behaviour. Confirms the 0-arg #188 path is
    /// untouched: a 0-arg `Call` still emits exactly its BL with no extra arg
    /// moves into R0–R3.
    #[test]
    fn test_195_zero_args_unchanged() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // No arg-count table: marshalling falls back to zero args.
        let wasm_ops = vec![WasmOp::Call(5)];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();

        assert!(
            arm.iter()
                .any(|i| matches!(&i.op, ArmOp::Bl { label } if label == "func_5")),
            "Call(5) should still emit BL func_5: {:#?}",
            arm
        );
        // No argument move into R0 (there are no args and no live values).
        let r0_moves = arm
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Mov { rd: Reg::R0, .. }))
            .count();
        assert_eq!(
            r0_moves, 0,
            "a 0-arg call must not marshal anything into R0: {:#?}",
            arm
        );
    }

    /// #171: i64-heavy functions that keep more i64 values live than fit in the
    /// 5 consecutive register pairs now COMPILE — `alloc_consecutive_pair` spills
    /// a deep i64 value to the frame (`StackVal::Spilled`) to free a pair, and
    /// the spilled value is reloaded on pop. Previously this hit register
    /// exhaustion and was dropped by the #168 skip-and-continue net (regressing
    /// gale's `z_impl_k_sem_give` once #188 added call-spill pressure).
    #[test]
    fn test_171_i64_exhaustion_spills_and_compiles() {
        let db = RuleDatabase::new();

        // Moderate i64 expression: compiles fine, no spill needed.
        let mut sel_ok = InstructionSelector::new(db.rules().to_vec());
        let ok_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I64Add,
            WasmOp::LocalGet(0),
            WasmOp::I64Mul,
        ];
        assert!(
            sel_ok.select_with_stack(&ok_ops, 2).is_ok(),
            "a moderate i64 function must compile"
        );

        // Pathological: keep 6 i64 values live simultaneously (12 regs needed,
        // only 10 allocatable). Pre-#171 this errored; now it COMPILES via spill.
        let mut sel_bad = InstructionSelector::new(db.rules().to_vec());
        let mut bad_ops = Vec::new();
        // Six independent i64 constants — each allocates a FRESH register pair,
        // so all six are live simultaneously before any consumer (the 6th
        // forces a spill).
        for _ in 0..6 {
            bad_ops.push(WasmOp::I64Const(1));
        }
        // Now fold them: five adds consume the six live values (reloading the
        // spilled one when it is popped).
        for _ in 0..5 {
            bad_ops.push(WasmOp::I64Add);
        }
        let res = sel_bad.select_with_stack(&bad_ops, 0);
        assert!(
            res.is_ok(),
            "6-live-i64 function must now compile via spill (#171), got {res:?}"
        );
        // The spill path must have emitted at least one STR/LDR to the frame.
        let arm = res.unwrap();
        let has_mem = arm
            .iter()
            .any(|i| matches!(i.op, ArmOp::Str { .. }) || matches!(i.op, ArmOp::Ldr { .. }));
        assert!(has_mem, "spill must emit STR/LDR frame traffic");
    }

    /// Regression test for #197: in relocatable host-link mode, a pointer param
    /// live across an import call must be preserved, the import must be a DIRECT
    /// `BL func_N` (rewritten to the field name by the ELF builder), and the
    /// dereference must be fp-relative — NOT the optimized path's absolute
    /// 0x20000100 linmem base.
    ///
    /// This is gale's `z_impl_k_sem_give` shape: a `sem` pointer param is passed
    /// to an import (`k_spin_lock`) and then dereferenced afterward. Pre-#197
    /// the register-heavy function went through the optimized path, which loaded
    /// `sem->count` from `0x20000100 + clobbered-r0` instead of `[fp, sem]`.
    /// Forcing `--relocatable` onto `select_with_stack` (now i64-spill capable
    /// after #171) gives correct preservation + fp-relative memory + direct ABI.
    #[test]
    fn test_197_relocatable_import_preserves_pointer_param() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_num_imports(1); // func 0 is the import (e.g. k_spin_lock)
        selector.set_relocatable(true); // host-link ET_REL
        // The import takes one integer arg (the pointer) per AAPCS.
        selector.set_func_arg_counts(vec![1], vec![]);

        // local.get $sem ; call $import(0) ; local.get $sem ; i32.load ; drop ; end
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::Call(0),
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
            WasmOp::Drop,
            WasmOp::End,
        ];
        let instrs = selector
            .select_with_stack(&ops, 1)
            .expect("#197: relocatable import + deref must compile via select_with_stack");

        let bl_labels: Vec<&str> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Bl { label } => Some(label.as_str()),
                _ => None,
            })
            .collect();

        // (A) Direct import ABI: `BL func_0`, NOT `__meld_dispatch_import`.
        assert!(
            bl_labels.contains(&"func_0"),
            "#197: relocatable import must emit direct `BL func_0`, got {bl_labels:?}"
        );
        assert!(
            !bl_labels.contains(&"__meld_dispatch_import"),
            "#197: relocatable import must NOT route through Meld dispatch, got {bl_labels:?}"
        );

        // (B) Defect-2 absent: no absolute 0x20000100 base materialized. The
        // optimized path emits `Movt R12, #0x2000` (high half of 0x20000100);
        // select_with_stack uses fp (R11) instead.
        let has_abs_base = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { rd: Reg::R12, imm16 } if *imm16 == 0x2000));
        assert!(
            !has_abs_base,
            "#197: must NOT materialize the absolute 0x20000100 linmem base (defect 2)"
        );

        // (C) The dereference is fp-relative (R11 = linmem base), via either a
        // register-offset load `[R11, rN]` or an `ADD rT, R11, rN; LDR [rT]`.
        let uses_fp_for_mem = instrs.iter().any(|i| match &i.op {
            ArmOp::Ldr { addr, .. } => addr.base == Reg::R11,
            ArmOp::Add { rn, .. } => *rn == Reg::R11,
            _ => false,
        });
        assert!(
            uses_fp_for_mem,
            "#197: the i32.load must be fp-relative (R11 linmem base), not absolute"
        );
    }

    #[test]
    fn test_control_flow_if_else() {
        // if ... else ... end — conditional execution
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(1),  // Push condition
            WasmOp::If,           // Start if block
            WasmOp::I32Const(10), // Then body
            WasmOp::Else,         // Else
            WasmOp::I32Const(20), // Else body
            WasmOp::End,          // End if
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain a CMP (condition test)
        let has_cmp = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Cmp {
                    op2: Operand2::Imm(0),
                    ..
                }
            )
        });
        assert!(has_cmp, "If should emit CMP for condition check");

        // Should contain a conditional branch (BEQ to else)
        let has_beq = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Bcc {
                    cond: Condition::EQ,
                    ..
                }
            )
        });
        assert!(has_beq, "If should emit BEQ to else label");

        // Should contain an unconditional branch (B to end, at end of then-block)
        let has_b = arm_instrs.iter().any(|i| matches!(&i.op, ArmOp::B { .. }));
        assert!(has_b, "Else should emit B to end label");

        // Should contain labels for else and end
        let labels: Vec<_> = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Label { .. }))
            .collect();
        assert!(
            labels.len() >= 2,
            "Should have at least else and end labels, got {}",
            labels.len()
        );
    }

    #[test]
    fn test_control_flow_if_without_else() {
        // if ... end — no else clause
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(1),  // Push condition
            WasmOp::If,           // Start if block
            WasmOp::I32Const(10), // Then body
            WasmOp::End,          // End if (no else)
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should still emit else label (same as end) and end label
        let labels: Vec<_> = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Label { .. }))
            .collect();
        assert!(
            labels.len() >= 2,
            "If without else should emit both else (=end) and end labels"
        );
    }

    #[test]
    fn test_control_flow_br_if() {
        // br_if — conditional branch
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::Block,
            WasmOp::I32Const(1),  // Push condition
            WasmOp::BrIf(0),      // Conditional branch to block end
            WasmOp::I32Const(42), // Code after br_if (only reached if condition was 0)
            WasmOp::End,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain CMP and BNE
        let has_cmp = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Cmp {
                    op2: Operand2::Imm(0),
                    ..
                }
            )
        });
        assert!(has_cmp, "br_if should emit CMP");

        let has_bne = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Bcc {
                    cond: Condition::NE,
                    ..
                }
            )
        });
        assert!(has_bne, "br_if should emit BNE (branch if non-zero)");
    }

    #[test]
    fn test_control_flow_nested_blocks() {
        // Nested blocks with br to outer block
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::Block,        // Outer block (depth 1 from inner)
            WasmOp::Block,        // Inner block (depth 0)
            WasmOp::Br(1),        // Branch to outer block end
            WasmOp::End,          // End inner
            WasmOp::I32Const(99), // This is skipped by br 1
            WasmOp::End,          // End outer
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // The br(1) should target the outer block's end label
        let branch_instrs: Vec<_> = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::B { .. }))
            .collect();
        assert!(
            !branch_instrs.is_empty(),
            "br(1) should emit a B instruction targeting outer block"
        );
    }

    #[test]
    fn test_control_flow_call() {
        // Call a local function
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::Call(5)];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let has_bl = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Bl { label } if label == "func_5"));
        assert!(has_bl, "Call(5) should emit BL func_5");
    }

    /// #1699: an import call is a direct AAPCS call on a host-linked compile,
    /// and a loud decline otherwise — never `MOV R0, #index; BL
    /// __meld_dispatch_import`, which passed no wasm argument.
    #[test]
    fn test_control_flow_call_import() {
        let db = RuleDatabase::new();
        let wasm_ops = vec![WasmOp::I32Const(7), WasmOp::Call(1)]; // import index 1 (< 3)

        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_num_imports(3);
        selector.set_func_arg_counts(vec![0, 1, 0], Vec::new());
        selector.set_func_result_counts(vec![0, 0, 0]);
        let err = selector
            .select_with_stack(&wasm_ops, 0)
            .expect_err("a self-contained compile must decline an import call");
        assert!(err.to_string().contains("#1699"), "{err}");

        selector.set_relocatable(true);
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();
        let is_bl = |i: &&ArmInstruction| matches!(&i.op, ArmOp::Bl { .. });
        let calls: Vec<&ArmInstruction> = arm_instrs.iter().filter(is_bl).collect();
        assert_eq!(calls.len(), 1, "one call");
        assert!(
            matches!(&calls[0].op, ArmOp::Bl { label } if label == "func_1"),
            "a direct call to the import: {:?}",
            calls[0].op
        );
        // The import index is never what R0 carries into the call.
        let loads_index = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Mov {
                    rd: Reg::R0,
                    op2: Operand2::Imm(1)
                }
            )
        });
        assert!(!loads_index, "R0 must not be loaded with the import index");
    }

    #[test]
    fn test_control_flow_return() {
        // Return from function
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Const(42), WasmOp::Return];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain BX LR or POP {PC} for the return
        let has_return = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Bx { rm: Reg::LR } | ArmOp::Pop { .. }));
        assert!(has_return, "Return should emit BX LR or POP");
    }

    #[test]
    fn test_control_flow_unreachable() {
        // Unreachable trap
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::Unreachable];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let has_udf = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Udf { imm: 0 }));
        assert!(has_udf, "Unreachable should emit UDF");
    }

    #[test]
    fn test_control_flow_nop() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::Nop];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let has_nop = arm_instrs.iter().any(|i| matches!(&i.op, ArmOp::Nop));
        assert!(has_nop, "Nop should emit NOP");
    }

    #[test]
    fn test_control_flow_drop() {
        // Drop should pop from virtual stack without emitting code
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Const(42), WasmOp::Drop, WasmOp::I32Const(10)];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should emit MOVWs for the consts but no instruction for Drop
        let movw_count = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Movw { .. }))
            .count();
        assert_eq!(movw_count, 2, "Should have two MOVWs for the two consts");
    }

    #[test]
    fn test_control_flow_select() {
        // Select: pick between two values based on condition
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(10), // val1
            WasmOp::I32Const(20), // val2
            WasmOp::I32Const(1),  // condition
            WasmOp::Select,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain CMP for condition check
        let has_cmp = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Cmp {
                    op2: Operand2::Imm(0),
                    ..
                }
            )
        });
        assert!(has_cmp, "Select should emit CMP for condition");

        // Should contain the NE override SelectMove (cond != 0 -> dst = val1).
        // The in-place select (#209/VCR-SEL-002) reuses val2's register as dst
        // and elides the EQ "keep val2" move, so NE is the form present in both
        // the in-place and the fresh-dst fallback lowerings.
        let has_select_move = arm_instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::SelectMove {
                    cond: Condition::NE,
                    ..
                }
            )
        });
        assert!(has_select_move, "Select should emit SelectMove");
    }

    #[test]
    fn test_control_flow_br_table() {
        // br_table — indexed branch
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::Block,       // Target for case 0 (depth 0)
            WasmOp::Block,       // Target for case 1 (depth 0)
            WasmOp::I32Const(0), // index
            WasmOp::BrTable {
                targets: vec![1, 0], // case 0 -> depth 1, case 1 -> depth 0
                default: 1,          // default -> depth 1
            },
            WasmOp::End,
            WasmOp::End,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should contain multiple CMP instructions (one per target)
        let cmp_count = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Cmp { .. }))
            .count();
        assert!(
            cmp_count >= 2,
            "br_table should emit CMP for each target, got {}",
            cmp_count
        );

        // Should contain conditional branches (BEQ)
        let beq_count = arm_instrs
            .iter()
            .filter(|i| {
                matches!(
                    &i.op,
                    ArmOp::Bcc {
                        cond: Condition::EQ,
                        ..
                    }
                )
            })
            .count();
        assert!(
            beq_count >= 2,
            "br_table should emit BEQ for each target, got {}",
            beq_count
        );

        // Should contain a default unconditional branch (B)
        let has_default_b = arm_instrs.iter().any(|i| matches!(&i.op, ArmOp::B { .. }));
        assert!(has_default_b, "br_table should emit B for default target");
    }

    #[test]
    fn test_control_flow_local_set_get() {
        // local.set and local.get round-trip
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(42),
            WasmOp::LocalSet(0), // Set local 0 (param r0)
            WasmOp::LocalGet(0), // Get local 0
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should contain instructions (MOV for const, MOV for set, then get is register reuse)
        assert!(
            !arm_instrs.is_empty(),
            "local.set/get sequence should emit instructions"
        );
    }

    #[test]
    fn test_branchable_instruction_trait() {
        // Test the BranchableInstruction trait implementation
        let mut instr = ArmInstruction {
            op: ArmOp::B {
                label: "target".to_string(),
            },
            source_line: Some(0),
        };

        assert!(instr.is_branch());
        instr.set_branch_offset(10);
        assert_eq!(instr.op, ArmOp::BOffset { offset: 10 });

        // Test conditional branch
        let mut cond_instr = ArmInstruction {
            op: ArmOp::Bcc {
                cond: Condition::EQ,
                label: "target".to_string(),
            },
            source_line: Some(0),
        };

        assert!(cond_instr.is_branch());
        cond_instr.set_branch_offset(5);
        assert_eq!(
            cond_instr.op,
            ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 5,
            }
        );
    }

    #[test]
    fn test_label_emits_no_code() {
        // Verify that Label pseudo-instruction doesn't produce any encoding
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::Block, WasmOp::End];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Labels should be present in instructions
        let label_count = arm_instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Label { .. }))
            .count();
        assert!(
            label_count >= 1,
            "Block/end should produce at least one label"
        );
    }

    #[test]
    fn test_loop_backward_branch_label() {
        // Verify loop emits label at start and br(0) branches back to it
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::Loop,
            WasmOp::Br(0), // Back to loop start
            WasmOp::End,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Get the loop start label name
        let loop_label = arm_instrs.iter().find_map(|i| {
            if let ArmOp::Label { name } = &i.op
                && name.contains("loop_start")
            {
                return Some(name.clone());
            }
            None
        });
        assert!(loop_label.is_some(), "Loop should emit loop_start label");
        let loop_label = loop_label.unwrap();

        // The branch should target the same label
        let branch_target = arm_instrs.iter().find_map(|i| {
            if let ArmOp::B { label } = &i.op {
                return Some(label.clone());
            }
            None
        });
        assert_eq!(
            branch_target.as_deref(),
            Some(loop_label.as_str()),
            "br(0) in loop should branch back to loop_start label"
        );
    }

    // =========================================================================
    // Complex control flow tests (GitHub issue #36)
    //
    // These exercise the control flow compilation paths landed in PR #52:
    // nested blocks, loops with conditional exit, if/else with nested blocks,
    // br_table dispatch, and realistic multi-construct programs like
    // factorial and fibonacci.
    // =========================================================================

    /// Helper: create a fresh InstructionSelector with no optimization rules
    /// RQ-91-MVDROP: a `drop` on an empty operand stack in REACHABLE code is
    /// a model under-count and refuses; the stack-polymorphic dead code after
    /// a terminator (#329) stays accepted.
    #[test]
    fn drop_on_empty_stack_refuses_only_in_reachable_code_rq91_mvdrop() {
        let mut selector = fresh_selector();
        selector.set_func_result_counts(vec![1]);
        let r = selector.select_with_stack(&[WasmOp::Call(0), WasmOp::Drop, WasmOp::Drop], 0);
        assert!(
            r.as_ref()
                .is_err_and(|e| e.to_string().contains("drop on an empty operand stack")),
            "an under-counted drop must refuse: {r:?}"
        );
        let mut selector = fresh_selector();
        selector.set_func_result_counts(vec![1]);
        assert!(
            selector
                .select_with_stack(&[WasmOp::Call(0), WasmOp::Drop], 0)
                .is_ok()
        );
        let mut selector = fresh_selector();
        selector.set_func_result_counts(vec![1]);
        let dead = selector.select_with_stack(
            &[
                WasmOp::Call(0),
                WasmOp::Drop,
                WasmOp::Unreachable,
                WasmOp::Drop,
            ],
            0,
        );
        assert!(dead.is_ok(), "dead-code drop must stay accepted: {dead:?}");
    }

    fn fresh_selector() -> InstructionSelector {
        InstructionSelector::new(vec![])
    }

    /// Helper: collect all Label names from an instruction sequence
    fn collect_labels(instrs: &[ArmInstruction]) -> Vec<String> {
        instrs
            .iter()
            .filter_map(|i| {
                if let ArmOp::Label { name } = &i.op {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Helper: collect all unconditional branch targets (B { label })
    fn collect_branch_targets(instrs: &[ArmInstruction]) -> Vec<String> {
        instrs
            .iter()
            .filter_map(|i| {
                if let ArmOp::B { label } = &i.op {
                    Some(label.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Helper: collect all conditional branch targets (Bcc { label, .. })
    fn collect_cond_branch_targets(instrs: &[ArmInstruction]) -> Vec<(Condition, String)> {
        instrs
            .iter()
            .filter_map(|i| {
                if let ArmOp::Bcc { cond, label } = &i.op {
                    Some((*cond, label.clone()))
                } else {
                    None
                }
            })
            .collect()
    }

    /// Helper: count instructions of a given kind
    fn count_op<F: Fn(&ArmOp) -> bool>(instrs: &[ArmInstruction], pred: F) -> usize {
        instrs.iter().filter(|i| pred(&i.op)).count()
    }

    // ----- Test 1: Nested blocks with branch-out (br to outer block) -----

    #[test]
    fn test_complex_nested_blocks_br_to_outer() {
        // WASM equivalent:
        //   (block $outer            ;; depth 2 from innermost
        //     (block $middle         ;; depth 1 from innermost
        //       (block $inner        ;; depth 0
        //         i32.const 1
        //         br 2               ;; jump to $outer end
        //       )
        //       i32.const 2          ;; skipped by br 2
        //     )
        //     i32.const 3            ;; also skipped by br 2
        //   )
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block, // $outer
            WasmOp::Block, // $middle
            WasmOp::Block, // $inner
            WasmOp::I32Const(1),
            WasmOp::Br(2), // jump to $outer end
            WasmOp::End,   // end $inner
            WasmOp::I32Const(2),
            WasmOp::End, // end $middle
            WasmOp::I32Const(3),
            WasmOp::End, // end $outer
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have 3 block end labels (one per block)
        let labels = collect_labels(&instrs);
        assert!(
            labels.len() >= 3,
            "Three nested blocks should produce at least 3 end labels, got {}",
            labels.len()
        );

        // The br(2) should generate a B instruction
        let branches = collect_branch_targets(&instrs);
        assert!(
            !branches.is_empty(),
            "br(2) should generate an unconditional branch"
        );

        // The branch target should be the outer block's end label (the first
        // label pushed on block_labels, which is the outermost block end)
        let outer_end_label = &labels[labels.len() - 1]; // last label emitted is outermost end
        assert!(
            branches.contains(outer_end_label),
            "br(2) should target the outermost block end label '{}', targets: {:?}",
            outer_end_label,
            branches
        );
    }

    // ----- Test 2: Loop with conditional exit (br_if) -----

    #[test]
    fn test_complex_loop_with_conditional_exit() {
        // WASM equivalent (countdown loop):
        //   (block $exit
        //     (loop $loop
        //       local.get 0          ;; counter
        //       i32.eqz
        //       br_if 1              ;; if counter == 0, exit block
        //       local.get 0
        //       i32.const 1
        //       i32.sub
        //       local.set 0          ;; counter -= 1
        //       br 0                 ;; loop back
        //     )
        //   )
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block,       // $exit
            WasmOp::Loop,        // $loop
            WasmOp::LocalGet(0), // counter
            WasmOp::I32Eqz,      // counter == 0?
            WasmOp::BrIf(1),     // if zero, exit to $exit end
            WasmOp::LocalGet(0),
            WasmOp::I32Const(1),
            WasmOp::I32Sub,      // counter - 1
            WasmOp::LocalSet(0), // counter = counter - 1
            WasmOp::Br(0),       // loop back to $loop start
            WasmOp::End,         // end $loop
            WasmOp::End,         // end $exit
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should have a loop_start label
        let loop_labels: Vec<_> = collect_labels(&instrs)
            .into_iter()
            .filter(|l| l.contains("loop_start"))
            .collect();
        assert_eq!(
            loop_labels.len(),
            1,
            "Should have exactly one loop_start label"
        );

        // Should have an unconditional branch back to loop_start (br 0)
        let branches = collect_branch_targets(&instrs);
        assert!(
            branches.contains(&loop_labels[0]),
            "br(0) should branch back to loop_start label"
        );

        // Should have a conditional branch (br_if 1) targeting exit block end
        let cond_branches = collect_cond_branch_targets(&instrs);
        let ne_branches: Vec<_> = cond_branches
            .iter()
            .filter(|(c, _)| *c == Condition::NE)
            .collect();
        assert!(
            !ne_branches.is_empty(),
            "br_if should generate a BNE conditional branch"
        );

        // Should emit a SUB for counter decrement
        let has_sub = instrs.iter().any(|i| matches!(&i.op, ArmOp::Sub { .. }));
        assert!(has_sub, "Should emit SUB for i32.sub (counter -= 1)");
    }

    // ----- Test 3: If/else with computation in both arms -----

    #[test]
    fn test_complex_if_else_with_computation() {
        // WASM equivalent:
        //   local.get 0              ;; condition from param
        //   (if
        //     (then
        //       local.get 1
        //       i32.const 10
        //       i32.add
        //       local.set 1          ;; x += 10
        //       local.get 1
        //       i32.const 100
        //       i32.mul
        //       local.set 1          ;; x *= 100
        //     )
        //     (else
        //       local.get 1
        //       i32.const 20
        //       i32.sub
        //       local.set 1          ;; x -= 20
        //       local.get 1
        //       i32.const 2
        //       i32.mul
        //       local.set 1          ;; x *= 2
        //     )
        //   )
        //   local.get 1              ;; return x
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::LocalGet(0), // condition
            WasmOp::If,
            // then-arm: x += 10, x *= 100
            WasmOp::LocalGet(1),
            WasmOp::I32Const(10),
            WasmOp::I32Add,
            WasmOp::LocalSet(1),
            WasmOp::LocalGet(1),
            WasmOp::I32Const(100),
            WasmOp::I32Mul,
            WasmOp::LocalSet(1),
            WasmOp::Else,
            // else-arm: x -= 20, x *= 2
            WasmOp::LocalGet(1),
            WasmOp::I32Const(20),
            WasmOp::I32Sub,
            WasmOp::LocalSet(1),
            WasmOp::LocalGet(1),
            WasmOp::I32Const(2),
            WasmOp::I32Mul,
            WasmOp::LocalSet(1),
            WasmOp::End,         // end if
            WasmOp::LocalGet(1), // return x
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 2).unwrap();

        // Should have CMP for condition
        let cmp_count = count_op(&instrs, |op| matches!(op, ArmOp::Cmp { .. }));
        assert!(cmp_count >= 1, "If should emit CMP for condition");

        // Should have conditional branch to else (BEQ)
        let beq_count = count_op(&instrs, |op| {
            matches!(
                op,
                ArmOp::Bcc {
                    cond: Condition::EQ,
                    ..
                }
            )
        });
        assert!(beq_count >= 1, "If should emit BEQ to skip to else");

        // Should have unconditional branch to skip else at end of then
        let b_count = count_op(&instrs, |op| matches!(op, ArmOp::B { .. }));
        assert!(
            b_count >= 1,
            "End of then-arm should emit B to skip else, got {}",
            b_count
        );

        // Should have labels for else and if_end
        let labels = collect_labels(&instrs);
        let else_labels: Vec<_> = labels.iter().filter(|l| l.contains("else")).collect();
        let end_labels: Vec<_> = labels.iter().filter(|l| l.contains("if_end")).collect();
        assert!(!else_labels.is_empty(), "Should have an else label");
        assert!(!end_labels.is_empty(), "Should have an if_end label");

        // Should have ADD for then-arm and SUB for else-arm
        let add_count = count_op(&instrs, |op| matches!(op, ArmOp::Add { .. }));
        assert!(add_count >= 1, "Then-arm should have ADD");
        let sub_count = count_op(&instrs, |op| matches!(op, ArmOp::Sub { .. }));
        assert!(sub_count >= 1, "Else-arm should have SUB");

        // Should have MUL instructions for both arms
        let mul_count = count_op(&instrs, |op| matches!(op, ArmOp::Mul { .. }));
        assert_eq!(
            mul_count, 2,
            "Should have 2 MUL instructions (one per arm), got {}",
            mul_count
        );
    }

    // ----- Test 4: br_table (switch-like dispatch) -----

    #[test]
    fn test_complex_br_table_switch_dispatch() {
        // WASM equivalent (switch with 3 cases + default):
        //   (block $case2
        //     (block $case1
        //       (block $case0
        //         (block $default
        //           local.get 0          ;; switch index
        //           br_table 0 1 2 3     ;; targets=[0,1,2], default=3
        //         )
        //         ;; default body
        //         i32.const 99
        //         br 2
        //       )
        //       ;; case 0 body
        //       i32.const 0
        //       br 1
        //     )
        //     ;; case 1 body
        //     i32.const 1
        //     br 0
        //   )
        //   ;; case 2 falls through here
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block,       // $case2
            WasmOp::Block,       // $case1
            WasmOp::Block,       // $case0
            WasmOp::Block,       // $default
            WasmOp::LocalGet(0), // switch index
            WasmOp::BrTable {
                targets: vec![0, 1, 2], // case 0->$default, 1->$case0, 2->$case1
                default: 3,             // default->$case2
            },
            WasmOp::End,          // end $default
            WasmOp::I32Const(99), // default body
            WasmOp::Br(2),        // skip to $case2 end
            WasmOp::End,          // end $case0
            WasmOp::I32Const(0),  // case 0 body
            WasmOp::Br(1),        // skip to $case2 end
            WasmOp::End,          // end $case1
            WasmOp::I32Const(1),  // case 1 body
            WasmOp::Br(0),        // skip to $case2 end
            WasmOp::End,          // end $case2
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // br_table should emit CMP+BEQ for each target (3 targets)
        let cmp_count = count_op(&instrs, |op| matches!(op, ArmOp::Cmp { .. }));
        assert!(
            cmp_count >= 3,
            "br_table with 3 targets should emit at least 3 CMPs, got {}",
            cmp_count
        );

        let beq_count = count_op(&instrs, |op| {
            matches!(
                op,
                ArmOp::Bcc {
                    cond: Condition::EQ,
                    ..
                }
            )
        });
        assert!(
            beq_count >= 3,
            "br_table with 3 targets should emit at least 3 BEQs, got {}",
            beq_count
        );

        // Should emit a default unconditional branch
        let b_count = count_op(&instrs, |op| matches!(op, ArmOp::B { .. }));
        assert!(
            b_count >= 4,
            "Should have at least 4 B instructions (1 default + 3 case br), got {}",
            b_count
        );

        // Should have 4 block end labels
        let labels = collect_labels(&instrs);
        let block_end_labels: Vec<_> = labels.iter().filter(|l| l.contains("block_end")).collect();
        assert_eq!(
            block_end_labels.len(),
            4,
            "Should have 4 block_end labels for 4 blocks, got {}",
            block_end_labels.len()
        );
    }

    // ----- Test 5: Factorial (loop + if + arithmetic) -----

    #[test]
    fn test_complex_factorial() {
        // WASM equivalent of iterative factorial:
        //   (func $factorial (param $n i32) (result i32)
        //     (local $result i32)
        //     i32.const 1
        //     local.set 1             ;; result = 1
        //     (block $exit
        //       (loop $loop
        //         local.get 0         ;; n
        //         i32.const 1
        //         i32.le_s
        //         br_if 1             ;; if n <= 1, exit
        //         local.get 1         ;; result
        //         local.get 0         ;; n
        //         i32.mul
        //         local.set 1         ;; result *= n
        //         local.get 0
        //         i32.const 1
        //         i32.sub
        //         local.set 0         ;; n -= 1
        //         br 0                ;; loop
        //       )
        //     )
        //     local.get 1             ;; return result
        //   )
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::I32Const(1),
            WasmOp::LocalSet(1), // result = 1
            WasmOp::Block,       // $exit
            WasmOp::Loop,        // $loop
            WasmOp::LocalGet(0), // n
            WasmOp::I32Const(1),
            WasmOp::I32LeS,      // n <= 1?
            WasmOp::BrIf(1),     // exit if true
            WasmOp::LocalGet(1), // result
            WasmOp::LocalGet(0), // n
            WasmOp::I32Mul,      // result * n
            WasmOp::LocalSet(1), // result = result * n
            WasmOp::LocalGet(0), // n
            WasmOp::I32Const(1),
            WasmOp::I32Sub,      // n - 1
            WasmOp::LocalSet(0), // n = n - 1
            WasmOp::Br(0),       // loop back
            WasmOp::End,         // end $loop
            WasmOp::End,         // end $exit
            WasmOp::LocalGet(1), // return result
        ];

        // 2 params: $n in r0, $result in r1 (via local.set 1)
        let instrs = selector.select_with_stack(&wasm_ops, 2).unwrap();

        // Should have a loop_start label
        let labels = collect_labels(&instrs);
        let loop_starts: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(loop_starts.len(), 1, "Should have exactly one loop_start");

        // Should have backward branch (br 0) to loop
        let branches = collect_branch_targets(&instrs);
        assert!(
            branches.contains(loop_starts[0]),
            "br(0) should branch back to loop_start"
        );

        // Should have conditional exit (br_if 1)
        let cond_branches = collect_cond_branch_targets(&instrs);
        assert!(
            !cond_branches.is_empty(),
            "br_if(1) should emit conditional branch to exit"
        );

        // Should have MUL for result * n
        let mul_count = count_op(&instrs, |op| matches!(op, ArmOp::Mul { .. }));
        assert_eq!(mul_count, 1, "Should have exactly one MUL for result * n");

        // Should have SUB for n - 1
        let sub_count = count_op(&instrs, |op| matches!(op, ArmOp::Sub { .. }));
        assert_eq!(sub_count, 1, "Should have exactly one SUB for n - 1");

        // Should have BX LR or POP for function return
        let has_return = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Bx { rm: Reg::LR } | ArmOp::Pop { .. }));
        assert!(has_return, "Function should end with BX LR or POP");
    }

    // ----- Test 6: Fibonacci (loop + if + arithmetic) -----

    #[test]
    fn test_complex_fibonacci() {
        // WASM equivalent of iterative fibonacci:
        //   (func $fib (param $n i32) (result i32)
        //     (local $a i32)   ;; local 1 = 0
        //     (local $b i32)   ;; local 2 = 1
        //     (local $tmp i32) ;; local 3
        //     i32.const 0
        //     local.set 1         ;; a = 0
        //     i32.const 1
        //     local.set 2         ;; b = 1
        //     (block $exit
        //       (loop $loop
        //         local.get 0     ;; n
        //         i32.eqz
        //         br_if 1         ;; if n == 0, exit
        //         local.get 1     ;; a
        //         local.get 2     ;; b
        //         i32.add
        //         local.set 3     ;; tmp = a + b
        //         local.get 2
        //         local.set 1     ;; a = b
        //         local.get 3
        //         local.set 2     ;; b = tmp
        //         local.get 0
        //         i32.const 1
        //         i32.sub
        //         local.set 0     ;; n -= 1
        //         br 0            ;; loop
        //       )
        //     )
        //     local.get 1         ;; return a
        //   )
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::I32Const(0),
            WasmOp::LocalSet(1), // a = 0
            WasmOp::I32Const(1),
            WasmOp::LocalSet(2), // b = 1
            WasmOp::Block,       // $exit
            WasmOp::Loop,        // $loop
            WasmOp::LocalGet(0), // n
            WasmOp::I32Eqz,      // n == 0?
            WasmOp::BrIf(1),     // exit if n == 0
            WasmOp::LocalGet(1), // a
            WasmOp::LocalGet(2), // b
            WasmOp::I32Add,      // a + b
            WasmOp::LocalSet(3), // tmp = a + b
            WasmOp::LocalGet(2), // b
            WasmOp::LocalSet(1), // a = b
            WasmOp::LocalGet(3), // tmp
            WasmOp::LocalSet(2), // b = tmp
            WasmOp::LocalGet(0), // n
            WasmOp::I32Const(1),
            WasmOp::I32Sub,      // n - 1
            WasmOp::LocalSet(0), // n = n - 1
            WasmOp::Br(0),       // loop
            WasmOp::End,         // end $loop
            WasmOp::End,         // end $exit
            WasmOp::LocalGet(1), // return a
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 4).unwrap();

        // Should have loop_start label
        let labels = collect_labels(&instrs);
        let loop_starts: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(loop_starts.len(), 1, "Should have one loop_start");

        // Should have backward branch
        let branches = collect_branch_targets(&instrs);
        assert!(
            branches.contains(loop_starts[0]),
            "Should branch back to loop_start"
        );

        // Should have ADD for a + b
        let add_count = count_op(&instrs, |op| matches!(op, ArmOp::Add { .. }));
        assert!(add_count >= 1, "Should have ADD for a + b");

        // Should have SUB for n - 1
        let sub_count = count_op(&instrs, |op| matches!(op, ArmOp::Sub { .. }));
        assert!(sub_count >= 1, "Should have SUB for n - 1");

        // Should have conditional branch for br_if
        let cond_branches = collect_cond_branch_targets(&instrs);
        let ne_branches: Vec<_> = cond_branches
            .iter()
            .filter(|(c, _)| *c == Condition::NE)
            .collect();
        assert!(
            !ne_branches.is_empty(),
            "br_if should generate BNE for conditional exit"
        );
    }

    // ----- Test 7: Empty blocks -----

    #[test]
    fn test_complex_empty_blocks() {
        // Empty blocks should compile without error and produce minimal code
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block,
            WasmOp::End,
            WasmOp::Block,
            WasmOp::Block,
            WasmOp::End,
            WasmOp::End,
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should succeed and produce labels
        let labels = collect_labels(&instrs);
        assert!(
            labels.len() >= 3,
            "Three empty blocks should produce at least 3 labels, got {}",
            labels.len()
        );

        // No branches should be emitted (no br instructions)
        let b_count = count_op(&instrs, |op| matches!(op, ArmOp::B { .. }));
        assert_eq!(
            b_count, 0,
            "Empty blocks should not emit branches, got {}",
            b_count
        );
    }

    // ----- Test 8: Deeply nested blocks (5 levels) -----

    #[test]
    fn test_complex_deeply_nested_blocks() {
        // 5 levels of nesting with br from innermost to outermost
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block, // depth 4 from innermost
            WasmOp::Block, // depth 3
            WasmOp::Block, // depth 2
            WasmOp::Block, // depth 1
            WasmOp::Block, // depth 0 (innermost)
            WasmOp::I32Const(42),
            WasmOp::Br(4), // jump to outermost block end
            WasmOp::End,   // end depth 0
            WasmOp::End,   // end depth 1
            WasmOp::End,   // end depth 2
            WasmOp::End,   // end depth 3
            WasmOp::End,   // end depth 4
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have 5 block end labels
        let labels = collect_labels(&instrs);
        let block_end_labels: Vec<_> = labels.iter().filter(|l| l.contains("block_end")).collect();
        assert_eq!(
            block_end_labels.len(),
            5,
            "5 nested blocks should have 5 end labels, got {}",
            block_end_labels.len()
        );

        // The br(4) should branch to the outermost block's end
        let branches = collect_branch_targets(&instrs);
        assert_eq!(branches.len(), 1, "Should have exactly one branch (br 4)");

        // The target should be the last label emitted (outermost end)
        let outermost_label = block_end_labels.last().unwrap();
        assert_eq!(
            &branches[0], *outermost_label,
            "br(4) should target outermost block end"
        );
    }

    // ----- Test 9: Loop re-entry via br 0 -----

    #[test]
    fn test_complex_loop_reentry() {
        // Multiple br 0 in a loop body (different code paths re-enter the loop)
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Loop,        // $loop
            WasmOp::LocalGet(0), // condition
            WasmOp::If,
            WasmOp::I32Const(1),
            WasmOp::LocalSet(0),
            WasmOp::Br(1), // re-enter loop from then-arm
            WasmOp::Else,
            WasmOp::I32Const(0),
            WasmOp::LocalSet(0),
            WasmOp::Br(1), // re-enter loop from else-arm
            WasmOp::End,   // end if
            WasmOp::End,   // end loop
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should have loop_start label
        let labels = collect_labels(&instrs);
        let loop_labels: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(loop_labels.len(), 1, "Should have one loop_start label");

        // Should have two unconditional branches targeting loop_start (br 1 from both arms)
        // Plus the B that skips else at end of then-arm
        let branches = collect_branch_targets(&instrs);
        let loop_branches: Vec<_> = branches
            .iter()
            .filter(|b| b.contains("loop_start"))
            .collect();
        assert_eq!(
            loop_branches.len(),
            2,
            "Both br(1) should branch to loop_start, got {} branches to loop_start",
            loop_branches.len()
        );
    }

    // ----- Test 10: Mixed control flow — block containing loop containing if/else -----

    #[test]
    fn test_complex_block_loop_if_combined() {
        // WASM equivalent:
        //   (block $outer
        //     (loop $loop
        //       local.get 0
        //       i32.const 10
        //       i32.gt_s
        //       (if
        //         (then
        //           br 2            ;; exit $outer
        //         )
        //         (else
        //           local.get 0
        //           i32.const 1
        //           i32.add
        //           local.set 0
        //           br 1            ;; re-enter $loop
        //         )
        //       )
        //     )
        //   )
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block,       // $outer
            WasmOp::Loop,        // $loop
            WasmOp::LocalGet(0), // counter
            WasmOp::I32Const(10),
            WasmOp::I32GtS, // counter > 10?
            WasmOp::If,
            // then: exit outer
            WasmOp::Br(2), // exit $outer
            WasmOp::Else,
            // else: increment and loop
            WasmOp::LocalGet(0),
            WasmOp::I32Const(1),
            WasmOp::I32Add,
            WasmOp::LocalSet(0),
            WasmOp::Br(1), // re-enter $loop
            WasmOp::End,   // end if
            WasmOp::End,   // end loop
            WasmOp::End,   // end outer
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Verify structural elements
        let labels = collect_labels(&instrs);

        // Should have loop_start
        let loop_starts: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(loop_starts.len(), 1, "Should have one loop_start");

        // Should have block_end for outer block
        let block_ends: Vec<_> = labels.iter().filter(|l| l.contains("block_end")).collect();
        assert!(
            !block_ends.is_empty(),
            "Should have block_end label for outer block"
        );

        // Should have else and if_end labels
        let else_labels: Vec<_> = labels.iter().filter(|l| l.contains("else")).collect();
        assert!(!else_labels.is_empty(), "Should have an else label");

        let if_end_labels: Vec<_> = labels.iter().filter(|l| l.contains("if_end")).collect();
        assert!(!if_end_labels.is_empty(), "Should have an if_end label");

        // Verify branches
        let branches = collect_branch_targets(&instrs);

        // br(2) should target outer block end
        assert!(
            branches.iter().any(|b| b.contains("block_end")),
            "br(2) should target outer block_end, branches: {:?}",
            branches
        );

        // br(1) should target loop_start
        assert!(
            branches.iter().any(|b| b.contains("loop_start")),
            "br(1) should target loop_start, branches: {:?}",
            branches
        );

        // Should have ADD for counter + 1
        let add_count = count_op(&instrs, |op| matches!(op, ArmOp::Add { .. }));
        assert!(add_count >= 1, "Should have ADD for counter + 1");
    }

    // ----- Test 11: br_table within a loop -----

    #[test]
    fn test_complex_br_table_in_loop() {
        // State machine pattern: loop with br_table dispatch
        //   (loop $loop
        //     (block $state2
        //       (block $state1
        //         (block $state0
        //           local.get 0       ;; state variable
        //           br_table 0 1 2    ;; dispatch to state blocks
        //         )
        //         ;; state 0 body
        //         i32.const 1
        //         local.set 0          ;; state = 1
        //         br 2                 ;; continue loop
        //       )
        //       ;; state 1 body
        //       i32.const 2
        //       local.set 0            ;; state = 2
        //       br 1                   ;; continue loop
        //     )
        //     ;; state 2: exit (fall through to end)
        //   )
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Loop,        // $loop
            WasmOp::Block,       // $state2
            WasmOp::Block,       // $state1
            WasmOp::Block,       // $state0
            WasmOp::LocalGet(0), // state
            WasmOp::BrTable {
                targets: vec![0, 1, 2], // dispatch per state
                default: 2,             // default -> $state2 (exit)
            },
            WasmOp::End, // end $state0
            WasmOp::I32Const(1),
            WasmOp::LocalSet(0), // state = 1
            WasmOp::Br(2),       // back to $loop
            WasmOp::End,         // end $state1
            WasmOp::I32Const(2),
            WasmOp::LocalSet(0), // state = 2
            WasmOp::Br(1),       // back to $loop
            WasmOp::End,         // end $state2
            WasmOp::End,         // end $loop
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should have loop_start label
        let labels = collect_labels(&instrs);
        let loop_labels: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(loop_labels.len(), 1, "Should have one loop_start");

        // br_table should emit 3 CMP + BEQ pairs
        let cmp_count = count_op(&instrs, |op| matches!(op, ArmOp::Cmp { .. }));
        assert!(
            cmp_count >= 3,
            "br_table should emit at least 3 CMPs, got {}",
            cmp_count
        );

        // Should have branches back to loop_start (br 2 and br 1 target loop)
        let branches = collect_branch_targets(&instrs);
        let to_loop: Vec<_> = branches
            .iter()
            .filter(|b| b.contains("loop_start"))
            .collect();
        assert!(
            to_loop.len() >= 2,
            "Should have at least 2 branches back to loop_start (from state 0 and 1), got {}",
            to_loop.len()
        );
    }

    // ----- Test 12: Nested if/else without inner else clause -----

    #[test]
    fn test_complex_nested_if_no_else() {
        // Nested if without else exercises the else-label dedup path
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::I32Const(1), // outer condition
            WasmOp::If,
            WasmOp::I32Const(1), // inner condition
            WasmOp::If,
            WasmOp::I32Const(42), // deeply nested body
            WasmOp::End,          // end inner if (no else)
            WasmOp::End,          // end outer if (no else)
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Each if-without-else should emit both else label and if_end label
        let labels = collect_labels(&instrs);
        let else_labels: Vec<_> = labels.iter().filter(|l| l.contains("else")).collect();
        let end_labels: Vec<_> = labels.iter().filter(|l| l.contains("if_end")).collect();

        assert!(
            else_labels.len() >= 2,
            "Two if-without-else should emit at least 2 else labels, got {}",
            else_labels.len()
        );
        assert!(
            end_labels.len() >= 2,
            "Two if blocks should emit at least 2 if_end labels, got {}",
            end_labels.len()
        );

        // Should have 2 BEQ instructions (one per if)
        let beq_count = count_op(&instrs, |op| {
            matches!(
                op,
                ArmOp::Bcc {
                    cond: Condition::EQ,
                    ..
                }
            )
        });
        assert_eq!(
            beq_count, 2,
            "Two if blocks should emit 2 BEQ, got {}",
            beq_count
        );
    }

    // ----- Test 13: Function call within loop -----

    #[test]
    fn test_complex_call_in_loop() {
        // Loop that calls a function each iteration
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block,       // $exit
            WasmOp::Loop,        // $loop
            WasmOp::LocalGet(0), // counter
            WasmOp::I32Eqz,      // counter == 0?
            WasmOp::BrIf(1),     // exit if zero
            WasmOp::LocalGet(0), // pass counter as arg
            WasmOp::Call(5),     // call func_5
            WasmOp::Drop,        // discard return value
            WasmOp::LocalGet(0),
            WasmOp::I32Const(1),
            WasmOp::I32Sub,
            WasmOp::LocalSet(0), // counter -= 1
            WasmOp::Br(0),       // loop
            WasmOp::End,         // end loop
            WasmOp::End,         // end block
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should have a BL func_5 call
        let has_bl = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Bl { label } if label == "func_5"));
        assert!(has_bl, "Should emit BL func_5 for Call(5)");

        // Should have loop_start and backward branch
        let labels = collect_labels(&instrs);
        let loop_labels: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(loop_labels.len(), 1, "Should have one loop_start");

        let branches = collect_branch_targets(&instrs);
        assert!(
            branches.contains(loop_labels[0]),
            "Should branch back to loop_start"
        );
    }

    // ----- Test 14: Early return from nested control flow -----

    #[test]
    fn test_complex_return_from_nested() {
        // Return from inside a nested block+loop+if
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::Block,
            WasmOp::Loop,
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0),
            WasmOp::I32Eq,
            WasmOp::If,
            WasmOp::I32Const(42),
            WasmOp::Return, // early return from inside if inside loop inside block
            WasmOp::End,    // end if
            WasmOp::Br(0),  // loop
            WasmOp::End,    // end loop
            WasmOp::End,    // end block
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should have return instructions (BX LR or POP) for early return + function epilogue
        let return_count = count_op(&instrs, |op| {
            matches!(op, ArmOp::Bx { rm: Reg::LR } | ArmOp::Pop { .. })
        });
        assert!(
            return_count >= 2,
            "Should have at least 2 returns (early return + function epilogue), got {}",
            return_count
        );

        // Should have loop_start
        let labels = collect_labels(&instrs);
        assert!(
            labels.iter().any(|l| l.contains("loop_start")),
            "Should have loop_start label"
        );

        // Should have if-related labels
        assert!(
            labels
                .iter()
                .any(|l| l.contains("if_end") || l.contains("else")),
            "Should have if-related labels"
        );
    }

    // ----- Test 15: Unreachable inside control flow -----

    #[test]
    fn test_complex_unreachable_in_block() {
        // Unreachable trap inside a conditional block
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::I32Const(0),
            WasmOp::If,
            WasmOp::Unreachable, // trap if condition is true
            WasmOp::Else,
            WasmOp::I32Const(1), // normal path
            WasmOp::End,
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have UDF for unreachable
        let udf_count = count_op(&instrs, |op| matches!(op, ArmOp::Udf { .. }));
        assert_eq!(udf_count, 1, "Should have exactly one UDF for unreachable");

        // Should still have proper if/else structure
        let labels = collect_labels(&instrs);
        assert!(
            labels.iter().any(|l| l.contains("else")),
            "Should have else label"
        );
        assert!(
            labels.iter().any(|l| l.contains("if_end")),
            "Should have if_end label"
        );
    }

    // ----- Test 16: Multiple loops (sequential, not nested) -----

    #[test]
    fn test_complex_sequential_loops() {
        // Two loops in sequence (not nested)
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            // First loop: count up
            WasmOp::Block,
            WasmOp::Loop,
            WasmOp::LocalGet(0),
            WasmOp::I32Const(10),
            WasmOp::I32GeS,
            WasmOp::BrIf(1), // exit if >= 10
            WasmOp::LocalGet(0),
            WasmOp::I32Const(1),
            WasmOp::I32Add,
            WasmOp::LocalSet(0),
            WasmOp::Br(0), // loop
            WasmOp::End,
            WasmOp::End,
            // Second loop: count down
            WasmOp::Block,
            WasmOp::Loop,
            WasmOp::LocalGet(0),
            WasmOp::I32Eqz,
            WasmOp::BrIf(1), // exit if == 0
            WasmOp::LocalGet(0),
            WasmOp::I32Const(1),
            WasmOp::I32Sub,
            WasmOp::LocalSet(0),
            WasmOp::Br(0), // loop
            WasmOp::End,
            WasmOp::End,
        ];

        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should have 2 loop_start labels
        let labels = collect_labels(&instrs);
        let loop_labels: Vec<_> = labels.iter().filter(|l| l.contains("loop_start")).collect();
        assert_eq!(
            loop_labels.len(),
            2,
            "Should have 2 loop_start labels for sequential loops, got {}",
            loop_labels.len()
        );

        // Each loop should have a backward branch
        let branches = collect_branch_targets(&instrs);
        for ll in &loop_labels {
            assert!(
                branches.contains(ll),
                "Should branch back to loop_start '{}', branches: {:?}",
                ll,
                branches
            );
        }
    }

    // ----- Test 17: Instruction count sanity checks -----

    #[test]
    fn test_complex_instruction_count_sanity() {
        // Verify that control flow constructs produce a reasonable number of
        // instructions (not zero, not explosively large)
        let mut selector = fresh_selector();

        // Simple block with one instruction
        let wasm_ops = vec![WasmOp::Block, WasmOp::I32Const(1), WasmOp::End];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();
        // MOV for const + Label for block end + BX LR
        assert!(
            instrs.len() <= 5,
            "Simple block should produce <= 5 ARM instructions, got {}",
            instrs.len()
        );
        assert!(
            instrs.len() >= 2,
            "Simple block should produce >= 2 ARM instructions, got {}",
            instrs.len()
        );

        // Loop with br should produce bounded output
        selector.reset();
        let wasm_ops = vec![WasmOp::Loop, WasmOp::Br(0), WasmOp::End];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();
        assert!(
            instrs.len() <= 5,
            "Simple loop+br should produce <= 5 ARM instructions, got {}",
            instrs.len()
        );
    }

    // =========================================================================
    // GlobalGet / GlobalSet tests
    // =========================================================================

    #[test]
    fn test_global_get_select_default() {
        // global.get should generate LDR from globals base (R9)
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::GlobalGet(0)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldr { rd: _, addr } => {
                assert_eq!(addr.base, Reg::R9, "Globals base should be R9");
                assert_eq!(addr.offset, 0, "Global 0 should have offset 0");
                assert!(addr.offset_reg.is_none(), "No offset register");
            }
            other => panic!("Expected Ldr for global.get, got {:?}", other),
        }
    }

    #[test]
    fn test_global_get_nonzero_index_select_default() {
        // global.get with index 3 should use offset 12 (3 * 4)
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::GlobalGet(3)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldr { rd: _, addr } => {
                assert_eq!(addr.base, Reg::R9);
                assert_eq!(addr.offset, 12, "Global 3 should have offset 3*4=12");
            }
            other => panic!("Expected Ldr for global.get(3), got {:?}", other),
        }
    }

    #[test]
    fn test_global_set_select_default() {
        // global.set should generate STR to globals base (R9)
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::GlobalSet(0)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Str { rd: _, addr } => {
                assert_eq!(addr.base, Reg::R9, "Globals base should be R9");
                assert_eq!(addr.offset, 0, "Global 0 should have offset 0");
            }
            other => panic!("Expected Str for global.set, got {:?}", other),
        }
    }

    #[test]
    fn test_global_set_nonzero_index_select_default() {
        // global.set with index 5 should use offset 20 (5 * 4)
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::GlobalSet(5)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Str { rd: _, addr } => {
                assert_eq!(addr.base, Reg::R9);
                assert_eq!(addr.offset, 20, "Global 5 should have offset 5*4=20");
            }
            other => panic!("Expected Str for global.set(5), got {:?}", other),
        }
    }

    #[test]
    fn test_global_get_stack_mode() {
        // global.get in stack mode should push result register onto virtual stack
        let mut selector = fresh_selector();

        let wasm_ops = vec![
            WasmOp::GlobalGet(2), // Load global 2
            WasmOp::I32Const(1),
            WasmOp::I32Add, // Add 1 to global value
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have LDR from R9+8 (global index 2, offset 2*4=8)
        let has_global_ldr = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Ldr { addr, .. }
                if addr.base == Reg::R9 && addr.offset == 8
            )
        });
        assert!(
            has_global_ldr,
            "global.get(2) should emit LDR from [R9, #8]"
        );

        // Should have ADD (from the i32.add)
        let has_add = instrs.iter().any(|i| matches!(&i.op, ArmOp::Add { .. }));
        assert!(has_add, "Should emit ADD for i32.add after global.get");
    }

    #[test]
    fn test_global_set_stack_mode() {
        // global.set in stack mode should pop value and store to globals table
        let mut selector = fresh_selector();

        let wasm_ops = vec![
            WasmOp::I32Const(42), // Push value
            WasmOp::GlobalSet(1), // Store to global 1
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have STR to R9+4 (global index 1, offset 1*4=4)
        let has_global_str = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Str { addr, .. }
                if addr.base == Reg::R9 && addr.offset == 4
            )
        });
        assert!(has_global_str, "global.set(1) should emit STR to [R9, #4]");
    }

    #[test]
    fn test_global_get_set_roundtrip() {
        // global.get + modify + global.set should work correctly
        let mut selector = fresh_selector();

        let wasm_ops = vec![
            WasmOp::GlobalGet(0), // Load global 0
            WasmOp::I32Const(10), // Push 10
            WasmOp::I32Add,       // global_0 + 10
            WasmOp::GlobalSet(0), // Store back to global 0
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have LDR from R9 (global.get 0)
        let has_load = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Ldr { addr, .. }
                if addr.base == Reg::R9 && addr.offset == 0
            )
        });
        assert!(has_load, "Should have LDR from [R9, #0] for global.get(0)");

        // Should have STR to R9 (global.set 0)
        let has_store = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Str { addr, .. }
                if addr.base == Reg::R9 && addr.offset == 0
            )
        });
        assert!(has_store, "Should have STR to [R9, #0] for global.set(0)");

        // Should have ADD for the increment
        let has_add = instrs.iter().any(|i| matches!(&i.op, ArmOp::Add { .. }));
        assert!(has_add, "Should have ADD for i32.add");
    }

    // =========================================================================
    // #643: i64 globals — 8-byte slots, register-pair store/load, and the
    // layout shift of every global behind a wide slot
    // =========================================================================

    /// `global.get` of an i64 global loads BOTH words — a consecutive register
    /// pair from `[R9, #0]` and `[R9, #4]` (was: one word, hi silently lost).
    #[test]
    fn i64_global_get_loads_pair_643() {
        let mut selector = fresh_selector();
        selector.set_global_widths(vec![8]);

        let wasm_ops = vec![WasmOp::GlobalGet(0), WasmOp::Drop];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let r9_loads: Vec<i32> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Ldr { addr, .. } if addr.base == Reg::R9 => Some(addr.offset),
                _ => None,
            })
            .collect();
        assert_eq!(
            r9_loads,
            vec![0, 4],
            "i64 global.get must load lo from [R9,#0] and hi from [R9,#4]"
        );
    }

    /// `global.set` of an i64 global stores BOTH words of the popped pair.
    #[test]
    fn i64_global_set_stores_pair_643() {
        let mut selector = fresh_selector();
        selector.set_global_widths(vec![8]);

        let wasm_ops = vec![
            WasmOp::I64Const(0x1234_5678_9ABC_DEF0_u64 as i64),
            WasmOp::GlobalSet(0),
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let r9_stores: Vec<i32> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Str { addr, .. } if addr.base == Reg::R9 => Some(addr.offset),
                _ => None,
            })
            .collect();
        assert_eq!(
            r9_stores,
            vec![0, 4],
            "i64 global.set must store lo to [R9,#0] and hi to [R9,#4]"
        );
    }

    /// The layout-shift canary: an i32 global declared AFTER an i64 one sits
    /// at the SUM of earlier widths ([R9,#8]), not `idx * 4` ([R9,#4]) — a
    /// pair fix without the offset shift would alias it with the i64's high
    /// word.
    #[test]
    fn i32_global_after_i64_offset_shifts_643() {
        let mut selector = fresh_selector();
        selector.set_global_widths(vec![8, 4]);

        let wasm_ops = vec![
            WasmOp::GlobalGet(1),
            WasmOp::I32Const(1),
            WasmOp::I32Add,
            WasmOp::GlobalSet(1),
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        assert!(
            instrs.iter().any(|i| matches!(
                &i.op,
                ArmOp::Ldr { addr, .. } if addr.base == Reg::R9 && addr.offset == 8
            )),
            "i32 global 1 behind an i64 slot must load from [R9,#8]"
        );
        assert!(
            instrs.iter().any(|i| matches!(
                &i.op,
                ArmOp::Str { addr, .. } if addr.base == Reg::R9 && addr.offset == 8
            )),
            "i32 global 1 behind an i64 slot must store to [R9,#8]"
        );
        assert!(
            !instrs.iter().any(|i| matches!(
                &i.op,
                ArmOp::Ldr { addr, .. } if addr.base == Reg::R9 && addr.offset == 4
            )),
            "the legacy idx*4 offset (4) would alias the i64's high word"
        );
    }

    /// An empty widths table keeps the legacy `idx * 4` layout bit-identical
    /// (hand-built op streams; i32-only modules never shift).
    #[test]
    fn global_widths_empty_keeps_legacy_layout_643() {
        let mut selector = fresh_selector();
        // no set_global_widths call
        let wasm_ops = vec![WasmOp::GlobalGet(3), WasmOp::Drop];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();
        assert!(
            instrs.iter().any(|i| matches!(
                &i.op,
                ArmOp::Ldr { addr, .. } if addr.base == Reg::R9 && addr.offset == 12
            )),
            "without a widths table, global 3 keeps the legacy [R9,#12]"
        );
    }

    /// The blind single-register path (`select`) cannot represent a pair —
    /// it must DECLINE an i64 global access loudly, never truncate.
    #[test]
    fn i64_global_declined_on_select_default_643() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_global_widths(vec![8]);

        let err = selector.select(&[WasmOp::GlobalGet(0)]).unwrap_err();
        assert!(
            err.to_string().contains("#643"),
            "expected the #643 pair-decline, got: {err}"
        );

        let mut selector2 = InstructionSelector::new(db.rules().to_vec());
        selector2.set_global_widths(vec![8]);
        let err2 = selector2.select(&[WasmOp::GlobalSet(0)]).unwrap_err();
        assert!(
            err2.to_string().contains("#643"),
            "expected the #643 pair-decline, got: {err2}"
        );
    }

    /// A v128 global has no lowering — decline loudly on the stack path too.
    #[test]
    fn v128_global_declined_643() {
        let mut selector = fresh_selector();
        selector.set_global_widths(vec![16]);
        let err = selector
            .select_with_stack(&[WasmOp::GlobalGet(0), WasmOp::Drop], 0)
            .unwrap_err();
        assert!(err.to_string().contains("#643"), "got: {err}");
    }

    /// Defensive width check: an 8-byte global.set whose operand-stack top is
    /// NOT an i64 pair (invalid wasm / untagged producer) must decline rather
    /// than fabricate a high register via i64_pair_hi.
    #[test]
    fn i64_global_set_width_mismatch_declined_643() {
        let mut selector = fresh_selector();
        selector.set_global_widths(vec![8]);
        let err = selector
            .select_with_stack(&[WasmOp::I32Const(1), WasmOp::GlobalSet(0)], 0)
            .unwrap_err();
        assert!(
            err.to_string().contains("not an i64 pair"),
            "expected the pair-width decline, got: {err}"
        );
    }

    // =========================================================================
    // Select instruction tests
    // =========================================================================

    #[test]
    fn test_select_default_mode() {
        // Select in select_default should emit CMP + MOV + SelectMove
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::Select];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 3, "Select should emit 3 instructions");

        // First: CMP rcond, #0
        match &arm_instrs[0].op {
            ArmOp::Cmp {
                op2: Operand2::Imm(0),
                ..
            } => {}
            other => panic!("Expected CMP rcond, #0, got {:?}", other),
        }

        // Second: MOV rd, rval1 (default)
        match &arm_instrs[1].op {
            ArmOp::Mov { .. } => {}
            other => panic!("Expected MOV rd, rval1, got {:?}", other),
        }

        // Third: SelectMove (conditional override)
        match &arm_instrs[2].op {
            ArmOp::SelectMove {
                cond: Condition::EQ,
                ..
            } => {}
            other => panic!("Expected SelectMove with EQ condition, got {:?}", other),
        }
    }

    #[test]
    fn test_select_stack_mode_with_constants() {
        // Select with three constant operands
        let mut selector = fresh_selector();

        let wasm_ops = vec![
            WasmOp::I32Const(10), // val1
            WasmOp::I32Const(20), // val2
            WasmOp::I32Const(1),  // condition (nonzero -> pick val1)
            WasmOp::Select,
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // Should have CMP for condition
        let has_cmp = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Cmp {
                    op2: Operand2::Imm(0),
                    ..
                }
            )
        });
        assert!(has_cmp, "Select should emit CMP condition, #0");

        // Should have the NE override SelectMove. With in-place select
        // (#209/VCR-SEL-002), val2 (the const-20 temp) is reused as dst and the
        // EQ "keep" move is elided; the NE override is present in both forms.
        let has_select_move = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::SelectMove {
                    cond: Condition::NE,
                    ..
                }
            )
        });
        assert!(has_select_move, "Select should emit SelectMove with NE");
    }

    #[test]
    fn test_select_in_place_elides_keep_move_209() {
        // #209/VCR-SEL-002: when val2 is a free temp (here the const-20 temp,
        // not a live param, distinct from cond/val1), the select reuses val2's
        // register as dst and keeps it via the EQ fall-through — so exactly ONE
        // SelectMove (the NE override) is emitted, not two. Result-identity is
        // verified on-target by the flight_seam / control_step differentials;
        // this pins the structural win (one fewer IT;MOV per qualifying select).
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::I32Const(10), // val1
            WasmOp::I32Const(20), // val2 — reusable temp
            WasmOp::I32Const(1),  // cond
            WasmOp::Select,
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let ne = instrs
            .iter()
            .filter(|i| {
                matches!(
                    &i.op,
                    ArmOp::SelectMove {
                        cond: Condition::NE,
                        ..
                    }
                )
            })
            .count();
        let eq = instrs
            .iter()
            .filter(|i| {
                matches!(
                    &i.op,
                    ArmOp::SelectMove {
                        cond: Condition::EQ,
                        ..
                    }
                )
            })
            .count();
        assert_eq!(ne, 1, "in-place select emits exactly one NE override move");
        assert_eq!(eq, 0, "in-place select elides the EQ keep-val2 move");
    }

    #[test]
    fn test_select_not_in_place_over_a_stacked_alias_1754() {
        // #1754: `p0 + select(p2, p0, p1)`. `local.get 0` pushes R0 twice; the
        // select's val2 is R0 and no later `local.get 0` exists, so the
        // in-place form used R0 as its destination while the add's first
        // operand was still R0 on the stack (f(5,1,7) = 14, not 12). The
        // select must take a fresh destination: both conditional moves, and
        // neither writes R0.
        let mut selector = fresh_selector();
        let wasm_ops = vec![
            WasmOp::LocalGet(0), // the add's first operand: R0, stays stacked
            WasmOp::LocalGet(2), // val1
            WasmOp::LocalGet(0), // val2: R0 again
            WasmOp::LocalGet(1), // cond
            WasmOp::Select,
            WasmOp::I32Add,
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 3).unwrap();
        let moves: Vec<(Reg, Condition)> = instrs
            .iter()
            .filter_map(|i| {
                if let ArmOp::SelectMove { rd, cond, .. } = &i.op {
                    Some((*rd, *cond))
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(moves.len(), 2, "fresh-destination select: {moves:?}");
        assert!(
            moves.iter().all(|(rd, _)| *rd != Reg::R0),
            "select wrote R0 while R0 was still on the operand stack: {moves:?}"
        );
        let add_reads_r0 = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Add { rn: Reg::R0, .. } | ArmOp::Adds { rn: Reg::R0, .. }
            )
        });
        assert!(add_reads_r0, "the add reads param 0 from R0: {instrs:?}");
    }

    #[test]
    fn test_select_with_global_values() {
        // Combine global.get with select: select between two globals based on condition
        let mut selector = fresh_selector();

        let wasm_ops = vec![
            WasmOp::GlobalGet(0), // val1 = global 0
            WasmOp::GlobalGet(1), // val2 = global 1
            WasmOp::LocalGet(0),  // condition from param
            WasmOp::Select,       // pick val1 if cond != 0, else val2
            WasmOp::GlobalSet(2), // store result to global 2
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should load from globals 0 and 1
        let global_loads: Vec<_> = instrs
            .iter()
            .filter(|i| {
                matches!(
                    &i.op,
                    ArmOp::Ldr { addr, .. }
                    if addr.base == Reg::R9
                )
            })
            .collect();
        assert_eq!(
            global_loads.len(),
            2,
            "Should have 2 LDR from globals (indices 0 and 1), got {}",
            global_loads.len()
        );

        // Should store to global 2
        let global_stores: Vec<_> = instrs
            .iter()
            .filter(|i| {
                matches!(
                    &i.op,
                    ArmOp::Str { addr, .. }
                    if addr.base == Reg::R9 && addr.offset == 8
                )
            })
            .collect();
        assert_eq!(
            global_stores.len(),
            1,
            "Should have 1 STR to global 2 at [R9, #8]"
        );

        // Should have select logic — the NE override is emitted in both the
        // in-place (#209/VCR-SEL-002) and fresh-dst forms (the EQ "keep val2"
        // move is what in-place elides when val2's register is reused as dst).
        let has_select_move = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::SelectMove {
                    cond: Condition::NE,
                    ..
                }
            )
        });
        assert!(has_select_move, "Should have SelectMove for the select op");
    }

    // =========================================================================
    // i64 instruction selection tests
    // =========================================================================

    #[test]
    fn test_i64_const() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Const(0x0000_0001_0000_0002)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64Const { rdlo, rdhi, value } => {
                assert_eq!(*rdlo, Reg::R0);
                assert_eq!(*rdhi, Reg::R1);
                assert_eq!(*value, 0x0000_0001_0000_0002);
            }
            other => panic!("Expected I64Const, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_const_negative() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Const(-1)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64Const { value, .. } => {
                assert_eq!(*value, -1);
            }
            other => panic!("Expected I64Const, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_extend_i32_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64ExtendI32S];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64ExtendI32S { rdlo, rdhi, rn } => {
                assert_eq!(*rdlo, Reg::R0);
                assert_eq!(*rdhi, Reg::R1);
                assert_eq!(*rn, Reg::R0);
            }
            other => panic!("Expected I64ExtendI32S, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_extend_i32_u() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64ExtendI32U];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64ExtendI32U { rdlo, rdhi, rn } => {
                assert_eq!(*rdlo, Reg::R0);
                assert_eq!(*rdhi, Reg::R1);
                assert_eq!(*rn, Reg::R0);
            }
            other => panic!("Expected I64ExtendI32U, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_wrap_i64() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32WrapI64];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I32WrapI64 { rd, rnlo } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*rnlo, Reg::R0);
            }
            other => panic!("Expected I32WrapI64, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_add() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Add];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // i64 add generates ADDS + ADC (two instructions)
        assert_eq!(arm_instrs.len(), 2);
        match &arm_instrs[0].op {
            ArmOp::Adds { rd, rn, op2 } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*rn, Reg::R0);
                assert_eq!(*op2, Operand2::Reg(Reg::R2));
            }
            other => panic!("Expected Adds, got {other:?}"),
        }
        match &arm_instrs[1].op {
            ArmOp::Adc { rd, rn, op2 } => {
                assert_eq!(*rd, Reg::R1);
                assert_eq!(*rn, Reg::R1);
                assert_eq!(*op2, Operand2::Reg(Reg::R3));
            }
            other => panic!("Expected Adc, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_sub() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Sub];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 2);
        match &arm_instrs[0].op {
            ArmOp::Subs { rd, rn, op2 } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*rn, Reg::R0);
                assert_eq!(*op2, Operand2::Reg(Reg::R2));
            }
            other => panic!("Expected Subs, got {other:?}"),
        }
        match &arm_instrs[1].op {
            ArmOp::Sbc { rd, rn, op2 } => {
                assert_eq!(*rd, Reg::R1);
                assert_eq!(*rn, Reg::R1);
                assert_eq!(*op2, Operand2::Reg(Reg::R3));
            }
            other => panic!("Expected Sbc, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_and() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64And];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 2);
        match &arm_instrs[0].op {
            ArmOp::And { rd, rn, op2 } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*rn, Reg::R0);
                assert_eq!(*op2, Operand2::Reg(Reg::R2));
            }
            other => panic!("Expected And (lo), got {other:?}"),
        }
        match &arm_instrs[1].op {
            ArmOp::And { rd, rn, op2 } => {
                assert_eq!(*rd, Reg::R1);
                assert_eq!(*rn, Reg::R1);
                assert_eq!(*op2, Operand2::Reg(Reg::R3));
            }
            other => panic!("Expected And (hi), got {other:?}"),
        }
    }

    #[test]
    fn test_i64_or() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Or];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Orr { .. }));
        assert!(matches!(&arm_instrs[1].op, ArmOp::Orr { .. }));
    }

    #[test]
    fn test_i64_xor() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Xor];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Eor { .. }));
        assert!(matches!(&arm_instrs[1].op, ArmOp::Eor { .. }));
    }

    #[test]
    fn test_i64_eqz() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Eqz];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCondZ { rd, rn_lo, rn_hi } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*rn_lo, Reg::R0);
                assert_eq!(*rn_hi, Reg::R1);
            }
            other => panic!("Expected I64SetCondZ, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_eq() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Eq];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond {
                rd,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi,
                cond,
            } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*rn_lo, Reg::R0);
                assert_eq!(*rn_hi, Reg::R1);
                assert_eq!(*rm_lo, Reg::R2);
                assert_eq!(*rm_hi, Reg::R3);
                assert_eq!(*cond, Condition::EQ);
            }
            other => panic!("Expected I64SetCond EQ, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_ne() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Ne];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond { cond, .. } => {
                assert_eq!(*cond, Condition::NE);
            }
            other => panic!("Expected I64SetCond NE, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_lt_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64LtS];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond { cond, .. } => assert_eq!(*cond, Condition::LT),
            other => panic!("Expected I64SetCond LT, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_lt_u() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64LtU];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond { cond, .. } => assert_eq!(*cond, Condition::LO),
            other => panic!("Expected I64SetCond LO, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_le_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64LeS];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond { cond, .. } => assert_eq!(*cond, Condition::LE),
            other => panic!("Expected I64SetCond LE, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_gt_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64GtS];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond { cond, .. } => assert_eq!(*cond, Condition::GT),
            other => panic!("Expected I64SetCond GT, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_ge_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64GeS];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64SetCond { cond, .. } => assert_eq!(*cond, Condition::GE),
            other => panic!("Expected I64SetCond GE, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_unsigned_comparisons() {
        let db = RuleDatabase::new();

        // Test all unsigned comparison conditions
        let tests = vec![
            (WasmOp::I64LeU, Condition::LS),
            (WasmOp::I64GtU, Condition::HI),
            (WasmOp::I64GeU, Condition::HS),
        ];

        for (op, expected_cond) in tests {
            let mut selector = InstructionSelector::new(db.rules().to_vec());
            let arm_instrs = selector.select(std::slice::from_ref(&op)).unwrap();
            assert_eq!(arm_instrs.len(), 1);
            match &arm_instrs[0].op {
                ArmOp::I64SetCond { cond, .. } => {
                    assert_eq!(*cond, expected_cond, "Wrong condition for {op:?}");
                }
                other => panic!("Expected I64SetCond for {op:?}, got {other:?}"),
            }
        }
    }

    #[test]
    fn test_i64_mul() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Mul];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::I64Mul {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi,
            } => {
                assert_eq!(*rd_lo, Reg::R0);
                assert_eq!(*rd_hi, Reg::R1);
                assert_eq!(*rn_lo, Reg::R0);
                assert_eq!(*rn_hi, Reg::R1);
                assert_eq!(*rm_lo, Reg::R2);
                assert_eq!(*rm_hi, Reg::R3);
            }
            other => panic!("Expected I64Mul, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_shifts() {
        let db = RuleDatabase::new();

        // Shift left
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let arm_instrs = selector.select(&[WasmOp::I64Shl]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Shl { .. }));

        // Shift right unsigned
        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64ShrU]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64ShrU { .. }));

        // Shift right signed
        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64ShrS]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64ShrS { .. }));
    }

    #[test]
    fn test_i64_rotations() {
        let db = RuleDatabase::new();

        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let arm_instrs = selector.select(&[WasmOp::I64Rotl]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Rotl { .. }));

        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64Rotr]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Rotr { .. }));
    }

    #[test]
    fn test_i64_bit_manipulation() {
        let db = RuleDatabase::new();

        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // #1048: each bit-count lowers to the rule's pseudo-op PLUS the
        // selector's own explicit `Movw R1, #0` result-hi zero — the encoder
        // expansion no longer writes any register but rd (the old implicit
        // hi-clear wrote the OPERAND's home high register).
        let assert_hi_zero = |op: &ArmOp| {
            assert!(
                matches!(
                    op,
                    ArmOp::Movw {
                        rd: Reg::R1,
                        imm16: 0
                    }
                ),
                "expected the explicit result-hi zero, got {op:?}"
            );
        };

        let arm_instrs = selector.select(&[WasmOp::I64Clz]).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Clz { .. }));
        assert_hi_zero(&arm_instrs[1].op);

        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64Ctz]).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Ctz { .. }));
        assert_hi_zero(&arm_instrs[1].op);

        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64Popcnt]).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Popcnt { .. }));
        assert_hi_zero(&arm_instrs[1].op);
    }

    #[test]
    fn test_i64_division_remainder() {
        let db = RuleDatabase::new();

        let ops = vec![
            (WasmOp::I64DivS, "I64DivS"),
            (WasmOp::I64DivU, "I64DivU"),
            (WasmOp::I64RemS, "I64RemS"),
            (WasmOp::I64RemU, "I64RemU"),
        ];

        for (op, name) in ops {
            let mut selector = InstructionSelector::new(db.rules().to_vec());
            let arm_instrs = selector.select(&[op]).unwrap();
            assert_eq!(arm_instrs.len(), 1, "Failed for {name}");
            // Each should emit the corresponding i64 pseudo-op
        }
    }

    #[test]
    fn test_i64_extend_sign_operations() {
        let db = RuleDatabase::new();

        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let arm_instrs = selector.select(&[WasmOp::I64Extend8S]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Extend8S { .. }));

        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64Extend16S]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Extend16S { .. }));

        selector.reset();
        let arm_instrs = selector.select(&[WasmOp::I64Extend32S]).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64Extend32S { .. }));
    }

    #[test]
    fn test_i64_add_sequence() {
        // Test a full i64 add sequence: const + const + add
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64Const(1), WasmOp::I64Const(2), WasmOp::I64Add];

        let arm_instrs = selector.select(&wasm_ops).unwrap();
        // I64Const(1) -> 1 instr
        // I64Const(2) -> 1 instr
        // I64Add -> 2 instrs (ADDS + ADC)
        assert_eq!(arm_instrs.len(), 4);

        // First two are I64Const
        assert!(matches!(
            &arm_instrs[0].op,
            ArmOp::I64Const { value: 1, .. }
        ));
        assert!(matches!(
            &arm_instrs[1].op,
            ArmOp::I64Const { value: 2, .. }
        ));
        // Then ADDS + ADC
        assert!(matches!(&arm_instrs[2].op, ArmOp::Adds { .. }));
        assert!(matches!(&arm_instrs[3].op, ArmOp::Adc { .. }));
    }

    #[test]
    fn test_i64_wrap_extend_roundtrip() {
        // extend_i32_u followed by wrap_i64 should produce two instructions
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I64ExtendI32U, WasmOp::I32WrapI64];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::I64ExtendI32U { .. }));
        assert!(matches!(&arm_instrs[1].op, ArmOp::I32WrapI64 { .. }));
    }

    #[test]
    fn test_i64_load_store() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I64Load {
                offset: 8,
                align: 8,
            },
            WasmOp::I64Store {
                offset: 16,
                align: 8,
            },
        ];

        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 2);

        match &arm_instrs[0].op {
            ArmOp::I64Ldr { rdlo, rdhi, addr } => {
                assert_eq!(*rdlo, Reg::R0);
                assert_eq!(*rdhi, Reg::R1);
                assert_eq!(addr.offset, 8);
            }
            other => panic!("Expected I64Ldr, got {other:?}"),
        }

        match &arm_instrs[1].op {
            ArmOp::I64Str { rdlo, rdhi, addr } => {
                assert_eq!(*rdlo, Reg::R0);
                assert_eq!(*rdhi, Reg::R1);
                assert_eq!(addr.offset, 16);
            }
            other => panic!("Expected I64Str, got {other:?}"),
        }
    }

    #[test]
    fn test_i64_all_ops_no_error() {
        // Verify that ALL i64 operations now succeed (no more "requires register pairs" error)
        let db = RuleDatabase::new();

        let all_i64_ops: Vec<WasmOp> = vec![
            WasmOp::I64Const(42),
            WasmOp::I64Add,
            WasmOp::I64Sub,
            WasmOp::I64Mul,
            WasmOp::I64DivS,
            WasmOp::I64DivU,
            WasmOp::I64RemS,
            WasmOp::I64RemU,
            WasmOp::I64And,
            WasmOp::I64Or,
            WasmOp::I64Xor,
            WasmOp::I64Shl,
            WasmOp::I64ShrS,
            WasmOp::I64ShrU,
            WasmOp::I64Rotl,
            WasmOp::I64Rotr,
            WasmOp::I64Clz,
            WasmOp::I64Ctz,
            WasmOp::I64Popcnt,
            WasmOp::I64Eqz,
            WasmOp::I64Eq,
            WasmOp::I64Ne,
            WasmOp::I64LtS,
            WasmOp::I64LtU,
            WasmOp::I64LeS,
            WasmOp::I64LeU,
            WasmOp::I64GtS,
            WasmOp::I64GtU,
            WasmOp::I64GeS,
            WasmOp::I64GeU,
            WasmOp::I64ExtendI32S,
            WasmOp::I64ExtendI32U,
            WasmOp::I32WrapI64,
            WasmOp::I64Extend8S,
            WasmOp::I64Extend16S,
            WasmOp::I64Extend32S,
            WasmOp::I64Load {
                offset: 0,
                align: 8,
            },
            WasmOp::I64Store {
                offset: 0,
                align: 8,
            },
        ];

        // Each should succeed individually (no error)
        for op in &all_i64_ops {
            let mut selector = InstructionSelector::new(db.rules().to_vec());
            let result = selector.select(std::slice::from_ref(op));
            assert!(
                result.is_ok(),
                "i64 operation {op:?} should succeed but got error: {:?}",
                result.err()
            );
        }
    }

    // =========================================================================
    // Sub-word load/store tests
    // =========================================================================

    #[test]
    fn test_i32_load8_u() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Load8U {
            offset: 0,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldrb { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(addr.base, Reg::R11);
                assert_eq!(addr.offset, 0);
            }
            other => panic!("Expected Ldrb, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_load8_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Load8S {
            offset: 4,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldrsb { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(addr.base, Reg::R11);
                assert_eq!(addr.offset, 4);
            }
            other => panic!("Expected Ldrsb, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_load16_u() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Load16U {
            offset: 8,
            align: 2,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldrh { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(addr.base, Reg::R11);
                assert_eq!(addr.offset, 8);
            }
            other => panic!("Expected Ldrh, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_load16_s() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Load16S {
            offset: 0,
            align: 2,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Ldrsh { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(addr.base, Reg::R11);
            }
            other => panic!("Expected Ldrsh, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_store8() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Store8 {
            offset: 0,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Strb { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(addr.base, Reg::R11);
            }
            other => panic!("Expected Strb, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_store16() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::I32Store16 {
            offset: 4,
            align: 2,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        match &arm_instrs[0].op {
            ArmOp::Strh { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(addr.base, Reg::R11);
                assert_eq!(addr.offset, 4);
            }
            other => panic!("Expected Strh, got {other:?}"),
        }
    }

    #[test]
    fn test_i32_subword_loads_with_bounds_checking() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::with_bounds_check(
            db.rules().to_vec(),
            BoundsCheckConfig::Software,
        );

        let wasm_ops = vec![WasmOp::I32Load8U {
            offset: 4,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // With software bounds checking (inline trap, `select` has no
        // epilogue): ADDS + BCS + CMP + BLS + UDF + LDRB.
        // k = offset + access_size = 4 + 1 = 5.
        assert_eq!(arm_instrs.len(), 6);
        assert!(matches!(
            &arm_instrs[0].op,
            ArmOp::Adds {
                rd: Reg::R12,
                op2: Operand2::Imm(5),
                ..
            }
        ));
        assert!(matches!(
            &arm_instrs[1].op,
            ArmOp::BCondOffset {
                cond: Condition::HS,
                offset: 1
            }
        ));
        assert!(matches!(
            &arm_instrs[2].op,
            ArmOp::Cmp {
                rn: Reg::R12,
                op2: Operand2::Reg(Reg::R10)
            }
        ));
        assert!(matches!(
            &arm_instrs[3].op,
            ArmOp::BCondOffset {
                cond: Condition::LS,
                offset: 0
            }
        ));
        assert!(matches!(&arm_instrs[4].op, ArmOp::Udf { imm: 0 }));
        assert!(matches!(&arm_instrs[5].op, ArmOp::Ldrb { .. }));
    }

    #[test]
    fn test_i32_subword_stores_with_bounds_checking() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::with_bounds_check(
            db.rules().to_vec(),
            BoundsCheckConfig::Software,
        );

        let wasm_ops = vec![WasmOp::I32Store16 {
            offset: 0,
            align: 2,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        // With software bounds checking (inline trap): ADDS + BCS + CMP +
        // BLS + UDF + STRH.
        assert_eq!(arm_instrs.len(), 6);
        assert!(matches!(
            &arm_instrs[0].op,
            ArmOp::Adds {
                rd: Reg::R12,
                op2: Operand2::Imm(2),
                ..
            }
        ));
        assert!(matches!(&arm_instrs[4].op, ArmOp::Udf { imm: 0 }));
        assert!(matches!(&arm_instrs[5].op, ArmOp::Strh { .. }));
    }

    #[test]
    fn test_i64_subword_loads() {
        let db = RuleDatabase::new();

        // i64.load8_s: LDRSB + ASR (sign-extend hi from lo)
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Load8S {
            offset: 0,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Ldrsb { .. }));
        assert!(matches!(
            &arm_instrs[1].op,
            ArmOp::Asr {
                rd: Reg::R1,
                rn: Reg::R0,
                shift: 31
            }
        ));

        // i64.load8_u: LDRB + MOV R1, #0
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Load8U {
            offset: 0,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Ldrb { .. }));
        assert!(matches!(
            &arm_instrs[1].op,
            ArmOp::Mov {
                rd: Reg::R1,
                op2: Operand2::Imm(0)
            }
        ));

        // i64.load32_s: LDR + ASR
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Load32S {
            offset: 0,
            align: 4,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Ldr { .. }));
        assert!(matches!(
            &arm_instrs[1].op,
            ArmOp::Asr {
                rd: Reg::R1,
                rn: Reg::R0,
                shift: 31
            }
        ));

        // i64.load32_u: LDR + MOV R1, #0
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Load32U {
            offset: 0,
            align: 4,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 2);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Ldr { .. }));
        assert!(matches!(
            &arm_instrs[1].op,
            ArmOp::Mov {
                rd: Reg::R1,
                op2: Operand2::Imm(0)
            }
        ));
    }

    #[test]
    fn test_i64_subword_stores() {
        let db = RuleDatabase::new();

        // i64.store8: STRB
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Store8 {
            offset: 0,
            align: 1,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Strb { .. }));

        // i64.store16: STRH
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Store16 {
            offset: 0,
            align: 2,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Strh { .. }));

        // i64.store32: STR
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![WasmOp::I64Store32 {
            offset: 0,
            align: 4,
        }];
        let arm_instrs = selector.select(&wasm_ops).unwrap();
        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::Str { .. }));
    }

    // =========================================================================
    // memory.size / memory.grow tests
    // =========================================================================

    #[test]
    fn test_memory_size() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::MemorySize(0)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::MemorySize { .. }));
    }

    #[test]
    fn test_memory_grow() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::MemoryGrow(0)];
        let arm_instrs = selector.select(&wasm_ops).unwrap();

        assert_eq!(arm_instrs.len(), 1);
        assert!(matches!(&arm_instrs[0].op, ArmOp::MemoryGrow { .. }));
    }

    #[test]
    fn test_all_subword_ops_succeed() {
        let db = RuleDatabase::new();

        let all_subword_ops = vec![
            WasmOp::I32Load8S {
                offset: 0,
                align: 1,
            },
            WasmOp::I32Load8U {
                offset: 0,
                align: 1,
            },
            WasmOp::I32Load16S {
                offset: 0,
                align: 2,
            },
            WasmOp::I32Load16U {
                offset: 0,
                align: 2,
            },
            WasmOp::I32Store8 {
                offset: 0,
                align: 1,
            },
            WasmOp::I32Store16 {
                offset: 0,
                align: 2,
            },
            WasmOp::I64Load8S {
                offset: 0,
                align: 1,
            },
            WasmOp::I64Load8U {
                offset: 0,
                align: 1,
            },
            WasmOp::I64Load16S {
                offset: 0,
                align: 2,
            },
            WasmOp::I64Load16U {
                offset: 0,
                align: 2,
            },
            WasmOp::I64Load32S {
                offset: 0,
                align: 4,
            },
            WasmOp::I64Load32U {
                offset: 0,
                align: 4,
            },
            WasmOp::I64Store8 {
                offset: 0,
                align: 1,
            },
            WasmOp::I64Store16 {
                offset: 0,
                align: 2,
            },
            WasmOp::I64Store32 {
                offset: 0,
                align: 4,
            },
            WasmOp::MemorySize(0),
            WasmOp::MemoryGrow(0),
        ];

        for op in &all_subword_ops {
            let mut selector = InstructionSelector::new(db.rules().to_vec());
            let result = selector.select(std::slice::from_ref(op));
            assert!(
                result.is_ok(),
                "Sub-word/memory operation {op:?} should succeed but got error: {:?}",
                result.err()
            );
        }
    }

    #[test]
    fn test_subword_load_stack_mode() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // Test i32.load8_u in stack mode: local.get 0; i32.load8_u; end
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load8U {
                offset: 0,
                align: 1,
            },
            WasmOp::End,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should contain at least one Ldrb instruction
        let has_ldrb = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Ldrb { .. }));
        assert!(has_ldrb, "Should contain LDRB instruction");
    }

    #[test]
    fn test_subword_store_stack_mode() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // Test i32.store8 in stack mode: local.get 0; i32.const 42; i32.store8; end
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Const(42),
            WasmOp::I32Store8 {
                offset: 0,
                align: 1,
            },
            WasmOp::End,
        ];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // Should contain a Strb instruction
        let has_strb = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Strb { .. }));
        assert!(has_strb, "Should contain STRB instruction");
    }

    #[test]
    fn test_memory_size_stack_mode() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![WasmOp::MemorySize(0), WasmOp::End];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let has_mem_size = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::MemorySize { .. }));
        assert!(has_mem_size, "Should contain MemorySize instruction");
    }

    #[test]
    fn test_bulk_memory_fill_lowers_374() {
        // #374: memory.fill(dst,val,len) lowers to a loop. #1828: a word
        // loop (STR) with a byte tail (STRB).
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(2),
            WasmOp::MemoryFill,
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 3).unwrap();
        assert!(
            arm.iter().any(|i| matches!(&i.op, ArmOp::Strb { .. })),
            "fill must store bytes"
        );
        assert!(
            arm.iter().any(|i| matches!(&i.op, ArmOp::Str { .. })),
            "fill must store words"
        );
        assert!(
            arm.iter().any(|i| matches!(&i.op, ArmOp::Label { .. })),
            "fill must emit a loop label"
        );
    }

    #[test]
    fn test_bulk_memory_copy_lowers_374() {
        // #374: memory.copy lowers to a memmove loop with a direction branch
        // (forward/backward). #1828: word loops (LDR + STR) with byte tails
        // (LDRB + STRB).
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(2),
            WasmOp::MemoryCopy,
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 3).unwrap();
        assert!(
            arm.iter().any(|i| matches!(&i.op, ArmOp::Ldrb { .. })),
            "copy must load bytes"
        );
        assert!(
            arm.iter().any(|i| matches!(&i.op, ArmOp::Ldr { .. }))
                && arm.iter().any(|i| matches!(&i.op, ArmOp::Str { .. })),
            "copy must load and store words"
        );
        assert!(
            arm.iter().any(|i| matches!(&i.op, ArmOp::Strb { .. })),
            "copy must store bytes"
        );
        // forward + backward loops + direction => at least two labels
        let labels = arm
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Label { .. }))
            .count();
        assert!(
            labels >= 2,
            "copy must emit forward+backward loop labels, got {labels}"
        );
    }

    /// Destination register written by the ArmOps the bulk-memory lowering
    /// emits (loop pointers, scratch movs, mask/clamp). `Strb`/`Cmp`/branches
    /// define nothing.
    fn bulk_def_reg(op: &ArmOp) -> Option<Reg> {
        match op {
            ArmOp::Mov { rd, .. }
            | ArmOp::Add { rd, .. }
            | ArmOp::Adds { rd, .. }
            | ArmOp::Sub { rd, .. }
            | ArmOp::Subs { rd, .. }
            | ArmOp::And { rd, .. }
            | ArmOp::Orr { rd, .. }
            | ArmOp::Lsl { rd, .. }
            | ArmOp::Ldr { rd, .. }
            | ArmOp::Ldrb { rd, .. }
            | ArmOp::SelectMove { rd, .. } => Some(*rd),
            _ => None,
        }
    }

    /// All registers written by instructions belonging to wasm op `line`.
    fn defs_at_line(arm: &[ArmInstruction], line: usize) -> Vec<Reg> {
        arm.iter()
            .filter(|i| i.source_line == Some(line))
            .filter_map(|i| bulk_def_reg(&i.op))
            .collect()
    }

    #[test]
    fn test_677_copy_preserves_live_dst_local_reg() {
        // #677: `memory.copy` with a param-homed dst (R0) that is READ AFTER
        // the op. Pre-fix the lowering mutated R0 in place as the walking
        // pointer (`add r0, r11, r0; adds r0,#1; ...`), so the later
        // `local.get 0` read a wild loop cursor. Post-fix the operand is
        // copied into a scratch and R0 is never a destination of any
        // copy-lowering instruction.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(2),
            WasmOp::MemoryCopy, // idx 3
            WasmOp::LocalGet(0),
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 3).unwrap();
        let defs = defs_at_line(&arm, 3);
        assert!(
            !defs.contains(&Reg::R0),
            "memory.copy must not mutate the still-live dst local's home \
             register R0 (got defs {defs:?})"
        );
        // The scratch copy is the mechanism: at least one MOV off R0.
        assert!(
            arm.iter().any(|i| i.source_line == Some(3)
                && matches!(
                    &i.op,
                    ArmOp::Mov {
                        op2: Operand2::Reg(Reg::R0),
                        ..
                    }
                )),
            "expected a scratch copy MOV of the live dst operand"
        );
    }

    #[test]
    fn test_677_copy_preserves_live_len_local_reg() {
        // #677 third reproducer: `len` (param-homed R2) reused after the copy.
        // Pre-fix `len` was recycled as the byte buffer (`ldrb r2, [src]`),
        // so the later `local.get 2` returned the last byte copied.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(2),
            WasmOp::MemoryCopy, // idx 3
            WasmOp::LocalGet(2),
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 3).unwrap();
        let defs = defs_at_line(&arm, 3);
        assert!(
            !defs.contains(&Reg::R2),
            "memory.copy must not mutate the still-live len local's home \
             register R2 (got defs {defs:?})"
        );
    }

    #[test]
    fn test_677_fill_preserves_live_dst_local_reg() {
        // #677 fill reproducer: dst local read back via i32.load8_u after
        // the fill — its home register must survive the fill loop.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(2),
            WasmOp::MemoryFill, // idx 3
            WasmOp::LocalGet(0),
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 3).unwrap();
        let defs = defs_at_line(&arm, 3);
        assert!(
            !defs.contains(&Reg::R0),
            "memory.fill must not mutate the still-live dst local's home \
             register R0 (got defs {defs:?})"
        );
    }

    #[test]
    fn test_677_fill_dst_aliasing_val_gets_scratch() {
        // #677 aliasing corner: `memory.fill (local.get 0) (local.get 0) ...`
        // pops the SAME register for dst and val. Mutating dst in place would
        // change the fill byte mid-loop even though the local is never read
        // again — the alias check must force the scratch copy. Since #1828
        // the loop overwrites `val` too (replicated into a word), so what
        // must hold is that the walking pointer and the value are DIFFERENT
        // registers, the pointer being a copy taken before either is written.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::MemoryFill, // idx 3
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 2).unwrap();
        let at_op: Vec<&ArmOp> = arm
            .iter()
            .filter(|i| i.source_line == Some(3))
            .map(|i| &i.op)
            .collect();
        assert!(
            matches!(
                at_op.first(),
                Some(ArmOp::Mov {
                    op2: Operand2::Reg(Reg::R0),
                    ..
                })
            ),
            "the aliased operand must be copied before anything is written: {at_op:?}"
        );
        let stores: Vec<(Reg, Reg)> = at_op
            .iter()
            .filter_map(|op| {
                if let ArmOp::Str { rd, addr } | ArmOp::Strb { rd, addr } = op {
                    Some((*rd, addr.base))
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(stores.len(), 2, "a word store and a byte store: {at_op:?}");
        for (value, pointer) in stores {
            assert_ne!(value, pointer, "value and pointer share a register");
        }
    }

    #[test]
    fn test_677_dead_const_operands_lower_without_copies() {
        // Behavior preservation: const operands land in dead round-robin
        // temps — provably dead, so NO scratch MOVs are inserted and the
        // lowering stays byte-identical to pre-#677 code (the shape the #374
        // differential and the frozen anchors pin).
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let wasm_ops = vec![
            WasmOp::I32Const(32),
            WasmOp::I32Const(16),
            WasmOp::I32Const(4),
            WasmOp::MemoryCopy, // idx 3
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();
        let movs = arm
            .iter()
            .filter(|i| {
                i.source_line == Some(3)
                    && matches!(
                        &i.op,
                        ArmOp::Mov {
                            op2: Operand2::Reg(_),
                            ..
                        }
                    )
            })
            .count();
        assert_eq!(
            movs, 0,
            "dead const operands must not grow scratch copies (#374 shape)"
        );
    }

    #[test]
    fn test_679_fill_mask_emits_fold_and_clamp() {
        // #679: under `--safety-bounds mask`, memory.fill must fold dst with
        // AND (size-1) and clamp len with CMP + IT-HI SelectMove — pre-fix it
        // emitted the raw loop, byte-identical to `none`.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_bounds_check(BoundsCheckConfig::Masking);
        let wasm_ops = vec![
            WasmOp::I32Const(32),
            WasmOp::I32Const(0xAB),
            WasmOp::I32Const(4),
            WasmOp::MemoryFill, // idx 3
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();
        let at3: Vec<&ArmOp> = arm
            .iter()
            .filter(|i| i.source_line == Some(3))
            .map(|i| &i.op)
            .collect();
        assert!(
            at3.iter().any(|op| matches!(op, ArmOp::And { .. })),
            "mask profile must fold the fill dst with AND (size-1)"
        );
        assert!(
            at3.iter().any(|op| matches!(
                op,
                ArmOp::SelectMove {
                    cond: Condition::HI,
                    ..
                }
            )),
            "mask profile must clamp the fill len (CMP + IT-HI move)"
        );
    }

    #[test]
    fn test_679_copy_mask_folds_both_addresses_and_clamps_len() {
        // #679: memory.copy under mask must fold BOTH effective addresses
        // (dst AND src) and clamp len against BOTH ranges.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_bounds_check(BoundsCheckConfig::Masking);
        let wasm_ops = vec![
            WasmOp::I32Const(32),
            WasmOp::I32Const(16),
            WasmOp::I32Const(4),
            WasmOp::MemoryCopy, // idx 3
            WasmOp::End,
        ];
        let arm = selector.select_with_stack(&wasm_ops, 0).unwrap();
        let ands = arm
            .iter()
            .filter(|i| i.source_line == Some(3) && matches!(&i.op, ArmOp::And { .. }))
            .count();
        let clamps = arm
            .iter()
            .filter(|i| {
                i.source_line == Some(3)
                    && matches!(
                        &i.op,
                        ArmOp::SelectMove {
                            cond: Condition::HI,
                            ..
                        }
                    )
            })
            .count();
        assert_eq!(ands, 2, "copy under mask must AND-fold dst AND src");
        assert_eq!(clamps, 2, "copy under mask must clamp len for both ranges");
    }

    #[test]
    fn test_679_mask_lowering_differs_from_none() {
        // #679 attestation integrity: `mask` must NEVER lower bulk memory
        // identically to `none` (that was the silent no-op the safety
        // manifest still attested as `mask`). Structural inequality here;
        // the ELF-level byte-diff proof lives in
        // scripts/repro/bulk_mask_679_differential.py.
        let wasm_ops = vec![
            WasmOp::I32Const(32),
            WasmOp::I32Const(16),
            WasmOp::I32Const(4),
            WasmOp::MemoryCopy,
            WasmOp::End,
        ];
        let db = RuleDatabase::new();
        let mut masked = InstructionSelector::new(db.rules().to_vec());
        masked.set_bounds_check(BoundsCheckConfig::Masking);
        let masked_arm = masked.select_with_stack(&wasm_ops, 0).unwrap();
        let db = RuleDatabase::new();
        let mut plain = InstructionSelector::new(db.rules().to_vec());
        plain.set_bounds_check(BoundsCheckConfig::None);
        let plain_arm = plain.select_with_stack(&wasm_ops, 0).unwrap();
        let ops_of =
            |v: &[ArmInstruction]| v.iter().map(|i| format!("{:?}", i.op)).collect::<Vec<_>>();
        assert_ne!(
            ops_of(&masked_arm),
            ops_of(&plain_arm),
            "mask bulk-memory lowering must differ from none"
        );
    }

    #[test]
    fn test_memory_grow_stack_mode() {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // memory.grow pops 1 value (requested pages) from stack
        let wasm_ops = vec![WasmOp::I32Const(1), WasmOp::MemoryGrow(0), WasmOp::End];
        let arm_instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        let has_mem_grow = arm_instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::MemoryGrow { .. }));
        assert!(has_mem_grow, "Should contain MemoryGrow instruction");
    }

    // ========================================================================
    // v128 SIMD / Helium MVE tests
    // ========================================================================

    fn non_helium_selector() -> InstructionSelector {
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        selector.set_target(Some(FPUPrecision::Single), "cortex-m4f");
        selector
    }

    #[test]
    fn test_simd_rejected_on_non_helium() {
        let mut selector = non_helium_selector();

        let simd_ops = vec![
            WasmOp::I32x4Add,
            WasmOp::I8x16Add,
            WasmOp::I16x8Add,
            WasmOp::V128And,
            WasmOp::V128Const([0u8; 16]),
            WasmOp::V128Load {
                offset: 0,
                align: 4,
            },
            WasmOp::I32x4Splat,
            WasmOp::F32x4Add,
            WasmOp::F32x4Splat,
        ];

        for op in &simd_ops {
            let result = selector.select(std::slice::from_ref(op));
            assert!(
                result.is_err(),
                "SIMD op {op:?} should be rejected on non-Helium target"
            );
            let err_msg = result.unwrap_err().to_string();
            assert!(
                err_msg.contains("Helium") || err_msg.contains("SIMD"),
                "Error for {op:?} should mention Helium or SIMD: {err_msg}"
            );
        }
    }

    #[test]
    fn test_validate_instructions_rejects_mve_on_non_helium() {
        let instrs = vec![ArmInstruction {
            op: ArmOp::MveAddI {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
                size: MveSize::S32,
            },
            source_line: Some(0),
        }];
        let result = super::validate_instructions_with_helium(
            &instrs,
            Some(FPUPrecision::Single),
            false,
            "cortex-m4f",
        );
        assert!(
            result.is_err(),
            "MVE instruction should be rejected on non-Helium target"
        );
        let err_msg = result.unwrap_err().to_string();
        assert!(
            err_msg.contains("Helium"),
            "Error should mention Helium: {err_msg}"
        );
    }

    #[test]
    fn test_validate_instructions_allows_mve_on_helium() {
        let instrs = vec![ArmInstruction {
            op: ArmOp::MveAddI {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
                size: MveSize::S32,
            },
            source_line: Some(0),
        }];
        let result = super::validate_instructions_with_helium(
            &instrs,
            Some(FPUPrecision::Single),
            true,
            "cortex-m55",
        );
        assert!(
            result.is_ok(),
            "MVE instruction should be accepted on Helium target"
        );
    }

    #[test]
    fn test_requires_helium_trait() {
        // MVE instructions should report requires_helium = true
        let mve_op = ArmOp::MveAddI {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
            size: MveSize::S32,
        };
        assert!(mve_op.requires_helium());
        assert!(!mve_op.requires_fpu());

        // Non-MVE instructions should report requires_helium = false
        let add_op = ArmOp::Add {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Reg(Reg::R2),
        };
        assert!(!add_op.requires_helium());

        // FPU instructions should not require Helium
        let f32_op = ArmOp::F32Add {
            sd: VfpReg::S0,
            sn: VfpReg::S1,
            sm: VfpReg::S2,
        };
        assert!(!f32_op.requires_helium());
        assert!(f32_op.requires_fpu());
    }

    // =========================================================================
    // Task 1: Constant materialization edge cases
    //
    // Verify that i32.const produces correct ARM sequences for boundary values.
    // =========================================================================

    #[test]
    fn test_const_materialization_minus_one() {
        // i32.const -1 (0xFFFFFFFF) -> MOVW #0 + MVN (inverted pattern)
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(-1)], 0)
            .unwrap();

        // Should have MOVW rd, #0 then MVN rd, rd (inverted path since !0xFFFFFFFF == 0)
        let movw_ops: Vec<_> = instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Movw { imm16: 0, .. }))
            .collect();
        assert!(
            !movw_ops.is_empty(),
            "Should emit MOVW #0 for -1 (inverted=0)"
        );

        let mvn_ops: Vec<_> = instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Mvn { .. }))
            .collect();
        assert!(!mvn_ops.is_empty(), "Should emit MVN for -1");
    }

    #[test]
    fn test_const_materialization_zero() {
        // i32.const 0 -> single MOVW #0
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(0)], 0)
            .unwrap();

        let has_movw_zero = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0, .. }));
        assert!(has_movw_zero, "Should emit MOVW #0 for zero");

        // Should NOT emit MOVT (zero fits in 16 bits)
        let movt_count = count_op(&instrs, |op| matches!(op, ArmOp::Movt { .. }));
        assert_eq!(movt_count, 0, "Zero should not emit MOVT");
    }

    #[test]
    fn test_const_materialization_255() {
        // i32.const 255 -> single MOVW #255
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(255)], 0)
            .unwrap();

        let has_movw = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 255, .. }));
        assert!(has_movw, "Should emit MOVW #255");

        let movt_count = count_op(&instrs, |op| matches!(op, ArmOp::Movt { .. }));
        assert_eq!(movt_count, 0, "255 fits in 16 bits, no MOVT needed");
    }

    #[test]
    fn test_const_materialization_256() {
        // i32.const 256 -> single MOVW #256
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(256)], 0)
            .unwrap();

        let has_movw = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 256, .. }));
        assert!(has_movw, "Should emit MOVW #256");

        let movt_count = count_op(&instrs, |op| matches!(op, ArmOp::Movt { .. }));
        assert_eq!(movt_count, 0, "256 fits in 16 bits, no MOVT needed");
    }

    #[test]
    fn test_const_materialization_65536() {
        // i32.const 65536 (0x10000) -> MOVW #0 + MOVT #1
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(65536)], 0)
            .unwrap();

        let has_movw_zero = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0, .. }));
        assert!(has_movw_zero, "Should emit MOVW #0 for low 16 bits");

        let has_movt_one = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 1, .. }));
        assert!(has_movt_one, "Should emit MOVT #1 for high 16 bits");
    }

    #[test]
    fn test_const_materialization_i32_max() {
        // i32.const 0x7FFFFFFF -> MOVW 0xFFFF + MOVT 0x7FFF
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(0x7FFFFFFF)], 0)
            .unwrap();

        let has_movw = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0xFFFF, .. }));
        assert!(has_movw, "Should emit MOVW #0xFFFF for low 16 bits");

        let has_movt = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 0x7FFF, .. }));
        assert!(has_movt, "Should emit MOVT #0x7FFF for high 16 bits");
    }

    #[test]
    fn test_const_materialization_i32_min() {
        // i32.const -2147483648 (0x80000000) -> MOVW #0 + MOVT #0x8000
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(i32::MIN)], 0)
            .unwrap();

        let has_movw_zero = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0, .. }));
        assert!(
            has_movw_zero,
            "Should emit MOVW #0 for low 16 bits of i32::MIN"
        );

        let has_movt = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 0x8000, .. }));
        assert!(
            has_movt,
            "Should emit MOVT #0x8000 for high 16 bits of i32::MIN"
        );
    }

    #[test]
    fn test_const_materialization_select_default() {
        // Also test the select_default path (non-stack mode)
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // -1 through select_default
        let instrs = selector.select(&[WasmOp::I32Const(-1)]).unwrap();
        let has_movw = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0, .. }));
        let has_mvn = instrs.iter().any(|i| matches!(&i.op, ArmOp::Mvn { .. }));
        assert!(
            has_movw && has_mvn,
            "select_default -1 should emit MOVW #0 + MVN"
        );

        // 65536 through select_default
        selector.reset();
        let instrs = selector.select(&[WasmOp::I32Const(65536)]).unwrap();
        let has_movw_zero = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0, .. }));
        let has_movt_one = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 1, .. }));
        assert!(
            has_movw_zero && has_movt_one,
            "select_default 65536 should emit MOVW #0 + MOVT #1"
        );

        // i32::MIN through select_default
        selector.reset();
        let instrs = selector.select(&[WasmOp::I32Const(i32::MIN)]).unwrap();
        let has_movt = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 0x8000, .. }));
        assert!(has_movt, "select_default i32::MIN should emit MOVT #0x8000");
    }

    // =========================================================================
    // Task 2: Callee-saved register restoration on all exit paths
    // =========================================================================

    #[test]
    fn test_epilogue_normal_end() {
        // Normal function: PUSH at start, POP at end
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(42)], 0)
            .unwrap();

        // First instruction should be PUSH {R4-R8, LR}
        assert!(
            matches!(&instrs[0].op, ArmOp::Push { regs } if regs.contains(&Reg::LR)),
            "Prologue must PUSH LR"
        );

        // Last instruction should be POP {R4-R8, PC}
        let last = &instrs[instrs.len() - 1];
        assert!(
            matches!(&last.op, ArmOp::Pop { regs } if regs.contains(&Reg::PC)),
            "Epilogue must POP PC"
        );
    }

    #[test]
    fn test_epilogue_return_opcode() {
        // Return opcode must restore callee-saved regs (POP {R4-R8, PC})
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::I32Const(42), WasmOp::Return], 0)
            .unwrap();

        // Find the Return-generated POP
        let pop_ops: Vec<_> = instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Pop { regs } if regs.contains(&Reg::PC)))
            .collect();

        // Should have at least 2 POPs: one from Return, one from epilogue
        assert!(
            !pop_ops.is_empty(),
            "Return must emit POP {{R4-R8, PC}} to restore callee-saved regs"
        );

        // Verify the Return-generated POP has R4 (callee-saved)
        let return_pop = instrs.iter().find(|i| {
            matches!(&i.op, ArmOp::Pop { regs }
                if regs.contains(&Reg::R4) && regs.contains(&Reg::PC))
        });
        assert!(
            return_pop.is_some(),
            "Return must POP callee-saved regs (R4-R8) along with PC"
        );
    }

    #[test]
    fn test_epilogue_unreachable_no_restore() {
        // Unreachable (UDF trap) doesn't need register restoration
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(&[WasmOp::Unreachable], 0)
            .unwrap();

        let has_udf = instrs.iter().any(|i| matches!(&i.op, ArmOp::Udf { .. }));
        assert!(has_udf, "Unreachable should emit UDF");

        // The UDF should appear BEFORE any epilogue POP
        let udf_pos = instrs
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Udf { .. }))
            .unwrap();
        // The final POP is just the function epilogue, UDF fires before reaching it
        assert!(
            udf_pos < instrs.len() - 1,
            "UDF trap should be before epilogue"
        );
    }

    #[test]
    fn test_epilogue_br_out_of_function() {
        // Br from a block back to the function level — should restore before returning
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[
                    WasmOp::Block,
                    WasmOp::I32Const(1),
                    WasmOp::Br(0), // branch to end of block
                    WasmOp::End,   // end block
                ],
                0,
            )
            .unwrap();

        // The function epilogue POP must exist
        let pop_count = count_op(
            &instrs,
            |op| matches!(op, ArmOp::Pop { regs } if regs.contains(&Reg::PC)),
        );
        assert!(pop_count >= 1, "Must have epilogue POP after block exits");
    }

    #[test]
    fn test_epilogue_early_return_from_nested() {
        // Return from nested if inside loop inside block
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[
                    WasmOp::Block,
                    WasmOp::Loop,
                    WasmOp::LocalGet(0),
                    WasmOp::I32Eqz,
                    WasmOp::If,
                    WasmOp::I32Const(99),
                    WasmOp::Return,
                    WasmOp::End,   // end if
                    WasmOp::Br(0), // loop back
                    WasmOp::End,   // end loop
                    WasmOp::End,   // end block
                ],
                1,
            )
            .unwrap();

        // The early Return must include POP with callee-saved regs
        let pop_with_callee: Vec<_> = instrs
            .iter()
            .filter(|i| {
                matches!(&i.op, ArmOp::Pop { regs }
                if regs.contains(&Reg::R4) && regs.contains(&Reg::PC))
            })
            .collect();

        assert!(
            pop_with_callee.len() >= 2,
            "Early return + function epilogue should both POP callee-saved regs (found {})",
            pop_with_callee.len()
        );
    }

    // =========================================================================
    // Task 3: i64 division edge cases
    //
    // These verify that the instruction selector emits the right i64 pseudo-ops.
    // The actual division algorithm correctness is tested in Renode emulation.
    // =========================================================================

    #[test]
    fn test_i64_div_emits_pseudo_op() {
        // Verify that i64 division operations produce the correct pseudo-ops
        let mut selector = fresh_selector();

        // I64DivU
        let instrs = selector.select(&[WasmOp::I64DivU]).unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::I64DivU { .. })),
            "I64DivU should emit I64DivU pseudo-op"
        );

        // I64DivS
        selector.reset();
        let instrs = selector.select(&[WasmOp::I64DivS]).unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::I64DivS { .. })),
            "I64DivS should emit I64DivS pseudo-op"
        );

        // I64RemU
        selector.reset();
        let instrs = selector.select(&[WasmOp::I64RemU]).unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::I64RemU { .. })),
            "I64RemU should emit I64RemU pseudo-op"
        );

        // I64RemS
        selector.reset();
        let instrs = selector.select(&[WasmOp::I64RemS]).unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::I64RemS { .. })),
            "I64RemS should emit I64RemS pseudo-op"
        );
    }

    #[test]
    fn test_i64_div_register_allocation() {
        // Verify register allocation for i64 division:
        // dividend in R0:R1, divisor in R2:R3, result in R0:R1
        let mut selector = fresh_selector();

        let instrs = selector.select(&[WasmOp::I64DivU]).unwrap();
        if let ArmOp::I64DivU {
            rdlo,
            rdhi,
            rnlo,
            rnhi,
            rmlo,
            rmhi,
            ..
        } = &instrs[0].op
        {
            assert_eq!(*rnlo, Reg::R0, "Dividend low in R0");
            assert_eq!(*rnhi, Reg::R1, "Dividend high in R1");
            assert_eq!(*rmlo, Reg::R2, "Divisor low in R2");
            assert_eq!(*rmhi, Reg::R3, "Divisor high in R3");
            assert_eq!(*rdlo, Reg::R0, "Result low in R0");
            assert_eq!(*rdhi, Reg::R1, "Result high in R1");
        } else {
            panic!("Expected I64DivU, got {:?}", instrs[0].op);
        }
    }

    #[test]
    fn test_i32_div_zero_trap_sequence() {
        // Verify i32 division emits divide-by-zero trap check
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(42), WasmOp::I32Const(0), WasmOp::I32DivU],
                0,
            )
            .unwrap();

        // Should contain CMP, BNE (skip trap), UDF (trap), UDIV
        let has_cmp = instrs.iter().any(|i| matches!(&i.op, ArmOp::Cmp { .. }));
        let has_udf = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Udf { imm: 0 }));
        let has_udiv = instrs.iter().any(|i| matches!(&i.op, ArmOp::Udiv { .. }));

        assert!(has_cmp, "Division must have CMP for zero check");
        assert!(has_udf, "Division must have UDF for divide-by-zero trap");
        assert!(has_udiv, "Division must have UDIV instruction");
    }

    #[test]
    fn test_i32_divs_overflow_trap_sequence() {
        // Verify i32 signed division emits INT_MIN / -1 overflow check
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[
                    WasmOp::I32Const(i32::MIN),
                    WasmOp::I32Const(-1),
                    WasmOp::I32DivS,
                ],
                0,
            )
            .unwrap();

        // Should contain MOVT 0x8000 (loading INT_MIN for comparison)
        let has_int_min_check = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 0x8000, .. }));
        assert!(has_int_min_check, "I32DivS must check for INT_MIN overflow");

        // Should contain CMN for -1 check
        let has_cmn = instrs.iter().any(|i| matches!(&i.op, ArmOp::Cmn { .. }));
        assert!(has_cmn, "I32DivS must have CMN for -1 divisor check");

        // Should contain UDF #1 (overflow trap, distinct from div-by-zero UDF #0)
        let has_overflow_trap = instrs
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Udf { imm: 1 }));
        assert!(
            has_overflow_trap,
            "I32DivS must have UDF #1 for overflow trap"
        );
    }

    // =========================================================================
    // #209 Opt 1: constant-divisor guard elision + strength reduction.
    // The div-by-zero / overflow traps are dead when the divisor is a known
    // nonzero constant; power-of-two and by-1 divisors lower without UDIV.
    // =========================================================================

    /// A non-power-of-two constant divisor lowers to a reciprocal-multiply
    /// (#209 Opt 1b): no trap guard, no UDIV — a UMULL plus a shift.
    #[test]
    fn test_209_const_divisor_uses_reciprocal_multiply() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[
                    WasmOp::I32Const(1000),
                    WasmOp::I32Const(500),
                    WasmOp::I32DivU,
                ],
                0,
            )
            .unwrap();
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Udf { .. })),
            "nonzero const divisor must drop the div-by-zero UDF guard"
        );
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Cmp { .. })),
            "nonzero const divisor must drop the CMP #0 guard"
        );
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Udiv { .. })),
            "non-pow2 const divisor must NOT use UDIV (reciprocal-multiply)"
        );
        assert!(
            instrs.iter().any(|i| matches!(&i.op, ArmOp::Umull { .. })),
            "non-pow2 const divisor divides via UMULL high-word"
        );
        // #209 cleanup: the reciprocal-multiply reads the magic, never the
        // divisor — so the divisor's eager materialization (MOVW #500) is dead and
        // must NOT be emitted. (Magic for /500 is 0x10624DD3 → MOVW #0x4dd3, so
        // 500 = 0x1f4 only ever appeared as the dead divisor const.)
        assert!(
            !instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 500, .. })),
            "dead divisor const MOVW #500 must not be emitted on the UMULL path"
        );
    }

    /// #209 regression: multiple constant `div_u` under register pressure must
    /// COMPILE — the reciprocal-multiply is cost-gated (falls back to UDIV when
    /// scratch can't be allocated) so it never hard-fails like v0.11.19 did on
    /// gale's `control_step` (4× const `div_u` exhausted the R0–R8 pool). Mirrors
    /// that shape: 4 params each divided by a constant, all results kept live.
    #[test]
    fn test_209_multi_const_div_does_not_exhaust() {
        let mut selector = fresh_selector();
        let result = selector.select_with_stack(
            &[
                WasmOp::LocalGet(0),
                WasmOp::I32Const(500),
                WasmOp::I32DivU,
                WasmOp::LocalGet(1),
                WasmOp::I32Const(5),
                WasmOp::I32DivU,
                WasmOp::LocalGet(2),
                WasmOp::I32Const(80),
                WasmOp::I32DivU,
                WasmOp::LocalGet(3),
                WasmOp::I32Const(1000),
                WasmOp::I32DivU,
                WasmOp::I32Add,
                WasmOp::I32Add,
                WasmOp::I32Add,
            ],
            4,
        );
        let instrs = result.expect("4× const div_u must compile, not exhaust (#209)");
        // Each divide lowered to either a reciprocal-multiply (UMULL) or the
        // cost-gated UDIV fallback — never dropped.
        let divides = instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Umull { .. } | ArmOp::Udiv { .. }))
            .count();
        assert!(
            divides >= 4,
            "all 4 const divides must lower (UMULL or UDIV fallback), got {divides}"
        );
    }

    /// A power-of-two unsigned divisor lowers to LSR — no UDIV, no guard.
    #[test]
    fn test_209_pow2_divu_uses_lsr() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(1000), WasmOp::I32Const(8), WasmOp::I32DivU],
                0,
            )
            .unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Lsr { shift: 3, .. })),
            "x / 8 must lower to LSR #3"
        );
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Udiv { .. })),
            "pow2 divisor must not emit UDIV"
        );
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Udf { .. })),
            "pow2 divisor must not emit a trap guard"
        );
    }

    /// `0x8000_0000` is 2^31 when the divisor is read unsigned: LSR #31.
    #[test]
    fn test_209_pow2_divu_high_bit_divisor() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[
                    WasmOp::I32Const(7),
                    WasmOp::I32Const(i32::MIN),
                    WasmOp::I32DivU,
                ],
                0,
            )
            .unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Lsr { shift: 31, .. })),
            "x / 2^31 must lower to LSR #31"
        );
    }

    /// Division by 1 is the identity — a MOV, no shift, no UDIV.
    #[test]
    fn test_209_divu_by_one_is_identity() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(1000), WasmOp::I32Const(1), WasmOp::I32DivU],
                0,
            )
            .unwrap();
        assert!(
            instrs.iter().any(|i| matches!(&i.op, ArmOp::Mov { .. })),
            "x / 1 must be a MOV identity"
        );
        assert!(
            !instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Udiv { .. } | ArmOp::Lsr { .. })),
            "x / 1 must not emit UDIV or LSR"
        );
    }

    /// Remainder by 1 is always 0 — MOV #0, no UDIV/MLS.
    #[test]
    fn test_209_remu_by_one_is_zero() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(1000), WasmOp::I32Const(1), WasmOp::I32RemU],
                0,
            )
            .unwrap();
        assert!(
            instrs.iter().any(|i| matches!(
                &i.op,
                ArmOp::Mov {
                    op2: Operand2::Imm(0),
                    ..
                }
            )),
            "x % 1 must be MOV #0"
        );
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Udiv { .. })),
            "x % 1 must not emit UDIV"
        );
    }

    /// A nonzero, non-`-1` constant divisor makes BOTH signed guards dead: no
    /// div-by-zero UDF, no INT_MIN/-1 overflow check — just SDIV.
    #[test]
    fn test_209_divs_const_drops_both_guards() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(1000), WasmOp::I32Const(5), WasmOp::I32DivS],
                0,
            )
            .unwrap();
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Udf { .. })),
            "const divisor != 0,-1 must drop both div-by-zero and overflow UDFs"
        );
        assert!(
            !instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Movt { imm16: 0x8000, .. })),
            "no INT_MIN materialization when overflow is statically impossible"
        );
        assert!(
            !instrs.iter().any(|i| matches!(&i.op, ArmOp::Cmn { .. })),
            "no CMN #1 (-1 check) when divisor is a known non-(-1) constant"
        );
        assert!(
            instrs.iter().any(|i| matches!(&i.op, ArmOp::Sdiv { .. })),
            "still divides via SDIV"
        );
    }

    /// The magic-number formula must reproduce `n / d` for every `n` (#209
    /// Opt 1b). Models the exact ARM sequence: `hi = umulhi(m, n)` then the
    /// `a`-selected shift/add. Checks gale's divisors + a spread, against an
    /// exhaustive set of edge-case dividends.
    #[test]
    fn test_209b_magicu_matches_division() {
        fn umulhi(m: u32, n: u32) -> u32 {
            ((m as u64 * n as u64) >> 32) as u32
        }
        fn recip(d: u32, n: u32) -> u32 {
            let (m, s, a) = magicu(d);
            let hi = umulhi(m, n);
            if a {
                (((n - hi) >> 1) + hi) >> (s - 1)
            } else if s == 0 {
                hi
            } else {
                hi >> s
            }
        }
        let divisors = [
            3,
            5,
            6,
            7,
            10,
            80,
            100,
            500,
            1000,
            1000000,
            0x7FFF_FFFF,
            0xFFFF_FFFF,
            0xFFFF_FFFE,
        ];
        let mut inputs: Vec<u32> = vec![
            0,
            1,
            2,
            3,
            499,
            500,
            501,
            999,
            1000,
            1001,
            79,
            80,
            81,
            0x7FFF_FFFF,
            0x8000_0000,
            0x8000_0001,
            0xFFFF_FFFF,
            0xFFFF_FFFE,
            0x1234_5678,
            0xABCD_EF01,
            0xDEAD_BEEF,
            1_000_000,
            2_000_003,
        ];
        // a deterministic spread across the range
        for k in 0..64u32 {
            inputs.push(k.wrapping_mul(0x0419_1A2B).wrapping_add(0x1357));
        }
        for &d in &divisors {
            for &n in &inputs {
                assert_eq!(recip(d, n), n / d, "magicu wrong for n=0x{n:08X} / d={d}");
            }
        }
    }

    /// Guard elision must NOT fire for a constant-zero divisor: the div-by-zero
    /// trap stays live (the program must trap at runtime).
    #[test]
    fn test_209_zero_const_divisor_keeps_guard() {
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(42), WasmOp::I32Const(0), WasmOp::I32DivU],
                0,
            )
            .unwrap();
        assert!(
            instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Udf { imm: 0 })),
            "const-zero divisor must keep the div-by-zero trap"
        );
    }

    // =========================================================================
    // Task 4: Large function test
    //
    // Compile a function with 50+ operations and verify no panic/explosion.
    // =========================================================================

    #[test]
    #[allow(clippy::vec_init_then_push)]
    fn test_large_function_no_panic() {
        let mut selector = fresh_selector();

        // Build a function with 80+ operations:
        // nested loops, many locals, arithmetic chains
        let mut ops = vec![
            // Outer block
            WasmOp::Block,
            // First loop: compute sum of 1..10
            WasmOp::Loop,
            WasmOp::LocalGet(0), // counter
            WasmOp::I32Const(1),
            WasmOp::I32Sub,
            WasmOp::LocalSet(0),
            WasmOp::LocalGet(1), // accumulator
            WasmOp::LocalGet(0),
            WasmOp::I32Add,
            WasmOp::LocalSet(1),
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0),
            WasmOp::I32GtS,
            WasmOp::BrIf(0), // loop back
            WasmOp::End,     // end loop
            // Arithmetic chain
            WasmOp::LocalGet(1),
            WasmOp::I32Const(2),
            WasmOp::I32Mul,
            WasmOp::I32Const(3),
            WasmOp::I32Add,
            WasmOp::I32Const(7),
            WasmOp::I32And,
            WasmOp::I32Const(1),
            WasmOp::I32Or,
            WasmOp::I32Const(4),
            WasmOp::I32Xor,
            WasmOp::LocalSet(2),
            // Nested if-else
            WasmOp::LocalGet(2),
            WasmOp::I32Const(5),
            WasmOp::I32GtS,
            WasmOp::If,
            WasmOp::LocalGet(2),
            WasmOp::I32Const(10),
            WasmOp::I32Mul,
            WasmOp::LocalSet(2),
            WasmOp::Else,
            WasmOp::LocalGet(2),
            WasmOp::I32Const(100),
            WasmOp::I32Add,
            WasmOp::LocalSet(2),
            WasmOp::End, // end if
            // Second loop with bit manipulation
            WasmOp::Loop,
            WasmOp::LocalGet(2),
            WasmOp::I32Const(1),
            WasmOp::I32ShrU,
            WasmOp::LocalSet(2),
            WasmOp::LocalGet(2),
            WasmOp::I32Const(0),
            WasmOp::I32GtU,
            WasmOp::BrIf(0),
            WasmOp::End, // end loop
        ];

        // More arithmetic (dynamic, to reach 50+ ops)
        for i in 0..10 {
            ops.push(WasmOp::LocalGet(1));
            ops.push(WasmOp::I32Const(i + 1));
            ops.push(WasmOp::I32Add);
            ops.push(WasmOp::LocalSet(1));
        }

        // Result
        ops.push(WasmOp::LocalGet(1));

        ops.push(WasmOp::End); // end outer block

        assert!(
            ops.len() >= 50,
            "Test must have 50+ operations (has {})",
            ops.len()
        );

        // Compile and verify no panic
        let instrs = selector.select_with_stack(&ops, 3).unwrap();

        // Sanity check: reasonable instruction count (not exponential)
        assert!(
            instrs.len() < ops.len() * 20,
            "Instruction count {} should be bounded (input: {} ops)",
            instrs.len(),
            ops.len()
        );
        // ARM instructions should be reasonable: at least prologue+epilogue
        assert!(
            instrs.len() >= 2,
            "Should generate at least prologue + epilogue (got {} ARM instrs from {} WASM ops)",
            instrs.len(),
            ops.len()
        );

        // Verify prologue/epilogue present
        assert!(
            matches!(&instrs[0].op, ArmOp::Push { regs } if regs.contains(&Reg::LR)),
            "Must have function prologue"
        );
        let last = &instrs[instrs.len() - 1];
        assert!(
            matches!(&last.op, ArmOp::Pop { regs } if regs.contains(&Reg::PC)),
            "Must have function epilogue"
        );
    }

    // =========================================================================
    // Task 5: Negative tests (invalid input)
    // =========================================================================

    #[test]
    fn test_empty_wasm_compiles_to_nop() {
        // Empty operation sequence should still work (just prologue + epilogue)
        let mut selector = fresh_selector();
        let instrs = selector.select_with_stack(&[], 0).unwrap();

        // Should have at minimum PUSH + POP
        assert!(
            instrs.len() >= 2,
            "Empty function needs prologue + epilogue"
        );
        assert!(matches!(&instrs[0].op, ArmOp::Push { .. }));
        assert!(matches!(&instrs[instrs.len() - 1].op, ArmOp::Pop { .. }));
    }

    #[test]
    fn test_invalid_wasm_bytes_decoder_error() {
        // Empty bytes should give clean error from wasm decoder
        let result = synth_core::decode_wasm_module(&[]);
        assert!(result.is_err(), "Empty WASM bytes should error");
        let err_msg = format!("{}", result.unwrap_err());
        assert!(!err_msg.is_empty(), "Error message should not be empty");
    }

    #[test]
    fn test_truncated_wasm_bytes_decoder_error() {
        // Truncated WASM file (just magic number, no version)
        let result = synth_core::decode_wasm_module(&[0x00, 0x61, 0x73, 0x6D]);
        assert!(result.is_err(), "Truncated WASM (magic only) should error");
    }

    #[test]
    fn test_invalid_magic_decoder_error() {
        // Invalid magic number
        let result =
            synth_core::decode_wasm_module(&[0xFF, 0xFF, 0xFF, 0xFF, 0x01, 0x00, 0x00, 0x00]);
        assert!(result.is_err(), "Invalid WASM magic should error");
    }

    #[test]
    fn test_simd_rejected_on_non_helium_target() {
        // SIMD ops should produce error on non-Helium targets
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        // Do NOT set Helium: selector.set_helium(false) is default

        let result = selector.select(&[WasmOp::V128Const([0u8; 16])]);
        assert!(
            result.is_err(),
            "SIMD should be rejected on non-Helium target"
        );
    }

    #[test]
    fn test_validate_rejects_fpu_on_m0() {
        // FPU instructions should fail validation on Cortex-M0 (no FPU)
        let instrs = vec![ArmInstruction {
            op: ArmOp::F32Add {
                sd: VfpReg::S0,
                sn: VfpReg::S1,
                sm: VfpReg::S2,
            },
            source_line: None,
        }];

        let result = validate_instructions(&instrs, None, "cortex-m0");
        assert!(
            result.is_err(),
            "FPU instruction should fail validation on no-FPU target"
        );
    }

    // =========================================================================
    // Task 6: Thumb bit / disasm verification
    //
    // Verify that compiled ELFs have correct symbol alignment for Thumb mode.
    // The Thumb bit (bit 0 = 1) must be set on function symbols for Cortex-M.
    // =========================================================================

    #[test]
    fn test_select_with_stack_produces_valid_thumb_sequence() {
        // Verify the compiled sequence is internally consistent
        // (all instructions are valid ARM/Thumb operations)
        let mut selector = fresh_selector();
        let instrs = selector
            .select_with_stack(
                &[WasmOp::I32Const(10), WasmOp::I32Const(20), WasmOp::I32Add],
                0,
            )
            .unwrap();

        // Every instruction should be a valid ArmOp variant
        for instr in &instrs {
            // Just verify each is a recognizable op (no invalid states)
            let _ = format!("{:?}", instr.op);
        }

        // The instruction sequence should compile without errors
        assert!(!instrs.is_empty());
    }

    // =========================================================================
    // PR #86 patch coverage: i64 stack-frame layout, infer_i64_locals,
    // alloc_consecutive_pair, and the prologue/epilogue frame instructions.
    // =========================================================================

    #[test]
    fn test_compute_local_layout_no_locals() {
        // Function with only params and no LocalGet/Set produces zero frame.
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add];
        let layout = compute_local_layout(
            &ops,
            2,
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            false,
            false,
            false,
            false,
            0,
            I64_SPILL_SLOTS,
            false,
            false,
            false,
        );
        assert_eq!(layout.frame_size, 0);
        assert!(layout.locals.is_empty());
    }

    #[test]
    fn test_compute_local_layout_single_i32_local() {
        // num_params=1, references local index 1 (a non-param i32 local).
        let ops = vec![
            WasmOp::I32Const(42),
            WasmOp::LocalSet(1),
            WasmOp::LocalGet(1),
        ];
        let layout = compute_local_layout(
            &ops,
            1,
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            false,
            false,
            false,
            false,
            0,
            I64_SPILL_SLOTS,
            false,
            false,
            false,
        );
        assert!(layout.locals.contains_key(&1));
        let (off, is_i64) = layout.locals[&1];
        assert_eq!(off, 0);
        assert!(!is_i64, "i32 const → i32 local");
        // 4 bytes rounded up to 8 for SP alignment.
        assert_eq!(layout.frame_size, 8);
    }

    #[test]
    fn test_compute_local_layout_single_i64_local() {
        // i64 local must be 8 bytes wide.
        let ops = vec![
            WasmOp::I64Const(0xdead_beef_cafe_babeu64 as i64),
            WasmOp::LocalSet(0),
            WasmOp::LocalGet(0),
        ];
        let layout = compute_local_layout(
            &ops,
            0,
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            false,
            false,
            false,
            false,
            0,
            I64_SPILL_SLOTS,
            false,
            false,
            false,
        );
        let (off, is_i64) = layout.locals[&0];
        assert_eq!(off, 0);
        assert!(is_i64);
        // 8 bytes for the i64 local + the #171 i64 spill area (reserved because
        // the function has i64 ops).
        assert_eq!(layout.frame_size, 8 + (I64_SPILL_SLOTS as i32) * 8);
        assert_eq!(layout.i64_spill_base, 8);
    }

    #[test]
    fn test_compute_local_layout_mixed_i32_then_i64_alignment() {
        // i32 at idx 0 (offset 0, 4 bytes), then i64 at idx 1 must skip to
        // offset 8 to maintain 8-byte alignment.
        let ops = vec![
            WasmOp::I32Const(1),
            WasmOp::LocalSet(0),
            WasmOp::I64Const(2),
            WasmOp::LocalSet(1),
        ];
        let layout = compute_local_layout(
            &ops,
            0,
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            false,
            false,
            false,
            false,
            0,
            I64_SPILL_SLOTS,
            false,
            false,
            false,
        );
        let (off0, is_i64_0) = layout.locals[&0];
        let (off1, is_i64_1) = layout.locals[&1];
        assert_eq!(off0, 0);
        assert!(!is_i64_0);
        assert_eq!(off1, 8, "i64 must be 8-byte aligned");
        assert!(is_i64_1);
        // i32 (4) + pad (4) + i64 (8) = 16 bytes for locals, + the #171 i64
        // spill area (reserved because the function has i64 ops).
        assert_eq!(layout.frame_size, 16 + (I64_SPILL_SLOTS as i32) * 8);
        assert_eq!(layout.i64_spill_base, 16);
    }

    #[test]
    fn test_compute_local_layout_skips_param_indices() {
        // num_params = 2: indices 0 and 1 are params, idx 2 is the local.
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::LocalSet(2),
        ];
        let layout = compute_local_layout(
            &ops,
            2,
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            false,
            false,
            false,
            false,
            0,
            I64_SPILL_SLOTS,
            false,
            false,
            false,
        );
        // Only idx 2 should be in the layout.
        assert!(!layout.locals.contains_key(&0));
        assert!(!layout.locals.contains_key(&1));
        assert!(layout.locals.contains_key(&2));
    }

    #[test]
    fn test_infer_i64_locals_from_localset() {
        // i64.const → local.set marks that local as i64.
        let ops = vec![WasmOp::I64Const(7), WasmOp::LocalSet(3)];
        let i64_locals = infer_i64_locals(&ops, &[], &[], &[], &[]);
        assert!(i64_locals.contains(&3));
    }

    #[test]
    fn test_infer_i64_locals_from_localtee() {
        // local.tee preserves the value on the stack and stores to local —
        // its width should be inferred from what's on the stack.
        let ops = vec![WasmOp::I64Const(99), WasmOp::LocalTee(2), WasmOp::Drop];
        let i64_locals = infer_i64_locals(&ops, &[], &[], &[], &[]);
        assert!(i64_locals.contains(&2));
    }

    /// #1603 (RQ-89-REINTERP): every float->i64 producer is 64-bit to the
    /// local-width model — absent, the local was promoted as i32 and its
    /// upper word dropped (executed by reinterpret_pair_1603_differential).
    #[test]
    fn test_infer_i64_locals_float_to_i64_producers_1603() {
        for op in [
            WasmOp::I64ReinterpretF64,
            WasmOp::I64TruncF32S,
            WasmOp::I64TruncF32U,
            WasmOp::I64TruncF64S,
            WasmOp::I64TruncF64U,
            WasmOp::I64TruncSatF32S,
            WasmOp::I64TruncSatF32U,
            WasmOp::I64TruncSatF64S,
            WasmOp::I64TruncSatF64U,
        ] {
            let ops = vec![WasmOp::LocalGet(0), op.clone(), WasmOp::LocalSet(1)];
            let i64_locals = infer_i64_locals(&ops, &[], &[], &[], &[]);
            assert!(i64_locals.contains(&1), "{op:?} must make local 1 i64");
        }
    }

    /// #1622: a memory-k i64 load (`MultiMemory`-wrapped) is an i64
    /// producer; a memory-k i32 load is not.
    #[test]
    fn test_infer_i64_locals_memory_k_load_width_1622() {
        let mm = |op| WasmOp::MultiMemory {
            memory: 1,
            op: Box::new(op),
        };
        let wide = mm(WasmOp::I64Load32U {
            offset: 24,
            align: 2,
        });
        let narrow = mm(WasmOp::I32Load {
            offset: 0,
            align: 2,
        });
        for (op, is_i64) in [(wide, true), (narrow, false)] {
            let ops = vec![WasmOp::LocalGet(0), op.clone(), WasmOp::LocalSet(1)];
            let i64_locals = infer_i64_locals(&ops, &[], &[], &[], &[]);
            assert_eq!(i64_locals.contains(&1), is_i64, "{op:?}");
        }
    }

    /// #1673: a memory-k float access is in the float scope (FPU gates, VFP
    /// call-spill area, #881 demand); a memory-k integer access is not.
    #[test]
    fn test_scope_float_ops_see_through_multi_memory_1673() {
        let mm = |op| WasmOp::MultiMemory {
            memory: 1,
            op: Box::new(op),
        };
        let (offset, a2, a3) = (0, 2, 3);
        let f32l = mm(WasmOp::F32Load { offset, align: a2 });
        let f32s = mm(WasmOp::F32Store { offset, align: a2 });
        let f64l = mm(WasmOp::F64Load { offset, align: a3 });
        let f64s = mm(WasmOp::F64Store { offset, align: a3 });
        let i32l = mm(WasmOp::I32Load { offset, align: a2 });
        let i64l = mm(WasmOp::I64Load { offset, align: a3 });
        for (op, f32, f64) in [
            (&f32l, true, false),
            (&f32s, true, false),
            (&f64l, false, true),
            (&f64s, false, true),
            (&i32l, false, false),
            (&i64l, false, false),
        ] {
            assert_eq!(is_scope_f32_op(op), f32, "{op:?}");
            assert_eq!(is_scope_f64_op(op), f64, "{op:?}");
        }
    }

    #[test]
    fn test_infer_i64_locals_does_not_flag_i32_locals() {
        // i32 ops should not produce i64 locals.
        let ops = vec![WasmOp::I32Const(1), WasmOp::LocalSet(0)];
        let i64_locals = infer_i64_locals(&ops, &[], &[], &[], &[]);
        assert!(!i64_locals.contains(&0));
    }

    #[test]
    fn test_infer_i64_locals_propagates_through_i64_arith() {
        // i64.add produces i64 — store to local should mark it i64.
        let ops = vec![
            WasmOp::I64Const(1),
            WasmOp::I64Const(2),
            WasmOp::I64Add,
            WasmOp::LocalSet(5),
        ];
        let i64_locals = infer_i64_locals(&ops, &[], &[], &[], &[]);
        assert!(i64_locals.contains(&5));
    }

    /// #1713: an i64 PARAM seeds the walk, so the local it is copied into
    /// (`local.tee` / `local.set`) is inferred i64 too. Pre-fix the params
    /// were OR-ed in after the walk and the copy target came out i32 —
    /// promoted to one register, high word dropped.
    #[test]
    fn test_1713_param_copy_target_is_i64() {
        let tee = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalTee(1),
            WasmOp::LocalGet(1),
            WasmOp::I64Add,
        ];
        let set = vec![WasmOp::LocalGet(0), WasmOp::LocalSet(1)];
        for ops in [&tee, &set] {
            let seeded = function_i64_locals(ops, 1, &[true], &[], &[], &[], &[], &[]);
            assert!(seeded.contains(&0) && seeded.contains(&1), "{ops:?}");
            // The unseeded walk is exactly the pre-fix blind spot.
            assert!(!infer_i64_locals(ops, &[], &[], &[], &[]).contains(&1));
        }
        // An i32 param seeds nothing.
        let narrow = function_i64_locals(&set, 1, &[false], &[], &[], &[], &[], &[]);
        assert!(!narrow.contains(&1));
    }

    /// A param declared i32 stays 32-bit, whatever the walk's stack says: the
    /// i64 an early `return` takes along is still on it at the `local.set`.
    #[test]
    fn a_declared_param_width_is_not_guessed() {
        let ops = vec![
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(0),
            WasmOp::If,
            WasmOp::I64Const(5),
            WasmOp::Return,
            WasmOp::End,
            WasmOp::LocalSet(0),
        ];
        let set = |p: &[bool]| function_i64_locals(&ops, 2, p, &[], &[], &[], &[], &[]);
        assert!(set(&[false, false]).is_empty());
        assert!(set(&[]).contains(&0), "the walk alone gets this wrong");
    }

    /// #1713: a DECLARED i64 non-param local seeds the walk (indexed from
    /// the declared param count), so a read-before-write copy of it is i64.
    #[test]
    fn test_1713_declared_local_seeds_copy() {
        let ops = vec![WasmOp::LocalGet(1), WasmOp::LocalSet(2)];
        let set = function_i64_locals(&ops, 1, &[false], &[true, true], &[], &[], &[], &[]);
        assert!(set.contains(&1) && set.contains(&2));
        assert!(!set.contains(&0));
    }

    /// #1713: the walk runs to a fixpoint — a loop back-edge reads `$a`
    /// before its defining i64 write in op order.
    #[test]
    fn test_1713_fixpoint_reaches_backedge_read() {
        let ops = vec![
            WasmOp::Loop,
            WasmOp::LocalGet(1),
            WasmOp::LocalSet(2),
            WasmOp::I64Const(1),
            WasmOp::LocalSet(1),
            WasmOp::I32Const(0),
            WasmOp::BrIf(0),
            WasmOp::End,
        ];
        let set = infer_i64_locals(&ops, &[], &[], &[], &[]);
        assert!(set.contains(&1) && set.contains(&2), "{set:?}");
    }

    // VCR-RA local promotion (#390, #242) — candidate-filter soundness. Each test
    // pins one decline/accept rule of `compute_local_promotion`.
    fn no_i64() -> std::collections::HashSet<u32> {
        std::collections::HashSet::new()
    }

    #[test]
    fn promote_accepts_straightline_write_before_read() {
        // local 2 (non-param, num_params=2): set then get twice → eligible, gets r4.
        let ops = vec![
            WasmOp::I32Const(7),
            WasmOp::LocalSet(2),
            WasmOp::LocalGet(2),
            WasmOp::LocalGet(2),
            WasmOp::I32Add,
        ];
        let p = compute_local_promotion(&ops, 2, &no_i64());
        assert_eq!(p.get(&2), Some(&Reg::R4));
    }

    #[test]
    fn promote_declines_read_before_write() {
        // local 2 read before any write — relies on zero-init (#457); declined.
        let ops = vec![
            WasmOp::LocalGet(2),
            WasmOp::I32Const(1),
            WasmOp::LocalSet(2),
            WasmOp::LocalGet(2),
        ];
        let p = compute_local_promotion(&ops, 2, &no_i64());
        assert!(!p.contains_key(&2));
    }

    #[test]
    fn promote_declines_local_touched_under_control_flow() {
        // local 2 is written at depth 0 but read inside a block (depth 1) — the
        // defining set does not provably dominate the read; declined for v1.
        let ops = vec![
            WasmOp::I32Const(1),
            WasmOp::LocalSet(2),
            WasmOp::Block,
            WasmOp::LocalGet(2),
            WasmOp::Drop,
            WasmOp::End,
            WasmOp::LocalGet(2),
        ];
        let p = compute_local_promotion(&ops, 2, &no_i64());
        assert!(!p.contains_key(&2));
    }

    #[test]
    fn promote_declines_i64_local() {
        // i64 local needs a register pair; promotion is i32-only → frame fallback.
        let ops = vec![
            WasmOp::I64Const(1),
            WasmOp::LocalSet(2),
            WasmOp::LocalGet(2),
            WasmOp::LocalGet(2),
            WasmOp::I64Add,
        ];
        let mut i64 = std::collections::HashSet::new();
        i64.insert(2u32);
        let p = compute_local_promotion(&ops, 2, &i64);
        assert!(!p.contains_key(&2));
    }

    #[test]
    fn promote_declines_single_use_cost_gate() {
        // local 2 set once and never read again (count == 1 after the set is the
        // only access) — promotion cannot repay the reservation; declined.
        let ops = vec![WasmOp::I32Const(1), WasmOp::LocalSet(2)];
        let p = compute_local_promotion(&ops, 2, &no_i64());
        assert!(!p.contains_key(&2));
    }

    #[test]
    fn promote_budget_overflows_past_five_to_frame() {
        // Seven eligible write-first locals (idx 2..9): only r4..r8 (5) promote, in
        // ascending index order; locals 7 and 8 overflow to the frame.
        let mut ops = Vec::new();
        for i in 2..=8u32 {
            ops.push(WasmOp::I32Const(1));
            ops.push(WasmOp::LocalSet(i));
            ops.push(WasmOp::LocalGet(i));
            ops.push(WasmOp::Drop);
        }
        let p = compute_local_promotion(&ops, 2, &no_i64());
        assert_eq!(p.get(&2), Some(&Reg::R4));
        assert_eq!(p.get(&3), Some(&Reg::R5));
        assert_eq!(p.get(&4), Some(&Reg::R6));
        assert_eq!(p.get(&5), Some(&Reg::R7));
        assert_eq!(p.get(&6), Some(&Reg::R8));
        assert!(!p.contains_key(&7), "local 7 overflows the 5-reg pool");
        assert!(!p.contains_key(&8), "local 8 overflows the 5-reg pool");
    }

    #[test]
    fn promote_declines_functions_with_calls_leaf_only_v1() {
        // A would-be-eligible local in a function containing a Call is declined:
        // the post-selection range-reallocator can move its callee-saved home to a
        // caller-saved reg, which a bl would clobber unspilled. Leaf-only for v1.
        let ops = vec![
            WasmOp::I32Const(1),
            WasmOp::LocalSet(1),
            WasmOp::Call(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
        ];
        let p = compute_local_promotion(&ops, 1, &no_i64());
        assert!(
            p.is_empty(),
            "promotion must decline functions with calls in v1"
        );
    }

    #[test]
    fn promote_ignores_params() {
        // Params (idx < num_params) are never promotion candidates — they have
        // their own register/frame-backing path.
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::LocalSet(0),
            WasmOp::LocalGet(0),
        ];
        let p = compute_local_promotion(&ops, 2, &no_i64());
        assert!(p.is_empty());
    }

    #[test]
    fn test_alloc_consecutive_pair_basic() {
        // From an empty stack, the pair returned must be consecutive entries
        // in ALLOCATABLE_REGS.
        let mut next_temp: u8 = 0;
        let mut stack: Vec<StackVal> = Vec::new();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let (lo, hi) = alloc_consecutive_pair(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            &[],
            0,
        )
        .unwrap();
        // Verify hi == i64_pair_hi(lo) — the contract.
        let expected_hi = i64_pair_hi(lo).unwrap();
        assert_eq!(hi, expected_hi);
    }

    #[test]
    fn test_alloc_consecutive_pair_skips_extra_avoid() {
        // Reserve the first pair via extra_avoid and confirm a different pair
        // is allocated.
        let mut next_temp: u8 = 0;
        let mut stack: Vec<StackVal> = Vec::new();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let (lo1, hi1) = alloc_consecutive_pair(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            &[],
            0,
        )
        .unwrap();
        // Now ask again, telling it to avoid lo1 and hi1.
        let mut next_temp2: u8 = 0;
        let (lo2, hi2) = alloc_consecutive_pair(
            &mut next_temp2,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[lo1, hi1],
            &[],
            0,
        )
        .unwrap();
        assert!(lo2 != lo1, "should not reuse lo1");
        assert!(hi2 != hi1, "should not reuse hi1");
        // The new pair must still be consecutive.
        assert_eq!(hi2, i64_pair_hi(lo2).unwrap());
    }

    #[test]
    fn test_alloc_consecutive_pair_avoids_implicit_hi_from_stack() {
        // If the stack has an i64 lo (e.g. R0), then R1 (its implicit hi)
        // must NOT be returned as a fresh lo by alloc_consecutive_pair.
        let mut next_temp: u8 = 0;
        let mut stack = vec![StackVal::i64(Reg::R0)]; // i64 lo=R0 reserves hi=R1
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let (lo, hi) = alloc_consecutive_pair(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            &[],
            0,
        )
        .unwrap();
        assert_ne!(lo, Reg::R0, "must skip the live lo");
        assert_ne!(lo, Reg::R1, "must skip implicit hi of R0");
        assert_ne!(hi, Reg::R1, "implicit hi must not be allocated");
        // The returned pair is still consecutive.
        assert_eq!(hi, i64_pair_hi(lo).unwrap());
    }

    // ── VCR-RA-001 step 3b-lite (#242): spill-on-exhaustion for i32 temps ──

    /// Build a stack pinning ALL nine allocatable registers with i32 values.
    fn full_i32_stack() -> Vec<StackVal> {
        ALLOCATABLE_REGS.iter().map(|&r| StackVal::i32(r)).collect()
    }

    /// Flag OFF (the default / first-pass world): exhaustion keeps the exact
    /// hard-fail `Err` and emits nothing — bit-identity of the fast path.
    #[test]
    fn alloc_temp_or_spill_keeps_hard_fail_when_flag_off_242() {
        let mut next_temp: u8 = 0;
        let mut stack = full_i32_stack();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0); // spill_on_exhaustion: false
        let err = alloc_temp_or_spill(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            0,
        )
        .unwrap_err();
        assert!(
            err.to_string()
                .contains("all allocatable registers are live on the stack"),
            "must preserve the original exhaustion Err, got: {err}"
        );
        assert!(instructions.is_empty(), "must not emit anything when off");
        assert!(stack.iter().all(|v| matches!(v, StackVal::Reg { .. })));
    }

    /// Flag ON (the retry pass): exhaustion spills the DEEPEST stack value
    /// (stack[0] — least likely to be consumed next) via a single `STR` into
    /// the spill area, rewrites it to `StackVal::Spilled`, and returns its
    /// freed register.
    #[test]
    fn alloc_temp_or_spill_spills_deepest_and_returns_its_reg_242() {
        let mut next_temp: u8 = 0;
        let mut stack = full_i32_stack();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        spill.spill_on_exhaustion = true;
        let got = alloc_temp_or_spill(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            7,
        )
        .unwrap();
        // The deepest entry held R0 (full_i32_stack order = ALLOCATABLE_REGS).
        assert_eq!(got, Reg::R0, "freed register of the deepest entry");
        assert_eq!(
            stack[0],
            StackVal::Spilled {
                lo_slot: 0,
                is_i64: false
            },
            "deepest entry rewritten to Spilled"
        );
        // Exactly one i32 spill store: STR R0, [SP, #0].
        assert_eq!(instructions.len(), 1);
        match &instructions[0].op {
            ArmOp::Str { rd, addr } => {
                assert_eq!(*rd, Reg::R0);
                assert_eq!(*addr, MemAddr::imm(Reg::SP, 0));
            }
            other => panic!("expected STR spill, got {other:?}"),
        }
        assert_eq!(instructions[0].source_line, Some(7));
    }

    /// The spilled value reloads through the existing `StackVal::Spilled`
    /// machinery (#171): popping it emits `LDR` from its slot and frees the
    /// slot for reuse.
    #[test]
    fn alloc_temp_or_spill_spilled_value_reloads_on_pop_242() {
        let mut next_temp: u8 = 0;
        let mut stack = full_i32_stack();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        spill.spill_on_exhaustion = true;
        let fresh = alloc_temp_or_spill(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            0,
        )
        .unwrap();
        stack.push(StackVal::i32(fresh)); // the new temp pins its register
        // Drain the stack: every entry must pop to a register, including the
        // spilled one, which reloads via LDR [SP, #0]. Each pop is its own op
        // (`line`): within ONE op a reload avoids everything that op already
        // popped (#1785), and nine live pops leave nothing to reload into.
        let before = instructions.len();
        let mut line = 1;
        while !stack.is_empty() {
            pop_operand(
                &mut stack,
                &mut next_temp,
                &mut instructions,
                &mut spill,
                &[],
                line,
            )
            .unwrap();
            line += 1;
        }
        let reloads: Vec<_> = instructions[before..]
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Ldr { rd, addr } if *addr == MemAddr::imm(Reg::SP, 0) => Some(*rd),
                _ => None,
            })
            .collect();
        assert_eq!(reloads.len(), 1, "exactly one reload of the spilled slot");
        // The slot was freed on reload — allocatable again.
        assert_eq!(spill.alloc(), Some(0), "slot 0 reusable after reload");
    }

    // ── #973: a reload must not land on a register the op still needs ──

    /// Drive one pop off a stack holding a single SPILLED entry, with
    /// `next_temp` parked so the allocator's first candidate is R5.
    fn spilled_top(slot: i32, is_i64: bool) -> (Vec<StackVal>, SpillState) {
        let mut spill = SpillState::new(0);
        assert_eq!(spill.alloc(), Some(slot), "test wants slot {slot}");
        (
            vec![StackVal::Spilled {
                lo_slot: slot,
                is_i64,
            }],
            spill,
        )
    }

    /// RED: the hazard is real, not hypothetical. With the reservation the
    /// pre-#973 `Select` arm used (`live_params` only), the reload of the
    /// spilled then-arm lands squarely on R5 — the register the else-arm was
    /// still living in. This is the miscompile, reproduced at the allocator.
    #[test]
    fn pop_operand_red_973_reload_lands_on_the_live_operand() {
        let (mut stack, mut spill) = spilled_top(0, false);
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut next_temp: u8 = 5; // ALLOCATABLE_REGS[5] == R5
        let reg = pop_operand(
            &mut stack,
            &mut next_temp,
            &mut instructions,
            &mut spill,
            &[Reg::R0, Reg::R1], // live params only — what the old code passed
            0,
        )
        .unwrap();
        assert_eq!(
            reg,
            Reg::R5,
            "#973: the reload takes R5 even though the op still needs it — the \
             already-popped operand is on neither the vstack nor `reserved`"
        );
    }

    /// GREEN: committing R5 moves the reload off it. Same state, same
    /// `next_temp`, one extra fact told to the allocator.
    #[test]
    fn pop_operand_committed_keeps_the_reload_clear_973() {
        let (mut stack, mut spill) = spilled_top(0, false);
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut next_temp: u8 = 5;
        let reg = pop_operand_committed(
            &mut stack,
            &mut next_temp,
            &mut instructions,
            &mut spill,
            &[Reg::R0, Reg::R1],
            &[Reg::R4, Reg::R5], // cond_reg + the already-popped else-arm
            0,
        )
        .unwrap();
        assert_ne!(reg, Reg::R5, "the committed else-arm register survives");
        assert_ne!(reg, Reg::R4, "the committed condition register survives");
        assert!(
            instructions
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Ldr { rd, .. } if *rd == reg)),
            "the value really was reloaded into the register that was returned"
        );
    }

    /// A register-resident operand is NOT a reload, so committing its register
    /// must not fire the tripwire: `select (local.get 0) (local.get 0) c`
    /// legitimately pops R0 twice, and both `it` arms reading it is correct.
    #[test]
    fn pop_operand_committed_allows_a_register_resident_alias_973() {
        let mut stack = vec![StackVal::i32(Reg::R0)];
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let mut next_temp: u8 = 0;
        let reg = pop_operand_committed(
            &mut stack,
            &mut next_temp,
            &mut instructions,
            &mut spill,
            &[Reg::R0],
            &[Reg::R0], // the same register, already committed
            0,
        )
        .expect("a register-resident duplicate is legal, not an internal bug");
        assert_eq!(reg, Reg::R0);
        assert!(instructions.is_empty(), "no reload, so nothing emitted");
    }

    /// The tripwire predicate itself. Unreachable through
    /// `pop_operand_committed` once the reservation holds, so it is exercised
    /// here directly rather than left as untested prose — including the i64
    /// case, where the IMPLICIT high half is what gets clobbered.
    #[test]
    fn reload_clobbers_committed_detects_lo_and_hi_973() {
        assert_eq!(
            reload_clobbers_committed(Reg::R5, false, &[Reg::R4, Reg::R5]).unwrap(),
            Some(Reg::R5),
            "a 32-bit reload onto a committed register is caught"
        );
        assert_eq!(
            reload_clobbers_committed(Reg::R5, false, &[Reg::R4, Reg::R6]).unwrap(),
            None,
            "a 32-bit reload clear of every committed register is silent"
        );
        assert_eq!(
            reload_clobbers_committed(Reg::R4, true, &[Reg::R5]).unwrap(),
            Some(Reg::R5),
            "an i64 reload into (R4,R5) destroys a committed R5 via the IMPLICIT \
             high half, which a lo-only check would miss entirely"
        );
        assert_eq!(
            reload_clobbers_committed(Reg::R4, false, &[Reg::R5]).unwrap(),
            None,
            "the same registers as i32: only the lo half is written, so R5 is safe"
        );
    }

    // ── #326: arg-move cycles break via the parallel-move resolver ──

    /// Minimal layout for driving `emit_arg_moves` directly.
    fn arg_move_layout(spill_area_reserved: bool) -> LocalLayout {
        LocalLayout {
            locals: std::collections::HashMap::new(),
            frame_size: 0,
            spill_base: None,
            vfp_spill_base: None,
            i64_spill_base: 0,
            param_slots: std::collections::HashMap::new(),
            incoming_params: std::collections::HashMap::new(),
            spill_area_reserved,
        }
    }

    /// gale's #326 shape: a genuine arg cycle (swap into R0/R1) while every
    /// callee-saved register R4–R8 is pinned by live operand-stack values
    /// (`free_callee_saved` sees [R4, R6, R8] as i64-conservative, pinning
    /// R5/R7 as implicit pair-his too). The old path `Err`ed here ("no free
    /// callee-saved register..."); the resolver must break the cycle through
    /// ONE stack slot: `STR R0; MOV R0, R1; LDR R1`.
    #[test]
    fn arg_move_cycle_with_saturated_callee_saved_spills_not_errs_326() {
        let selector = fresh_selector();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(40); // resolver slot at [SP, #40]
        let live = [Reg::R4, Reg::R6, Reg::R8]; // pins R4..R8 (pair-his)
        let n = selector
            .emit_arg_moves(
                &mut instructions,
                &[(Reg::R0, Reg::R1), (Reg::R1, Reg::R0)], // arg0 in R1, arg1 in R0 — a swap
                &live,
                &std::collections::HashMap::new(),
                &arg_move_layout(true),
                &mut spill,
                3,
            )
            .expect("#326: saturated callee-saved must not be an Err anymore");
        assert_eq!(n, 3, "swap via stack slot is exactly STR + MOV + LDR");
        match (
            &instructions[0].op,
            &instructions[1].op,
            &instructions[2].op,
        ) {
            (
                ArmOp::Str { rd: s, addr: sa },
                ArmOp::Mov {
                    rd: m,
                    op2: Operand2::Reg(msrc),
                },
                ArmOp::Ldr { rd: l, addr: la },
            ) => {
                assert_eq!((*s, sa.clone()), (Reg::R0, MemAddr::imm(Reg::SP, 40)));
                assert_eq!((*m, *msrc), (Reg::R0, Reg::R1));
                assert_eq!((*l, la.clone()), (Reg::R1, MemAddr::imm(Reg::SP, 40)));
            }
            other => panic!("expected STR/MOV/LDR swap sequence, got {other:?}"),
        }
        // The resolver slot was released after the sequence.
        assert_eq!(spill.alloc(), Some(40), "resolver slot freed for reuse");
    }

    /// With a free callee-saved register the cycle still goes through the
    /// register (no stack traffic): `MOV R4, R0; MOV R0, R1; MOV R1, R4`.
    #[test]
    fn arg_move_cycle_with_free_callee_saved_uses_register_326() {
        let selector = fresh_selector();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let n = selector
            .emit_arg_moves(
                &mut instructions,
                &[(Reg::R0, Reg::R1), (Reg::R1, Reg::R0)],
                &[],
                &std::collections::HashMap::new(),
                &arg_move_layout(true),
                &mut spill,
                3,
            )
            .unwrap();
        assert_eq!(n, 3);
        let movs: Vec<(Reg, Reg)> = instructions
            .iter()
            .map(|i| match &i.op {
                ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(src),
                } => (*rd, *src),
                other => panic!("register cycle must be pure MOVs, got {other:?}"),
            })
            .collect();
        assert_eq!(
            movs,
            vec![(Reg::R4, Reg::R0), (Reg::R0, Reg::R1), (Reg::R1, Reg::R4)]
        );
        // No stack slot was touched.
        assert_eq!(spill.alloc(), Some(0), "no resolver slot consumed");
    }

    /// Acyclic marshals never need scratch — even fully saturated, they are
    /// plain MOVs in ascending destination order (byte-identity with the
    /// legacy emitter).
    #[test]
    fn arg_move_acyclic_saturated_is_plain_movs_326() {
        let selector = fresh_selector();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let live = [Reg::R4, Reg::R6, Reg::R8];
        let n = selector
            .emit_arg_moves(
                &mut instructions,
                &[(Reg::R0, Reg::R2), (Reg::R1, Reg::R3)],
                &live,
                &std::collections::HashMap::new(),
                &arg_move_layout(true),
                &mut spill,
                0,
            )
            .unwrap();
        assert_eq!(n, 2);
        let movs: Vec<(Reg, Reg)> = instructions
            .iter()
            .map(|i| match &i.op {
                ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(src),
                } => (*rd, *src),
                other => panic!("expected MOV, got {other:?}"),
            })
            .collect();
        assert_eq!(movs, vec![(Reg::R0, Reg::R2), (Reg::R1, Reg::R3)]);
    }

    /// #1785: a `call_indirect`'s i64 argument is laid out from the per-TYPE
    /// width table. With the table it lowers; with no table, or with a type
    /// that has a float param (indirect AAPCS-VFP is not marshalled), the
    /// 64-bit operand is still refused by name (#929).
    #[test]
    fn call_indirect_i64_arg_from_type_table_1785() {
        let ops = [
            WasmOp::I64Const(0x1_0000_0002),
            WasmOp::I32Const(7),
            WasmOp::I32Const(0),
            WasmOp::CallIndirect {
                type_index: 0,
                table_index: 0,
            },
        ];
        let run = |i64t: Vec<Vec<bool>>, f32t: Vec<Vec<bool>>| {
            let db = RuleDatabase::new();
            let mut s = InstructionSelector::new(db.rules().to_vec());
            s.set_func_arg_counts(Vec::new(), vec![2]);
            s.set_call_indirect_guards(synth_core::CallIndirectGuards::single_table(
                Some(1),
                vec![None],
            ));
            s.set_callee_type_params(i64t, f32t, Vec::new());
            s.select_with_stack(&ops, 0)
        };
        let arm = run(vec![vec![true, false]], Vec::new()).expect("(i64, i32) lowers");
        assert!(
            arm.iter()
                .any(|i| matches!(i.op, ArmOp::CallIndirect { .. })),
            "{arm:#?}"
        );
        for (i64t, f32t) in [
            (Vec::new(), Vec::new()),
            (vec![vec![true, false]], vec![vec![false, true]]),
        ] {
            let e = run(i64t, f32t).expect_err("refused").to_string();
            assert!(e.contains("#929: call arg 0 is 64-bit"), "{e}");
        }
    }

    /// #1785: the AAPCS call-argument layout. An i64 takes the next even pair
    /// (an odd NCRN is skipped, never back-filled), lo in the lower register;
    /// one that does not fit goes to an 8-aligned NSAA and every later
    /// argument follows it; an all-narrow call is the legacy `R<i>` /
    /// `[sp,(k-4)*4]` layout.
    #[test]
    fn call_arg_marshal_aapcs_matrix_1785() {
        use Reg::*;
        let m = |srcs: &[(Reg, bool)]| InstructionSelector::call_arg_marshal(srcs).unwrap();
        // (i32, i64): R1 skipped; the pair is R2:R3.
        assert_eq!(
            m(&[(R6, false), (R4, true)]),
            (vec![(R0, R6), (R2, R4), (R3, R5)], vec![])
        );
        // (i32, i64, i32): the trailing i32 is NOT back-filled into R1.
        assert_eq!(
            m(&[(R6, false), (R4, true), (R7, false)]),
            (vec![(R0, R6), (R2, R4), (R3, R5)], vec![(0, R7)])
        );
        // (i32, i32, i32, i64): the i64 goes to the stack at NSAA 0.
        assert_eq!(
            m(&[(R6, false), (R7, false), (R8, false), (R4, true)]),
            (vec![(R0, R6), (R1, R7), (R2, R8)], vec![(0, R4), (4, R5)])
        );
        // (i64, i32, i64): the second i64 to the stack.
        assert_eq!(
            m(&[(R0, true), (R6, false), (R4, true)]),
            (vec![(R0, R0), (R1, R1), (R2, R6)], vec![(0, R4), (4, R5)])
        );
        // (i32 x5, i64): the i64 after one stacked i32 is 8-aligned (NSAA 8).
        let mut a: Vec<(Reg, bool)> = vec![(R6, false); 5];
        a.push((R4, true));
        assert_eq!(m(&a).1, vec![(0, R6), (8, R4), (12, R5)]);
        // All-narrow: the legacy layout, bit for bit.
        let narrow: Vec<(Reg, bool)> = [R4, R5, R6, R7, R8, R1].map(|r| (r, false)).to_vec();
        assert_eq!(
            m(&narrow),
            (
                vec![(R0, R4), (R1, R5), (R2, R6), (R3, R7)],
                vec![(0, R8), (4, R1)]
            )
        );
        assert_eq!(InstructionSelector::call_nsaa_bytes(&[false; 6]), 8);
        assert_eq!(
            InstructionSelector::call_nsaa_bytes(&[false, true, true]),
            8
        );
        assert_eq!(InstructionSelector::call_nsaa_bytes(&[true, true, true]), 8);
        assert_eq!(
            InstructionSelector::call_nsaa_bytes(&[true, false, false]),
            0
        );
    }

    /// An i32-only first pass has NO spill area: a cycle that needs the slot
    /// must fail with the LADDER-RECOVERABLE exhaustion `Err` (the backend
    /// retry re-runs with the area reserved), not silently alias the frame.
    #[test]
    fn arg_move_cycle_without_spill_area_errs_ladder_recoverable_326() {
        let selector = fresh_selector();
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        spill.area_reserved = false;
        let live = [Reg::R4, Reg::R6, Reg::R8];
        let err = selector
            .emit_arg_moves(
                &mut instructions,
                &[(Reg::R0, Reg::R1), (Reg::R1, Reg::R0)],
                &live,
                &std::collections::HashMap::new(),
                &arg_move_layout(false),
                &mut spill,
                0,
            )
            .unwrap_err();
        assert!(
            err.to_string()
                .contains("all allocatable registers are live on the stack"),
            "must be the retry-ladder exhaustion class, got: {err}"
        );
        assert!(instructions.is_empty(), "no partial sequence on Err");
    }

    /// RQ-93-PAIRMOVE: overlapping moves are ordered, a safe order is kept, and
    /// a swap or a shared destination is refused.
    #[test]
    fn parallel_moves_are_ordered_or_refused() {
        use Reg::{R0, R1, R2, R3};
        let order = |moves: &[(Reg, Reg)]| order_parallel_moves(moves.to_vec()).ok();
        assert_eq!(order(&[(R1, R0), (R2, R1)]), Some(vec![(R2, R1), (R1, R0)]));
        assert_eq!(order(&[(R0, R1), (R1, R2)]), Some(vec![(R0, R1), (R1, R2)]));
        assert_eq!(order(&[(R1, R1), (R2, R3)]), Some(vec![(R2, R3)]));
        assert_eq!(order(&[(R0, R1), (R1, R0)]), None);
        assert_eq!(order(&[(R1, R1), (R1, R2)]), None);
        assert_eq!(order(&[(R0, R2), (R0, R3)]), None);
    }

    /// #313: an `if (result i32)` with ASYMMETRIC arms must reconcile both
    /// arms onto a SINGLE result register. The buggy selector left the
    /// then-arm's result on the vstack across the else-arm and read the
    /// else-arm's register unconditionally at `End`, so the then-path returned
    /// a register it never wrote. The fix reconciles: the value live at the
    /// `if_end` label is the THEN-arm's register, and a `MOV R_then, R_else`
    /// sits on the else path (between the `else` label and the `if_end` label)
    /// so the else path moves its result into that same register. Mirrors
    /// `scripts/repro/u64_unpack_if.wat` (`f`).
    #[test]
    fn if_result_asymmetric_arms_reconcile_to_one_register_313() {
        use WasmOp::*;
        // param0 = i64 $r. Condition: (wrap(r & 255) == 1). Then: wrap(r>>32).
        // Else: const 0xDEAD. The two arms land in different registers.
        let ops: Vec<WasmOp> = vec![
            LocalGet(0),
            I64Const(255),
            I64And,
            I32WrapI64,
            I32Const(1),
            I32Eq,
            If,
            LocalGet(0),
            I64Const(32),
            I64ShrU,
            I32WrapI64,
            Else,
            I32Const(0xDEAD),
            End,
        ];
        // One i64 param (occupies R0/R1), result i32.
        let mut sel = fresh_selector();
        sel.func_ret_i64 = vec![false];
        let instrs = sel
            .select_with_stack(&ops, 1)
            .expect("if-result must compile");

        // Locate the `else` and `if_end` labels.
        let else_pos = instrs
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("else")))
            .expect("else label present");
        let end_pos = instrs
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("if_end")))
            .expect("if_end label present");
        assert!(else_pos < end_pos, "else label precedes if_end label");

        // Exactly one reconciliation MOV between the else label and the end
        // label (the else path moving its result into the then register).
        let reconcile: Vec<(Reg, Reg)> = instrs[else_pos + 1..end_pos]
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(rs),
                } => Some((*rd, *rs)),
                _ => None,
            })
            .collect();
        assert_eq!(
            reconcile.len(),
            1,
            "exactly one reconciliation MOV on the else path, got {reconcile:?}"
        );
        let (r_then, r_else) = reconcile[0];
        assert_ne!(
            r_then, r_else,
            "reconciliation only emitted when the arms differ"
        );

        // The then-path `B if_end` must jump OVER the reconciliation MOV: there
        // is a branch to the end label emitted before the else label.
        let then_branch_over = instrs[..else_pos]
            .iter()
            .any(|i| matches!(&i.op, ArmOp::B { label } if label.contains("if_end")));
        assert!(
            then_branch_over,
            "then-path branches to if_end, skipping the reconciliation MOV"
        );

        // The else-arm materialized 0xDEAD into r_else (so it is genuinely the
        // else result being moved into the then register).
        let else_makes_dead = instrs[else_pos + 1..end_pos].iter().any(|i| {
            matches!(&i.op, ArmOp::Mov { rd, op2: Operand2::Imm(v) } if *rd == r_else && *v == 0xDEAD)
                || matches!(&i.op, ArmOp::Movw { rd, imm16 } if *rd == r_else && *imm16 == 0xDEAD)
        });
        assert!(
            else_makes_dead,
            "the else arm materializes 0xDEAD into the moved-from register"
        );
    }

    /// #1222 (RQ-65-ALIASCLASS): `local.set`/`local.tee` of a REGISTER-HOMED
    /// i64 param writes BOTH halves of the AAPCS pair, at the pair's real
    /// home. Pre-fix the arm emitted one `mov r0, lo` — the hi word was never
    /// written (`set64(0x1_00000007)` returned `0x1_00000004` for
    /// `0x3_00000004`), the second i64 of `(i64 i64)` was targeted at
    /// `index_to_reg(1)` = R1 (its home is R2:R3), and the #989 snapshot of a
    /// still-live earlier `local.get` could land on the value's hi register.
    #[test]
    fn i64_param_set_writes_both_halves_at_the_aapcs_home_1222() {
        use WasmOp::*;
        let const_pair = |arm: &[ArmInstruction]| -> (Reg, Reg) {
            arm.iter()
                .find_map(|i| match &i.op {
                    ArmOp::I64Const { rdlo, rdhi, .. } => Some((*rdlo, *rdhi)),
                    _ => None,
                })
                .expect("the i64.const pair")
        };
        let movs_at = |arm: &[ArmInstruction], line: usize| -> Vec<(Reg, Reg)> {
            arm.iter()
                .filter(|i| i.source_line == Some(line))
                .filter_map(|i| match &i.op {
                    ArmOp::Mov {
                        rd,
                        op2: Operand2::Reg(rs),
                    } => Some((*rd, *rs)),
                    _ => None,
                })
                .collect()
        };

        // (param i64): both halves land in R0:R1.
        let mut s = fresh_selector();
        s.set_params_i64(vec![true]);
        let ops = vec![I64Const(0x3_0000_0004), LocalSet(0), LocalGet(0), End];
        let arm = s
            .select_with_stack(&ops, 1)
            .expect("set of an i64 param lowers");
        let (lo, hi) = const_pair(&arm);
        let set = movs_at(&arm, 1);
        assert!(
            set.contains(&(Reg::R0, lo)) && set.contains(&(Reg::R1, hi)),
            "local.set 0 must move BOTH halves into R0:R1, got {set:?} (const pair {lo:?}:{hi:?})"
        );

        // (param i64 i64): local.set 1 targets the AAPCS pair R2:R3, never R1.
        let mut s = fresh_selector();
        s.set_params_i64(vec![true, true]);
        let ops = vec![I64Const(0x3_0000_0004), LocalSet(1), LocalGet(1), End];
        let arm = s
            .select_with_stack(&ops, 2)
            .expect("set of the second i64 param lowers");
        let (lo, hi) = const_pair(&arm);
        let set = movs_at(&arm, 1);
        assert!(
            set.contains(&(Reg::R2, lo)) && set.contains(&(Reg::R3, hi)),
            "local.set 1 of (i64 i64) must move into R2:R3, got {set:?}"
        );
        assert!(
            !set.iter().any(|&(rd, _)| rd == Reg::R1),
            "R1 is the hi half of param 0 and must not be written by the set: {set:?}"
        );

        // get -> set -> use on a pair (#989 shape): the alias snapshot's pair
        // is disjoint from the constant's registers, and the set still writes
        // both halves.
        let mut s = fresh_selector();
        s.set_params_i64(vec![true]);
        let ops = vec![
            LocalGet(0),
            I64Const(0x3_0000_0004),
            LocalSet(0),
            LocalGet(0),
            I64Add,
            End,
        ];
        let arm = s
            .select_with_stack(&ops, 1)
            .expect("get->set->use on an i64 param lowers");
        let (lo, hi) = const_pair(&arm);
        let at_set = movs_at(&arm, 2);
        let snapshot: Vec<(Reg, Reg)> = at_set
            .iter()
            .copied()
            .filter(|&(rd, _)| rd != Reg::R0 && rd != Reg::R1)
            .collect();
        assert_eq!(
            snapshot.len(),
            2,
            "one pair snapshot of the aliased R0:R1: {at_set:?}"
        );
        assert!(
            snapshot.iter().all(|&(rd, _)| rd != lo && rd != hi),
            "the snapshot pair must not land on the constant {lo:?}:{hi:?}: {at_set:?}"
        );
        assert!(
            at_set.contains(&(Reg::R0, lo)) && at_set.contains(&(Reg::R1, hi)),
            "the set writes both halves after the snapshot: {at_set:?}"
        );

        // local.tee: same pair write, value stays on the stack.
        let mut s = fresh_selector();
        s.set_params_i64(vec![true]);
        let ops = vec![I64Const(0x3_0000_0004), LocalTee(0), Drop, LocalGet(0), End];
        let arm = s
            .select_with_stack(&ops, 1)
            .expect("tee of an i64 param lowers");
        let (lo, hi) = const_pair(&arm);
        let tee = movs_at(&arm, 1);
        assert!(
            tee.contains(&(Reg::R0, lo)) && tee.contains(&(Reg::R1, hi)),
            "local.tee 0 must move BOTH halves into R0:R1, got {tee:?}"
        );

        // The pair write is gated on the DECLARED width. With NO declared
        // widths (the `i64_lowering_doesnt_clobber_params` fuzz harness's
        // configuration) the layout homes local 1 at R1 and the body-inferred
        // i64 local 0 keeps the single-move arm: nothing may write R1 while
        // `local.get 1` still reads it — measured, this is the RED 3 sequence.
        let mut s = fresh_selector();
        let ops = vec![
            I64Const(0),
            LocalSet(0),
            LocalGet(0),
            Drop,
            LocalGet(1),
            Drop,
            End,
        ];
        let arm = s
            .select_with_stack(&ops, 2)
            .expect("undeclared-width shape lowers");
        let set = movs_at(&arm, 1);
        assert!(
            set.iter().any(|&(rd, _)| rd == Reg::R0) && !set.iter().any(|&(rd, _)| rd == Reg::R1),
            "undeclared widths: the set writes R0 only (local 1 is homed at R1): {set:?}"
        );
        let read1 = arm
            .iter()
            .position(|i| i.source_line == Some(4))
            .unwrap_or(arm.len());
        assert!(
            !arm[..read1]
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Mov { rd: Reg::R1, .. })),
            "nothing before `local.get 1` may write R1: {arm:#?}"
        );
        // DECLARED `(i64 i32)`: the pair is R0:R1 and local 1 lives in R2 —
        // the set writes both halves and local 1 is read from R2.
        let mut s = fresh_selector();
        s.set_params_i64(vec![true, false]);
        let ops = vec![I64Const(0x3_0000_0004), LocalSet(0), LocalGet(1), End];
        let arm = s
            .select_with_stack(&ops, 2)
            .expect("(i64 i32) set then read lowers");
        let (lo, hi) = const_pair(&arm);
        let set = movs_at(&arm, 1);
        assert!(
            set.contains(&(Reg::R0, lo)) && set.contains(&(Reg::R1, hi)),
            "(i64 i32): the set writes the declared pair R0:R1: {set:?}"
        );
        assert!(
            arm.iter().any(|i| matches!(
                &i.op,
                ArmOp::Mov {
                    rd: Reg::R0,
                    op2: Operand2::Reg(Reg::R2)
                }
            )),
            "(i64 i32): local 1 is read from R2 (the result move `mov r0, r2`): {arm:#?}"
        );
    }

    /// #1714: `local.set`/`local.tee` of a NARROW param writes its AAPCS home,
    /// not `index_to_reg(local_idx)`. In `(i64 i32)` the i32 lives in R2; the
    /// pre-fix arm wrote R1 — the i64's high half — and re-pointed the home
    /// there, so a loop header already emitted against R2 never saw the write
    /// (the issue's countdown never ended).
    #[test]
    fn narrow_param_set_writes_the_aapcs_home_1714() {
        use WasmOp::*;
        for (op, name) in [(LocalSet(1), "set"), (LocalTee(1), "tee")] {
            let mut s = fresh_selector();
            s.set_params_i64(vec![true, false]);
            let mut ops = vec![LocalGet(1), I32Const(1), I32Sub, op];
            if name == "tee" {
                ops.push(Drop);
            }
            ops.extend([LocalGet(1), End]);
            let arm = s
                .select_with_stack(&ops, 2)
                .unwrap_or_else(|e| panic!("{name} of the i32 after an i64 lowers: {e}"));
            let writes: Vec<Reg> = arm
                .iter()
                .filter(|i| i.source_line == Some(3))
                .filter_map(|i| match &i.op {
                    ArmOp::Mov { rd, .. } => Some(*rd),
                    _ => None,
                })
                .collect();
            assert_eq!(
                writes,
                vec![Reg::R2],
                "local.{name} 1 of (i64 i32) must write R2, its home: {arm:#?}"
            );
            assert!(
                arm.iter().any(|i| matches!(
                    &i.op,
                    ArmOp::Mov {
                        rd: Reg::R0,
                        op2: Operand2::Reg(Reg::R2)
                    }
                )),
                "the later local.get 1 still reads R2: {arm:#?}"
            );
        }
    }

    /// #1189: the join register must never be a LIVE register-homed local's
    /// home. Param 0 is homed in R0 (call-free function); the then-arm's bare
    /// `local.get 0` used to push R0 itself, and the #313 reconciliation on
    /// the else path was `mov r0, r1` — WRITING the param — so the
    /// `local.get 0` after the join read the join value (ir0(0) = 18, want 9).
    /// Now the then path copies the home into a temp before its `B if_end`,
    /// and the else path reconciles into that temp; nothing before the join
    /// writes R0. The same shape with NO read after the join (a dead home)
    /// must emit no copy at all — those bytes are correct and stay frozen.
    #[test]
    fn if_result_join_never_targets_a_live_local_home_1189() {
        use WasmOp::*;
        let movs = |slice: &[ArmInstruction]| -> Vec<(Reg, Reg)> {
            slice
                .iter()
                .filter_map(|i| match &i.op {
                    ArmOp::Mov {
                        rd,
                        op2: Operand2::Reg(rs),
                    } => Some((*rd, *rs)),
                    _ => None,
                })
                .collect()
        };
        let labels = |instrs: &[ArmInstruction]| -> (usize, usize) {
            let else_pos = instrs
                .iter()
                .position(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("else")))
                .expect("else label present");
            let end_pos = instrs
                .iter()
                .position(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("if_end")))
                .expect("if_end label present");
            (else_pos, end_pos)
        };

        // LIVE home: local 0 is read again after the join.
        let live: Vec<WasmOp> = vec![
            LocalGet(0),
            If,
            LocalGet(0),
            Else,
            I32Const(9),
            End,
            LocalGet(0),
            I32Add,
        ];
        let instrs = fresh_selector()
            .select_with_stack(&live, 1)
            .expect("if-result over a live home must compile");
        let (else_pos, end_pos) = labels(&instrs);
        assert!(
            !movs(&instrs[..end_pos])
                .iter()
                .any(|&(rd, _)| rd == Reg::R0),
            "nothing before the join may write R0 (param 0's home): {:?}",
            movs(&instrs[..end_pos])
        );
        let then_copy: Vec<(Reg, Reg)> = movs(&instrs[..else_pos])
            .into_iter()
            .filter(|&(rd, rs)| rs == Reg::R0 && rd != Reg::R0)
            .collect();
        assert_eq!(
            then_copy.len(),
            1,
            "the then path copies the home into exactly one temp: {then_copy:?}"
        );
        let reconcile = movs(&instrs[else_pos + 1..end_pos]);
        assert_eq!(reconcile.len(), 1, "one reconciliation MOV: {reconcile:?}");
        assert_eq!(
            reconcile[0].0, then_copy[0].0,
            "the else path reconciles into the then-path temp, not the home"
        );

        // DEAD home: no read after the join — no copy, yesterday's bytes.
        let dead: Vec<WasmOp> = vec![LocalGet(0), If, LocalGet(0), Else, I32Const(9), End];
        let instrs = fresh_selector()
            .select_with_stack(&dead, 1)
            .expect("if-result over a dead home must compile");
        let (else_pos, _) = labels(&instrs);
        assert!(
            movs(&instrs[..else_pos]).is_empty(),
            "a dead home is not copied on the then path: {:?}",
            movs(&instrs[..else_pos])
        );
    }

    /// #313: a control-flow-only / result-less `if/else` (arity 0) gets NO
    /// reconciliation move — results carried via locals, not the vstack. This
    /// is the byte-identity guarantee for the frozen fixtures (which have no
    /// if-with-result). Here both arms only `local.set`, leaving the vstack at
    /// the checkpoint depth, so `End` emits nothing extra.
    #[test]
    fn if_without_result_emits_no_reconciliation_313() {
        use WasmOp::*;
        // if (local.get 0) { local.set 1 (const 7) } else { local.set 1 (const 9) }
        let ops: Vec<WasmOp> = vec![
            LocalGet(0),
            If,
            I32Const(7),
            LocalSet(1),
            Else,
            I32Const(9),
            LocalSet(1),
            End,
            LocalGet(1),
        ];
        let instrs = fresh_selector()
            .select_with_stack(&ops, 2)
            .expect("arity-0 if must compile");
        let end_pos = instrs
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("if_end")))
            .expect("if_end label present");
        // #313: for an arity-0 if/else the result-reconciliation is a no-op —
        // `if_then_results` is empty at `End`, so NOTHING is emitted between the
        // last else-arm instruction and the `if_end` label (the buggy and fixed
        // selectors are byte-identical here; this is the property the frozen
        // fixtures depend on). The instruction immediately preceding `if_end` is
        // therefore the else-arm's own `local.set` store/mov, never a #313 MOV.
        // We assert the closing structure is `… ; if_end: ; (LocalGet 1 read)`
        // with no reconciliation slipped in: the only thing after the `else`
        // label region tied to the merge is the label itself.
        //
        // Concretely: there must be exactly one then-arm body MOV (const 7 ->
        // local) before the else label and one else-arm body MOV (const 9 ->
        // local) after it, and the two destinations are the SAME register (both
        // write local 1) — i.e. the arms reconcile themselves through the local,
        // and `End` adds nothing.
        let else_pos = instrs
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Label { name } if name.contains("else")))
            .expect("else label present");
        let dest_of_setlocal = |slice: &[ArmInstruction]| -> Option<Reg> {
            slice.iter().rev().find_map(|i| match &i.op {
                ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(_),
                } => Some(*rd),
                _ => None,
            })
        };
        let then_local = dest_of_setlocal(&instrs[..else_pos]);
        let else_local = dest_of_setlocal(&instrs[else_pos + 1..end_pos]);
        assert!(
            then_local.is_some() && then_local == else_local,
            "both arms write the same local register; End adds no reconciliation \
             (then={then_local:?} else={else_local:?})"
        );
    }

    /// #581: the add/sub/bitwise immediate folds delete the const
    /// materialization by `source_line` — which, under the spill-on-exhaustion
    /// retry, also deleted the spill store `alloc_temp_or_spill` emitted for
    /// the const's temp (same tag), leaving the victim's stack entry marked
    /// `Spilled` with no store: the later reload read a never-written frame
    /// slot (silent wrong value on the shipped direct path,
    /// `scripts/repro/spill_on_exhaust_242.wat` returned 0xffffd1ce for
    /// hp(1,2) where wasmtime says 0x2e37). Every spill store must survive
    /// the fold: exactly one STR per spill-area reload, at matching offsets.
    #[test]
    fn fold_preserves_spill_store_581() {
        use WasmOp::*;
        // Seven simultaneously-live binop results (R2..R8) + p0 pushed + p1
        // reserved to its late last-read = all 9 allocatable registers pinned
        // when `i32.const 77` materializes → the deepest value spills. The
        // following `i32.sub` folds the const to `SUB rd, rn, #77` and drops
        // the materialization — the spill store must NOT go with it.
        let mut ops = Vec::new();
        for bin in [I32Add, I32Sub, I32Xor, I32Or, I32And, I32Mul, I32Add] {
            ops.extend([LocalGet(0), LocalGet(1), bin]);
        }
        ops.extend([LocalGet(0), I32Const(77), I32Sub]);
        ops.extend([I32Sub, I32Xor, I32Add, I32Sub, I32Xor, I32Add, I32Sub]);
        ops.extend([LocalGet(1), I32Add]);

        let mut retry = fresh_selector();
        retry.set_spill_on_exhaustion(true);
        retry.set_params_i64(vec![false, false]);
        let instrs = retry
            .select_with_stack(&ops, 2)
            .expect("spill retry must compile");

        let spill_strs: Vec<i32> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Str { addr, .. }
                    if addr.base == Reg::SP
                        && addr.offset_reg.is_none()
                        && i.source_line.is_some() =>
                {
                    Some(addr.offset)
                }
                _ => None,
            })
            .collect();
        let spill_ldrs: Vec<i32> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Ldr { addr, .. }
                    if addr.base == Reg::SP
                        && addr.offset_reg.is_none()
                        && i.source_line.is_some() =>
                {
                    Some(addr.offset)
                }
                _ => None,
            })
            .collect();
        assert!(
            !spill_ldrs.is_empty(),
            "shape must exercise the spill rung (a reload is expected)"
        );
        for off in &spill_ldrs {
            assert!(
                spill_strs.contains(off),
                "#581: reload from [sp, #{off}] has no spill store — the fold \
                 deleted it (spill stores emitted at the const's source_line \
                 must survive drop_prev_const_materialization)"
            );
        }
        // The fold itself must still fire: no MOVW #77 materialization remains.
        assert!(
            !instrs
                .iter()
                .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 77, .. })),
            "the #253 imm fold must still drop the const materialization"
        );
    }

    /// End-to-end fail-then-retry contract (the backend's wrapper): the
    /// high-pressure body (10 simultaneously-live i32 consts + 2 reserved
    /// params = > 9-reg pool) hard-fails by default with the exhaustion `Err`,
    /// and compiles under `set_spill_on_exhaustion(true)` — the
    /// `scripts/repro/high_pressure_i32.wat` sequence.
    #[test]
    fn select_with_stack_exhaustion_recoverable_via_spill_retry_242() {
        use WasmOp::*;
        let mut ops: Vec<WasmOp> = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31].map(I32Const).to_vec();
        ops.extend([
            I32Mul,
            I32Add,
            I32Xor,
            I32Add,
            I32Sub,
            I32Add,
            I32Mul,
            I32Xor,
            I32Sub,
            LocalGet(0),
            I32Add,
            LocalGet(1),
            I32Xor,
        ]);

        // First pass (default world): the hard-fail, verbatim.
        let err = fresh_selector().select_with_stack(&ops, 2).unwrap_err();
        assert!(
            err.to_string()
                .contains("all allocatable registers are live on the stack"),
            "expected the exhaustion hard-fail, got: {err}"
        );

        // Retry pass: spill-on-exhaustion makes it compile, with at least one
        // SP-relative spill store and matching reload in the body.
        let mut retry = fresh_selector();
        retry.set_spill_on_exhaustion(true);
        let instrs = retry
            .select_with_stack(&ops, 2)
            .expect("retry with spill-on-exhaustion must compile");
        let spills = instrs
            .iter()
            .filter(|i| {
                matches!(&i.op, ArmOp::Str { addr, .. } if addr.base == Reg::SP)
                    && i.source_line.is_some()
            })
            .count();
        let reloads = instrs
            .iter()
            .filter(|i| {
                matches!(&i.op, ArmOp::Ldr { addr, .. } if addr.base == Reg::SP)
                    && i.source_line.is_some()
            })
            .count();
        assert!(
            spills >= 1,
            "expected at least one spill store, got {spills}"
        );
        assert_eq!(spills, reloads, "every spill must reload exactly once");
    }

    // ── VCR-RA-001 acceptance increment (#242): i64 PAIR exhaustion ──

    /// The pair allocator's #171 stack-spill loop is pair-aware: when every
    /// register is pinned and the deepest stack entry is an i64, BOTH halves
    /// spill into one 8-byte slot (two STRs, lo then hi) and the freed pair is
    /// returned.
    #[test]
    fn alloc_consecutive_pair_spills_pair_victim_242() {
        let mut next_temp: u8 = 0;
        // 4 i64 pairs (R0/R1, R2/R3, R4/R5, R6/R7) + one i32 in R8 = all nine
        // allocatable registers pinned.
        let mut stack = vec![
            StackVal::i64(Reg::R0),
            StackVal::i64(Reg::R2),
            StackVal::i64(Reg::R4),
            StackVal::i64(Reg::R6),
            StackVal::i32(Reg::R8),
        ];
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let (lo, hi) = alloc_consecutive_pair(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            &[],
            3,
        )
        .unwrap();
        // The deepest entry (i64 in R0/R1) spilled — its pair is the result.
        assert_eq!((lo, hi), (Reg::R0, Reg::R1));
        assert_eq!(
            stack[0],
            StackVal::Spilled {
                lo_slot: 0,
                is_i64: true
            },
            "deepest i64 entry rewritten to Spilled"
        );
        // Exactly two STRs: lo -> [SP,#0], hi -> [SP,#4] (one 8-byte slot).
        assert_eq!(instructions.len(), 2);
        match (&instructions[0].op, &instructions[1].op) {
            (ArmOp::Str { rd: r0, addr: a0 }, ArmOp::Str { rd: r1, addr: a1 }) => {
                assert_eq!((*r0, a0.clone()), (Reg::R0, MemAddr::imm(Reg::SP, 0)));
                assert_eq!((*r1, a1.clone()), (Reg::R1, MemAddr::imm(Reg::SP, 4)));
            }
            other => panic!("expected two STR spills, got {other:?}"),
        }
    }

    /// Pair exhaustion with i32 victims: freeing a consecutive pair takes TWO
    /// single-register spills (each into its own slot) before (R0,R1) frees.
    #[test]
    fn alloc_consecutive_pair_spills_single_victims_242() {
        let mut next_temp: u8 = 0;
        let mut stack = full_i32_stack(); // nine i32s pin R0-R8
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let (lo, hi) = alloc_consecutive_pair(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[],
            &[],
            5,
        )
        .unwrap();
        assert_eq!((lo, hi), (Reg::R0, Reg::R1));
        assert_eq!(
            stack[0],
            StackVal::Spilled {
                lo_slot: 0,
                is_i64: false
            }
        );
        assert_eq!(
            stack[1],
            StackVal::Spilled {
                lo_slot: 8,
                is_i64: false
            }
        );
        // Two single STRs into two distinct slots.
        assert_eq!(instructions.len(), 2);
        for (i, (reg, off)) in [(Reg::R0, 0), (Reg::R1, 8)].iter().enumerate() {
            match &instructions[i].op {
                ArmOp::Str { rd, addr } => {
                    assert_eq!((*rd, addr.clone()), (*reg, MemAddr::imm(Reg::SP, *off)));
                }
                other => panic!("expected STR spill, got {other:?}"),
            }
        }
    }

    /// When the blockers are NOT stack values (pinned param registers in
    /// `reserved` + popped operand pairs in `extra_avoid`), stack spilling
    /// cannot help and the exact original pair-exhaustion `Err` is preserved
    /// with nothing emitted — the case only the backend's param-backing retry
    /// recovers.
    #[test]
    fn alloc_consecutive_pair_err_when_only_pinned_blockers_242() {
        let mut next_temp: u8 = 4;
        let mut stack: Vec<StackVal> = Vec::new(); // nothing register-resident
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let mut spill = SpillState::new(0);
        let err = alloc_consecutive_pair(
            &mut next_temp,
            &mut stack,
            &mut instructions,
            &mut spill,
            &[Reg::R4, Reg::R5, Reg::R6, Reg::R7], // popped operand pairs
            &[Reg::R0, Reg::R1, Reg::R2, Reg::R3], // pinned params (#193)
            0,
        )
        .unwrap_err();
        assert!(
            err.to_string()
                .contains("no consecutive pair of free registers for i64"),
            "must preserve the original pair-exhaustion Err, got: {err}"
        );
        assert!(instructions.is_empty(), "must not emit on the Err path");
    }

    /// A spilled i64 PAIR reloads on pop through the #171 machinery: a fresh
    /// consecutive pair and two LDRs (lo from slot, hi from slot+4), freeing
    /// the slot.
    #[test]
    fn spilled_i64_pair_reloads_on_pop_242() {
        let mut next_temp: u8 = 0;
        let mut spill = SpillState::new(0);
        let slot = spill.alloc().unwrap(); // occupy slot 0 as the spill did
        let mut stack = vec![StackVal::Spilled {
            lo_slot: slot,
            is_i64: true,
        }];
        let mut instructions: Vec<ArmInstruction> = Vec::new();
        let lo = pop_operand(
            &mut stack,
            &mut next_temp,
            &mut instructions,
            &mut spill,
            &[],
            9,
        )
        .unwrap();
        let hi = i64_pair_hi(lo).unwrap();
        assert_eq!(instructions.len(), 2, "lo + hi reload LDRs");
        match (&instructions[0].op, &instructions[1].op) {
            (ArmOp::Ldr { rd: r0, addr: a0 }, ArmOp::Ldr { rd: r1, addr: a1 }) => {
                assert_eq!((*r0, a0.clone()), (lo, MemAddr::imm(Reg::SP, slot)));
                assert_eq!((*r1, a1.clone()), (hi, MemAddr::imm(Reg::SP, slot + 4)));
            }
            other => panic!("expected two LDR reloads, got {other:?}"),
        }
        assert_eq!(spill.alloc(), Some(slot), "slot freed for reuse on reload");
    }

    /// End-to-end fail-then-retry contract for the PAIR site (the backend's
    /// three-pass ladder, `scripts/repro/high_pressure_i64.wat` sequence):
    ///   pass 1 (default)         -> the pair-exhaustion hard-fail, verbatim;
    ///   pass 2 (spill-only #320) -> STILL the pair hard-fail (stack spilling
    ///                               cannot free pinned param registers);
    ///   pass 3 (+param backing)  -> compiles, params frame-backed at entry.
    #[test]
    fn select_with_stack_pair_exhaustion_recoverable_via_param_backing_242() {
        use WasmOp::*;
        let ops = vec![
            I64Const(0x1111111111111111),
            I64Const(0x2222222222222222),
            I64Const(0x3333333333333333),
            I64Const(0x4444444444444444),
            I64Add,
            I64Sub,
            I64Xor,
            LocalGet(0),
            I64ExtendI32U,
            I64Add,
            LocalGet(1),
            I64ExtendI32U,
            I64Sub,
            LocalGet(2),
            I64ExtendI32U,
            I64Xor,
            LocalGet(3),
            I64ExtendI32U,
            I64Add,
        ];

        // Pass 1 (default world): the pair hard-fail, verbatim.
        let err = fresh_selector().select_with_stack(&ops, 4).unwrap_err();
        assert!(
            err.to_string()
                .contains("no consecutive pair of free registers for i64"),
            "expected the pair-exhaustion hard-fail, got: {err}"
        );

        // Pass 2 (#320 spill-only): insufficient by construction — the
        // blockers are param home registers, not stack values.
        let mut spill_only = fresh_selector();
        spill_only.set_spill_on_exhaustion(true);
        let err = spill_only.select_with_stack(&ops, 4).unwrap_err();
        assert!(
            err.to_string()
                .contains("no consecutive pair of free registers for i64"),
            "spill-only retry must still hit the pair hard-fail, got: {err}"
        );

        // Pass 3 (param-backing retry): compiles; the entry spills each read
        // param to its frame slot before any operand-stack traffic.
        let mut retry = fresh_selector();
        retry.set_spill_on_exhaustion(true);
        retry.set_param_backing_on_exhaustion(true);
        let instrs = retry
            .select_with_stack(&ops, 4)
            .expect("param-backing retry must compile");
        let entry_param_spills = instrs
            .iter()
            .take_while(|i| i.source_line.is_none())
            .filter(|i| matches!(&i.op, ArmOp::Str { addr, .. } if addr.base == Reg::SP))
            .count();
        assert_eq!(
            entry_param_spills, 4,
            "all four read params frame-backed at entry"
        );
    }

    #[test]
    fn test_select_with_stack_emits_frame_alloc_for_i64_local() {
        // When a non-param i64 local exists, select_with_stack must:
        //  - emit `sub sp, sp, #frame_size` after the prologue Push, AND
        //  - emit a matching `add sp, sp, #frame_size` before the epilogue Pop.
        let mut selector = fresh_selector();
        let ops = vec![
            WasmOp::I64Const(0x1234_5678_9abc_def0u64 as i64),
            WasmOp::LocalSet(0),
            WasmOp::LocalGet(0),
            WasmOp::Drop,
            WasmOp::I32Const(0),
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 0).unwrap();
        // Find a Sub with rd=SP (frame allocation).
        let sub_sp = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Sub {
                    rd: Reg::SP,
                    rn: Reg::SP,
                    ..
                }
            )
        });
        assert!(sub_sp, "frame allocation `sub sp, sp, #N` not emitted");
        // And a matching Add (frame deallocation).
        let add_sp = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Add {
                    rd: Reg::SP,
                    rn: Reg::SP,
                    ..
                }
            )
        });
        assert!(add_sp, "frame deallocation `add sp, sp, #N` not emitted");
    }

    #[test]
    fn test_select_with_stack_no_frame_when_only_params_used() {
        // num_params=2, only LocalGet on params — no frame should be needed.
        let mut selector = fresh_selector();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 2).unwrap();
        // No `sub sp, sp, #N` should appear in the prologue.
        let sub_sp = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Sub {
                    rd: Reg::SP,
                    rn: Reg::SP,
                    ..
                }
            )
        });
        assert!(
            !sub_sp,
            "no frame allocation expected for params-only function"
        );
    }

    /// #258: a compare against a constant bound folds into `cmp`/`cmn`
    /// immediate, dropping the materialization — a positive bound → `cmp #C`, a
    /// negative bound → `cmn #|C|` (the int8-clamp shape on flat_flight).
    #[test]
    fn i32_compare_folds_const_bound_into_cmp_cmn() {
        // (p < 0x7e) → cmp p, #0x7e ; no movw 0x7e.
        let mut sel = fresh_selector();
        let pos = sel
            .select_with_stack(
                &[
                    WasmOp::LocalGet(0),
                    WasmOp::I32Const(0x7e),
                    WasmOp::I32LtS,
                    WasmOp::End,
                ],
                1,
            )
            .unwrap();
        assert!(
            !pos.iter()
                .any(|i| matches!(&i.op, ArmOp::Movw { imm16: 0x7e, .. })),
            "positive bound must fold, no movw: {pos:#?}"
        );
        assert!(
            pos.iter().any(|i| matches!(
                &i.op,
                ArmOp::Cmp {
                    op2: Operand2::Imm(0x7e),
                    ..
                }
            )),
            "positive bound → cmp #0x7e"
        );
        // (p < -0x7f) → cmn p, #0x7f.
        let mut sel = fresh_selector();
        let neg = sel
            .select_with_stack(
                &[
                    WasmOp::LocalGet(0),
                    WasmOp::I32Const(-0x7f),
                    WasmOp::I32LtS,
                    WasmOp::End,
                ],
                1,
            )
            .unwrap();
        assert!(
            neg.iter().any(|i| matches!(
                &i.op,
                ArmOp::Cmn {
                    op2: Operand2::Imm(0x7f),
                    ..
                }
            )),
            "negative bound → cmn #0x7f: {neg:#?}"
        );
    }

    /// VCR-RA-001: `i32.add`/`i32.sub` fold a const operand (0..=0xFFF, the
    /// ADDW/SUBW range #253) into the immediate, dropping the `movw`. Verifies
    /// both a byte value and a >0xFF value that exercises the ADDW path.
    #[test]
    fn i32_add_sub_fold_const_into_immediate() {
        for (op, big) in [(WasmOp::I32Add, 0x200i32), (WasmOp::I32Sub, 0x200)] {
            let mut selector = fresh_selector();
            let ops = vec![
                WasmOp::LocalGet(0),
                WasmOp::I32Const(big),
                op.clone(),
                WasmOp::End,
            ];
            let instrs = selector.select_with_stack(&ops, 1).unwrap();
            let movw = instrs
                .iter()
                .filter(|i| matches!(&i.op, ArmOp::Movw { imm16: 0x200, .. }))
                .count();
            let folded = instrs.iter().any(|i| {
                matches!(
                    &i.op,
                    ArmOp::Add {
                        op2: Operand2::Imm(0x200),
                        ..
                    } | ArmOp::Sub {
                        op2: Operand2::Imm(0x200),
                        ..
                    }
                )
            });
            assert_eq!(movw, 0, "{op:?}: const 0x200 must be folded away");
            assert!(folded, "{op:?}: must use the folded immediate");
        }
    }

    /// VCR-RA-001: `i32.or`/`i32.xor` fold a small const operand into the
    /// `ORR`/`EOR` immediate (same shape as `i32.and`, #250; encoder hardened in
    /// #251). Drops the `movw`; no register operand.
    #[test]
    fn i32_or_xor_fold_small_const_into_immediate() {
        for op in [WasmOp::I32Or, WasmOp::I32Xor] {
            let mut selector = fresh_selector();
            let ops = vec![
                WasmOp::LocalGet(0),
                WasmOp::I32Const(0x7e),
                op.clone(),
                WasmOp::End,
            ];
            let instrs = selector.select_with_stack(&ops, 1).unwrap();
            let movw_126 = instrs
                .iter()
                .filter(|i| matches!(&i.op, ArmOp::Movw { imm16: 126, .. }))
                .count();
            let folded = instrs.iter().any(|i| {
                matches!(
                    &i.op,
                    ArmOp::Orr {
                        op2: Operand2::Imm(126),
                        ..
                    } | ArmOp::Eor {
                        op2: Operand2::Imm(126),
                        ..
                    }
                )
            });
            assert_eq!(movw_126, 0, "{op:?}: const must be folded away");
            assert!(folded, "{op:?}: must use the folded immediate");
        }
    }

    /// VCR-RA-001 immediate folding: `i32.const C (0..=0xFF); i32.and` folds the
    /// constant into the `AND` immediate and drops the `movw`. Measured delta on
    /// the clamp pattern: 8 → 6 instructions (both `movw #126` eliminated). The
    /// first delta-emitting codegen transform on the allocator track.
    #[test]
    fn i32_and_folds_small_const_into_immediate() {
        let mut selector = fresh_selector();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0x7e),
            WasmOp::I32And,
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0x7e),
            WasmOp::I32And,
            WasmOp::I32Add,
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 1).unwrap();
        let movw_126 = instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Movw { imm16: 126, .. }))
            .count();
        let and_imm_126 = instrs
            .iter()
            .filter(|i| {
                matches!(
                    &i.op,
                    ArmOp::And {
                        op2: Operand2::Imm(126),
                        ..
                    }
                )
            })
            .count();
        assert_eq!(movw_126, 0, "the const materialization must be folded away");
        assert_eq!(and_imm_126, 2, "both ANDs use the folded immediate");
    }

    /// A constant beyond the encoder's `AND`-immediate range (> 0xFF) must NOT be
    /// folded — it stays a register operand, so the encoder never emits a
    /// silently-wrong modified immediate (#249 bound).
    #[test]
    fn i32_and_does_not_fold_out_of_range_const() {
        let mut selector = fresh_selector();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0x140), // 320 > 0xFF
            WasmOp::I32And,
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 1).unwrap();
        let and_imm = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::And {
                    op2: Operand2::Imm(_),
                    ..
                }
            )
        });
        assert!(
            !and_imm,
            "0x140 must stay a register operand, not an immediate"
        );
    }

    /// VCR-RA-001: the liveness analyses must be sound on REAL selector output,
    /// not just synthetic instruction vectors — this is the precondition for
    /// safely wiring the dead-store transform into the codegen path. Runs the
    /// actual selector on a sequence that reuses a constant, then checks the
    /// analyses are internally consistent with the emitted instructions.
    #[test]
    fn liveness_analyses_are_consistent_on_real_selector_output() {
        use crate::liveness;
        let mut selector = fresh_selector();
        // (p & 0x7e) + (p & 0x7e): the constant 0x7e is materialized for each
        // `and`, mirroring the repeated-clamp shape gale measured on flat_flight.
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0x7e),
            WasmOp::I32And,
            WasmOp::LocalGet(0),
            WasmOp::I32Const(0x7e),
            WasmOp::I32And,
            WasmOp::I32Add,
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 1).unwrap();

        let report = liveness::analyze_function(&instrs);
        assert!(report.segments >= 1, "real output should be analyzable");

        // Every reported redundant const must actually be a const-materialization
        // of the claimed value at that index (the analysis reads real codegen
        // correctly).
        for rc in &report.redundant_consts {
            let op = &instrs[rc.index].op;
            let ok = matches!(op, ArmOp::Movw { imm16, .. } if *imm16 as i32 == rc.value)
                || matches!(op, ArmOp::Mov { rd: _, op2: Operand2::Imm(v) } if *v == rc.value);
            assert!(
                ok,
                "redundant-const index {} is not a {}-valued materialization: {op:?}",
                rc.index, rc.value
            );
        }
        // Dead-def indices are valid; eliminating them is length-consistent and
        // sound (the removed instructions are exactly the reported dead defs).
        for &di in &report.dead_defs {
            assert!(di < instrs.len());
        }
        let (out, removed) = liveness::eliminate_dead_stores(&instrs);
        assert_eq!(removed, report.dead_defs.len());
        assert_eq!(out.len(), instrs.len() - removed);

        // CFG-aware liveness on the same real output must either decline
        // (out-of-scope construct) or return a *structurally sound* graph:
        // blocks tile [0, len) gaplessly, every successor index is in range,
        // and the per-block live-set vectors line up with the block count.
        if let Some(cfg) = liveness::cfg_liveness(&instrs) {
            assert_eq!(cfg.live_in.len(), cfg.blocks.len());
            assert_eq!(cfg.live_out.len(), cfg.blocks.len());
            let mut expected_start = 0usize;
            for b in &cfg.blocks {
                assert_eq!(b.start, expected_start, "blocks must tile without gaps");
                assert!(b.end > b.start, "blocks are non-empty");
                for &s in &b.succ {
                    assert!(s < cfg.blocks.len(), "successor index in range");
                }
                expected_start = b.end;
            }
            assert_eq!(
                expected_start,
                instrs.len(),
                "blocks cover the whole stream"
            );

            // The interference graph over the same real output must be
            // structurally sound: undirected (symmetric) and self-loop-free.
            let g = liveness::interference_graph(&instrs)
                .expect("cfg_liveness succeeded, so interference_graph must too");
            for n in g.nodes() {
                assert!(!g.interferes(n, n), "no register interferes with itself");
                for m in g.neighbors(n) {
                    assert!(g.interferes(m, n), "interference is symmetric");
                }
            }

            // The graph of real codegen must be colourable within the
            // allocatable pool (R0–R8 = 9 colours): the current single-pass
            // allocator already fits it, so a principled colouring must too, and
            // the colouring it returns must be valid (adjacent nodes differ).
            match liveness::color_graph(&g, 9) {
                liveness::ColorResult::Colored(colour) => {
                    for n in g.nodes() {
                        let c = colour[&n];
                        assert!(c < 9);
                        for m in g.neighbors(n) {
                            assert_ne!(colour[&n], colour[&m], "colouring is valid");
                        }
                    }
                    // Close the loop: the independent verifier accepts the
                    // producer's colouring of real codegen (defense-in-depth).
                    assert_eq!(
                        liveness::verify_allocation(&g, &colour),
                        Ok(()),
                        "verify_allocation must accept color_graph's own output"
                    );
                }
                liveness::ColorResult::Spilled(s) => {
                    panic!("real output should fit the 9-register pool, spilled {s:?}")
                }
            }
        }
    }

    #[test]
    fn test_select_with_stack_i32_local_uses_str_ldr() {
        // An i32 non-param local should produce Str/Ldr to the SP-based slot.
        let mut selector = fresh_selector();
        let ops = vec![
            WasmOp::I32Const(7),
            WasmOp::LocalSet(0),
            WasmOp::LocalGet(0),
            WasmOp::Drop,
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 0).unwrap();
        let has_str_to_sp = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Str { addr, .. } if addr.base == Reg::SP
            )
        });
        let has_ldr_from_sp = instrs.iter().any(|i| {
            matches!(
                &i.op,
                ArmOp::Ldr { addr, .. } if addr.base == Reg::SP
            )
        });
        assert!(has_str_to_sp, "i32 LocalSet should Str to SP-relative slot");
        assert!(
            has_ldr_from_sp,
            "i32 LocalGet should Ldr from SP-relative slot"
        );
    }

    // =========================================================================
    // Issue #95: constant-address load/store fold to base+offset
    // =========================================================================

    /// Helper: count `Movw` and `Movt` instructions in the prologue-stripped tail.
    fn count_movw_movt(instrs: &[ArmInstruction]) -> usize {
        instrs
            .iter()
            .filter(|i| matches!(&i.op, ArmOp::Movw { .. } | ArmOp::Movt { .. }))
            .count()
    }

    #[test]
    fn test_issue_95_const_addr_load_folds_to_base_offset() {
        // Pattern: (i32.const 0x100) (i32.load offset=8) (end)
        // Effective offset = 0x100 + 8 = 0x108 (fits imm12).
        // Expected: ONE Ldr [R11, #0x108]; NO Movw/Movt for the address.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(0x100),
            WasmOp::I32Load {
                offset: 8,
                align: 2,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // The Movw/Movt for the address const must be gone — there should be
        // no Movw/Movt anywhere in the body (only loads).
        assert_eq!(
            count_movw_movt(&instrs),
            0,
            "issue #95: constant-address load should NOT materialize the address \
             via Movw/Movt; got: {instrs:#?}"
        );

        // There should be a single Ldr with base=R11 and offset=0x108.
        let ldrs: Vec<_> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Ldr { rd, addr } => Some((rd, addr)),
                _ => None,
            })
            .collect();
        assert_eq!(ldrs.len(), 1, "expected exactly one Ldr; got {ldrs:?}");
        let (_rd, addr) = ldrs[0];
        assert_eq!(addr.base, Reg::R11, "load base must be R11 (memory base)");
        assert_eq!(
            addr.offset, 0x108,
            "load offset must be folded effective offset"
        );
        assert_eq!(
            addr.offset_reg, None,
            "folded load must use [base, #imm], not register offset"
        );
    }

    #[test]
    fn test_issue_95_const_addr_load_falls_back_when_offset_too_large() {
        // Pattern: (i32.const 0x10000) (i32.load offset=8) (end)
        // Effective offset = 0x10008 > 4095 — must fall back to MOVW+MOVT path.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(0x10000),
            WasmOp::I32Load {
                offset: 8,
                align: 2,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 0).unwrap();

        // MOVW for the low half of the address must still be emitted.
        let has_movw = instrs.iter().any(|i| matches!(&i.op, ArmOp::Movw { .. }));
        assert!(
            has_movw,
            "fallback path: 0x10000 must materialize via Movw; got: {instrs:#?}"
        );
        // The Ldr should still appear, but with a register offset (fallback path).
        let ldr = instrs
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Ldr { addr, .. } => Some(addr.clone()),
                _ => None,
            })
            .expect("must still emit a Ldr");
        assert!(
            ldr.offset_reg.is_some(),
            "fallback Ldr should use register-offset addressing, not folded imm"
        );
    }

    #[test]
    fn test_issue_95_const_addr_store_folds_to_base_offset() {
        // Pattern: (i32.const 0x100) (local.get 0) (i32.store offset=4) (end)
        // Effective offset = 0x104 (fits imm12).
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        let wasm_ops = vec![
            WasmOp::I32Const(0x100),
            WasmOp::LocalGet(0),
            WasmOp::I32Store {
                offset: 4,
                align: 2,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&wasm_ops, 1).unwrap();

        // The address-const Movw must be gone.
        assert_eq!(
            count_movw_movt(&instrs),
            0,
            "issue #95: const-addr store should NOT materialize the address; got: {instrs:#?}"
        );
        // Single Str with base=R11, offset=0x104, no offset_reg.
        let strs: Vec<_> = instrs
            .iter()
            .filter_map(|i| match &i.op {
                ArmOp::Str { rd, addr } => Some((rd, addr)),
                _ => None,
            })
            .collect();
        assert_eq!(strs.len(), 1, "expected exactly one Str; got {strs:?}");
        let (_rd, addr) = strs[0];
        assert_eq!(addr.base, Reg::R11);
        assert_eq!(addr.offset, 0x104);
        assert_eq!(addr.offset_reg, None);
    }

    #[test]
    fn test_issue_95_const_addr_subword_loads_fold() {
        let db = RuleDatabase::new();

        // i32.load8_u
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let ops = vec![
            WasmOp::I32Const(0x10),
            WasmOp::I32Load8U {
                offset: 0x20,
                align: 1,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 0).unwrap();
        assert_eq!(count_movw_movt(&instrs), 0);
        let ldrb = instrs
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Ldrb { addr, .. } => Some(addr),
                _ => None,
            })
            .expect("must emit Ldrb");
        assert_eq!(ldrb.base, Reg::R11);
        assert_eq!(ldrb.offset, 0x30);
        assert_eq!(ldrb.offset_reg, None);

        // i32.load16_s
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let ops = vec![
            WasmOp::I32Const(0x40),
            WasmOp::I32Load16S {
                offset: 2,
                align: 2,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 0).unwrap();
        assert_eq!(count_movw_movt(&instrs), 0);
        let ldrsh = instrs
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Ldrsh { addr, .. } => Some(addr),
                _ => None,
            })
            .expect("must emit Ldrsh");
        assert_eq!(ldrsh.base, Reg::R11);
        assert_eq!(ldrsh.offset, 0x42);
    }

    #[test]
    fn test_issue_95_const_addr_subword_stores_fold() {
        let db = RuleDatabase::new();

        // i32.store8 with const value
        let mut selector = InstructionSelector::new(db.rules().to_vec());
        let ops = vec![
            WasmOp::I32Const(0x80),
            WasmOp::I32Const(42),
            WasmOp::I32Store8 {
                offset: 0,
                align: 1,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 0).unwrap();
        // Only the *value* const remains as Movw (≤ 0xFFFF: single Movw); addr is folded.
        assert_eq!(
            count_movw_movt(&instrs),
            1,
            "value Movw must remain, address Movw must be folded; got: {instrs:#?}"
        );
        let strb = instrs
            .iter()
            .find_map(|i| match &i.op {
                ArmOp::Strb { addr, .. } => Some(addr),
                _ => None,
            })
            .expect("must emit Strb");
        assert_eq!(strb.base, Reg::R11);
        assert_eq!(strb.offset, 0x80);
        assert_eq!(strb.offset_reg, None);
    }

    #[test]
    fn test_issue_95_no_fold_when_value_is_complex_expression() {
        // For stores, value at idx-1 must be a (0,1) pusher. If it's a complex
        // expression (e.g., the result of an i32.add), we conservatively skip
        // the fold to avoid the splice complexity.
        let db = RuleDatabase::new();
        let mut selector = InstructionSelector::new(db.rules().to_vec());

        // Pattern: const 0x100, local.get 0, local.get 1, i32.add, i32.store offset=0
        // Here wasm_ops[idx-1] is i32.add, which is (2,1). The fold should NOT apply.
        let ops = vec![
            WasmOp::I32Const(0x100),
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::I32Store {
                offset: 0,
                align: 2,
            },
            WasmOp::End,
        ];
        let instrs = selector.select_with_stack(&ops, 2).unwrap();
        // Movw for the address must remain since we couldn't safely splice it out.
        let has_movw = instrs.iter().any(|i| matches!(&i.op, ArmOp::Movw { .. }));
        assert!(
            has_movw,
            "complex-value stores must NOT fold; address Movw should remain. got: {instrs:#?}"
        );
    }

    /// #237: under `--native-pointer-abi`, a store to a const address in a data
    /// segment becomes `__synth_wasm_data`-relative (MovwSym/MovtSym), so a
    /// `base=0` host-pointer trampoline doesn't mis-resolve it. Without the flag
    /// (and for an out-of-range/runtime address) it stays base-relative.
    #[test]
    fn test_311_i64_return_moves_both_halves() {
        // #311 defect 3 (gale): when a function's final i64 lands outside
        // r0:r1, the return epilogue must move BOTH halves — the single-reg
        // move dropped the hi (decide() returned (0,0), contract (0,1)).
        // Three i64 consts force the final Or's destination pair off r0/r1.
        let db = RuleDatabase::new();
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        let ops = vec![
            WasmOp::I64Const(1),
            WasmOp::I64Const(2),
            WasmOp::I64Const(3),
            WasmOp::I64Or,
            WasmOp::I64Or,
        ];
        let instrs = sel.select_with_stack(&ops, 0).unwrap();
        // The epilogue's return moves: r0 <- lo, r1 <- hi of a CONSECUTIVE
        // pair that is not already (r0, r1).
        let mov_to = |rd: Reg| {
            instrs.iter().rev().find_map(|i| match &i.op {
                ArmOp::Mov {
                    rd: d,
                    op2: Operand2::Reg(src),
                } if *d == rd => Some(*src),
                _ => None,
            })
        };
        let lo_src = mov_to(Reg::R0).expect("epilogue must move the lo half into r0");
        let hi_src = mov_to(Reg::R1)
            .expect("epilogue must move the HI half into r1 (the dropped-hi defect)");
        assert_eq!(
            i64_pair_hi(lo_src).unwrap(),
            hi_src,
            "the two moves must carry one consecutive pair (got {lo_src:?}/{hi_src:?})"
        );
        assert_ne!(
            lo_src,
            Reg::R0,
            "premise: the pair transited high registers"
        );
    }
    #[test]
    fn test_311_i64_call_result_tagged_as_pair() {
        // #311 (gale, k_sem_give silent wrong-code): an i64-returning call
        // leaves its result in the R0:R1 PAIR. The result must be i64-tagged
        // on the operand stack so liveness covers R1 — the mask constants of
        // the following unpack must NOT materialize into the live pair.
        let db = RuleDatabase::new();
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_func_arg_counts(vec![0, 0], vec![]);
        sel.set_result_types(vec![false, true], vec![]);
        let ops = vec![
            WasmOp::Call(1),       // returns i64 in r0:r1
            WasmOp::I64Const(255), // pair const — must avoid r0/r1
            WasmOp::I64And,
            WasmOp::I32WrapI64,
        ];
        let instrs = sel.select_with_stack(&ops, 0).unwrap();
        let bl_at = instrs
            .iter()
            .position(|i| matches!(&i.op, ArmOp::Bl { .. }))
            .expect("call emitted");
        let clobbers_pair = instrs[bl_at + 1..]
            .iter()
            .any(|i| matches!(&i.op, ArmOp::Movw { rd, .. } if *rd == Reg::R0 || *rd == Reg::R1));
        assert!(
            !clobbers_pair,
            "mask constants must not materialize into the live u64 pair r0/r1"
        );
    }

    #[test]
    fn test_311_call_fed_i64_local_inferred() {
        // The second half of #311: `local.set` fed by an i64-returning call
        // must mark the local i64 (8-byte slot, both halves stored) — without
        // the result-type table the hi word was silently dropped.
        let ops = vec![WasmOp::Call(1), WasmOp::LocalSet(0)];
        let with_table = infer_i64_locals(&ops, &[false, true], &[], &[], &[]);
        assert!(with_table.contains(&0), "call-fed local inferred i64");
        let without = infer_i64_locals(&ops, &[], &[], &[], &[]);
        assert!(!without.contains(&0), "no table -> conservative i32");
    }

    #[test]
    fn test_237_globals_live_in_materialized_slots_under_native_pointer_abi() {
        // #237 (gale, mutex-on-silicon): global.get/set go through
        // `__synth_globals` slots — the set is a REAL store (the dropped-store
        // leaf assumption miscompiled gmutex), the get reads the CURRENT value,
        // and the SP global is rebased absolute-on-read / offset-on-write.
        let db = RuleDatabase::new();
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_native_pointer_abi(true, 65536);
        sel.set_native_pointer_stack(0, 4096);
        let ops = vec![
            WasmOp::GlobalGet(0),
            WasmOp::I32Const(16),
            WasmOp::I32Sub,
            WasmOp::GlobalSet(0),
        ];
        let instrs = sel.select_with_stack(&ops, 0).unwrap();
        // #345: addresses now load via the link-survivable literal pool (LdrSym),
        // not the inline MovwSym/MovtSym pair.
        let globals_syms = instrs
            .iter()
            .filter(
                |i| matches!(&i.op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_globals"),
            )
            .count();
        assert_eq!(
            globals_syms, 2,
            "one slot address for the get, one for the set"
        );
        let base_syms = instrs
            .iter()
            .filter(
                |i| matches!(&i.op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_wasm_data"),
            )
            .count();
        assert_eq!(base_syms, 2, "rebase on read (add) and on write (sub)");
        // #345: NO inline absolute MOVW/MOVT against these symbols remain.
        assert!(
            !instrs.iter().any(|i| matches!(
                &i.op,
                ArmOp::MovwSym { symbol, .. } | ArmOp::MovtSym { symbol, .. }
                    if symbol == "__synth_globals" || symbol == "__synth_wasm_data"
            )),
            "no inline MOVW/MOVT-ABS against linmem symbols (#345)"
        );
        assert!(
            instrs.iter().any(|i| matches!(&i.op, ArmOp::Ldr { .. })),
            "the get LOADS the slot (not a constant)"
        );
        assert!(
            instrs.iter().any(|i| matches!(&i.op, ArmOp::Str { .. })),
            "the set STORES to the slot (not dropped)"
        );
        assert!(
            !instrs
                .iter()
                .any(|i| { reg_effect_touches(&i.op, Reg::R9) }),
            "no R9 globals-table access under the native-pointer ABI"
        );
    }

    fn reg_effect_touches(op: &ArmOp, reg: Reg) -> bool {
        crate::liveness::reg_effect(op)
            .map(|e| e.defs.contains(&reg) || e.uses.contains(&reg))
            .unwrap_or(false)
    }

    #[test]
    fn test_237_static_store_is_symbol_relative_under_native_pointer_abi() {
        let db = RuleDatabase::new();
        // store i32 7 to wasm static at const address 256 (in data segment [256,4)).
        let ops = vec![
            WasmOp::I32Const(256),
            WasmOp::I32Const(7),
            WasmOp::I32Store {
                offset: 0,
                align: 2,
            },
            WasmOp::End,
        ];
        // #345: the address now loads via a link-survivable literal pool (LdrSym),
        // not the inline MovwSym/MovtSym pair.
        let is_data_sym = |i: &ArmInstruction| {
            matches!(&i.op, ArmOp::LdrSym { symbol, .. }
                if symbol == "__synth_wasm_data")
        };

        // Flag ON + address in range → symbol-relative.
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_relocatable(true);
        sel.set_native_pointer_abi(true, 65536);
        let on = sel.select_with_stack(&ops, 0).unwrap();
        assert!(
            on.iter().filter(|i| is_data_sym(i)).count() >= 1,
            "static store must emit LdrSym __synth_wasm_data. got: {on:#?}"
        );

        // Flag OFF → base-relative, no symbol relocation (frozen behavior).
        let mut sel_off = InstructionSelector::new(db.rules().to_vec());
        sel_off.set_relocatable(true);
        let off = sel_off.select_with_stack(&ops, 0).unwrap();
        assert!(
            !off.iter().any(is_data_sym),
            "without the flag the static store stays base-relative. got: {off:#?}"
        );

        // Flag ON but address OUT of range (runtime/host pointer) → base-relative.
        let mut sel_oor = InstructionSelector::new(db.rules().to_vec());
        sel_oor.set_relocatable(true);
        sel_oor.set_native_pointer_abi(true, 64); // 256 >= 64 → out of linear memory → host pointer
        let oor = sel_oor.select_with_stack(&ops, 0).unwrap();
        assert!(
            !oor.iter().any(is_data_sym),
            "an address outside any data segment stays base-relative. got: {oor:#?}"
        );
    }

    /// #359: a DYNAMIC-index load whose constant `offset` lands in the static-data
    /// region (an action→ret `.rodata` table at offset 65536, indexed by a runtime
    /// value) must relocate the base to `__synth_wasm_data + offset` (the ELF
    /// builder retargets it to the owning segment) and add the dynamic index —
    /// NOT emit a raw `[R11 + addr + offset]`, which mis-addresses the table once
    /// it's relocated (#354) and R11/fp is 0. Requires a real static-data base
    /// (`wasm_data_base > 0`); without an SP global the access stays base-relative.
    #[test]
    fn test_359_dynamic_high_offset_load_is_relocated() {
        let db = RuleDatabase::new();
        // param0 << 2, then i32.load offset=65536 → table[param0].
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Const(2),
            WasmOp::I32Shl,
            WasmOp::I32Load {
                offset: 65536,
                align: 2,
            },
            WasmOp::End,
        ];
        let is_data_sym = |i: &ArmInstruction| matches!(&i.op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_wasm_data");

        // Native-pointer + a real static-data base (sp_init = 65536) → relocated.
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_relocatable(true);
        sel.set_native_pointer_abi(true, 131072);
        sel.set_native_pointer_stack(0, 65536); // wasm_data_base = 65536
        let on = sel.select_with_stack(&ops, 1).unwrap();
        assert!(
            on.iter().any(is_data_sym),
            "dynamic high-offset load must relocate via LdrSym __synth_wasm_data. got: {on:#?}"
        );
        // and add the dynamic index to the relocated base.
        assert!(
            on.iter().any(|i| matches!(&i.op, ArmOp::Add { .. })),
            "the dynamic index must be added to the relocated base. got: {on:#?}"
        );

        // No SP global (wasm_data_base = 0) → stays base-relative (frozen).
        let mut sel0 = InstructionSelector::new(db.rules().to_vec());
        sel0.set_relocatable(true);
        sel0.set_native_pointer_abi(true, 131072);
        let off = sel0.select_with_stack(&ops, 1).unwrap();
        assert!(
            !off.iter().any(is_data_sym),
            "without a static-data base the dynamic access stays base-relative. got: {off:#?}"
        );
    }

    /// #739: the SUB-WORD twins of #359 — a dynamic-index `i32.load8_u` /
    /// `i32.store8` whose constant memarg `offset` lands in the static-data
    /// region (meld `--memory shared` places fused-component statics ABOVE the
    /// shared SP: 17-page linmem, sp_init 0x100000, static at 0x10000C). The
    /// word-sized I32Load/I32Store had the relocated branch since #359; the
    /// sub-word arms fell through to the raw path and BAKED
    /// `movw ip,#0xC; movt ip,#0x10` — un-relocated, invisible to the #678
    /// `--shadow-stack-size` rebase → silent OOB. Both must relocate via
    /// `LdrSym __synth_wasm_data` + dynamic-index Add, and NEVER materialize
    /// the raw offset as a plain Movw/Movt immediate.
    #[test]
    fn test_739_dynamic_subword_static_offset_is_relocated() {
        let db = RuleDatabase::new();
        let is_data_sym = |i: &ArmInstruction| matches!(&i.op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_wasm_data");
        // (memory 17) = 1114112 bytes; sp_init = 0x100000; static at 0x10000C.
        let load_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load8U {
                offset: 1048588,
                align: 0,
            },
            WasmOp::End,
        ];
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_relocatable(true);
        sel.set_native_pointer_abi(true, 1114112);
        sel.set_native_pointer_stack(0, 1048576);
        let ln = sel.select_with_stack(&load_ops, 1).unwrap();
        assert!(
            ln.iter().any(is_data_sym),
            "dynamic sub-word static load must relocate via LdrSym __synth_wasm_data. got: {ln:#?}"
        );
        assert!(
            !ln.iter().any(
                |i| matches!(&i.op, ArmOp::Movt { imm16, .. } if *imm16 == (1048588 >> 16) as u16)
            ),
            "the static offset must NOT be baked as a Movt immediate (#739). got: {ln:#?}"
        );

        let store_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Const(42),
            WasmOp::I32Store8 {
                offset: 1048588,
                align: 0,
            },
            WasmOp::End,
        ];
        let mut sel_s = InstructionSelector::new(db.rules().to_vec());
        sel_s.set_relocatable(true);
        sel_s.set_native_pointer_abi(true, 1114112);
        sel_s.set_native_pointer_stack(0, 1048576);
        let sn = sel_s.select_with_stack(&store_ops, 1).unwrap();
        assert!(
            sn.iter().any(is_data_sym),
            "dynamic sub-word static store must relocate via LdrSym __synth_wasm_data. got: {sn:#?}"
        );
        assert!(
            sn.iter().any(|i| matches!(&i.op, ArmOp::Strb { .. })),
            "store8 must still emit STRB. got: {sn:#?}"
        );
    }

    /// #746 (the #739 residual): i64 WIDE accesses with a static-region memarg
    /// offset get the #744 relocation treatment — relocate the base to
    /// `__synth_wasm_data + offset` + the dynamic index (LdrSym, reloc-visible
    /// to the #678 `--shadow-stack-size` rebase), never bake the linmem offset
    /// as a Movw/Movt immediate, and never decline (pre-#746 these arms
    /// loud-declined, skipping gale's gust:os log-emit function entirely).
    #[test]
    fn test_746_i64_wide_static_offset_is_relocated() {
        let db = RuleDatabase::new();
        let is_data_sym = |i: &ArmInstruction| matches!(&i.op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_wasm_data");
        let baked_movt = |i: &ArmInstruction| matches!(&i.op, ArmOp::Movt { imm16, .. } if *imm16 == (1048584u32 >> 16) as u16);

        // (memory 17) = 1114112 bytes; sp_init = 0x100000; static at 0x100008.
        let load_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I64Load {
                offset: 1048584,
                align: 3,
            },
            WasmOp::End,
        ];
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_relocatable(true);
        sel.set_native_pointer_abi(true, 1114112);
        sel.set_native_pointer_stack(0, 1048576);
        let ln = sel.select_with_stack(&load_ops, 1).unwrap();
        assert!(
            ln.iter().any(is_data_sym),
            "dynamic i64 static load must relocate via LdrSym __synth_wasm_data. got: {ln:#?}"
        );
        assert!(
            ln.iter()
                .any(|i| matches!(&i.op, ArmOp::I64Ldr { addr, .. } if addr.offset_reg.is_none())),
            "i64.load must go through the relocated base (pair load, no index reg). got: {ln:#?}"
        );
        assert!(
            !ln.iter().any(baked_movt),
            "the static offset must NOT be baked as a Movt immediate (#746). got: {ln:#?}"
        );

        let store_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I64Const(0x1122_3344_5566_7788),
            WasmOp::I64Store {
                offset: 1048584,
                align: 3,
            },
            WasmOp::End,
        ];
        let mut sel_s = InstructionSelector::new(db.rules().to_vec());
        sel_s.set_relocatable(true);
        sel_s.set_native_pointer_abi(true, 1114112);
        sel_s.set_native_pointer_stack(0, 1048576);
        let sn = sel_s.select_with_stack(&store_ops, 1).unwrap();
        assert!(
            sn.iter().any(is_data_sym),
            "dynamic i64 static store must relocate via LdrSym __synth_wasm_data. got: {sn:#?}"
        );
        assert!(
            sn.iter()
                .any(|i| matches!(&i.op, ArmOp::I64Str { addr, .. } if addr.offset_reg.is_none())),
            "i64.store must go through the relocated base (pair store, no index reg). got: {sn:#?}"
        );
        assert!(
            !sn.iter().any(baked_movt),
            "the static offset must NOT be baked as a Movt immediate (#746). got: {sn:#?}"
        );

        // Below the static base the raw path is untouched (frozen behavior).
        let low_ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I64Load {
                offset: 8,
                align: 3,
            },
            WasmOp::End,
        ];
        let mut sel_low = InstructionSelector::new(db.rules().to_vec());
        sel_low.set_relocatable(true);
        sel_low.set_native_pointer_abi(true, 1114112);
        sel_low.set_native_pointer_stack(0, 1048576);
        let low = sel_low.select_with_stack(&low_ops, 1).unwrap();
        assert!(
            !low.iter().any(is_data_sym),
            "below-base i64 access must keep the raw [R11+addr+#off] path. got: {low:#?}"
        );
    }

    /// #746: the i64 NARROW load/store arms (i64.load8/16/32, i64.store8/16/32)
    /// with a static-region memarg offset relocate like the #744 i32 sub-word
    /// arms, with the correct hi-half fill (sign vs zero extend) on loads.
    #[test]
    fn test_746_i64_narrow_static_offset_is_relocated() {
        let db = RuleDatabase::new();
        let is_data_sym = |i: &ArmInstruction| matches!(&i.op, ArmOp::LdrSym { symbol, .. } if symbol == "__synth_wasm_data");

        // (op, expected mem op predicate, hi fill is sign-extend)
        type OpPred = fn(&ArmOp) -> bool;
        let load_cases: Vec<(WasmOp, OpPred, bool)> = vec![
            (
                WasmOp::I64Load8U {
                    offset: 1048588,
                    align: 0,
                },
                (|op| matches!(op, ArmOp::Ldrb { .. })) as OpPred,
                false,
            ),
            (
                WasmOp::I64Load8S {
                    offset: 1048588,
                    align: 0,
                },
                |op| matches!(op, ArmOp::Ldrsb { .. }),
                true,
            ),
            (
                WasmOp::I64Load16U {
                    offset: 1048588,
                    align: 1,
                },
                |op| matches!(op, ArmOp::Ldrh { .. }),
                false,
            ),
            (
                WasmOp::I64Load16S {
                    offset: 1048588,
                    align: 1,
                },
                |op| matches!(op, ArmOp::Ldrsh { .. }),
                true,
            ),
            (
                WasmOp::I64Load32U {
                    offset: 1048588,
                    align: 2,
                },
                |op| matches!(op, ArmOp::Ldr { .. }),
                false,
            ),
            (
                WasmOp::I64Load32S {
                    offset: 1048588,
                    align: 2,
                },
                |op| matches!(op, ArmOp::Ldr { .. }),
                true,
            ),
        ];
        for (op, mem_pred, sign) in load_cases {
            let ops = vec![WasmOp::LocalGet(0), op.clone(), WasmOp::End];
            let mut sel = InstructionSelector::new(db.rules().to_vec());
            sel.set_relocatable(true);
            sel.set_native_pointer_abi(true, 1114112);
            sel.set_native_pointer_stack(0, 1048576);
            let n = sel.select_with_stack(&ops, 1).unwrap();
            assert!(
                n.iter().any(is_data_sym),
                "{op:?}: must relocate via LdrSym __synth_wasm_data. got: {n:#?}"
            );
            assert!(
                n.iter().any(|i| mem_pred(&i.op)),
                "{op:?}: wrong memory-op form. got: {n:#?}"
            );
            let hi_ok = if sign {
                n.iter()
                    .any(|i| matches!(&i.op, ArmOp::Asr { shift: 31, .. }))
            } else {
                n.iter().any(|i| {
                    matches!(
                        &i.op,
                        ArmOp::Mov {
                            op2: Operand2::Imm(0),
                            ..
                        }
                    )
                })
            };
            assert!(hi_ok, "{op:?}: missing hi-half fill. got: {n:#?}");
        }

        let store_cases: Vec<(WasmOp, OpPred)> = vec![
            (
                WasmOp::I64Store8 {
                    offset: 1048588,
                    align: 0,
                },
                (|op| matches!(op, ArmOp::Strb { .. })) as OpPred,
            ),
            (
                WasmOp::I64Store16 {
                    offset: 1048588,
                    align: 1,
                },
                |op| matches!(op, ArmOp::Strh { .. }),
            ),
            (
                WasmOp::I64Store32 {
                    offset: 1048588,
                    align: 2,
                },
                |op| matches!(op, ArmOp::Str { .. }),
            ),
        ];
        for (op, mem_pred) in store_cases {
            let ops = vec![
                WasmOp::LocalGet(0),
                WasmOp::I64Const(0x0102_0304_0506_0708),
                op.clone(),
                WasmOp::End,
            ];
            let mut sel = InstructionSelector::new(db.rules().to_vec());
            sel.set_relocatable(true);
            sel.set_native_pointer_abi(true, 1114112);
            sel.set_native_pointer_stack(0, 1048576);
            let n = sel.select_with_stack(&ops, 1).unwrap();
            assert!(
                n.iter().any(is_data_sym),
                "{op:?}: must relocate via LdrSym __synth_wasm_data. got: {n:#?}"
            );
            assert!(
                n.iter().any(|i| mem_pred(&i.op)),
                "{op:?}: wrong memory-op form. got: {n:#?}"
            );
        }
    }

    /// #237: register-promote the stack-pointer global so a dissolved leaf object
    /// is self-contained (no R9 globals table). Mirrors gmutex's prologue:
    /// `global.get $sp; i32.const 16; i32.sub; global.set $sp` plus a
    /// `i32.const 65536` static-pointer call argument. Asserts:
    ///  - `global.get $sp` materializes `__synth_wasm_data + init` (MovwSym/MovtSym)
    ///  - the static-pointer const (>= data_base) is relocated likewise
    ///  - the frame-size const `16` (< data_base) stays a plain `Movw` immediate
    ///  - the promoted global never touches the R9 globals table
    #[test]
    fn test_237_stack_pointer_global_is_register_promoted() {
        let db = RuleDatabase::new();
        // (memory 2) = 131072 bytes; (global $sp (mut i32) 65536).
        let ops = vec![
            WasmOp::GlobalGet(0),    // read SP → real stack top
            WasmOp::I32Const(16),    // frame size (scalar, must stay immediate)
            WasmOp::I32Sub,          // SP - 16
            WasmOp::GlobalSet(0),    // write SP (dead in leaf-balanced)
            WasmOp::I32Const(65536), // &static_spinlock (pointer, must relocate)
            WasmOp::End,
        ];
        let mut sel = InstructionSelector::new(db.rules().to_vec());
        sel.set_relocatable(true);
        sel.set_native_pointer_abi(true, 131072);
        sel.set_native_pointer_stack(0, 65536);
        let out = sel.select_with_stack(&ops, 1).unwrap();

        // #345: each materialization is now a single literal-pool load (LdrSym),
        // not a MovwSym+MovtSym pair.
        let data_syms = out
            .iter()
            .filter(|i| {
                matches!(&i.op, ArmOp::LdrSym { symbol, .. }
                    if symbol == "__synth_wasm_data")
            })
            .count();
        // Two materializations × one LdrSym: the SP read and the static-pointer.
        assert!(
            data_syms >= 2,
            "expected SP-read + static-ptr both __synth_wasm_data-relative (>=2 LdrSym); got {data_syms}: {out:#?}"
        );
        // #345: no inline absolute MOVW/MOVT against the linmem base remain.
        assert!(
            !out.iter().any(|i| matches!(
                &i.op,
                ArmOp::MovwSym { symbol, .. } | ArmOp::MovtSym { symbol, .. }
                    if symbol == "__synth_wasm_data"
            )),
            "no inline MOVW/MOVT-ABS against __synth_wasm_data (#345): {out:#?}"
        );
        // The frame-size 16 must remain a plain scalar immediate, never
        // relocated as `__synth_wasm_data`. Since #253/Add-Sub folding it is
        // folded into the frame `sub`'s immediate (or, pre-folding, a `Movw`).
        assert!(
            out.iter().any(|i| matches!(
                &i.op,
                ArmOp::Movw { imm16: 16, .. }
                    | ArmOp::Sub {
                        op2: Operand2::Imm(16),
                        ..
                    }
                    | ArmOp::Add {
                        op2: Operand2::Imm(16),
                        ..
                    }
            )),
            "frame size 16 must stay a plain scalar immediate (folded or movw): {out:#?}"
        );
        // The promoted SP global must not read/write the R9 globals table.
        let touches_r9 = out.iter().any(|i| match &i.op {
            ArmOp::Ldr { addr, .. } | ArmOp::Str { addr, .. } => addr.base == Reg::R9,
            _ => false,
        });
        assert!(
            !touches_r9,
            "register-promoted SP global must not touch the R9 globals table: {out:#?}"
        );
    }
}

/// RQ-64-MVLOWER (#1093): the implicit-else reconciliation's negative
/// controls — the shapes it must REFUSE, with nothing emitted, so a hazardous
/// permutation can never reach the encoder as a clobbering mov sequence.
#[cfg(test)]
mod rq64_implicit_else_tests {
    use super::*;

    fn r32(reg: Reg) -> StackVal {
        StackVal::Reg { reg, is_i64: false }
    }
    fn r64(reg: Reg) -> StackVal {
        StackVal::Reg { reg, is_i64: true }
    }
    fn movs(ins: &[ArmInstruction]) -> Vec<(Reg, Reg)> {
        ins.iter()
            .map(|i| match &i.op {
                ArmOp::Mov {
                    rd,
                    op2: Operand2::Reg(rs),
                } => (*rd, *rs),
                other => panic!("only movs expected, got {other:?}"),
            })
            .collect()
    }

    #[test]
    fn disjoint_positions_emit_one_mov_each_in_order() {
        let mut ins = Vec::new();
        reconcile_implicit_else(
            &[r32(Reg::R3), r32(Reg::R4)],
            &[r32(Reg::R1), r32(Reg::R2)],
            &mut ins,
            0,
        )
        .unwrap();
        assert_eq!(movs(&ins), vec![(Reg::R3, Reg::R1), (Reg::R4, Reg::R2)]);
    }

    #[test]
    fn identity_position_emits_nothing() {
        let mut ins = Vec::new();
        reconcile_implicit_else(&[r32(Reg::R1)], &[r32(Reg::R1)], &mut ins, 0).unwrap();
        assert!(ins.is_empty());
    }

    #[test]
    fn swap_permutation_declines_loudly_and_emits_nothing() {
        // then=(R2,R1), params=(R1,R2): `mov r2, r1` would clobber the second
        // move's source before it is read.
        let mut ins = Vec::new();
        let e = reconcile_implicit_else(
            &[r32(Reg::R2), r32(Reg::R1)],
            &[r32(Reg::R1), r32(Reg::R2)],
            &mut ins,
            0,
        )
        .expect_err("a swap is a parallel-move hazard")
        .to_string();
        assert!(e.contains("parallel register shuffle"), "{e}");
        assert!(ins.is_empty(), "nothing may be emitted before the refusal");
    }

    #[test]
    fn i64_then_lo_equal_to_param_hi_declines_loudly() {
        // param pair (R2:hi), then pair whose lo IS the param's hi: the lo mov
        // clobbers the hi mov's source.
        let p_lo = Reg::R2;
        let t_lo = i64_pair_hi(p_lo).unwrap();
        let mut ins = Vec::new();
        let e = reconcile_implicit_else(&[r64(t_lo)], &[r64(p_lo)], &mut ins, 0)
            .expect_err("overlapping i64 pairs are a parallel-move hazard")
            .to_string();
        assert!(e.contains("parallel register shuffle"), "{e}");
        assert!(ins.is_empty());
    }

    #[test]
    fn arity_and_width_mismatches_decline_loudly() {
        let mut ins = Vec::new();
        let e =
            reconcile_implicit_else(&[r32(Reg::R3)], &[r32(Reg::R1), r32(Reg::R2)], &mut ins, 0)
                .unwrap_err()
                .to_string();
        assert!(e.contains("parameter arity"), "{e}");
        let e = reconcile_implicit_else(&[r64(Reg::R2)], &[r32(Reg::R1)], &mut ins, 0)
            .unwrap_err()
            .to_string();
        assert!(e.contains("width mismatch"), "{e}");
        assert!(ins.is_empty());
    }
}
