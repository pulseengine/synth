//! RQ-71-STACKDEPTH (#1341): a SOUND per-export maximum native stack depth for
//! a `--relocatable` object.
//!
//! WHY THIS IS A SIBLING PASS AND NOT A FIELD ON THE WCET INTERMEDIATE. The
//! reporter proposed reusing `--emit-wcet`'s traversal, and the TRAVERSAL is
//! right — a memoized DFS over the direct call graph with honest declines for
//! recursion, cycles, `call_indirect` and external callees. Two things are not:
//!
//! 1. THE ARITHMETIC. [`crate::wcet_compose`] composes
//!    `total = own + Σ_site multiplier × total(callee)`, where `multiplier` is
//!    the site's PROVEN EXECUTION COUNT. A callee invoked 1000 times inside a
//!    proven loop costs 1000× the cycles and **once** the stack: frames are
//!    popped between calls. Stack depth is a MAX over the call tree, never a
//!    trip-weighted sum. Reusing the composer unchanged would over-report by
//!    orders of magnitude, and over-reporting is not the safe direction — an
//!    embedder told to reserve 2 MB for a 2.3 KB requirement stops believing
//!    the number, which is its own failure.
//!
//! 2. THE DECLINE SET. `WcetDecline` includes `Loop`, `LoopedExpansion`,
//!    `UnmodeledOp` and `UnresolvedBranch`. None of those affect stack depth:
//!    a data-dependent loop is WCET-unbounded and perfectly stack-bounded,
//!    because the loop body's frame is the same frame every trip. Riding on the
//!    WCET decline would refuse a bound for most real modules — including the
//!    reporter's, whose control loop is exactly that shape.
//!
//! WHAT A FRAME ACTUALLY COSTS, measured rather than assumed. The prologue
//! moves SP in up to three separate steps:
//!
//! ```text
//!   push.w { r4-r8, lr }      24 B   DIRECT_PROLOGUE_BYTES — ALWAYS present
//!   vpush  { d8-d15 }         64 B   only when the AAPCS VFP half is in play
//!   sub.w  sp, sp, #0x20      32 B   only when frame_size > 0
//! ```
//!
//! Summing only the `sub sp` — the obvious reading, and the one #1341 reports —
//! misses the callee-saved push entirely AND misses every function whose
//! `frame_size` is 0, which emits no `sub sp` at all while still consuming 8 or
//! 24 bytes. On `stack_depth_branch_1341.wat` that method gives 96 B against a
//! true 120 B: a 20 % UNDER-report, in the direction that corrupts memory.
//! (The immediate is also printed in HEX — `#0x20` is 32, and a `#[0-9]+`
//! regex silently reads it as 0.)
//!
//! So this pass walks the EMITTED BYTES — each op encoded by the encoder that
//! writes the object — and tracks the running SP delta, taking the maximum over
//! every MACHINE instruction. Until v0.92 it walked the `ArmOp` list and asked
//! the WCET model's `may_move_sp` about everything else. That answers a
//! different question ("is SP changed AFTER this op"), so an op whose expansion
//! pushes and pops again (i64 div/rem, rotl/rotr, popcnt) counted as 0 bytes and
//! the bound was up to 48 bytes below the executed peak; and it answers "give
//! up" for every float op, which the cycle model never sees, so no function with
//! floats had a bound at all.
//!
//! ANY INSTRUCTION THE DECODER CANNOT CLASSIFY DECLINES. The give-up direction
//! is [`StackDecline::UnknownSpMove`]; a silent lower bound would reproduce the
//! exact defect being reported.

use crate::arm_encoder::ArmEncoder;
use std::collections::HashMap;
pub use synth_core::stack_depth::{StackDecline, StackFrame, StackResult};
use synth_synthesis::{ArmInstruction, ArmOp};

/// What one Thumb instruction does to SP.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SpEffect {
    /// SP is not written.
    None,
    /// SP moves by this many bytes; positive is deeper.
    Deeper(i64),
    /// Loads PC from the stack: SP moves, and control does not fall through.
    Return(i64),
    /// A branch-and-link (`BL`, `BLX`): the callee is the composer's business.
    Call,
    /// Writes SP in a way that is not priced, or is not decoded here.
    Unknown,
}

/// Decode a 16-bit Thumb instruction's effect on SP. Total: every encoding
/// outside the ones named writes no general register but a low one (R0-R7).
fn sp_effect_16(h: u16) -> SpEffect {
    let regs = i64::from((h & 0xFF).count_ones());
    let imm7 = i64::from(h & 0x7F) * 4;
    match h {
        // ADD SP, #imm7 / SUB SP, #imm7
        _ if h & 0xFF80 == 0xB000 => SpEffect::Deeper(-imm7),
        _ if h & 0xFF80 == 0xB080 => SpEffect::Deeper(imm7),
        // PUSH {low.., LR} / POP {low..} / POP {low.., PC}
        _ if h & 0xFE00 == 0xB400 => SpEffect::Deeper(4 * (regs + i64::from((h >> 8) & 1))),
        _ if h & 0xFF00 == 0xBC00 => SpEffect::Deeper(-4 * regs),
        _ if h & 0xFF00 == 0xBD00 => SpEffect::Return(-4 * (regs + 1)),
        // CPS and the rest of the 0xB6xx row: nothing synth emits.
        _ if h & 0xFF00 == 0xB600 => SpEffect::Unknown,
        // ADD / MOV with a high destination register; CMP writes none.
        _ if matches!(h & 0xFF00, 0x4400 | 0x4600) => {
            if ((h >> 4) & 8) | (h & 7) == 13 {
                SpEffect::Unknown
            } else {
                SpEffect::None
            }
        }
        // BLX Rm
        _ if h & 0xFF80 == 0x4780 => SpEffect::Call,
        _ => SpEffect::None,
    }
}

/// Decode a 32-bit Thumb-2 instruction's effect on SP, by the ARMv7-M
/// top-level encoding classes. Covers what an M-profile core executes; an
/// encoding outside these classes answers `Unknown`.
fn sp_effect_32(h1: u16, h2: u16) -> SpEffect {
    const SP: u16 = 13;
    let rn = h1 & 0xF;
    let hi = h2 >> 12; // Rt / RdLo
    let lo = (h2 >> 8) & 0xF; // Rd / RdHi / Rt2
    let load = h1 & 0x10 != 0;
    let gpr = |writes_sp: bool| {
        if writes_sp {
            SpEffect::Unknown
        } else {
            SpEffect::None
        }
    };
    match h1 >> 9 {
        // 1110100: load/store multiple, dual, exclusive, table branch
        0b111_0100 => {
            let writeback = h1 & 0x20 != 0;
            if h1 & 0x40 == 0 {
                let bytes = 4 * i64::from(h2.count_ones());
                match h1 {
                    0xE92D if h2 & 0xA000 == 0 => SpEffect::Deeper(bytes),
                    0xE8BD if h2 & 0x2000 != 0 => SpEffect::Unknown,
                    0xE8BD if h2 & 0x8000 != 0 => SpEffect::Return(-bytes),
                    0xE8BD => SpEffect::Deeper(-bytes),
                    _ => gpr((rn == SP && writeback) || (load && h2 & 0x2000 != 0)),
                }
            } else {
                // Counting every field read here as a destination only costs a
                // bound. A byte- or halfword-wide strex keeps its status
                // register in h2[3:0]; SP is unpredictable there and no such
                // instruction is emitted.
                gpr((rn == SP && writeback) || hi == SP || lo == SP)
            }
        }
        // 1110101: data processing, shifted register
        0b111_0101 => gpr(lo == SP),
        // 111x110, 111x111: coprocessor and VFP
        0b111_0110 | 0b111_1110 => {
            if h1 == 0xED2D && matches!(h2 & 0x0F00, 0x0A00 | 0x0B00) {
                SpEffect::Deeper(4 * i64::from(h2 & 0xFF)) // VPUSH
            } else if h1 == 0xECBD && matches!(h2 & 0x0F00, 0x0A00 | 0x0B00) {
                SpEffect::Deeper(-4 * i64::from(h2 & 0xFF)) // VPOP
            } else if h1 & 0x0FE0 == 0x0C40 {
                // VMOV between two core registers and a D/S pair
                gpr(load && (hi == SP || rn == SP))
            } else {
                gpr(rn == SP && h1 & 0x20 != 0)
            }
        }
        0b111_0111 | 0b111_1111 => {
            if h1 & 0x0100 != 0 {
                SpEffect::Unknown // Advanced SIMD / MVE
            } else {
                // MRC, VMOV and VMRS to a core register
                gpr(load && h2 & 0x10 != 0 && hi == SP)
            }
        }
        // 11110x: immediates, or (h2 bit 15) branches and system control
        0b111_1000..=0b111_1011 if h2 & 0x8000 == 0 => {
            if lo != SP {
                return SpEffect::None;
            }
            let i = (h1 >> 10) & 1;
            let imm12 = u32::from((i << 11) | ((h2 >> 4) & 0x700) | (h2 & 0xFF));
            let modified = || expand_modified_immediate(imm12);
            match h1 & 0xFBFF {
                0xF10D => SpEffect::Deeper(-i64::from(modified())), // ADD.W
                0xF1AD => SpEffect::Deeper(i64::from(modified())),  // SUB.W
                0xF20D => SpEffect::Deeper(-i64::from(imm12)),      // ADDW
                0xF2AD => SpEffect::Deeper(i64::from(imm12)),       // SUBW
                _ => SpEffect::Unknown,
            }
        }
        0b111_1000..=0b111_1011 => {
            if h2 & 0x4000 != 0 {
                SpEffect::Call // BL / BLX
            } else if h1 & 0xFFE0 == 0xF380 {
                // MSR: SYSm 8 is MSP, 9 is PSP, 0x14 CONTROL switches them
                gpr(matches!(h2 & 0xFF, 8 | 9 | 0x14))
            } else if h1 & 0xFFE0 == 0xF3E0 {
                gpr(lo == SP) // MRS
            } else {
                SpEffect::None // B.W, B<c>.W, barriers, hints, UDF.W
            }
        }
        // 1111100: load/store single
        0b111_1100 => {
            let imm8_form = h1 & 0x80 == 0 && h2 & 0x0800 != 0;
            if rn == SP && imm8_form && h2 & 0x0100 != 0 {
                // pre- or post-indexed with writeback to SP
                let imm = i64::from(h2 & 0xFF);
                let effect = if h2 & 0x0200 != 0 { -imm } else { imm };
                return match (load, hi) {
                    (true, 15) => SpEffect::Return(effect),
                    (true, SP) => SpEffect::Unknown,
                    _ => SpEffect::Deeper(effect),
                };
            }
            gpr(load && hi == SP)
        }
        // 1111101: register data processing, multiply, divide
        0b111_1101 => gpr(lo == SP || (h1 & 0xFF80 == 0xFB80 && hi == SP)),
        _ => SpEffect::Unknown,
    }
}

/// `ThumbExpandImm` for the value (ARMv7-M A5.3.2).
fn expand_modified_immediate(imm12: u32) -> u32 {
    let byte = imm12 & 0xFF;
    match imm12 >> 8 {
        0 => byte,
        1 => byte | byte << 16,
        2 => byte << 8 | byte << 24,
        3 => byte * 0x0101_0101,
        _ => (0x80 | (imm12 & 0x7F)).rotate_right(imm12 >> 7),
    }
}

/// Walk one function's FINAL emitted stream and record its own stack profile.
///
/// `encoder` must be the one that writes the object: the figure is read from
/// the bytes it produces, never from a model of them.
///
/// The running delta is signed because an epilogue `POP`/`ADD SP` legitimately
/// brings it back up; the reported figure is the maximum depth reached, which
/// is what an embedder must reserve. Code after a return in the middle of the
/// function is reached by a branch from the body, not from the epilogue above
/// it, so it resumes at the deepest level seen between two ops so far.
pub fn analyze_function(name: &str, instrs: &[ArmInstruction], encoder: &ArmEncoder) -> StackFrame {
    let mut cur: i64 = 0;
    let mut max: i64 = 0;
    let mut body: i64 = 0;
    let mut calls = Vec::new();
    // The decoder reads Thumb. A32 code has no bound, rather than a wrong one.
    let mut decline = (!encoder.is_thumb()).then_some(StackDecline::UnknownSpMove);

    for ins in instrs {
        // The reasons that name the call graph, taken from the op, where the
        // call's target still has a name. `call_indirect` reaches the stream as
        // an indirect branch (`ldr rN,[pc,#..]` + `blx rN`) on one path and as
        // the pseudo-op on another.
        match &ins.op {
            ArmOp::Bl { label } => calls.push(label.clone()),
            ArmOp::CallIndirect { .. } | ArmOp::Blx { .. } | ArmOp::Bx { .. } => {
                decline.get_or_insert(StackDecline::IndirectCall);
                continue;
            }
            _ => {}
        }
        let Ok(bytes) = encoder.encode(&ins.op) else {
            decline.get_or_insert(StackDecline::UnknownSpMove);
            continue;
        };
        let mut halves = bytes
            .chunks(2)
            .map(|b| u16::from_le_bytes([b[0], b.get(1).copied().unwrap_or(0)]));
        while let Some(h1) = halves.next() {
            let effect = if h1 >= 0xE800 {
                match halves.next() {
                    Some(h2) => sp_effect_32(h1, h2),
                    None => SpEffect::Unknown,
                }
            } else {
                sp_effect_16(h1)
            };
            match effect {
                SpEffect::None => {}
                SpEffect::Deeper(n) => cur += n,
                SpEffect::Return(n) => {
                    // An epilogue that does not land on the entry SP means the
                    // walk lost count somewhere above it.
                    if cur + n != 0 {
                        decline.get_or_insert(StackDecline::UnknownSpMove);
                    }
                    cur = body;
                }
                SpEffect::Call if matches!(ins.op, ArmOp::Bl { .. }) => {}
                SpEffect::Call | SpEffect::Unknown => {
                    decline.get_or_insert(StackDecline::UnknownSpMove);
                }
            }
            max = max.max(cur);
        }
        body = body.max(cur);
    }

    StackFrame {
        name: name.to_string(),
        own_bytes: max.max(0) as u64,
        calls,
        decline,
    }
}

/// Compose per-function profiles into a per-function maximum over the call
/// tree: `total(f) = own(f) + MAX over call sites of total(callee)`.
///
/// `index_by_label` maps a direct-call label (`func_<idx>`) to a position in
/// `frames`; a label absent from it is an external callee and declines.
pub fn compose(frames: &[StackFrame], index_by_label: &HashMap<String, usize>) -> Vec<StackResult> {
    #[derive(Clone)]
    enum State {
        Pending,
        OnStack,
        Bounded(u64),
        Declined(StackDecline),
    }
    let mut state = vec![State::Pending; frames.len()];

    fn resolve(
        i: usize,
        frames: &[StackFrame],
        index_by_label: &HashMap<String, usize>,
        state: &mut Vec<State>,
    ) -> State {
        match &state[i] {
            State::Bounded(b) => return State::Bounded(*b),
            State::Declined(d) => return State::Declined(d.clone()),
            // A back-edge: this node is already on the current DFS path, so the
            // call graph has a cycle and no finite depth exists.
            State::OnStack => return State::Declined(StackDecline::Recursion),
            State::Pending => {}
        }
        if let Some(d) = &frames[i].decline {
            let s = State::Declined(d.clone());
            state[i] = s.clone();
            return s;
        }
        state[i] = State::OnStack;
        let mut deepest: u64 = 0;
        for label in &frames[i].calls {
            let Some(&j) = index_by_label.get(label) else {
                let s = State::Declined(StackDecline::ExternalCall);
                state[i] = s.clone();
                return s;
            };
            match resolve(j, frames, index_by_label, state) {
                State::Bounded(b) => deepest = deepest.max(b),
                State::Declined(StackDecline::Recursion) => {
                    // Name the cycle as recursion at every node on it, rather
                    // than reporting the caller as merely "callee-unbounded".
                    let s = State::Declined(StackDecline::Recursion);
                    state[i] = s.clone();
                    return s;
                }
                State::Declined(_) => {
                    let s = State::Declined(StackDecline::CalleeUnbounded);
                    state[i] = s.clone();
                    return s;
                }
                State::Pending | State::OnStack => unreachable!("resolve always settles"),
            }
        }
        let s = State::Bounded(frames[i].own_bytes.saturating_add(deepest));
        state[i] = s.clone();
        s
    }

    (0..frames.len())
        .map(|i| match resolve(i, frames, index_by_label, &mut state) {
            State::Bounded(b) => StackResult::Bounded {
                name: frames[i].name.clone(),
                bytes: b,
            },
            State::Declined(d) => StackResult::Declined {
                name: frames[i].name.clone(),
                reason: d,
            },
            State::Pending | State::OnStack => unreachable!("resolve always settles"),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use synth_synthesis::{Operand2, Reg};

    fn ins(op: ArmOp) -> ArmInstruction {
        ArmInstruction {
            op,
            source_line: None,
        }
    }
    fn add_sp(n: i32) -> ArmInstruction {
        ins(ArmOp::Add {
            rd: Reg::SP,
            rn: Reg::SP,
            op2: Operand2::Imm(n),
        })
    }
    const SAVED: [Reg; 6] = [Reg::R4, Reg::R5, Reg::R6, Reg::R7, Reg::R8, Reg::LR];
    fn push(n: usize) -> ArmInstruction {
        ins(ArmOp::Push {
            regs: SAVED[6 - n..].to_vec(),
        })
    }
    fn pop(n: usize) -> ArmInstruction {
        ins(ArmOp::Pop {
            regs: SAVED[..n].to_vec(),
        })
    }
    /// The epilogue of a `push(6)` prologue.
    fn ret() -> ArmInstruction {
        let mut regs = SAVED[..5].to_vec();
        regs.push(Reg::PC);
        ins(ArmOp::Pop { regs })
    }
    fn walk(name: &str, instrs: &[ArmInstruction]) -> StackFrame {
        analyze_function(name, instrs, &ArmEncoder::new_thumb2())
    }
    fn effect(hw: &[u16]) -> SpEffect {
        match hw {
            [h] => sp_effect_16(*h),
            [a, b] => sp_effect_32(*a, *b),
            _ => unreachable!(),
        }
    }
    fn sub_sp(n: i32) -> ArmInstruction {
        ins(ArmOp::Sub {
            rd: Reg::SP,
            rn: Reg::SP,
            op2: Operand2::Imm(n),
        })
    }

    #[test]
    fn prologue_push_counts_even_with_no_sub_sp() {
        // The `leaf` shape: frame_size 0 emits NO `sub sp`, yet the function
        // still consumes its callee-saved push. Summing `sub sp` alone reports
        // 0 here — the under-count that makes #1341's 1456 B look ample.
        let f = walk("leaf", &[push(2), pop(2)]);
        assert_eq!(f.own_bytes, 8, "2 registers pushed = 8 bytes, not 0");
    }

    #[test]
    fn frame_is_push_plus_sub_sp() {
        let f = walk("mid", &[push(6), sub_sp(32)]);
        assert_eq!(f.own_bytes, 24 + 32);
    }

    #[test]
    fn transient_push_inside_the_body_raises_the_maximum() {
        // An encoder expansion (I64Popcnt/Rotl/Rotr really do this) pushes
        // mid-body. The reported figure is the MAXIMUM depth, not the depth at
        // the end, so a transient that is popped again still counts.
        let f = walk("t", &[push(6), sub_sp(8), push(2), pop(2)]);
        assert_eq!(f.own_bytes, 24 + 8 + 8);
    }

    #[test]
    fn an_expansion_that_pushes_and_pops_counts_its_peak() {
        // PUSH {R3,R4,R5} .. POP {R3,R4,R5}: 12 bytes deeper, net zero. The
        // op-level walk reported 24 here.
        let popcnt = ins(ArmOp::I64Popcnt {
            rd: Reg::R0,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
        });
        let f = walk("p", &[push(6), popcnt.clone(), ret()]);
        assert_eq!((f.own_bytes, f.decline), (24 + 12, None));
        // The same op after an early return: the epilogue above it must not
        // reset the depth it is counted from.
        let f = walk(
            "q",
            &[
                push(6),
                sub_sp(8),
                add_sp(8),
                ret(),
                popcnt,
                add_sp(8),
                ret(),
            ],
        );
        assert_eq!((f.own_bytes, f.decline), (24 + 8 + 12, None));
    }

    #[test]
    fn a_float_op_does_not_decline() {
        let add = ins(ArmOp::F32Add {
            sd: synth_synthesis::VfpReg::S0,
            sn: synth_synthesis::VfpReg::S0,
            sm: synth_synthesis::VfpReg::S1,
        });
        let enc = ArmEncoder::new_thumb2_with_fpu(Some(synth_core::target::FPUPrecision::Single));
        let f = analyze_function("a", &[push(2), add], &enc);
        assert_eq!((f.own_bytes, f.decline), (8, None));
    }

    #[test]
    fn what_the_decoder_cannot_price_declines() {
        use SpEffect::{Call, Deeper, None, Return, Unknown};
        // (encoding, effect, mnemonic)
        let table: &[(&[u16], SpEffect, &str)] = &[
            (&[0xB40F], Deeper(16), "push {r0-r3}"),
            (&[0xB510], Deeper(8), "push {r4, lr}"),
            (&[0xBC01], Deeper(-4), "pop {r0}"),
            (&[0xBD10], Return(-8), "pop {r4, pc}"),
            (&[0xB090], Deeper(64), "sub sp, #64"),
            (&[0xB010], Deeper(-64), "add sp, #64"),
            (&[0x4685], Unknown, "mov sp, r0"),
            (&[0x4485], Unknown, "add sp, r0"),
            (&[0x4668], None, "mov r0, sp"),
            (&[0x4780], Call, "blx r0"),
            (&[0xE92D, 0x41F0], Deeper(24), "push.w {r4-r8, lr}"),
            (&[0xE8BD, 0x81F0], Return(-24), "pop.w {r4-r8, pc}"),
            (&[0xE8BD, 0x0FF0], Deeper(-32), "pop.w {r4-r11}"),
            (&[0xE8AD, 0x0003], Unknown, "stmia sp!, {r0, r1}"),
            (&[0xE96D, 0x0102], Unknown, "strd r0, r1, [sp, #-8]!"),
            (&[0xE9DD, 0x0102], None, "ldrd r0, r1, [sp, #8]"),
            (&[0xF84D, 0x3D04], Deeper(4), "str r3, [sp, #-4]!"),
            (&[0xF85D, 0x3B04], Deeper(-4), "ldr r3, [sp], #4"),
            (&[0xF85D, 0xFB04], Return(-4), "ldr pc, [sp], #4"),
            (&[0xF8DD, 0xD008], Unknown, "ldr sp, [sp, #8]"),
            (&[0xF8CD, 0xD008], None, "str sp, [sp, #8]"),
            (&[0xF1AD, 0x0D40], Deeper(64), "sub.w sp, sp, #64"),
            (&[0xF5AD, 0x5D80], Deeper(4096), "sub.w sp, sp, #4096"),
            (&[0xF10D, 0x0D40], Deeper(-64), "add.w sp, sp, #64"),
            (&[0xF2AD, 0x4D04], Deeper(1028), "subw sp, sp, #1028"),
            (&[0xF1A0, 0x0D40], Unknown, "sub.w sp, r0, #64"),
            (&[0xF1AD, 0x0040], None, "sub.w r0, sp, #64"),
            (&[0xEBAD, 0x0D00], Unknown, "sub.w sp, sp, r0"),
            (&[0xED2D, 0x8B10], Deeper(64), "vpush {d8-d15}"),
            (&[0xECBD, 0x8B10], Deeper(-64), "vpop {d8-d15}"),
            (&[0xED2D, 0x0A01], Deeper(4), "vpush {s0}"),
            (&[0xEE30, 0x0A20], None, "vadd.f32 s0, s0, s1"),
            (&[0xEE10, 0xDA10], Unknown, "vmov sp, s0"),
            (&[0xEE10, 0x0A10], None, "vmov r0, s0"),
            (&[0xEC51, 0x0B10], None, "vmov r0, r1, d0"),
            (&[0xF380, 0x8808], Unknown, "msr msp, r0"),
            (&[0xF000, 0xF800], Call, "bl"),
            (&[0xF000, 0x8000], None, "beq.w"),
            (&[0xF3AF, 0x8000], None, "nop.w"),
            (&[0xEF00, 0x0D00], Unknown, "an Advanced SIMD encoding"),
        ];
        for (hw, want, what) in table {
            assert_eq!(effect(hw), *want, "{what}: {hw:04x?}");
        }
    }

    #[test]
    fn a_planted_unknown_sp_write_and_an_unbalanced_epilogue_decline() {
        let mov_sp = ins(ArmOp::Mov {
            rd: Reg::SP,
            op2: Operand2::Reg(Reg::R0),
        });
        let f = walk("m", &[push(6), mov_sp, ret()]);
        assert_eq!(f.decline, Some(StackDecline::UnknownSpMove));
        let f = walk("u", &[push(6), sub_sp(8), ret()]);
        assert_eq!(f.decline, Some(StackDecline::UnknownSpMove));
    }

    #[test]
    fn a32_code_declines_whatever_its_bytes_look_like() {
        for body in [vec![], vec![ins(ArmOp::Nop)], vec![push(6), ret()]] {
            let f = analyze_function("a32", &body, &ArmEncoder::new_arm32());
            assert_eq!(f.decline, Some(StackDecline::UnknownSpMove));
        }
    }

    #[test]
    fn composition_takes_the_max_over_branches_not_the_sum() {
        // THE load-bearing test. top calls a and b; a and b are never live at
        // the same time. A trip-weighted or summing composer reports 56+56+56;
        // the truth is 56 + max(56, 56) = 112.
        let frames = vec![
            StackFrame {
                name: "top".into(),
                own_bytes: 56,
                calls: vec!["func_1".into(), "func_2".into()],
                decline: None,
            },
            StackFrame {
                name: "a".into(),
                own_bytes: 56,
                calls: vec![],
                decline: None,
            },
            StackFrame {
                name: "b".into(),
                own_bytes: 56,
                calls: vec![],
                decline: None,
            },
        ];
        let idx = HashMap::from([("func_1".to_string(), 1), ("func_2".to_string(), 2)]);
        let out = compose(&frames, &idx);
        match &out[0] {
            StackResult::Bounded { bytes, .. } => assert_eq!(
                *bytes, 112,
                "must be own + MAX(callees) = 112, not the sum 168"
            ),
            other => panic!("expected bounded, got {other:?}"),
        }
    }

    #[test]
    fn a_cycle_declines_recursion_rather_than_looping_forever() {
        let frames = vec![
            StackFrame {
                name: "f".into(),
                own_bytes: 8,
                calls: vec!["func_1".into()],
                decline: None,
            },
            StackFrame {
                name: "g".into(),
                own_bytes: 8,
                calls: vec!["func_0".into()],
                decline: None,
            },
        ];
        let idx = HashMap::from([("func_0".to_string(), 0), ("func_1".to_string(), 1)]);
        for r in compose(&frames, &idx) {
            match r {
                StackResult::Declined { reason, .. } => assert_eq!(reason, StackDecline::Recursion),
                other => panic!("expected a recursion decline, got {other:?}"),
            }
        }
    }

    #[test]
    fn an_unresolved_label_is_an_external_call_decline_not_a_zero() {
        let frames = vec![StackFrame {
            name: "f".into(),
            own_bytes: 24,
            calls: vec!["func_99".into()],
            decline: None,
        }];
        match &compose(&frames, &HashMap::new())[0] {
            StackResult::Declined { reason, .. } => assert_eq!(*reason, StackDecline::ExternalCall),
            other => panic!("an unknown callee must DECLINE, not contribute 0: {other:?}"),
        }
    }

    #[test]
    fn a_decline_propagates_up_as_callee_unbounded() {
        let frames = vec![
            StackFrame {
                name: "top".into(),
                own_bytes: 24,
                calls: vec!["func_1".into()],
                decline: None,
            },
            StackFrame {
                name: "bad".into(),
                own_bytes: 24,
                calls: vec![],
                decline: Some(StackDecline::IndirectCall),
            },
        ];
        let idx = HashMap::from([("func_1".to_string(), 1)]);
        match &compose(&frames, &idx)[0] {
            StackResult::Declined { reason, .. } => {
                assert_eq!(*reason, StackDecline::CalleeUnbounded)
            }
            other => panic!("expected propagation, got {other:?}"),
        }
    }
}
