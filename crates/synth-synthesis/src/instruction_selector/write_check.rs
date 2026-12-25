//! RQ-93-WRITECHECK: no operation writes a register whose value is read later.
//!
//! The direct selector keeps the wasm operand stack as a list of places
//! ([`StackVal`]). An operation consumes entries at the top; every entry below
//! them is read by a later operation. This check compares the code each
//! operation emitted with that list, on the emitted instructions and with the
//! exhaustive write tables of [`crate::home_alias`], so it does not depend on
//! which arm emitted them:
//!
//!   * an entry that stayed where it was: no instruction of the operation
//!     writes its registers or its frame slot, except with its own value;
//!   * an entry that moved: it is saved before the first write of its old
//!     registers, and its new place, register or slot, holds the value at the
//!     end on every way ([`holds`]). A write on a way out of the function does
//!     not count;
//!   * at the `end` of an `if`, or of a block a branch leaves, no entry
//!     beneath moved in the code of that `end` ([`super::check_join_state`]
//!     sees only the moves made before it).
//!
//! Locals in registers are the second half of the rule; `home_alias::audit`
//! checks them on the same stream.
//!
//! Not covered: code no path reaches, a frame slot written through another
//! register than SP, and what an operation does with its own operands and
//! scratch registers.
//!
//! A hit refuses the function. It never rewrites code.

use super::*;
use crate::home_alias::{
    Home, store_footprint, vfp_slots, write_is_bracketed_by_save_restore, write_is_terminal,
    writes_home,
};

/// The marker of this check's refusal.
pub const WAITING_VALUE_WRITTEN: &str = "a register was written while its value is still needed";

/// The operand stack before one operation, and where that operation's code starts.
pub(super) struct WriteCheck {
    idx: usize,
    start: usize,
    /// The entries the operation leaves on the stack, bottom first.
    waiting: Vec<StackVal>,
    /// An `end` more than one path reaches.
    join: bool,
}

impl WriteCheck {
    /// `None` for code no path reaches. `call_args` is the number of operands
    /// of a `call`/`call_indirect`, the table index included.
    pub(super) fn before(
        idx: usize,
        op: &WasmOp,
        reachable: bool,
        call_args: usize,
        stack: &[StackVal],
        labels: &[BlockLabel],
        start: usize,
    ) -> Option<Self> {
        use WasmOp::*;
        let target = |d: u32| {
            let i = labels.len().checked_sub(1 + d as usize)?;
            Some(labels[i].entry_height)
        };
        let mut join = false;
        let mut live = stack;
        let keep = match op {
            // The other arm, or a branch, may reach these when the code before
            // them does not.
            Else | End => {
                let bl = labels.last()?;
                if let Some(prefix) = bl.dead_prefix.as_deref() {
                    live = prefix;
                }
                join = matches!(op, End) && !bl.is_loop && (bl.is_if || bl.branched);
                bl.entry_height
            }
            _ if !reachable => return None,
            Return | Unreachable => return None,
            Br(d) => target(*d)?,
            BrTable { targets, default } => targets
                .iter()
                .chain(std::iter::once(default))
                .filter_map(|&d| target(d))
                .max()?,
            If => stack.len().saturating_sub(1),
            Call(_) | CallIndirect { .. } => stack.len().saturating_sub(call_args),
            _ => match synth_core::wasm_stack_check::fixed_stack_effect(op) {
                Some((pops, _)) => stack.len().saturating_sub(pops as usize),
                None => stack.len(),
            },
        };
        Some(Self {
            idx,
            start,
            waiting: live[..keep.min(live.len())].to_vec(),
            join,
        })
    }

    /// Check the operation's code; `stack` is the operand stack after it, and
    /// `entry` the number of instructions before the first operation.
    pub(super) fn after(
        &self,
        instrs: &[ArmInstruction],
        entry: usize,
        stack: &[StackVal],
    ) -> Result<()> {
        if self.join && !stack.starts_with(&self.waiting) {
            return Err(synth_core::Error::synthesis(format!(
                "{JOIN_STATE_MOVED} (RQ-93-JOINSTATE): the code of the end itself \
                 moved it, on one path only"
            )));
        }
        let start = self.start_in(instrs, entry);
        for (pos, old) in self.waiting.iter().enumerate() {
            let new = stack.get(pos);
            let moved = new != Some(old);
            for (half, home) in homes(old).into_iter().enumerate() {
                for k in writes(instrs, start, &home) {
                    let saved = moved && instrs[start..k].iter().any(|i| saves(&i.op, &home));
                    // Its own value, taken back from a copy, changes nothing.
                    let same = || holds(&instrs[start..=k], &home, old, half, self.idx);
                    if !saved
                        && !same()
                        && !write_is_terminal(instrs, k, self.idx)
                        && !write_is_bracketed_by_save_restore(instrs, k, self.idx, &home)
                    {
                        return Err(self.refuse(&instrs[k], &home, pos));
                    }
                    if moved {
                        break;
                    }
                }
            }
            if moved && let Some(new) = new {
                for (half, home) in homes(new).into_iter().enumerate() {
                    if holds(&instrs[start..], &home, old, half, self.idx) {
                        continue;
                    }
                    let last = writes(instrs, start, &home)
                        .rfind(|&k| !write_is_terminal(instrs, k, self.idx));
                    return Err(match last {
                        Some(k) => self.refuse(&instrs[k], &home, pos),
                        None => self.not_brought(pos, &home),
                    });
                }
            }
            // In the frame, moved there or there before.
            if let Some((slot, words)) = new.and_then(slot_of) {
                for half in 0..words {
                    let at = slot + 4 * half as i32;
                    if !frame_holds(&instrs[start..], at, old, half, self.idx) {
                        return Err(self.not_brought(pos, &slot));
                    }
                }
            }
        }
        Ok(())
    }

    /// Where the operation's code starts now. An arm may take back a constant an
    /// earlier operation put in a register, which moves everything after it.
    /// Never in the function's entry code, which belongs to no operation.
    fn start_in(&self, instrs: &[ArmInstruction], entry: usize) -> usize {
        let earlier = instrs
            .iter()
            .rposition(|i| i.source_line.is_some_and(|line| line < self.idx));
        self.start
            .min(earlier.map_or(entry, |last| entry.max(last + 1)))
    }

    fn not_brought(&self, pos: usize, place: &impl std::fmt::Debug) -> synth_core::Error {
        synth_core::Error::synthesis(format!(
            "{WAITING_VALUE_WRITTEN} (RQ-93-WRITECHECK): operation {} leaves operand {pos} \
             in {place:?}, not brought there on every way; refused, not compiled wrong",
            self.idx
        ))
    }

    fn refuse(&self, ins: &ArmInstruction, home: &Home, pos: usize) -> synth_core::Error {
        synth_core::Error::synthesis(format!(
            "{WAITING_VALUE_WRITTEN} (RQ-93-WRITECHECK): operation {} emits `{:?}`, which \
             writes {home:?}, the place of operand {pos}. The function is not compiled \
             rather than compiled wrong; splitting it into smaller functions usually avoids this",
            self.idx, ins.op
        ))
    }
}

/// The registers an entry lives in; none for one in the frame.
fn homes(v: &StackVal) -> Vec<Home> {
    match *v {
        StackVal::Reg { reg, is_i64 } => {
            let hi = is_i64.then(|| i64_pair_hi(reg).ok()).flatten();
            std::iter::once(reg)
                .chain(hi)
                .map(|r| Home::Gp(r, 0))
                .collect()
        }
        StackVal::Float { sreg: r } | StackVal::Double { dreg: r } => vfp_slots(r)
            .into_iter()
            .map(|s| Home::Vfp(s, 0, 0))
            .collect(),
        _ => Vec::new(),
    }
}

/// The instructions from `start` on that write `home`, without a register's
/// move to itself.
fn writes<'a>(
    instrs: &'a [ArmInstruction],
    start: usize,
    home: &'a Home,
) -> impl DoubleEndedIterator<Item = usize> + 'a {
    (start..instrs.len()).filter(move |&k| {
        let op = &instrs[k].op;
        writes_home(op, home)
            && !matches!(op, ArmOp::Mov { rd, op2: Operand2::Reg(rs) } if rd == rs)
    })
}

/// Does every way through `code` reach its last instruction, and run each one at
/// most once? A branch to a label that is not behind it in `code` goes past the
/// end or back.
fn always_reached(code: &[ArmInstruction]) -> bool {
    code.iter().enumerate().all(|(at, i)| match &i.op {
        ArmOp::B { label: to }
        | ArmOp::Bcc { label: to, .. }
        | ArmOp::Bhs { label: to }
        | ArmOp::Blo { label: to } => code[at..]
            .iter()
            .any(|l| matches!(&l.op, ArmOp::Label { name } if name == to)),
        // A branch without a label: only the one that skips a single trap.
        ArmOp::BOffset { offset } | ArmOp::BCondOffset { offset, .. } => {
            *offset == 0 && matches!(code.get(at + 1), Some(n) if matches!(n.op, ArmOp::Udf { .. }))
        }
        ArmOp::BrTable { .. } => false,
        _ => true,
    })
}

/// The frame offset and the number of words of an entry in the frame.
fn slot_of(v: &StackVal) -> Option<(i32, usize)> {
    match *v {
        StackVal::Spilled { lo_slot, is_i64 } => Some((lo_slot, 1 + usize::from(is_i64))),
        StackVal::FloatSpilled { slot } => Some((slot, 1)),
        StackVal::DoubleSpilled { slot } => Some((slot, 2)),
        _ => None,
    }
}

/// Does `op` copy the value of `home` somewhere else?
fn saves(op: &ArmOp, home: &Home) -> bool {
    match (op, *home) {
        (
            ArmOp::Str { rd, .. }
            | ArmOp::Mov {
                op2: Operand2::Reg(rd),
                ..
            },
            Home::Gp(r, _),
        ) => *rd == r,
        (ArmOp::I64Str { rdlo, rdhi, .. }, Home::Gp(r, _)) => *rdlo == r || *rdhi == r,
        (
            ArmOp::F32Store { sd: v, .. }
            | ArmOp::F64Store { dd: v, .. }
            | ArmOp::I32ReinterpretF32 { sm: v, .. }
            | ArmOp::I64ReinterpretF64 { dm: v, .. },
            Home::Vfp(s, _, _),
        ) => vfp_slots(*v).contains(&s),
        _ => false,
    }
}

/// After `code`, does `place` hold word `half` of the value that was at `old`
/// before it, on every way? (0 is the low register or the only one.) Followed
/// back through register copies and the frame; anything else is a no.
fn holds(code: &[ArmInstruction], place: &Home, old: &StackVal, half: usize, idx: usize) -> bool {
    let last = writes(code, 0, place).rfind(|&k| {
        !write_is_terminal(code, k, idx) && !write_is_bracketed_by_save_restore(code, k, idx, place)
    });
    let Some(k) = last else {
        return homes(old).get(half) == Some(place);
    };
    let before = &code[..k];
    let gp = |r: Reg| holds(before, &Home::Gp(r, 0), old, half, idx);
    let vfp = |s: u8| holds(before, &Home::Vfp(s, 0, 0), old, half, idx);
    let frame = |addr: &MemAddr, word: usize| {
        addr.base == Reg::SP
            && addr.offset_reg.is_none()
            && frame_holds(before, addr.offset + 4 * word as i32, old, half, idx)
    };
    // Which word of a two-word destination `place` is.
    let high = |hi: Reg| usize::from(*place == Home::Gp(hi, 0));
    let word = |d: VfpReg| {
        let slots = vfp_slots(d);
        slots.iter().position(|&s| *place == Home::Vfp(s, 0, 0))
    };
    always_reached(&code[..=k])
        && match &code[k].op {
            ArmOp::Mov {
                op2: Operand2::Reg(rs),
                ..
            } => gp(*rs),
            ArmOp::Ldr { addr, .. } | ArmOp::F32Load { addr, .. } => frame(addr, 0),
            ArmOp::I64Ldr { rdhi, addr, .. } => frame(addr, high(*rdhi)),
            ArmOp::F64Load { dd, addr } => word(*dd).is_some_and(|w| frame(addr, w)),
            ArmOp::F32ReinterpretI32 { rm, .. } => gp(*rm),
            ArmOp::F64ReinterpretI64 { dd, rmlo, rmhi } => {
                word(*dd).is_some_and(|w| gp([*rmlo, *rmhi][w]))
            }
            ArmOp::I32ReinterpretF32 { sm, .. } => vfp(vfp_slots(*sm)[0]),
            ArmOp::I64ReinterpretF64 { rdhi, dm, .. } => {
                vfp_slots(*dm).get(high(*rdhi)).is_some_and(|&s| vfp(s))
            }
            _ => false,
        }
}

/// The same for the word at `[sp, #at]`, SP as it is after `code`.
fn frame_holds(code: &[ArmInstruction], at: i32, old: &StackVal, half: usize, idx: usize) -> bool {
    let mut at = at;
    for k in (0..code.len()).rev() {
        let op = &code[k].op;
        match op {
            ArmOp::Push { regs } => at -= 4 * regs.len() as i32,
            // A return: what comes after it is reached by a branch from before.
            ArmOp::Pop { regs } if !regs.contains(&Reg::PC) => at += 4 * regs.len() as i32,
            // SP moved in another way: not followed, unless on the way out.
            _ if writes_home(op, &Home::Gp(Reg::SP, 0)) && !write_is_terminal(code, k, idx) => {
                return false;
            }
            _ => {}
        }
        if at < 0 {
            return false;
        }
        let Some(Some((Reg::SP, offset, width))) = store_footprint(op) else {
            continue;
        };
        if matches!(op, ArmOp::Push { .. }) || offset >= at + 4 || at >= offset + width {
            continue;
        }
        let before = &code[..k];
        let gp = |r: Reg| holds(before, &Home::Gp(r, 0), old, half, idx);
        let word = usize::from(at == offset + 4);
        return (at == offset || at == offset + 4)
            && always_reached(&code[..=k])
            && match op {
                ArmOp::Str { rd, .. } => gp(*rd),
                ArmOp::I64Str { rdlo, rdhi, .. } => gp([*rdlo, *rdhi][word]),
                ArmOp::F32Store { sd: v, .. } | ArmOp::F64Store { dd: v, .. } => vfp_slots(*v)
                    .get(word)
                    .is_some_and(|&s| holds(before, &Home::Vfp(s, 0, 0), old, half, idx)),
                _ => false,
            };
    }
    // Not stored here: it must have been there before.
    slot_of(old).is_some_and(|(slot, words)| half < words && at == slot + 4 * half as i32)
}

#[cfg(test)]
mod tests {
    use super::*;

    const R0: StackVal = StackVal::Reg {
        reg: Reg::R0,
        is_i64: false,
    };

    fn mov(rd: Reg, rs: Reg) -> ArmOp {
        ArmOp::Mov {
            rd,
            op2: Operand2::Reg(rs),
        }
    }

    /// The verdict on code that leaves `after` where `before` waited.
    fn verdict(before: StackVal, after: StackVal, join: bool, code: &[ArmOp]) -> Result<()> {
        let instrs: Vec<_> = code
            .iter()
            .map(|op| ArmInstruction {
                op: op.clone(),
                source_line: Some(3),
            })
            .collect();
        WriteCheck {
            idx: 3,
            start: 0,
            waiting: vec![before],
            join,
        }
        .after(&instrs, 0, &[after])
    }

    #[test]
    fn a_waiting_value_may_not_be_overwritten() {
        let hit = verdict(R0, R0, false, &[mov(Reg::R0, Reg::R5)]).unwrap_err();
        assert!(hit.to_string().contains(WAITING_VALUE_WRITTEN), "{hit}");
        verdict(R0, R0, false, &[mov(Reg::R1, Reg::R5)]).unwrap();
        // Both halves of a pair wait.
        let pair = StackVal::i64(Reg::R0);
        verdict(pair, pair, false, &[mov(Reg::R1, Reg::R5)]).unwrap_err();
    }

    #[test]
    fn a_value_may_move_if_it_arrives() {
        let r4 = StackVal::i32(Reg::R4);
        // Straight there, in two steps, and with the old register reused after.
        verdict(R0, r4, false, &[mov(Reg::R4, Reg::R0)]).unwrap();
        verdict(
            R0,
            r4,
            false,
            &[mov(Reg::R1, Reg::R0), mov(Reg::R4, Reg::R1)],
        )
        .unwrap();
        verdict(
            R0,
            r4,
            false,
            &[mov(Reg::R4, Reg::R0), mov(Reg::R0, Reg::R5)],
        )
        .unwrap();
        // The registers a return restores do not count as the last write.
        let out = |pop: Vec<Reg>| {
            let skip = ArmOp::Bcc {
                cond: Condition::EQ,
                label: "on".into(),
            };
            let on = ArmOp::Label { name: "on".into() };
            verdict(
                R0,
                r4,
                false,
                &[mov(Reg::R4, Reg::R0), skip, ArmOp::Pop { regs: pop }, on],
            )
        };
        out(vec![Reg::R4, Reg::PC]).unwrap();
        out(vec![Reg::R4]).unwrap_err();
        // Brought there on one way only, to a register and to the frame.
        let (beq, on) = (
            ArmOp::Bcc {
                cond: Condition::EQ,
                label: "on".into(),
            },
            ArmOp::Label { name: "on".into() },
        );
        let store = ArmOp::Str {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::SP, 16),
        };
        let slot = StackVal::Spilled {
            lo_slot: 16,
            is_i64: false,
        };
        let one_way = |op: ArmOp| [beq.clone(), op, on.clone()];
        verdict(R0, r4, false, &one_way(mov(Reg::R4, Reg::R0))).unwrap_err();
        verdict(R0, slot, false, &one_way(store.clone())).unwrap_err();
        verdict(R0, slot, false, std::slice::from_ref(&store)).unwrap();
        verdict(R0, slot, false, &[]).unwrap_err();
        verdict(R0, slot, false, &[mov(Reg::R0, Reg::R5), store]).unwrap_err();
        // Stored from a copy: of the value, of another one, made on one way only.
        let from_r7 = ArmOp::Str {
            rd: Reg::R7,
            addr: MemAddr::imm(Reg::SP, 16),
        };
        let copy = mov(Reg::R7, Reg::R0);
        verdict(R0, slot, false, &[copy.clone(), from_r7.clone()]).unwrap();
        verdict(R0, slot, false, &[mov(Reg::R7, Reg::R5), from_r7.clone()]).unwrap_err();
        verdict(R0, slot, false, &[beq.clone(), copy, on.clone(), from_r7]).unwrap_err();
        // Said to have moved, but nothing brought it there.
        verdict(R0, r4, false, &[mov(Reg::R1, Reg::R0)]).unwrap_err();
        // Overwritten before it was saved, and overwritten where it went.
        verdict(
            R0,
            r4,
            false,
            &[mov(Reg::R0, Reg::R5), mov(Reg::R4, Reg::R0)],
        )
        .unwrap_err();
        verdict(
            R0,
            r4,
            false,
            &[mov(Reg::R4, Reg::R0), mov(Reg::R4, Reg::R5)],
        )
        .unwrap_err();
        verdict(
            R0,
            r4,
            false,
            &[
                mov(Reg::R1, Reg::R0),
                mov(Reg::R1, Reg::R5),
                mov(Reg::R4, Reg::R1),
            ],
        )
        .unwrap_err();
    }

    #[test]
    fn every_step_of_a_move_is_on_every_way() {
        let r4 = StackVal::i32(Reg::R4);
        let beq = ArmOp::Bcc {
            cond: Condition::EQ,
            label: "on".into(),
        };
        let on = ArmOp::Label { name: "on".into() };
        let slot = MemAddr::imm(Reg::SP, 16);
        let store = |rd| ArmOp::Str {
            rd,
            addr: slot.clone(),
        };
        let load = |rd| ArmOp::Ldr {
            rd,
            addr: slot.clone(),
        };
        // The last step is always reached, the one before it is not.
        let two = [mov(Reg::R1, Reg::R0), mov(Reg::R4, Reg::R1)];
        let [a, b] = two.clone();
        verdict(R0, r4, false, &two).unwrap();
        verdict(R0, r4, false, &[beq.clone(), a, on.clone(), b]).unwrap_err();
        // A numeric branch may skip a trap, not a step.
        let over = ArmOp::BCondOffset {
            cond: Condition::NE,
            offset: 0,
        };
        let trap = ArmOp::Udf { imm: 0 };
        let [a, b] = two.clone();
        verdict(R0, r4, false, &[over.clone(), trap, a.clone(), b.clone()]).unwrap();
        verdict(R0, r4, false, &[over, a, b]).unwrap_err();
        // The same through the frame; and another value stored in between.
        let (put, get) = (store(Reg::R0), load(Reg::R4));
        verdict(R0, r4, false, &[put.clone(), get.clone()]).unwrap();
        verdict(R0, r4, false, &[beq, put.clone(), on, get.clone()]).unwrap_err();
        verdict(R0, r4, false, &[put.clone(), store(Reg::R5), get.clone()]).unwrap_err();
        // Stored after the register had been written.
        verdict(R0, r4, false, &[mov(Reg::R0, Reg::R5), put, get]).unwrap_err();
    }

    #[test]
    fn a_frame_slot_is_followed_through_push_and_pop() {
        let slot = StackVal::Spilled {
            lo_slot: 16,
            is_i64: false,
        };
        let r4 = StackVal::i32(Reg::R4);
        let store = |rd, at| ArmOp::Str {
            rd,
            addr: MemAddr::imm(Reg::SP, at),
        };
        let load = |rd, at| ArmOp::Ldr {
            rd,
            addr: MemAddr::imm(Reg::SP, at),
        };
        let regs = || vec![Reg::R5, Reg::R6];
        let push = ArmOp::Push { regs: regs() };
        let pop = ArmOp::Pop { regs: regs() };
        let down = ArmOp::Sub {
            rd: Reg::SP,
            rn: Reg::SP,
            op2: Operand2::Imm(8),
        };
        // A value that stays in the frame: not touched, or the word beside it.
        verdict(slot, slot, false, &[store(Reg::R5, 12)]).unwrap();
        verdict(slot, slot, false, &[store(Reg::R5, 16)]).unwrap_err();
        // After a push the same word is 8 bytes further up.
        verdict(slot, r4, false, &[load(Reg::R4, 16)]).unwrap();
        let around = |at| [push.clone(), load(Reg::R4, at), pop.clone()];
        verdict(slot, r4, false, &around(24)).unwrap();
        verdict(slot, r4, false, &around(16)).unwrap_err();
        let hit = [push.clone(), store(Reg::R5, 24), pop.clone()];
        verdict(slot, slot, false, &hit).unwrap_err();
        // SP moved in a way that is not followed.
        verdict(slot, r4, false, &[down, load(Reg::R4, 24)]).unwrap_err();
    }

    #[test]
    fn a_register_may_get_its_own_value_back() {
        let pair = StackVal::i64(Reg::R2);
        let there = [mov(Reg::R4, Reg::R2), mov(Reg::R5, Reg::R3)];
        let back = [mov(Reg::R2, Reg::R4), mov(Reg::R3, Reg::R5)];
        let all = [there.clone(), back.clone()].concat();
        verdict(pair, pair, false, &all).unwrap();
        // Crossed over, only half copied, or the copy written in between.
        let crossed = [mov(Reg::R2, Reg::R5), mov(Reg::R3, Reg::R4)];
        verdict(pair, pair, false, &[there.clone(), crossed].concat()).unwrap_err();
        verdict(pair, pair, false, &[&there[..1], &back[..]].concat()).unwrap_err();
        let written = [&there[..], &[mov(Reg::R4, Reg::R6)], &back[..]].concat();
        verdict(pair, pair, false, &written).unwrap_err();
    }

    #[test]
    fn a_constant_taken_back_does_not_hide_the_save() {
        let slot = MemAddr::imm(Reg::SP, 8);
        let at = |op: ArmOp, line: usize| ArmInstruction {
            op,
            source_line: Some(line),
        };
        // Two instructions came before operation 3; it took one back.
        let check = WriteCheck {
            idx: 3,
            start: 2,
            waiting: vec![R0],
            join: false,
        };
        let save = ArmOp::Str {
            rd: Reg::R0,
            addr: slot,
        };
        let code = [
            at(mov(Reg::R0, Reg::R6), 1),
            at(save, 3),
            at(mov(Reg::R0, Reg::R5), 3),
        ];
        let spilled = StackVal::Spilled {
            lo_slot: 8,
            is_i64: false,
        };
        check.after(&code, 0, &[spilled]).unwrap();
        let unsaved = [code[0].clone(), code[2].clone()];
        check.after(&unsaved, 0, &[spilled]).unwrap_err();
    }

    #[test]
    fn the_entry_code_belongs_to_no_operation() {
        let ins = |op: ArmOp, line: Option<usize>| ArmInstruction {
            op,
            source_line: line,
        };
        // Entry code sets a local's register; operation 0 reads the local
        // without code of its own, so R0 waits when operation 1 runs.
        let check = WriteCheck {
            idx: 1,
            start: 1,
            waiting: vec![R0],
            join: false,
        };
        let entry = ins(mov(Reg::R0, Reg::R6), None);
        let good = [entry.clone(), ins(mov(Reg::R1, Reg::R5), Some(1))];
        check.after(&good, 1, &[R0]).unwrap();
        let bad = [entry, ins(mov(Reg::R0, Reg::R5), Some(1))];
        check.after(&bad, 1, &[R0]).unwrap_err();
    }

    #[test]
    fn nothing_moves_in_the_code_of_a_join() {
        let r4 = StackVal::i32(Reg::R4);
        let hit = verdict(R0, r4, true, &[mov(Reg::R4, Reg::R0)]).unwrap_err();
        assert!(hit.to_string().contains(JOIN_STATE_MOVED), "{hit}");
        verdict(R0, R0, true, &[]).unwrap();
    }
}
