//! RQ-93-FRAMECHECK: every store to the stack stays inside the frame the
//! function reserved.
//!
//! Read from the finished instructions alone: `push` saves registers, `sub sp`
//! reserves space, and a store through SP may only write reserved space. A
//! store on a saved register, on the return address or in the caller's frame
//! refuses the function. The function's own stack arguments lie above the saved
//! registers and belong to it (AAPCS), so it may write those. Not covered: two values that share a place inside the
//! frame, and an address computed from SP into another register.

use crate::ArmInstruction;
use crate::home_alias::store_footprint;
use crate::rules::{ArmOp, Operand2, Reg};
use std::collections::HashMap;

/// The stack from the incoming arguments down to the current SP: how many
/// bytes, and whether a store may write them. The first entry is the arguments,
/// which stay when the function returns.
type Stack = Vec<(i64, bool)>;

fn shrink(stack: &mut Stack, mut bytes: i64) -> Result<(), String> {
    while bytes > 0 {
        if stack.len() < 2 {
            return Err("SP rises above its value at entry".into());
        }
        let (n, _) = stack.last_mut().expect("two entries");
        let step = bytes.min(*n);
        *n -= step;
        bytes -= step;
        if *n == 0 {
            stack.pop();
        }
    }
    Ok(())
}

/// Are the `width` bytes at `[sp, #offset]` all reserved?
fn reserved(stack: &Stack, offset: i64, width: i64) -> bool {
    let (mut at, mut covered) = (0, 0);
    for &(n, writable) in stack.iter().rev() {
        if writable {
            covered += (offset + width).min(at + n) - offset.max(at).min(at + n);
        }
        at += n;
        if at >= offset + width {
            break;
        }
    }
    offset >= 0 && covered == width
}

/// Err names the first store outside the reserved frame. `arguments` is the
/// number of bytes the caller passed on the stack.
pub fn stores_stay_in_frame(instrs: &[ArmInstruction], arguments: i64) -> Result<(), String> {
    let mut stack: Stack = vec![(arguments, true)];
    // The deepest stack between two instructions: where a label goes on that
    // only a later branch reaches.
    let mut body = stack.clone();
    let mut at_label: HashMap<&str, Stack> = HashMap::new();
    let mut reached = true;
    for (i, ins) in instrs.iter().enumerate() {
        let fail = |what: String| Err(format!("instruction {i} `{:?}`: {what}", ins.op));
        match &ins.op {
            ArmOp::Label { name } if !reached => {
                stack = at_label.get(name.as_str()).unwrap_or(&body).clone();
                reached = true;
            }
            ArmOp::B { label }
            | ArmOp::Bcc { label, .. }
            | ArmOp::Bhs { label }
            | ArmOp::Blo { label } => {
                at_label
                    .entry(label.as_str())
                    .or_insert_with(|| stack.clone());
                reached &= !matches!(ins.op, ArmOp::B { .. });
            }
            ArmOp::Push { regs } => stack.push((4 * regs.len() as i64, false)),
            ArmOp::VPushCalleeSavedVfp => stack.push((64, false)),
            ArmOp::VPopCalleeSavedVfp => {
                if let Err(e) = shrink(&mut stack, 64) {
                    return fail(e);
                }
            }
            ArmOp::Pop { regs } => {
                if let Err(e) = shrink(&mut stack, 4 * regs.len() as i64) {
                    return fail(e);
                }
                if regs.contains(&Reg::PC) {
                    stack = body.clone();
                    reached = false;
                }
            }
            ArmOp::Sub {
                rd: Reg::SP,
                rn: Reg::SP,
                op2: Operand2::Imm(n),
            } => stack.push((i64::from(*n), true)),
            ArmOp::Add {
                rd: Reg::SP,
                rn: Reg::SP,
                op2: Operand2::Imm(n),
            } => {
                if let Err(e) = shrink(&mut stack, i64::from(*n)) {
                    return fail(e);
                }
            }
            op => match store_footprint(op) {
                Some(Some((Reg::SP, offset, width)))
                    if !reserved(&stack, i64::from(offset), i64::from(width)) =>
                {
                    return fail("writes outside the stack frame the function reserved".into());
                }
                _ => {}
            },
        }
        let depth = |s: &Stack| s.iter().map(|x| x.0).sum::<i64>();
        if depth(&stack) > depth(&body) {
            body = stack.clone();
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::MemAddr;

    fn sp(n: i32, down: bool) -> ArmOp {
        let (rd, rn, op2) = (Reg::SP, Reg::SP, Operand2::Imm(n));
        if down {
            ArmOp::Sub { rd, rn, op2 }
        } else {
            ArmOp::Add { rd, rn, op2 }
        }
    }
    fn store(offset: i32) -> ArmOp {
        ArmOp::Str {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::SP, offset),
        }
    }
    fn push() -> ArmOp {
        ArmOp::Push {
            regs: vec![Reg::R4, Reg::LR],
        }
    }
    fn ret() -> ArmOp {
        ArmOp::Pop {
            regs: vec![Reg::R4, Reg::PC],
        }
    }
    fn check(ops: Vec<ArmOp>) -> Result<(), String> {
        check_with(0, ops)
    }
    fn check_with(arguments: i64, ops: Vec<ArmOp>) -> Result<(), String> {
        let instrs: Vec<_> = ops
            .into_iter()
            .map(|op| ArmInstruction {
                op,
                source_line: None,
            })
            .collect();
        stores_stay_in_frame(&instrs, arguments)
    }

    // rivet: verifies RQ-93-FRAMECHECK
    #[test]
    fn a_store_must_lie_in_reserved_space() {
        let at = |o| check(vec![push(), sp(16, true), store(o), sp(16, false), ret()]);
        at(0).unwrap();
        at(12).unwrap();
        for outside in [-4, 14, 16, 20, 24] {
            at(outside).unwrap_err();
        }
        // No frame at all: only the saved registers are there.
        check(vec![push(), store(0), ret()]).unwrap_err();
        // Space for a call's arguments below the frame, and a push below that.
        check(vec![push(), sp(16, true), sp(8, true), store(20)]).unwrap();
        check(vec![push(), sp(16, true), push(), store(4)]).unwrap_err();
        check(vec![push(), sp(16, true), push(), store(8)]).unwrap();
        let vpush = || ArmOp::VPushCalleeSavedVfp;
        check(vec![push(), vpush(), sp(16, true), store(16)]).unwrap_err();
        check(vec![push(), sp(16, true), vpush(), store(64)]).unwrap();
        // Given back too early, and more given back than there was.
        check(vec![push(), sp(16, true), sp(16, false), store(0)]).unwrap_err();
        check(vec![push(), sp(16, true), sp(32, false)]).unwrap_err();
    }

    // rivet: verifies RQ-93-FRAMECHECK
    #[test]
    fn a_function_may_write_its_own_stack_arguments() {
        // 16 reserved, 8 saved, then 12 bytes of arguments.
        let at = |o| check_with(12, vec![push(), sp(16, true), store(o)]);
        at(24).unwrap();
        at(32).unwrap();
        for outside in [16, 20, 34, 36] {
            at(outside).unwrap_err();
        }
        check_with(12, vec![push(), sp(16, true), sp(28, false)]).unwrap_err();
    }

    // rivet: verifies RQ-93-FRAMECHECK
    #[test]
    fn code_after_a_return_still_has_its_frame() {
        let label = || ArmOp::Label { name: "on".into() };
        let skip = ArmOp::Bhs { label: "on".into() };
        let body = |o| {
            let early = [
                sp(16, false),
                ret(),
                label(),
                store(o),
                sp(16, false),
                ret(),
            ];
            check(
                [push(), sp(16, true), skip.clone()]
                    .into_iter()
                    .chain(early)
                    .collect(),
            )
        };
        body(12).unwrap();
        body(16).unwrap_err();
    }
}
