//! PROTOTYPE (#1856, opt-in via `SYNTH_OUTLINE_TRAPS`): move every inline
//! trap off the in-range path of an RV32 function.
//!
//! The selector emits two trap shapes, and in both the path that does NOT
//! trap pays a taken control transfer:
//!
//! ```text
//! skip   (div/rem guards):   b<c>  .., Lok        ; taken when fine
//!                            ebreak
//!                          Lok:
//! bounds (software guard):   bltu  mlim, addr, Lt ; not taken when fine
//!                            j     Lok            ; ALWAYS taken when fine
//!                          Lt:
//!                            ebreak
//!                          Lok:
//! ```
//!
//! [`outline_traps`] rewrites the skip shape to `b<!c> .., Ltrap` and drops
//! the bounds shape's `j`, and moves each `ebreak` (behind its own label)
//! after the function's last instruction. The trapping condition of every
//! guard is unchanged; every other label stays where it was, so every other
//! branch keeps its target.
//!
//! Reach: a B-type branch reaches +4094 bytes and the encoder does not relax
//! an out-of-range branch, it refuses it. A guard is therefore moved only
//! when `end - branch + 4 * candidates <= 4094`, an upper bound on the
//! branch's distance to its trap after the rewrite (the rewrite only removes
//! instructions before the end, and appends at most one 4-byte `ebreak` per
//! candidate). A guard that fails the bound keeps its inline shape, so the
//! pass never changes which functions compile.

use crate::register::Reg;
use crate::riscv_op::{Branch, RiscVOp};
use std::collections::{HashMap, HashSet};

/// The pass is opt-in while it is a prototype.
pub fn enabled() -> bool {
    std::env::var_os("SYNTH_OUTLINE_TRAPS").is_some()
}

/// The byte size the ELF builder's `assemble_function` gives each op.
fn size(op: &RiscVOp) -> u32 {
    match op {
        RiscVOp::Label { .. } => 0,
        RiscVOp::Call { .. } | RiscVOp::La { .. } => 8,
        _ => 4,
    }
}

fn invert(c: Branch) -> Branch {
    match c {
        Branch::Eq => Branch::Ne,
        Branch::Ne => Branch::Eq,
        Branch::Lt => Branch::Ge,
        Branch::Ge => Branch::Lt,
        Branch::Ltu => Branch::Geu,
        Branch::Geu => Branch::Ltu,
    }
}

enum Shape {
    /// `b<c> Lok; ebreak; Lok:` at `i`.
    Skip { cond: Branch },
    /// `b<c> Lt; j Lok; Lt: ebreak; Lok:` at `i`.
    Bounds,
}

/// Rewrite `ops` (one function) as described in the module docs. Returns
/// `ops` unchanged when there is nothing to move, or when the function does
/// not end in an unconditional transfer (the moved traps must not be reached
/// by falling through).
pub fn outline_traps(ops: Vec<RiscVOp>) -> Vec<RiscVOp> {
    let ends_closed = matches!(
        ops.iter()
            .rev()
            .find(|o| !matches!(o, RiscVOp::Label { .. })),
        Some(RiscVOp::Jalr { rd: Reg::ZERO, .. } | RiscVOp::Jal { rd: Reg::ZERO, .. })
    );
    if !ends_closed {
        return ops;
    }

    let mut refs: HashMap<&str, usize> = HashMap::new();
    let mut names: HashSet<String> = HashSet::new();
    for op in &ops {
        match op {
            RiscVOp::Branch { label, .. }
            | RiscVOp::Jal { label, .. }
            | RiscVOp::Call { label } => {
                *refs.entry(label.as_str()).or_default() += 1;
            }
            RiscVOp::Label { name } => {
                names.insert(name.clone());
            }
            _ => {}
        }
    }
    let label_is = |op: Option<&RiscVOp>, want: &str| matches!(op, Some(RiscVOp::Label { name }) if name == want);

    let mut shapes: Vec<(usize, Shape)> = Vec::new();
    for (i, op) in ops.iter().enumerate() {
        let RiscVOp::Branch { cond, label, .. } = op else {
            continue;
        };
        match ops.get(i + 1) {
            Some(RiscVOp::Ebreak) if label_is(ops.get(i + 2), label) => {
                shapes.push((i, Shape::Skip { cond: *cond }));
            }
            Some(RiscVOp::Jal {
                rd: Reg::ZERO,
                label: ok,
            }) if label_is(ops.get(i + 2), label)
                && matches!(ops.get(i + 3), Some(RiscVOp::Ebreak))
                && label_is(ops.get(i + 4), ok)
                && refs.get(label.as_str()) == Some(&1) =>
            {
                shapes.push((i, Shape::Bounds));
            }
            _ => {}
        }
    }
    if shapes.is_empty() {
        return ops;
    }

    let mut pos = Vec::with_capacity(ops.len());
    let mut end = 0u32;
    for op in &ops {
        pos.push(end);
        end += size(op);
    }
    let budget = 4 * shapes.len() as u32;
    let mut moved: HashMap<usize, Shape> = HashMap::new();
    for (i, shape) in shapes {
        if end - pos[i] + budget <= 4094 {
            moved.insert(i, shape);
        }
    }
    if moved.is_empty() {
        return ops;
    }

    let fresh = |i: usize| {
        let mut n = format!("Lot_trap_{i}");
        while names.contains(&n) {
            n.push('_');
        }
        n
    };
    let mut out = Vec::with_capacity(ops.len());
    let mut traps = Vec::new();
    let mut i = 0;
    while i < ops.len() {
        match (moved.get(&i), &ops[i]) {
            (Some(Shape::Skip { cond }), RiscVOp::Branch { rs1, rs2, .. }) => {
                let t = fresh(i);
                out.push(RiscVOp::Branch {
                    cond: invert(*cond),
                    rs1: *rs1,
                    rs2: *rs2,
                    label: t.clone(),
                });
                traps.push(t);
                // Drop the `ebreak`; the `Lok` label stays in place.
                i += 2;
            }
            (Some(Shape::Bounds), RiscVOp::Branch { label, .. }) => {
                out.push(ops[i].clone());
                traps.push(label.clone());
                // Drop `j Lok`, `Lt:` and `ebreak`; the `Lok` label stays.
                i += 4;
            }
            _ => {
                out.push(ops[i].clone());
                i += 1;
            }
        }
    }
    for name in traps {
        out.push(RiscVOp::Label { name });
        out.push(RiscVOp::Ebreak);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lbl(n: &str) -> RiscVOp {
        RiscVOp::Label { name: n.into() }
    }

    fn ret() -> RiscVOp {
        RiscVOp::Jalr {
            rd: Reg::ZERO,
            rs1: Reg::RA,
            imm: 0,
        }
    }

    /// Both shapes move, with the trapping condition unchanged, and every
    /// label the stream had is still defined exactly once.
    #[test]
    fn both_shapes_move_out_of_line_1856() {
        let ops = vec![
            RiscVOp::Branch {
                cond: Branch::Ne,
                rs1: Reg::A1,
                rs2: Reg::ZERO,
                label: "Lok0".into(),
            },
            RiscVOp::Ebreak,
            lbl("Lok0"),
            RiscVOp::Branch {
                cond: Branch::Ltu,
                rs1: Reg::T1,
                rs2: Reg::A0,
                label: "Lt1".into(),
            },
            RiscVOp::Jal {
                rd: Reg::ZERO,
                label: "Lok1".into(),
            },
            lbl("Lt1"),
            RiscVOp::Ebreak,
            lbl("Lok1"),
            ret(),
        ];
        let out = outline_traps(ops);
        // Nothing traps before the return any more.
        let r = out
            .iter()
            .position(|o| matches!(o, RiscVOp::Jalr { .. }))
            .unwrap();
        assert!(
            !out[..r]
                .iter()
                .any(|o| matches!(o, RiscVOp::Ebreak | RiscVOp::Jal { .. }))
        );
        // The skip guard is inverted (traps on divisor == 0), the bounds
        // guard keeps its condition and its label.
        let branches: Vec<(Branch, String)> = out
            .iter()
            .filter_map(|o| match o {
                RiscVOp::Branch { cond, label, .. } => Some((*cond, label.clone())),
                _ => None,
            })
            .collect();
        assert_eq!(branches[0].0, Branch::Eq);
        assert_eq!(branches[1], (Branch::Ltu, "Lt1".into()));
        // Each branch's label is followed by an `ebreak`, after the return.
        for (_, l) in &branches {
            let at = out
                .iter()
                .position(|o| matches!(o, RiscVOp::Label { name } if name == l))
                .unwrap();
            assert!(at > r);
            assert!(matches!(out[at + 1], RiscVOp::Ebreak));
        }
        // Every label is defined once (the ELF builder refuses duplicates).
        let mut seen = HashSet::new();
        for o in &out {
            if let RiscVOp::Label { name } = o {
                assert!(seen.insert(name.clone()), "duplicate {name}");
            }
        }
        assert!(seen.contains("Lok0") && seen.contains("Lok1"));
    }

    /// A guard whose trap would be out of B-type reach stays inline.
    #[test]
    fn far_guard_stays_inline_1856() {
        let mut ops = vec![
            RiscVOp::Branch {
                cond: Branch::Ne,
                rs1: Reg::A1,
                rs2: Reg::ZERO,
                label: "Lok".into(),
            },
            RiscVOp::Ebreak,
            lbl("Lok"),
        ];
        ops.extend((0..1100).map(|_| RiscVOp::Addi {
            rd: Reg::A0,
            rs1: Reg::A0,
            imm: 1,
        }));
        ops.push(ret());
        let before = ops.clone();
        assert_eq!(outline_traps(ops), before);
    }
}
