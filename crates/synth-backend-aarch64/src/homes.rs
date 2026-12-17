//! RQ-92-A64REGLOCAL — where each wasm local lives for the whole function.
//!
//! The selector is a single-pass stack machine: every `local.get` copies the
//! local into a fresh value-stack temp and every `local.set` writes it back.
//! With every local in an 8-byte frame slot (the #851 model) that copy is a
//! load and the write a store, so a loop counter travels through memory on
//! every iteration. This module decides, once per function and before any
//! code is emitted, which integer locals get a REGISTER home instead; the
//! selector then copies with `mov` and writes with `mov` (or retargets the
//! producing instruction). The copy semantics are unchanged, so the alias
//! safety the slot model has by construction is kept: a value-stack entry is
//! never the home itself.
//!
//! The decision is a cost model, not a search (CLAUDE.md, North Star): each
//! local's static reference count is weighted by loop depth, and registers go
//! to the heaviest locals first.
//!
//! Register pools:
//! - A LEAF function (no `call`/`call_indirect`) owns the caller-saved
//!   argument registers no parameter arrives in, and `x8`: `x{ngrn}..=x8`.
//!   They cost nothing to use. A parameter the body writes keeps its own
//!   argument register as its home.
//! - Any function may use the callee-saved `x19..=x27`, which the prologue
//!   saves and the epilogue restores. A local is put there only when its
//!   weight reaches [`CALLEE_SAVED_MIN_WEIGHT`], below which the save and
//!   restore cost more than the slot traffic they replace.
//!
//! Never a home: `x9..=x15` (the value-stack temps), `x16`/`x17` (the
//! `call_indirect` and bulk-memory scratch), `x18` (platform), `x28` (the
//! linear-memory base), `x29`/`x30`, and the argument register of any
//! parameter other than the local's own.
//!
//! Float locals keep their frame slot (#1763) and a leaf's never-written
//! parameters stay by-reference in their argument registers, both as before.

use crate::encoder as enc;
use crate::encoder::Reg;
use synth_core::WasmOp;

/// Where one local lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Home {
    /// The body never references the local: it has no home.
    None,
    /// A parameter read BY REFERENCE from its AAPCS64 argument register (a
    /// leaf that never writes it; a float parameter).
    ParamRef,
    /// An 8-byte frame slot at `[sp, #offset]`.
    Slot(u32),
    /// A general-purpose register that holds the local for the whole body.
    Reg(Reg),
}

/// The home of every local index the body references, plus the frame facts
/// the prologue and epilogue need.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct HomePlan {
    /// Indexed by local index, `0..=max referenced index`.
    pub homes: Vec<Home>,
    /// Number of 8-byte frame slots (slot `k` at `[sp, #8k]`).
    pub num_slots: u32,
    /// The callee-saved registers the homes occupy, ascending. Saved above
    /// the slots, at `[sp, #8 * (num_slots + k)]`.
    pub saves: Vec<Reg>,
}

/// The callee-saved registers a home may occupy. `x28` is the linear-memory
/// base and is not in the list.
pub(crate) const CALLEE_SAVED: [Reg; 9] = [19, 20, 21, 22, 23, 24, 25, 26, 27];

/// The last caller-saved register a leaf may use as a home (`x8`; the pool
/// starts at the first argument register no integer parameter arrives in).
const LEAF_POOL_LAST: Reg = 8;

/// The loop-depth-weighted reference count from which a callee-saved home
/// pays for its save and restore. A slot costs one store at entry and one
/// memory access per reference; a callee-saved home costs a save, a restore
/// and an initializing move, and one register move per reference. At three
/// references the home wins on memory accesses; below that the slot does.
pub(crate) const CALLEE_SAVED_MIN_WEIGHT: u64 = 3;

/// Is `op` lowered as STRAIGHT-LINE code whose last instruction defines the
/// one value it pushes? Only after such an op may a `local.set` retarget the
/// last emitted instruction to write the local's register home.
///
/// The list is closed on purpose. An op whose lowering ends at an internal
/// label (a guard that hops over its tail, a branchless-or-not select, a
/// division's trap hops) must never appear here: on the path that jumps to
/// the label the last instruction did not run, so its destination is not
/// the value. The loads qualify because their only hop (the bounds guard)
/// lands BEFORE the address computation, not after the load.
pub(crate) fn forwardable_producer(op: &WasmOp) -> bool {
    use WasmOp::*;
    matches!(
        op,
        LocalGet(_)
            | I32Const(_)
            | I32Add
            | I32Sub
            | I32Mul
            | I32And
            | I32Or
            | I32Xor
            | I32Shl
            | I32ShrU
            | I32ShrS
            | I32Rotr
            | I32Clz
            | I32Eqz
            | I32Eq
            | I32Ne
            | I32LtS
            | I32LtU
            | I32LeS
            | I32LeU
            | I32GtS
            | I32GtU
            | I32GeS
            | I32GeU
            | I64Add
            | I64Sub
            | I64Mul
            | I64And
            | I64Or
            | I64Xor
            | I64Shl
            | I64ShrU
            | I64ShrS
            | I64Rotr
            | I64Clz
            | I64Eqz
            | I64Eq
            | I64Ne
            | I64LtS
            | I64LtU
            | I64LeS
            | I64LeU
            | I64GtS
            | I64GtU
            | I64GeS
            | I64GeU
            | I32WrapI64
            | I64ExtendI32U
            | I32Load { .. }
            | I64Load { .. }
            | I32Load8U { .. }
            | I32Load8S { .. }
            | I32Load16U { .. }
            | I32Load16S { .. }
            | I64Load8U { .. }
            | I64Load8S { .. }
            | I64Load16U { .. }
            | I64Load16S { .. }
            | I64Load32U { .. }
            | I64Load32S { .. }
    )
}

/// Weight of one reference at loop depth `d`: `10^min(d, 6)`.
fn ref_weight(depth: u32) -> u64 {
    10u64.pow(depth.min(6))
}

/// Per local index: `(weight, written)`. The weight is the reference count
/// with each reference scaled by its loop depth.
fn reference_weights(ops: &[WasmOp], len: usize) -> (Vec<u64>, Vec<bool>) {
    let mut weight = vec![0u64; len];
    let mut written = vec![false; len];
    let mut open: Vec<bool> = Vec::new(); // true = a `loop`
    let mut depth = 0u32;
    for op in ops {
        match op {
            WasmOp::Loop => {
                open.push(true);
                depth += 1;
            }
            WasmOp::Block | WasmOp::If => open.push(false),
            WasmOp::End => {
                if open.pop() == Some(true) {
                    depth -= 1;
                }
            }
            WasmOp::LocalGet(i) | WasmOp::LocalSet(i) | WasmOp::LocalTee(i) => {
                let i = *i as usize;
                if i < len {
                    weight[i] = weight[i].saturating_add(ref_weight(depth));
                    if !matches!(op, WasmOp::LocalGet(_)) {
                        written[i] = true;
                    }
                }
            }
            _ => {}
        }
    }
    (weight, written)
}

/// Decide every local's home.
///
/// `param_gp[k]` is parameter `k`'s integer argument register, or `None` for
/// a float parameter. `home_params` is the selector's homing predicate (the
/// function calls and references a parameter, or writes one); a function for
/// which it holds and that declares a float parameter never reaches here.
/// `declared_float_locals[k]` is `4`/`8` when non-param local `k` is f32/f64.
///
/// With `reg_locals == false` the result is the #851 frame model exactly:
/// slot `idx - base` for every index from `base` (0 when params are homed,
/// `num_params` otherwise) to the highest referenced one, and no register.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_homes(
    ops: &[WasmOp],
    num_params: u32,
    param_gp: &[Option<Reg>],
    home_params: bool,
    is_non_leaf: bool,
    max_local_idx: Option<u32>,
    declared_float_locals: &[u8],
    reg_locals: bool,
) -> HomePlan {
    let Some(max) = max_local_idx else {
        return HomePlan {
            homes: Vec::new(),
            num_slots: 0,
            saves: Vec::new(),
        };
    };
    let len = max as usize + 1;
    if !reg_locals {
        let base = if home_params { 0 } else { num_params };
        let homes = (0..=max)
            .map(|l| {
                if l >= base {
                    Home::Slot((l - base) * 8)
                } else {
                    Home::ParamRef
                }
            })
            .collect();
        let num_slots = if max >= base { max - base + 1 } else { 0 };
        return HomePlan {
            homes,
            num_slots,
            saves: Vec::new(),
        };
    }

    let (weight, written) = reference_weights(ops, len);
    let is_float_local = |l: u32| -> bool {
        l.checked_sub(num_params)
            .and_then(|k| declared_float_locals.get(k as usize))
            .is_some_and(|w| matches!(w, 4 | 8))
    };
    let mut homes = vec![Home::None; len];
    // Locals that need a home of their own, heaviest first (index breaks ties
    // so the plan is deterministic).
    let mut candidates: Vec<u32> = Vec::new();
    for l in 0..=max {
        let li = l as usize;
        if weight[li] == 0 {
            continue;
        }
        if l < num_params {
            match param_gp.get(li).copied().flatten() {
                // A float parameter stays in its `v` register.
                None => homes[li] = Home::ParamRef,
                Some(_) if !is_non_leaf && !written[li] => homes[li] = Home::ParamRef,
                // A leaf's written parameter keeps its own argument register.
                Some(r) if !is_non_leaf => homes[li] = Home::Reg(r),
                Some(_) => candidates.push(l),
            }
        } else if is_float_local(l) {
            homes[li] = Home::Slot(0); // offset assigned below
        } else {
            candidates.push(l);
        }
    }
    candidates.sort_by(|a, b| weight[*b as usize].cmp(&weight[*a as usize]).then(a.cmp(b)));
    let ngrn = param_gp.iter().filter(|p| p.is_some()).count() as Reg;
    let mut leaf_pool = if is_non_leaf {
        Vec::new()
    } else {
        (ngrn..=LEAF_POOL_LAST).rev().collect::<Vec<Reg>>()
    };
    let mut callee_pool: Vec<Reg> = CALLEE_SAVED.iter().rev().copied().collect();
    let mut saves: Vec<Reg> = Vec::new();
    for l in candidates {
        let li = l as usize;
        homes[li] = if let Some(r) = leaf_pool.pop() {
            Home::Reg(r)
        } else if weight[li] >= CALLEE_SAVED_MIN_WEIGHT && !callee_pool.is_empty() {
            let r = callee_pool.pop().expect("checked non-empty");
            saves.push(r);
            Home::Reg(r)
        } else {
            Home::Slot(0) // offset assigned below
        };
    }
    saves.sort_unstable();
    // Compact slot numbering, in local-index order.
    let mut num_slots = 0u32;
    for h in homes.iter_mut() {
        if let Home::Slot(off) = h {
            *off = num_slots * 8;
            num_slots += 1;
        }
    }
    HomePlan {
        homes,
        num_slots,
        saves,
    }
}

/// RQ-92-A64REGLOCAL: save (`store`) or restore the callee-saved registers
/// the register homes occupy, at `[sp, #base + 8k]`, in pairs where two
/// remain (`stp`/`ldp`) and singly otherwise.
pub(crate) fn emit_saves(words: &mut Vec<u32>, saves: &[Reg], base: u32, store: bool) {
    let mut k = 0usize;
    while k < saves.len() {
        let off = base + 8 * k as u32;
        if k + 1 < saves.len() && off / 8 < 64 {
            words.push(if store {
                enc::stp_x(saves[k], saves[k + 1], enc::SP, off)
            } else {
                enc::ldp_x(saves[k], saves[k + 1], enc::SP, off)
            });
            k += 2;
        } else {
            words.push(if store {
                enc::str_x_imm(saves[k], enc::SP, off)
            } else {
                enc::ldr_x_imm(saves[k], enc::SP, off)
            });
            k += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use WasmOp::*;

    fn plan(
        ops: &[WasmOp],
        params: &[Option<Reg>],
        non_leaf: bool,
        floats: &[u8],
        reg: bool,
    ) -> HomePlan {
        let n = params.len() as u32;
        let refs_param = ops
            .iter()
            .any(|op| matches!(op, LocalGet(i) | LocalSet(i) | LocalTee(i) if *i < n));
        let writes_param = ops
            .iter()
            .any(|op| matches!(op, LocalSet(i) | LocalTee(i) if *i < n));
        let max = ops
            .iter()
            .filter_map(|op| match op {
                LocalGet(i) | LocalSet(i) | LocalTee(i) => Some(*i),
                _ => None,
            })
            .max();
        plan_homes(
            ops,
            n,
            params,
            (non_leaf && refs_param) || writes_param,
            non_leaf,
            max,
            floats,
            reg,
        )
    }

    #[test]
    fn frame_model_is_the_dense_851_layout() {
        // Leaf, params by reference, locals 2 and 4 referenced: slots for 2..=4.
        let ops = [LocalGet(0), LocalSet(2), LocalGet(4), End];
        let p = plan(&ops, &[Some(0), Some(1)], false, &[], false);
        assert_eq!(
            p.homes,
            vec![
                Home::ParamRef,
                Home::ParamRef,
                Home::Slot(0),
                Home::Slot(8),
                Home::Slot(16)
            ]
        );
        assert_eq!((p.num_slots, p.saves.len()), (3, 0));
        // A written param homes every local from index 0.
        let ops = [LocalGet(1), LocalSet(0), End];
        let p = plan(&ops, &[Some(0), Some(1)], false, &[], false);
        assert_eq!(p.homes, vec![Home::Slot(0), Home::Slot(8)]);
    }

    #[test]
    fn leaf_uses_free_argument_registers_and_x8_without_saves() {
        // 2 params: the pool is x2..=x8. Local 3 sits in a loop, so it is
        // heavier than local 2 and takes the first register.
        let ops = [
            LocalGet(0),
            LocalSet(2),
            Loop,
            LocalGet(3),
            LocalSet(3),
            End,
            End,
        ];
        let p = plan(&ops, &[Some(0), Some(1)], false, &[], true);
        assert_eq!(
            p.homes,
            vec![Home::ParamRef, Home::None, Home::Reg(3), Home::Reg(2)]
        );
        assert_eq!((p.num_slots, p.saves.len()), (0, 0));
    }

    #[test]
    fn leaf_written_param_keeps_its_own_register() {
        let ops = [LocalGet(1), LocalSet(0), LocalGet(0), End];
        let p = plan(&ops, &[Some(0), Some(1)], false, &[], true);
        assert_eq!(p.homes, vec![Home::Reg(0), Home::ParamRef]);
    }

    #[test]
    fn non_leaf_takes_callee_saved_only_from_the_weight_threshold() {
        // Param 0: three references -> x19. Local 1: one reference -> a slot.
        let ops = [
            LocalGet(0),
            LocalGet(0),
            LocalGet(0),
            LocalSet(1),
            Call(0),
            End,
        ];
        let p = plan(&ops, &[Some(0)], true, &[], true);
        assert_eq!(p.homes, vec![Home::Reg(19), Home::Slot(0)]);
        assert_eq!((p.num_slots, p.saves.clone()), (1, vec![19]));
    }

    #[test]
    fn float_locals_keep_slots_and_float_params_stay_by_reference() {
        let ops = [LocalGet(0), LocalSet(1), LocalGet(2), LocalSet(2), End];
        // param 0 is f32 (no GP register), local 1 is f64, local 2 is i32.
        let p = plan(&ops, &[None], false, &[8, 0], true);
        assert_eq!(p.homes, vec![Home::ParamRef, Home::Slot(0), Home::Reg(0)]);
        assert_eq!(p.num_slots, 1);
    }

    #[test]
    fn overflow_goes_to_callee_saved_then_slots() {
        // 8 params fill x0..x7; the leaf pool is x8 alone. Locals 8..=18 are
        // each referenced 3 times: x8, then x19..x27, then one slot.
        let mut ops = Vec::new();
        for l in 8..=18u32 {
            ops.extend([LocalGet(l), LocalGet(l), LocalSet(l)]);
        }
        ops.push(End);
        let params: Vec<Option<Reg>> = (0..8).map(Some).collect();
        let p = plan(&ops, &params, false, &[], true);
        assert_eq!(p.homes[8], Home::Reg(8));
        assert_eq!(p.homes[9], Home::Reg(19));
        assert_eq!(p.homes[17], Home::Reg(27));
        assert_eq!(p.homes[18], Home::Slot(0));
        assert_eq!(p.saves, CALLEE_SAVED.to_vec());
    }
}
