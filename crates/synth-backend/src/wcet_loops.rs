//! #778 phase 2 (v0.47) — statically-evident loop trip counts + the `--wcet-hints`
//! sound-checker seam, over the FINAL Thumb-2 instruction stream.
//!
//! Phase 1 declined EVERY backward branch. This module upgrades exactly the
//! shapes it can PROVE and keeps declining everything else:
//!
//! - A **loop region** is `[head..=closer]` where `closer` is a backward
//!   `BOffset`/`BCondOffset` targeting `head`. Regions must nest properly.
//! - A region is **proven** when a tiny symbolic walk over its body shows the
//!   canonical counted-loop induction: a counter living in an SP-relative word
//!   slot, written EXACTLY once per iteration with `old + step` (const step),
//!   and an exit comparison against a CONST bound that provably fires once the
//!   counter reaches it (head-test `cmp; b<cond> → resume` or bottom-test
//!   conditional backward branch). The counter's INIT must be a const store
//!   found on the straight-line path into the head (function prologue for a
//!   top-level loop, the parent body for a nested one).
//! - Every instruction's worst-case cycle cost is then multiplied by its proven
//!   worst-case execution count: `K+1` for a head-test region (the head check
//!   runs once more than the body), `K` for a bottom-test region, multiplied
//!   through nesting. Anything unproven → the function keeps the loud `loop`
//!   decline.
//!
//! ## Soundness argument (why the multiplier is an upper bound)
//!
//! For a proven region entered with counter slot value `v`:
//!
//! 1. **Single entry**: the global branch discipline (below) guarantees control
//!    enters the region only at `head` — every other branch in the function is
//!    a region closer (targeting its own head), a region exit (targeting
//!    exactly its innermost region's fall-through resume point), or (#1846) a
//!    forward branch OUTSIDE every region whose target is not inside any
//!    region's body.
//! 2. **Monotone counter**: the walk proves the ONLY write to the counter slot
//!    on the straight-line body is `old + step`, and no sub-word/dynamic store
//!    can alias it (any such store taints the slot and fails the proof). SP
//!    itself cannot move inside a region (`push`/`pop`/SP-writes decline), and
//!    non-SP-based stores cannot alias the SP frame: WASM has no address-of-
//!    local, so synth-generated non-SP stores address the linear-memory/global
//!    image, which is layout-disjoint from the native stack frame (a sandbox-
//!    respecting execution — the same precondition the bound already carries).
//! 3. **Guaranteed exit**: the proven exit predicate `(v + a) REL bound` fires
//!    by the K-th head evaluation, where `K` is computed from (init, step,
//!    bound) in exact i64/u64 arithmetic WITH static no-overflow checks over
//!    the whole counter walk (a wrap would break monotonicity, so any possible
//!    wrap fails the proof). Early exits (extra conditional exits, traps) only
//!    REDUCE iteration counts, so ignoring their predicates is conservative.
//! 4. Anything the walk does not precisely model kills the affected symbolic
//!    state (registers → Top, flags → unknown, slots → tainted), which can only
//!    cause a DECLINE, never a smaller bound.
//!
//! **Equality exits are hint-gated**: a `(v + a) == bound` exit is the one shape
//! where an off-by-one (step not dividing the distance) flips terminating into
//! infinite. synth derives the trip count and verifies divisibility, but only
//! CONSUMES it when an explicit `--wcet-hints` entry asserts a bound the derived
//! count respects (`derived ≤ hint`) — the scry-oracle seam: the untrusted hint
//! asserts intent, synth's checker re-derives and cross-checks, and the emitted
//! trip count is always synth's own derived value, never the raw hint. A hint
//! below the derived count, or on a loop whose induction synth cannot verify
//! (data-dependent bound, non-canonical shape), is REJECTED with a machine
//! reason and never trusted into a bound.
//!
//! ## #1846 — forward control flow outside loops, and register counters
//!
//! Two additions, both proven from the final stream with no caller premise:
//!
//! - **Paths may fork outside regions.** A forward branch that sits outside
//!   every region (an `if`, an `if/else`, an early return) used to decline the
//!   whole function. It is now admitted, and the function-level walk that
//!   resolves each loop's entry facts became a forward dataflow with a SOUND
//!   join ([`WalkState::merge`]): where paths rejoin, a fact survives only if
//!   every incoming path agrees on it. A value assigned on one path only is
//!   unknown after the join — never one side's value. A return ends its path.
//!   Exits from INSIDE a region are unchanged: still exactly the resume point.
//! - **Register counters** ([`RegProof`]) — synth's own `memory.fill` byte
//!   loop: `cmp ptr, end; bhs done; strb …; add ptr, ptr, #step; b head`, with
//!   `end − ptr` a compile-time constant at entry (`end = base + (x + len)`,
//!   `ptr = base + x`, tracked as a linear form over unknown register values,
//!   [`Sym::Lin`]). The loop runs at most `len / step` times from ANY entry
//!   state — if `ptr + len` wraps past 2^32 it runs zero times — see
//!   [`reg_trip`]. The step must divide the distance exactly; every other step
//!   is refused. The bound is fully static (source `static`), never
//!   hint-gated; an offered hint is cross-checked like any other.
//!
//! ## #1828 — down-counting register loops (word-wise fill / copy)
//!
//! The word-wise `memory.fill`/`memory.copy` lowering counts its LENGTH down:
//! a bottom-test body ending `subs len, len, #s; b<cond> head`. [`DecProof`]
//! admits exactly that shape — no forward exit from the body, the flags of
//! the closer compare the counter's ENTRY value `e` with the constant step
//! `s > 0`, and the body leaves `e − s` in the counter. With `e` a constant at
//! the loop's entry (const `len`), the body runs [`dec_trip`] times: `⌊e/s⌋+1`
//! for `bhs` (carry = no borrow), `e/s` for `bne` only when `s` divides a
//! non-zero `e`; any other condition or step is refused (the loop then
//! declines `loop`). The counter's exit value `e − s·K` is exact and is carried
//! past the loop ([`dec_exit`]), so the tail's `adds len, #4; beq end` is
//! decided statically; a `b<cond>` whose flags compare two constants follows
//! one direction only ([`const_cond`]), and a loop no walked path reaches
//! (the tail of a length that is a multiple of 4) gets trip 0. `udf` ends its
//! path (the software bounds guard's trap). Static, never hint-gated.

use std::collections::BTreeMap;

use synth_core::wcet::{
    WcetFunctionHints, WcetHintReject, WcetHintRejection, WcetLoopBound, WcetLoopBoundSource,
};
use synth_synthesis::{ArmInstruction, ArmOp, Condition, Operand2, Reg};

/// Result of the loop analysis over one function's final instruction stream.
pub(crate) enum LoopAnalysis {
    /// No backward branches — the plain loop-free sum applies (multiplier 1).
    NoLoops {
        hint_rejections: Vec<WcetHintRejection>,
    },
    /// EVERY loop region proved a trip count: per-instruction execution-count
    /// multipliers (product of enclosing region factors, u128 to survive
    /// nesting) plus the per-loop bound records for the sidecar.
    Proven {
        multipliers: Vec<u128>,
        loops: Vec<WcetLoopBound>,
        hint_rejections: Vec<WcetHintRejection>,
    },
    /// At least one region could not be proven — the function keeps the loud
    /// `loop` decline; any offered hints that were rejected are recorded.
    Unproven {
        hint_rejections: Vec<WcetHintRejection>,
    },
}

// ---------------------------------------------------------------------------
// Symbolic domain
// ---------------------------------------------------------------------------

/// Comparison relation of a predicate over the counter, by signedness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rel {
    Eq,
    Ne,
    LtS,
    LeS,
    GtS,
    GeS,
    LoU,
    LsU,
    HiU,
    HsU,
}

impl Rel {
    pub(crate) fn of(cond: Condition) -> Rel {
        match cond {
            Condition::EQ => Rel::Eq,
            Condition::NE => Rel::Ne,
            Condition::LT => Rel::LtS,
            Condition::LE => Rel::LeS,
            Condition::GT => Rel::GtS,
            Condition::GE => Rel::GeS,
            Condition::LO => Rel::LoU,
            Condition::LS => Rel::LsU,
            Condition::HI => Rel::HiU,
            Condition::HS => Rel::HsU,
        }
    }

    /// Logical negation over the same operands.
    pub(crate) fn negate(self) -> Rel {
        match self {
            Rel::Eq => Rel::Ne,
            Rel::Ne => Rel::Eq,
            Rel::LtS => Rel::GeS,
            Rel::GeS => Rel::LtS,
            Rel::LeS => Rel::GtS,
            Rel::GtS => Rel::LeS,
            Rel::LoU => Rel::HsU,
            Rel::HsU => Rel::LoU,
            Rel::LsU => Rel::HiU,
            Rel::HiU => Rel::LsU,
        }
    }
}

/// A boolean predicate over the counter slot's REGION-ENTRY value `v`:
/// `(v + add) REL rhs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Pred {
    /// SP-relative byte offset of the counter slot this predicate reads.
    pub(crate) off: i64,
    /// Constant added to the entry value before the comparison.
    pub(crate) add: i64,
    pub(crate) rel: Rel,
    pub(crate) rhs: i32,
    /// (#778 phase 5) The DATA-DEPENDENT masked bound: when the compare RHS is a
    /// masked value `x & K` (`K = masked_ceiling ≥ 0`), the real per-iteration
    /// bound lies in `[0, K]` for ANY runtime input (`x & K ∈ [0,K]`). `rhs` is
    /// then the ceiling `K` (the entry-independent worst case). The trip count is
    /// derived as the MAX over both endpoints of the bound domain (`rhs = K` and
    /// `rhs = 0`) — a single endpoint is unsound for count-DOWN shapes — and the
    /// result is always HINT-GATED (opt-in, mirroring the equality-exit gate).
    /// `None` for a normal const bound (unchanged phase-2 behavior).
    pub(crate) masked_ceiling: Option<i32>,
}

impl Pred {
    pub(crate) fn negate(self) -> Pred {
        Pred {
            rel: self.rel.negate(),
            ..self
        }
    }
}

/// Symbolic register/slot value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sym {
    /// Unknown.
    Top,
    /// A compile-time constant (i32 bit pattern).
    Const(i32),
    /// `(value of [sp,#off] at region entry) + add`.
    Slot { off: i64, add: i64 },
    /// A 0/1 boolean holding `pred`.
    Bool(Pred),
    /// (#778 phase 5) A masked value `x & K` (`mask = K ≥ 0`), for ANY `x`. The
    /// value is entry-independently bounded to `[0, K]` — the base identity is
    /// irrelevant (`x & K ≤ K` regardless of what `x` holds), unlike the
    /// recursion module's masked chain which needs the base identity for the
    /// decrement. Used ONLY as a data-dependent loop-bound ceiling (the compare
    /// RHS); the trip count it yields is always hint-gated.
    Masked { mask: i32 },
    /// (#1846) A LINEAR form over unknown register values, modulo 2^32:
    /// `(Σ atoms) + c`. An ATOM is a name for one concrete 32-bit value that is
    /// unknown to the walk — the content of a register at one point of the
    /// walked path. Ids `1..=16` name the registers' values at WALK ENTRY
    /// (`r + 1` for register index `r`); every later unknown definition gets a
    /// fresh id (see [`WalkState::name_unknowns`]). `0` marks an absent atom;
    /// the pair is kept sorted descending so equal multisets compare equal.
    ///
    /// Two `Lin`s with the SAME atoms differ by exactly `c1 - c2` (mod 2^32)
    /// whatever the atoms hold — the fact the register-counter proof rests on
    /// (`end - pointer == len` for a `memory.fill` byte loop). A `Lin` carries
    /// strictly more information than `Top` and nothing else reads it: every
    /// pre-#1846 consumer matches `Const`/`Slot`/`Bool`/`Masked` and treats a
    /// `Lin` exactly as it treated `Top`.
    Lin { atoms: [u32; 2], c: i32 },
    /// (#1828) Second operand of a `flags` pair that records only the Z flag:
    /// `flags = (result, ZeroTest)` after an `ADDS`, whose Z is `result == 0`
    /// while its C and V are NOT those of a compare. Only `EQ`/`NE` may read
    /// such a pair ([`const_cond`]); every other consumer matches no pattern on
    /// it and treats the flags as unknown.
    ZeroTest,
}

/// (#1846) May register index `r` hold a tracked symbolic value? Not SP: the
/// walks model SP motion by re-basing slot offsets (`shift_slots`) and never
/// update a value held for SP itself, so an SP-derived linear form taken before
/// a `push`/`sub sp` and one taken after would differ by a stale constant. Not
/// PC: its value changes with every instruction. Both stay `Top`, exactly as
/// every register was before #1846.
fn names_a_value(r: usize) -> bool {
    r != Reg::SP as usize && r != Reg::PC as usize
}

/// First atom id that does not name a walk-entry register value.
const FIRST_FREE_ATOM: u32 = 17;

/// The `Lin` naming atom `id` alone.
fn lin_atom(id: u32) -> Sym {
    Sym::Lin {
        atoms: [id, 0],
        c: 0,
    }
}

/// `a - b` (mod 2^32) when it is the same for EVERY valuation of the atoms:
/// two `Lin`s over the same atom multiset, or two constants.
fn lin_diff(a: Sym, b: Sym) -> Option<u32> {
    match (a, b) {
        (Sym::Lin { atoms: x, c: cx }, Sym::Lin { atoms: y, c: cy }) if x == y => {
            Some(cx.wrapping_sub(cy) as u32)
        }
        (Sym::Const(x), Sym::Const(y)) => Some(x.wrapping_sub(y) as u32),
        _ => None,
    }
}

/// Walk state: symbolic registers, slot writes since walk start, tainted slots
/// (unreliable after a sub-word/unaligned store), and the last compare.
#[derive(Clone)]
struct WalkState {
    regs: [Sym; 16],
    /// Word-aligned SP-relative offsets written during THIS walk.
    written: BTreeMap<i64, Sym>,
    /// Offsets whose content is unreliable (sub-word overlap). A later full
    /// word store un-taints (it fully replaces the slot).
    tainted: std::collections::BTreeSet<i64>,
    /// Operands of the last flag-setting compare, when precisely known.
    flags: Option<(Sym, Sym)>,
    /// (#1846) Net bytes SP has moved DOWN since walk start (the sum of every
    /// `shift_slots` delta). Slot offsets are relative to the CURRENT SP, so
    /// two states may only be merged at equal depth.
    sp_depth: i64,
}

impl WalkState {
    /// Walk-entry state: every register holds its (unknown) entry value, named
    /// by its entry atom `r + 1`.
    fn fresh() -> Self {
        let mut regs = [Sym::Top; 16];
        for (r, v) in regs.iter_mut().enumerate() {
            if names_a_value(r) {
                *v = lin_atom(r as u32 + 1);
            }
        }
        WalkState {
            regs,
            written: BTreeMap::new(),
            tainted: std::collections::BTreeSet::new(),
            flags: None,
            sp_depth: 0,
        }
    }

    /// (#1846) Give every register that holds `Top` a FRESH atom drawn from
    /// `next`. Sound by construction: `Top` claims nothing, and a fresh atom
    /// only names "whatever this register holds here" — it is equal to no other
    /// value the walk knows. `next` must be ONE counter per walk (shared by
    /// every forked path), so two different unknown values can never get the
    /// same id.
    fn name_unknowns(&mut self, next: &mut u32) {
        for (r, v) in self.regs.iter_mut().enumerate() {
            if *v == Sym::Top && names_a_value(r) {
                *v = lin_atom(*next);
                *next += 1;
            }
        }
    }

    /// (#1846) Drop every `Lin` fact: registers holding one become `Top`, and a
    /// remembered compare over one is forgotten. Called after any op that is
    /// NOT a single machine instruction (see [`is_single_machine_insn`]).
    fn forget_lin(&mut self) {
        for v in self.regs.iter_mut() {
            if matches!(v, Sym::Lin { .. }) {
                *v = Sym::Top;
            }
        }
        // R12 (IP) is the encoder's own expansion scratch (`arm_encoder.rs`,
        // #212): an expansion may overwrite it without naming it, so no fact
        // about it — a constant included — survives one.
        self.regs[Reg::R12 as usize] = Sym::Top;
        if let Some((a, b)) = self.flags
            && (matches!(a, Sym::Lin { .. }) || matches!(b, Sym::Lin { .. }))
        {
            self.flags = None;
        }
    }

    /// (#1846) SOUND join of two states that reach the same instruction along
    /// different paths. A fact survives only when BOTH paths agree on it:
    ///
    /// - a register keeps its value only if both sides hold the identical
    ///   symbol, else it becomes `Top`;
    /// - a frame slot keeps a written value only if both sides wrote the
    ///   identical symbol. A slot written on ONE side only — or with different
    ///   values — is TAINTED: on the other path it still holds its older
    ///   content, so neither side's value may be believed after the join;
    /// - taints are unioned, flags survive only if identical.
    ///
    /// `None` when the two paths arrive at different SP depths (slot offsets
    /// would not line up) — the caller gives up.
    fn merge(&self, other: &WalkState) -> Option<WalkState> {
        if self.sp_depth != other.sp_depth {
            return None;
        }
        let mut regs = [Sym::Top; 16];
        for (r, v) in regs.iter_mut().enumerate() {
            if self.regs[r] == other.regs[r] {
                *v = self.regs[r];
            }
        }
        let mut written = BTreeMap::new();
        let mut tainted: std::collections::BTreeSet<i64> =
            self.tainted.union(&other.tainted).copied().collect();
        for (&off, &v) in &self.written {
            if other.written.get(&off) == Some(&v) {
                written.insert(off, v);
            } else {
                tainted.insert(off);
            }
        }
        for &off in other.written.keys() {
            if !written.contains_key(&off) {
                tainted.insert(off);
            }
        }
        for off in &tainted {
            written.remove(off);
        }
        Some(WalkState {
            regs,
            written,
            tainted,
            flags: if self.flags == other.flags {
                self.flags
            } else {
                None
            },
            sp_depth: self.sp_depth,
        })
    }

    fn reg(&self, r: Reg) -> Sym {
        self.regs[r as usize]
    }

    fn set_reg(&mut self, r: Reg, v: Sym) {
        // (#1846) SP and PC never carry a tracked value (`names_a_value`).
        self.regs[r as usize] = if names_a_value(r as usize) {
            v
        } else {
            Sym::Top
        };
    }

    fn kill_all_regs(&mut self) {
        self.regs = [Sym::Top; 16];
    }

    fn op2(&self, op2: &Operand2) -> Sym {
        match op2 {
            Operand2::Imm(c) => Sym::Const(*c),
            Operand2::Reg(r) => self.reg(*r),
            Operand2::RegShift { .. } => Sym::Top,
        }
    }

    /// Read a word slot `[sp,#off]`: the value written during this walk, else
    /// the symbolic entry value `Slot{off,0}`.
    ///
    /// (#946) A NEGATIVE offset is never tracked. Everything at or above SP is
    /// the function's own live frame; everything below is scratch that any
    /// interrupt, or any multi-instruction encoder expansion that transiently
    /// pushes, may overwrite. Refusing to mint a `Slot` identity below SP is
    /// what lets `may_move_sp` answer `false` for the priced expansions that
    /// wrap a fixed-register core in `PUSH`/`POP` (`I64Popcnt`, `I64Rotl`,
    /// `I64Rotr`): their transient writes land strictly BELOW the incoming SP,
    /// so they provably cannot alias any slot this walk tracks. Conservative in
    /// one direction only — `Top` can cost a bound, never invent one.
    fn read_slot(&self, off: i64) -> Sym {
        if off < 0 || off % 4 != 0 || self.tainted.contains(&off) {
            return Sym::Top;
        }
        self.written
            .get(&off)
            .copied()
            .unwrap_or(Sym::Slot { off, add: 0 })
    }

    fn write_slot_word(&mut self, off: i64, v: Sym) {
        if off < 0 {
            // Below SP — see `read_slot`. Record nothing; taint so a later
            // re-base cannot resurrect a value written into scratch space.
            self.taint_range(off, 4);
        } else if off % 4 == 0 {
            // A full word store replaces the slot entirely — un-taint.
            self.tainted.remove(&off);
            self.written.insert(off, v);
        } else {
            // Unaligned word store touches two words: taint both.
            self.taint_range(off, 4);
        }
    }

    /// Mark every word overlapping `[off, off+width)` unreliable.
    fn taint_range(&mut self, off: i64, width: i64) {
        let first = off & !3;
        let last = (off + width - 1) & !3;
        let mut w = first;
        while w <= last {
            self.written.remove(&w);
            self.tainted.insert(w);
            w += 4;
        }
    }
}

/// Evaluate the predicate a condition computes over the last compare.
fn eval_pred(cond: Condition, flags: &Option<(Sym, Sym)>) -> Option<Pred> {
    let (a, b) = flags.as_ref()?;
    match (a, b) {
        (Sym::Slot { off, add }, Sym::Const(c)) => Some(Pred {
            off: *off,
            add: *add,
            rel: Rel::of(cond),
            rhs: *c,
            masked_ceiling: None,
        }),
        // (#778 phase 5) `cmp <counter slot>, <masked value>` — the counter is
        // compared against a DATA-DEPENDENT masked bound `x & K ∈ [0, K]`. The
        // ceiling `K` is the entry-independent worst case (`rhs = K`); the trip
        // this yields is derived at BOTH endpoints of `[0, K]` and hint-gated.
        (Sym::Slot { off, add }, Sym::Masked { mask }) => Some(Pred {
            off: *off,
            add: *add,
            rel: Rel::of(cond),
            rhs: *mask,
            masked_ceiling: Some(*mask),
        }),
        // `cmp <bool>, #0` — the eqz / br_if lowering shape. The bool carries the
        // ORIGINAL predicate (including any masked_ceiling), so a masked bound
        // survives the SetCond→cmp#0 indirection.
        (Sym::Bool(p), Sym::Const(0)) => match cond {
            Condition::EQ => Some(p.negate()),
            Condition::NE => Some(*p),
            _ => None,
        },
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Regions
// ---------------------------------------------------------------------------

/// The exit shape a region's trip count is derived from.
#[derive(Debug, Clone, Copy)]
enum ExitShape {
    /// Head-test: unconditional backward closer; `pred` (on some forward exit
    /// branch) is TRUE ⇒ control leaves the region. Factor = K + 1.
    HeadTest(Pred),
    /// Bottom-test: conditional backward closer; `pred` TRUE ⇒ another
    /// iteration. Factor = K.
    BottomTest(Pred),
}

struct Region {
    /// Instruction index of the loop head (backward-branch target).
    head: usize,
    /// Instruction index of the closing backward branch.
    closer: usize,
    /// `Some(cond)` when the closer is a conditional (bottom-test) branch.
    closer_cond: Option<Condition>,
    /// Immediate children (indices into the region vec), ascending head.
    children: Vec<usize>,
    /// Whether some other region directly contains this one.
    has_parent: bool,
    // --- proof results ---
    /// Counter slot offset, step, and exit shape (from the structure walk).
    proof: Option<(i64, i64, ExitShape)>,
    /// Constant initial counter value (resolved by the enclosing walk).
    init: Option<i32>,
    /// (#1846) Register-counter proof (the `memory.fill` byte-loop shape), when
    /// the slot-counter proof did not apply.
    reg_proof: Option<RegProof>,
    /// (#1846) `end - counter` (mod 2^32) at region entry, resolved by the
    /// enclosing walk — the same on EVERY entry, for any register contents.
    dist: Option<u32>,
    /// (#1828) Down-counting register proof (the word-wise `memory.fill` /
    /// `memory.copy` loops), when neither proof above applied.
    dec_proof: Option<DecProof>,
    /// (#1828) The counter's constant value at region entry, resolved by the
    /// enclosing walk.
    dec_entry: Option<u32>,
    /// (#1828) No walked path reaches this top-level region's head: it never
    /// executes (trip 0; its instructions are still priced once).
    unreached: bool,
    /// Proven trip count (body executions) + whether it is hint-gated.
    trip: Option<(u64, bool)>,
    /// (#778 phase 5) True when the exit bound is a DATA-DEPENDENT masked ceiling
    /// (`x & K`) rather than a literal const — the accepted bound then carries
    /// the `MaskCeiling` source so the sidecar states the extra assumption.
    masked_bound: bool,
    /// Per-iteration execution-count factor for instructions in this region.
    factor: u128,
}

/// (#1846) Does this encoding hold AT MOST ONE machine instruction? Zero bytes
/// (a label), one 16-bit Thumb instruction, or one 32-bit Thumb-2 instruction
/// (first halfword `0b11101…`/`0b11110…`/`0b11111…`). Anything else is an
/// encoder EXPANSION.
///
/// Why the `Lin` tracking asks: a register counter must keep its value across
/// a whole loop iteration, and `sym_step` models an op by the registers the op
/// NAMES. An expansion may also write a scratch register it does not name (the
/// encoder's R12, the #1021 R11 class), so after any expansion every `Lin`
/// fact is dropped ([`WalkState::forget_lin`]). A single machine instruction
/// writes only its own destination. Read from the bytes the encoder really
/// emitted, so a new expansion cannot go unnoticed.
fn is_single_machine_insn(bytes: &[u8]) -> bool {
    match bytes.len() {
        0 | 2 => true,
        4 => matches!(u16::from_le_bytes([bytes[0], bytes[1]]) >> 11, 0x1D..=0x1F),
        _ => false,
    }
}

/// (#1846) A REGISTER-counter induction: a head-test region whose forward exit
/// is `cmp counter, end; bhs <resume>` (unsigned `counter >= end` leaves),
/// where one walk of the body leaves `counter = entry + step` and `end`
/// unchanged. Register indices are `Reg as usize`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RegProof {
    counter: usize,
    end: usize,
    step: u32,
}

/// (#1846) Worst-case body executions of a [`RegProof`] region entered with
/// `end - counter == dist` (mod 2^32). Holds for ANY entry state:
///
/// - `counter + dist` does NOT wrap past 2^32: then `end = counter + dist`
///   as integers, `counter + n·step ≤ end` for every `n ≤ dist/step`, nothing
///   wraps on the way, and at `n = dist/step` the pointer EQUALS `end`, so the
///   unsigned `>=` exit fires. Exactly `dist/step` body executions.
/// - it DOES wrap: then `end = counter + dist − 2^32 < counter`, the exit fires
///   on the very first head evaluation, and the body runs 0 times.
///
/// The step must divide the distance EXACTLY. With a remainder the pointer
/// steps OVER `end`; if that overshoot also crosses 2^32 the pointer lands
/// below `end` again and the loop keeps running — so every such step is
/// refused (`None` → the `loop` decline, and `hint-unverifiable-induction` for
/// an offered hint), never rounded up.
fn reg_trip(dist: u32, step: u32) -> Option<u64> {
    if step == 0 || !dist.is_multiple_of(step) {
        return None;
    }
    Some((dist / step) as u64)
}

/// (#1828) A DOWN-COUNTING register induction: a bottom-test region with NO
/// forward exit whose closer reads the flags of `subs counter, counter, #step`
/// (the last flag-setter on the body), and one walk of the body leaves
/// `counter = entry - step`. It is the shape of the word-wise bulk-memory
/// loops: `str …; add ptr, #4; subs len, len, #4; bhs head` and the byte tail
/// `strb …; add ptr, #1; subs len, len, #1; bne head`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DecProof {
    counter: usize,
    step: u32,
    /// The closer's condition, over `old counter` vs `step` (SUBS ≡ CMP).
    cond: Condition,
}

/// (#1828) Body executions of a [`DecProof`] region entered with the counter
/// equal to `e` (as u32). Iteration n ≥ 1 enters with `e - (n-1)·step` (no
/// wrap: the loop leaves before the counter can go below `step`, see below)
/// and repeats when the closer's predicate holds on that OLD value:
///
/// - `HS` (`old ≥ step`, unsigned): the counter stays ≥ 0 on every repeat, so
///   the run is `n ≤ e/step` repeats after the first: `⌊e/step⌋ + 1`.
/// - `NE` (`old ≠ step`, i.e. new ≠ 0): stops at the first n with
///   `e = n·step`. Exact when `step` divides a NON-ZERO `e`. Otherwise the
///   counter steps over zero, wraps, and runs ~2^32/step times — refused
///   (`None` → the `loop` decline), never rounded.
///
/// Every other condition is refused.
fn dec_trip(e: u32, step: u32, cond: Condition) -> Option<u64> {
    if step == 0 {
        return None;
    }
    match cond {
        Condition::HS => Some((e / step) as u64 + 1),
        Condition::NE if e != 0 && e.is_multiple_of(step) => Some((e / step) as u64),
        _ => None,
    }
}

/// (#1828) The counter's value when a [`DecProof`] region falls through its
/// closer (its only way out): `e - step·K` (mod 2^32), exact, because each of
/// the K iterations subtracts `step` once and nothing else writes it.
fn dec_exit(r: &Region) -> Option<(usize, Sym)> {
    let (dp, e) = (r.dec_proof?, r.dec_entry?);
    let k = dec_trip(e, dp.step, dp.cond)?;
    let v = (e as u64).wrapping_sub((dp.step as u64).wrapping_mul(k)) as u32;
    Some((dp.counter, Sym::Const(v as i32)))
}

/// (#1828) Decide a conditional branch from flags whose operands are both
/// constants: `Some(taken)` when it is the same on every execution. A
/// `ZeroTest` pair decides only `EQ`/`NE`. Anything else is `None` (both
/// directions stay possible).
fn const_cond(cond: Condition, flags: &Option<(Sym, Sym)>) -> Option<bool> {
    match flags.as_ref()? {
        (Sym::Const(v), Sym::ZeroTest) => match cond {
            Condition::EQ => Some(*v == 0),
            Condition::NE => Some(*v != 0),
            _ => None,
        },
        (Sym::Const(a), Sym::Const(b)) => {
            let (a, b) = (*a, *b);
            let (ua, ub) = (a as u32, b as u32);
            Some(match cond {
                Condition::EQ => a == b,
                Condition::NE => a != b,
                Condition::HS => ua >= ub,
                Condition::LO => ua < ub,
                Condition::HI => ua > ub,
                Condition::LS => ua <= ub,
                Condition::GE => a >= b,
                Condition::LT => a < b,
                Condition::GT => a > b,
                Condition::LE => a <= b,
            })
        }
        _ => None,
    }
}

/// Analyze the loop structure of `instrs`. `hints` is the (already
/// name-matched) UNTRUSTED per-function hint entry, if any.
pub(crate) fn analyze_loops(
    instrs: &[ArmInstruction],
    hints: Option<&WcetFunctionHints>,
) -> LoopAnalysis {
    // Byte positions from the REAL encoder — the SAME source of truth
    // `resolve_label_branches` computed the `BOffset`/`BCondOffset` halfword
    // displacements against. (The `estimate_arm_byte_size` estimator was NOT
    // exact for every op — a high-register `SetCond` was sized 6 where the
    // encoder emits 10, the #1206 hang — and a drifted layout would
    // reconstruct branch targets off-by-N. EST1206 made it agree with the
    // encoder over an exhaustive operand-class sweep, but only for the ops
    // that sweep covers; the real encoder stays the source here.) Any op the
    // encoder refuses → conservatively unproven.
    let n = instrs.len();
    let encoder = crate::arm_encoder::ArmEncoder::new_thumb2();
    let mut sizes: Vec<i64> = Vec::with_capacity(n);
    // (#1846) Whether each op encodes to AT MOST ONE machine instruction — read
    // off the encoder's own bytes, never assumed per op kind. See
    // `is_single_machine_insn` for why the register-value tracking needs it.
    let mut single: Vec<bool> = Vec::with_capacity(n);
    for instr in instrs {
        match encoder.encode(&instr.op) {
            Ok(bytes) => {
                sizes.push(bytes.len() as i64);
                single.push(is_single_machine_insn(&bytes));
            }
            Err(_) => return unproven(hints, &[]),
        }
    }
    let mut positions = Vec::with_capacity(n);
    let mut pos: i64 = 0;
    for &sz in &sizes {
        positions.push(pos);
        pos += sz;
    }
    // Byte offset → FIRST instruction index at that offset (labels are 0-size).
    let mut idx_at: BTreeMap<i64, usize> = BTreeMap::new();
    for (i, &p) in positions.iter().enumerate() {
        idx_at.entry(p).or_insert(i);
    }
    let target_byte = |i: usize, offset: i32| positions[i] + 4 + (offset as i64) * 2;

    // ---- collect regions from backward branches ----
    let mut regions: Vec<Region> = Vec::new();
    for (i, instr) in instrs.iter().enumerate() {
        let (offset, cond) = match &instr.op {
            ArmOp::BOffset { offset } => (*offset, None),
            ArmOp::BCondOffset { cond, offset } => (*offset, Some(*cond)),
            _ => continue,
        };
        let tgt = target_byte(i, offset);
        if tgt > positions[i] {
            continue; // forward — validated by the branch discipline below
        }
        let Some(&head) = idx_at.get(&tgt) else {
            return unproven(hints, &[]); // target not at an instruction start
        };
        if head > i {
            return unproven(hints, &[]);
        }
        regions.push(Region {
            head,
            closer: i,
            closer_cond: cond,
            children: Vec::new(),
            has_parent: false,
            proof: None,
            init: None,
            reg_proof: None,
            dist: None,
            dec_proof: None,
            dec_entry: None,
            unreached: false,
            trip: None,
            masked_bound: false,
            factor: 1,
        });
    }
    if regions.is_empty() {
        // Loop-free: any hints offered for this function address nonexistent
        // loops — reject them loudly rather than silently ignoring them.
        return LoopAnalysis::NoLoops {
            hint_rejections: reject_extra_hints(hints, 0, &[]),
        };
    }

    // Loop order for hint indexing + the sidecar: ascending head byte offset.
    regions.sort_by_key(|r| (positions[r.head], r.closer));
    let head_offsets: Vec<i64> = regions.iter().map(|r| positions[r.head]).collect();

    // ---- structural sanity: distinct heads, proper nesting ----
    for w in regions.windows(2) {
        if w[0].head == w[1].head {
            return unproven(hints, &head_offsets);
        }
    }
    for a in 0..regions.len() {
        for b in 0..regions.len() {
            if a == b {
                continue;
            }
            let (ra, rb) = (&regions[a], &regions[b]);
            let disjoint = ra.closer < rb.head || rb.closer < ra.head;
            let a_in_b = rb.head < ra.head && ra.closer < rb.closer;
            let b_in_a = ra.head < rb.head && rb.closer < ra.closer;
            if !(disjoint || a_in_b || b_in_a) {
                return unproven(hints, &head_offsets);
            }
        }
    }
    // Parent/child links (immediate containment).
    for a in 0..regions.len() {
        let mut parent: Option<usize> = None;
        for b in 0..regions.len() {
            if b == a {
                continue;
            }
            if regions[b].head < regions[a].head && regions[a].closer < regions[b].closer {
                // b contains a; keep the tightest.
                if parent.is_none_or(|p| {
                    regions[b].closer - regions[b].head < regions[p].closer - regions[p].head
                }) {
                    parent = Some(b);
                }
            }
        }
        if let Some(p) = parent {
            regions[a].has_parent = true;
            regions[p].children.push(a);
        }
    }
    for r in &mut regions {
        r.children.sort_by_key(|&c| c); // regions vec is head-sorted already
    }

    // ---- global branch discipline ----
    // Every branch must be (a) a region closer, (b) a forward conditional
    // branch inside a region targeting EXACTLY its innermost region's resume
    // point (the byte after the closer), or (c) (#1846) a forward branch —
    // conditional or not — that sits OUTSIDE every region and whose target is
    // an instruction start that is not inside any region's body (a region HEAD
    // is allowed: that is entry at the head). Anything else → unproven.
    //
    // (c) keeps both facts the multipliers rest on. SINGLE ENTRY: no branch
    // from outside lands past a head, so a region is still entered only at its
    // head. EXECUTED AT MOST ONCE: every backward branch is a closer, so an
    // instruction outside every `[head..=closer]` lies on no cycle. Which of
    // the paths (c) creates is taken is not modelled: the cost sum prices
    // every instruction, and the init walk joins the paths soundly
    // (`WalkState::merge`).
    let innermost_of = |i: usize| -> Option<usize> {
        regions
            .iter()
            .enumerate()
            .filter(|(_, r)| r.head <= i && i <= r.closer)
            .min_by_key(|(_, r)| r.closer - r.head)
            .map(|(k, _)| k)
    };
    for (i, instr) in instrs.iter().enumerate() {
        let (offset, is_cond) = match &instr.op {
            ArmOp::BOffset { offset } => (*offset, false),
            ArmOp::BCondOffset { offset, .. } => (*offset, true),
            _ => continue,
        };
        if regions.iter().any(|r| r.closer == i) {
            continue; // a closer — backward to its own head by construction
        }
        let tgt = target_byte(i, offset);
        if tgt <= positions[i] {
            return unproven(hints, &head_offsets); // backward non-closer (unreachable)
        }
        let Some(rid) = innermost_of(i) else {
            // (c) forward control flow outside every loop region.
            let Some(&t) = idx_at.get(&tgt) else {
                return unproven(hints, &head_offsets); // not an instruction start
            };
            if regions.iter().any(|r| r.head < t && t <= r.closer) {
                return unproven(hints, &head_offsets); // jumps INTO a region body
            }
            continue;
        };
        if !is_cond {
            return unproven(hints, &head_offsets); // forward unconditional inside a region — non-canonical
        }
        let resume = positions[regions[rid].closer] + sizes[regions[rid].closer];
        if tgt != resume {
            return unproven(hints, &head_offsets); // mid-region or multi-level exit
        }
    }

    // ---- per-region hard checks: nothing may move SP inside a region ----
    for r in &regions {
        for instr in &instrs[r.head..=r.closer] {
            match &instr.op {
                ArmOp::Push { .. } | ArmOp::Pop { .. } | ArmOp::Bx { .. } => {
                    return unproven(hints, &head_offsets);
                }
                op => {
                    if may_move_sp(op) {
                        return unproven(hints, &head_offsets);
                    }
                    // A dynamic or non-word-offset SP store inside a region is
                    // handled by the walk (it taints), but a dynamic SP STORE
                    // could alias ANY slot — refuse outright.
                    if let ArmOp::Str { addr, .. }
                    | ArmOp::Strb { addr, .. }
                    | ArmOp::Strh { addr, .. } = op
                        && addr.base == Reg::SP
                        && addr.offset_reg.is_some()
                    {
                        return unproven(hints, &head_offsets);
                    }
                }
            }
        }
    }

    // ---- structure walks, innermost first ----
    let mut order: Vec<usize> = (0..regions.len()).collect();
    order.sort_by_key(|&k| regions[k].closer - regions[k].head);
    for k in order {
        if !prove_region_structure(&mut regions, k, instrs, &single) {
            return unproven(hints, &head_offsets);
        }
    }

    // ---- function-level walk: resolve top-level regions' inits ----
    if !resolve_toplevel_inits(&mut regions, instrs, &positions, &idx_at, &single) {
        return unproven(hints, &head_offsets);
    }

    // ---- trip counts ----
    for r in &mut regions {
        // (#1828) A region no walked path reaches never runs.
        if r.unreached {
            r.trip = Some((0, false));
            continue;
        }
        // (#1828) Down-counting register region: static, never hint-gated.
        if let (Some(dp), Some(e)) = (r.dec_proof, r.dec_entry) {
            r.trip = dec_trip(e, dp.step, dp.cond).map(|k| (k, false));
            continue;
        }
        // (#1846) Register-counter region: the trip is the entry distance over
        // the step, for ANY entry state — fully static, never hint-gated.
        if let (Some(rp), Some(dist)) = (r.reg_proof, r.dist) {
            r.trip = reg_trip(dist, rp.step).map(|k| (k, false));
            continue;
        }
        let (Some((_, step, shape)), Some(init)) = (r.proof, r.init) else {
            r.trip = None;
            continue;
        };
        r.masked_bound = match shape {
            ExitShape::HeadTest(p) | ExitShape::BottomTest(p) => p.masked_ceiling.is_some(),
        };
        r.trip = match shape {
            ExitShape::HeadTest(p) => masked_exit_index(init, step, &p),
            ExitShape::BottomTest(p) => {
                // Body n (n ≥ 1) enters with v = init + (n−1)·step and repeats
                // while `pred` holds. K = 1 + (first m ≥ 0 where ¬pred fires).
                masked_exit_index(init, step, &p.negate())
                    .and_then(|(m, h)| m.checked_add(1).map(|k| (k, h)))
            }
        };
    }

    // ---- hints: verify / reject (the scry seam) ----
    let mut rejections: Vec<WcetHintRejection> = Vec::new();
    let empty = Vec::new();
    let hint_list: &Vec<Option<u64>> = hints.map_or(&empty, |h| &h.loop_bounds);
    let mut loops_out: Vec<WcetLoopBound> = Vec::new();
    let mut all_proven = true;
    for (idx, r) in regions.iter_mut().enumerate() {
        let hint = hint_list.get(idx).copied().flatten();
        let head_off = positions[r.head] as u64;
        let (accepted, source): (Option<u64>, WcetLoopBoundSource) = match (r.trip, hint) {
            // Fully static proof; no hint offered.
            (Some((k, false)), None) => (Some(k), WcetLoopBoundSource::Static),
            // Static proof + hint: the hint is cross-checked. A hint BELOW the
            // derived trip is a wrong oracle claim — reject it loudly (the
            // static bound stands on synth's own proof).
            (Some((k, false)), Some(h)) => {
                if h < k {
                    rejections.push(rejection(
                        idx,
                        Some(head_off),
                        h,
                        WcetHintReject::HintBelowDerivedTrip,
                    ));
                }
                (Some(k), WcetLoopBoundSource::Static)
            }
            // Hint-gated shape (equality-exit OR data-dependent masked ceiling,
            // #778 phase 5): unhinted → keep the `loop` decline. A bound resting
            // on either assumption is opt-in.
            (Some((_, true)), None) => (None, WcetLoopBoundSource::Static),
            // Hint-gated shape WITH a hint: consume ONLY if derived ≤ hint. The
            // accepted source distinguishes a masked ceiling from an equality
            // exit so the sidecar states which assumption the bound rests on. The
            // emitted trip is always synth's DERIVED value, never the raw hint.
            (Some((k, true)), Some(h)) => {
                if k <= h {
                    let source = if r.masked_bound {
                        WcetLoopBoundSource::MaskCeiling
                    } else {
                        WcetLoopBoundSource::HintVerified
                    };
                    (Some(k), source)
                } else {
                    rejections.push(rejection(
                        idx,
                        Some(head_off),
                        h,
                        WcetHintReject::HintBelowDerivedTrip,
                    ));
                    (None, WcetLoopBoundSource::Static)
                }
            }
            // Unproven induction: any hint is unverifiable — never trusted.
            (None, Some(h)) => {
                rejections.push(rejection(
                    idx,
                    Some(head_off),
                    h,
                    WcetHintReject::HintUnverifiableInduction,
                ));
                (None, WcetLoopBoundSource::Static)
            }
            (None, None) => (None, WcetLoopBoundSource::Static),
        };
        match accepted {
            Some(k) => {
                r.factor = match r.closer_cond {
                    // Head-test: the head check runs K+1 times.
                    None => k as u128 + 1,
                    // Bottom-test: every region instruction runs exactly K times.
                    Some(_) => (k as u128).max(1),
                };
                loops_out.push(WcetLoopBound {
                    head_offset: head_off,
                    trip_count: k,
                    region_instr_count: r.closer - r.head + 1,
                    source,
                    hint: match source {
                        WcetLoopBoundSource::HintVerified | WcetLoopBoundSource::MaskCeiling => {
                            hint
                        }
                        WcetLoopBoundSource::Static => None,
                    },
                });
            }
            None => all_proven = false,
        }
    }
    rejections.extend(reject_extra_hints(hints, regions.len(), &head_offsets));

    if !all_proven {
        return LoopAnalysis::Unproven {
            hint_rejections: rejections,
        };
    }

    // ---- per-instruction multipliers ----
    let mut multipliers = vec![1u128; n];
    for r in &regions {
        for m in multipliers.iter_mut().take(r.closer + 1).skip(r.head) {
            *m = m.saturating_mul(r.factor);
        }
    }
    LoopAnalysis::Proven {
        multipliers,
        loops: loops_out,
        hint_rejections: rejections,
    }
}

fn rejection(
    loop_index: usize,
    head_offset: Option<u64>,
    hint: u64,
    reason: WcetHintReject,
) -> WcetHintRejection {
    let note = reason.note().to_string();
    WcetHintRejection {
        loop_index,
        head_offset,
        hint,
        reason,
        note,
    }
}

/// Reject hint entries beyond the function's real loop count.
fn reject_extra_hints(
    hints: Option<&WcetFunctionHints>,
    loop_count: usize,
    _head_offsets: &[i64],
) -> Vec<WcetHintRejection> {
    let Some(h) = hints else {
        return Vec::new();
    };
    h.loop_bounds
        .iter()
        .enumerate()
        .skip(loop_count)
        .filter_map(|(i, b)| b.map(|v| rejection(i, None, v, WcetHintReject::HintUnknownLoop)))
        .collect()
}

/// Unproven WITHOUT any structure info: every offered hint is unverifiable.
fn unproven(hints: Option<&WcetFunctionHints>, head_offsets: &[i64]) -> LoopAnalysis {
    let rejections = hints
        .map(|h| {
            h.loop_bounds
                .iter()
                .enumerate()
                .filter_map(|(i, b)| {
                    b.map(|v| {
                        rejection(
                            i,
                            head_offsets.get(i).map(|&o| o as u64),
                            v,
                            WcetHintReject::HintUnverifiableInduction,
                        )
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    LoopAnalysis::Unproven {
        hint_rejections: rejections,
    }
}

// ---------------------------------------------------------------------------
// Structure walk
// ---------------------------------------------------------------------------

/// Prove region `k`'s induction structure: counter slot, const step, exit
/// predicate. Children must already be proven (innermost-first order); their
/// inits are resolved here (a child's init store lives in THIS region's body).
fn prove_region_structure(
    regions: &mut [Region],
    k: usize,
    instrs: &[ArmInstruction],
    single: &[bool],
) -> bool {
    let (head, closer) = (regions[k].head, regions[k].closer);
    let mut st = WalkState::fresh();
    // (off, sym, order) of every word SP store on the region's own body.
    let mut store_events: Vec<(i64, Sym)> = Vec::new();
    // Exit predicates from forward conditional exits (branch TAKEN ⇒ leave).
    let mut exits: Vec<Option<Pred>> = Vec::new();
    // (#1846) `(counter, end)` register indices of every forward exit of the
    // exact form `cmp <reg entry value>, <other reg entry value>; bhs`.
    let mut reg_exits: Vec<(usize, usize)> = Vec::new();
    let mut next_atom = FIRST_FREE_ATOM;

    let mut i = head;
    while i <= closer {
        // Child region: resolve its init from the current state, then skip it.
        if let Some(&c) = regions[k].children.iter().find(|&&c| regions[c].head == i) {
            // The same const init (or register distance) holds on the
            // straight-line path before the child head on EVERY parent
            // iteration. An unproven child makes the parent unprovable.
            if !resolve_region_entry(&st, &mut regions[c]) {
                return false;
            }
            // Kill everything the child may change: registers (its body uses
            // scratch freely), flags, and every slot it stores to.
            st.kill_all_regs();
            st.name_unknowns(&mut next_atom);
            st.flags = None;
            for instr in &instrs[regions[c].head..=regions[c].closer] {
                match &instr.op {
                    ArmOp::Str { addr, .. } if addr.base == Reg::SP => {
                        st.taint_range(addr.offset as i64, 4);
                    }
                    ArmOp::Strb { addr, .. } if addr.base == Reg::SP => {
                        st.taint_range(addr.offset as i64, 1);
                    }
                    ArmOp::Strh { addr, .. } if addr.base == Reg::SP => {
                        st.taint_range(addr.offset as i64, 2);
                    }
                    _ => {}
                }
            }
            if let Some((r, v)) = dec_exit(&regions[c]) {
                st.regs[r] = v;
            }
            i = regions[c].closer + 1;
            continue;
        }

        let instr = &instrs[i];
        match &instr.op {
            ArmOp::BOffset { .. } if i == closer => break, // head-test closer
            ArmOp::BCondOffset { cond, .. } if i == closer => {
                // Bottom-test closer: TAKEN ⇒ another iteration.
                let Some(p) = eval_pred(*cond, &st.flags) else {
                    // (#1828) No slot predicate: try the down-counting register
                    // shape. No forward exit may leave the body (its exit value
                    // is then exact, `dec_exit`), the flags must compare the
                    // counter's ENTRY value with a positive const step, and the
                    // body must leave exactly `entry - step` in it.
                    if !exits.is_empty() || !regions[k].children.is_empty() {
                        return false;
                    }
                    let Some((Sym::Const(sv), rc)) =
                        st.flags.and_then(|(a, b)| entry_reg(a).map(|rc| (b, rc)))
                    else {
                        return false;
                    };
                    if sv <= 0 || !matches!(*cond, Condition::HS | Condition::NE) {
                        return false;
                    }
                    let want = Sym::Lin {
                        atoms: [rc as u32 + 1, 0],
                        c: sv.wrapping_neg(),
                    };
                    if st.regs[rc] != want {
                        return false;
                    }
                    regions[k].dec_proof = Some(DecProof {
                        counter: rc,
                        step: sv as u32,
                        cond: *cond,
                    });
                    return true;
                };
                let Some((off, step, _)) = counter_candidate(&st, &store_events, &[Some(p)]) else {
                    return false;
                };
                if p.off != off {
                    return false;
                }
                regions[k].proof = Some((off, step, ExitShape::BottomTest(p)));
                return true;
            }
            ArmOp::BCondOffset { cond, .. } => {
                // Forward exit (global discipline verified the target). TAKEN ⇒
                // leave the region; fall through otherwise. Unknown predicates
                // are early exits — sound to ignore.
                exits.push(eval_pred(*cond, &st.flags));
                if *cond == Condition::HS
                    && let Some((a, b)) = st.flags
                    && let (Some(rc), Some(re)) = (entry_reg(a), entry_reg(b))
                    && rc != re
                {
                    reg_exits.push((rc, re));
                }
            }
            ArmOp::BOffset { .. } => return false, // forward BOffset inside region
            op => {
                sym_step(op, &mut st, &mut store_events);
                if !single[i] {
                    st.forget_lin();
                }
                st.name_unknowns(&mut next_atom);
            }
        }
        i += 1;
    }

    // Head-test: pick the counter/exit pair.
    if let Some((off, step, pred)) = counter_candidate(&st, &store_events, &exits) {
        regions[k].proof = Some((off, step, ExitShape::HeadTest(pred)));
        return true;
    }
    // (#1846) No slot counter — try the register-counter shape. The walk above
    // covered ONE whole iteration on the only path that reaches the closer
    // (every other branch in the region leaves it), so the end state is the
    // state the next head evaluation sees: `counter` must be exactly its entry
    // value plus a positive const step, and `end` exactly its entry value. A
    // child region, a call or any unmodelled op re-names the registers it may
    // touch, which breaks both equalities and declines.
    for (rc, re) in reg_exits {
        let step = match st.regs[rc] {
            Sym::Lin { atoms, c } if atoms == [rc as u32 + 1, 0] && c > 0 => c as u32,
            _ => continue,
        };
        if st.regs[re] != lin_atom(re as u32 + 1) {
            continue;
        }
        regions[k].reg_proof = Some(RegProof {
            counter: rc,
            end: re,
            step,
        });
        return true;
    }
    false
}

/// (#1846) The register index `r` when `v` is exactly register `r`'s
/// WALK-ENTRY value (entry atom alone, no offset). SP and PC never qualify.
fn entry_reg(v: Sym) -> Option<usize> {
    match v {
        Sym::Lin {
            atoms: [id, 0],
            c: 0,
        } if (1..FIRST_FREE_ATOM).contains(&id) => {
            let r = (id - 1) as usize;
            (r != Reg::SP as usize && r != Reg::PC as usize).then_some(r)
        }
        _ => None,
    }
}

/// Resolve what the ENCLOSING walk must supply for region `r`, from the state
/// at its head: the const init of a slot counter, or (#1846) the const
/// `end - counter` distance of a register counter. False when it is not a
/// compile-time constant on this path, or `r` has no proof at all.
fn resolve_region_entry(st: &WalkState, r: &mut Region) -> bool {
    if let Some(dp) = r.dec_proof {
        return match st.regs[dp.counter] {
            Sym::Const(e) => {
                r.dec_entry = Some(e as u32);
                true
            }
            _ => false,
        };
    }
    if let Some(rp) = r.reg_proof {
        return match lin_diff(st.regs[rp.end], st.regs[rp.counter]) {
            Some(d) => {
                r.dist = Some(d);
                true
            }
            None => false,
        };
    }
    match r.proof {
        Some((off, _, _)) => match st.read_slot(off) {
            Sym::Const(init) => {
                r.init = Some(init);
                true
            }
            _ => false,
        },
        None => false,
    }
}

/// Find the counter slot: a word slot written EXACTLY once on the body with
/// `entry + step` (step ≠ 0), still holding that value at the end of the walk
/// (no child kill, no taint), that some usable exit predicate reads.
fn counter_candidate(
    st: &WalkState,
    store_events: &[(i64, Sym)],
    exits: &[Option<Pred>],
) -> Option<(i64, i64, Pred)> {
    for p in exits.iter().flatten() {
        let off = p.off;
        if st.tainted.contains(&off) {
            continue;
        }
        let events: Vec<&Sym> = store_events
            .iter()
            .filter(|(o, _)| *o == off)
            .map(|(_, s)| s)
            .collect();
        if events.len() != 1 {
            continue;
        }
        let Sym::Slot { off: so, add: step } = *events[0] else {
            continue;
        };
        if so != off || step == 0 {
            continue;
        }
        // The final state must still show the increment (nothing killed it).
        if st.written.get(&off) != Some(&Sym::Slot { off, add: step }) {
            continue;
        }
        return Some((off, step, *p));
    }
    None
}

/// One symbolic step for a non-control op. Precisely models the ops the
/// canonical counted-loop chain is built from; everything else conservatively
/// kills exactly what it can define (or all registers for multi-instruction
/// encoder expansions with scratch clobbers).
fn sym_step(op: &ArmOp, st: &mut WalkState, store_events: &mut Vec<(i64, Sym)>) {
    use ArmOp::*;
    match op {
        Mov { rd, op2 } => {
            let v = st.op2(op2);
            st.set_reg(*rd, v);
            st.flags = None; // 16-bit MOVS immediate sets flags
        }
        Movw { rd, imm16 } => {
            st.set_reg(*rd, Sym::Const(*imm16 as i32));
            st.flags = None;
        }
        Add { rd, rn, op2 } => {
            let v = sym_add(st.reg(*rn), st.op2(op2), 1);
            st.set_reg(*rd, v);
            st.flags = None; // a 16-bit ADD encodes as ADDS: flags unknown
        }
        // (#1828) ADDS: Z is `result == 0`; C and V are not a compare's, so
        // only the zero test is recorded (see `Sym::ZeroTest`).
        Adds { rd, rn, op2 } => {
            let v = sym_add(st.reg(*rn), st.op2(op2), 1);
            st.set_reg(*rd, v);
            st.flags = Some((v, Sym::ZeroTest));
        }
        Sub { rd, rn, op2 } => {
            let v = sym_add(st.reg(*rn), st.op2(op2), -1);
            st.set_reg(*rd, v);
            st.flags = None;
        }
        // (#1828) SUBS rd, rn, op2 sets NZCV exactly as `CMP rn, op2` does
        // (ARM ARM: both compute rn - op2 and set flags from it), read BEFORE
        // rd is written — rd may be rn.
        Subs { rd, rn, op2 } => {
            let (a, b) = (st.reg(*rn), st.op2(op2));
            st.set_reg(*rd, sym_add(a, b, -1));
            st.flags = Some((a, b));
        }
        Ldr { rd, addr } => {
            let v = if addr.base == Reg::SP && addr.offset_reg.is_none() {
                st.read_slot(addr.offset as i64)
            } else {
                Sym::Top
            };
            st.set_reg(*rd, v);
            // Loads never set flags.
        }
        Ldrb { rd, addr } | Ldrh { rd, addr } | Ldrsb { rd, addr } | Ldrsh { rd, addr } => {
            let _ = addr;
            st.set_reg(*rd, Sym::Top);
        }
        LdrSym { rd, .. } => st.set_reg(*rd, Sym::Top),
        Str { rd, addr } => {
            if addr.base == Reg::SP {
                if addr.offset_reg.is_none() {
                    let off = addr.offset as i64;
                    let v = st.reg(*rd);
                    st.write_slot_word(off, v);
                    if off % 4 == 0 {
                        store_events.push((off, v));
                    }
                } else {
                    // Dynamic SP store (pre-declined inside regions; harden
                    // anyway): could alias anything.
                    let offs: Vec<i64> = st.written.keys().copied().collect();
                    for o in offs {
                        st.taint_range(o, 4);
                    }
                }
            }
            // Non-SP stores address the linear-memory/global image — layout-
            // disjoint from the SP frame (see module doc, soundness point 2).
        }
        Strb { rd: _, addr } => {
            if addr.base == Reg::SP && addr.offset_reg.is_none() {
                st.taint_range(addr.offset as i64, 1);
            }
        }
        Strh { rd: _, addr } => {
            if addr.base == Reg::SP && addr.offset_reg.is_none() {
                st.taint_range(addr.offset as i64, 2);
            }
        }
        Cmp { rn, op2 } => {
            st.flags = Some((st.reg(*rn), st.op2(op2)));
        }
        Cmn { .. } => st.flags = None,
        SetCond { rd, cond } => {
            // IT + MOV + MOV: writes rd, PRESERVES the compare's flags.
            let v = eval_pred(*cond, &st.flags).map_or(Sym::Top, Sym::Bool);
            st.set_reg(*rd, v);
        }
        SelectMove { rd, .. } => {
            st.set_reg(*rd, Sym::Top); // conditional write — value unknown
        }
        Label { .. } | Nop => {}
        Udf { .. } => {
            // Execution faults and never continues — over-approximating as a
            // state kill is sound.
            st.kill_all_regs();
            st.flags = None;
        }
        // (#778 phase 5) `And rd, _, #K` with a NON-NEGATIVE const mask yields a
        // value in `[0, K]` for ANY input (`x & K ≤ K`, and `≥ 0` because K's
        // sign bit is clear). A masked value with K's sign bit SET (`K < 0`,
        // e.g. 0xFFFFFFFF) can be negative — the ceiling reasoning collapses —
        // so only a non-negative mask is tracked; everything else kills rd.
        And { rd, op2, .. } => {
            let v = match st.op2(op2) {
                Sym::Const(mask) if mask >= 0 => Sym::Masked { mask },
                _ => Sym::Top,
            };
            st.set_reg(*rd, v);
            st.flags = None;
        }
        // Single-register-destination ALU ops: kill exactly rd.
        Orr { rd, .. }
        | Eor { rd, .. }
        | Rsb { rd, .. }
        | Mvn { rd, .. }
        | Adc { rd, .. }
        | Sbc { rd, .. }
        | Movt { rd, .. }
        | MovwSym { rd, .. }
        | MovtSym { rd, .. }
        | Clz { rd, .. }
        | Rbit { rd, .. }
        | Sxtb { rd, .. }
        | Sxth { rd, .. }
        | Uxtb { rd, .. }
        | Uxth { rd, .. }
        | Lsl { rd, .. }
        | Lsr { rd, .. }
        | Asr { rd, .. }
        | Ror { rd, .. }
        | LslReg { rd, .. }
        | LsrReg { rd, .. }
        | AsrReg { rd, .. }
        | RorReg { rd, .. }
        | Mul { rd, .. }
        | Mla { rd, .. }
        | Mls { rd, .. }
        | Sdiv { rd, .. }
        | Udiv { rd, .. } => {
            st.set_reg(*rd, Sym::Top);
            st.flags = None;
        }
        Umull { rdlo, rdhi, .. } => {
            st.set_reg(*rdlo, Sym::Top);
            st.set_reg(*rdhi, Sym::Top);
            st.flags = None;
        }
        // Everything else (multi-instruction encoder expansions clobber scratch
        // registers not named in the op; off-path pseudos never reach here):
        // kill all registers and flags. Slots survive — only Str*/Push write
        // the SP frame, and Push/Pop are pre-declined inside regions.
        _ => {
            st.kill_all_regs();
            st.flags = None;
        }
    }
}

/// Symbolic add/sub: `a + sign·b` when it stays exactly representable.
fn sym_add(a: Sym, b: Sym, sign: i64) -> Sym {
    match (a, b) {
        (Sym::Const(x), Sym::Const(y)) => {
            let r = x as i64 + sign * y as i64;
            i32::try_from(r).map_or(Sym::Top, Sym::Const)
        }
        (Sym::Slot { off, add }, Sym::Const(y)) => {
            match add.checked_add(sign * y as i64) {
                // Keep the affine offset well inside i64 so later trip math in
                // i128 cannot overflow.
                Some(na) if na.abs() <= 1 << 33 => Sym::Slot { off, add: na },
                _ => Sym::Top,
            }
        }
        (Sym::Const(x), Sym::Slot { off, add }) if sign == 1 => match add.checked_add(x as i64) {
            Some(na) if na.abs() <= 1 << 33 => Sym::Slot { off, add: na },
            _ => Sym::Top,
        },
        // (#1846) Linear forms, modulo 2^32 — exactly what a 32-bit ADD/SUB
        // computes, so wrapping is the precise model here, not a hazard.
        (Sym::Lin { atoms, c }, Sym::Const(y)) => Sym::Lin {
            atoms,
            c: if sign == 1 {
                c.wrapping_add(y)
            } else {
                c.wrapping_sub(y)
            },
        },
        (Sym::Const(x), Sym::Lin { atoms, c }) if sign == 1 => Sym::Lin {
            atoms,
            c: c.wrapping_add(x),
        },
        (Sym::Lin { atoms: x, c: cx }, Sym::Lin { atoms: y, c: cy })
            if sign == 1 && x[1] == 0 && y[1] == 0 =>
        {
            // One atom each (an atom-less `Lin` is never built): the sum holds
            // both, sorted descending so the multiset has one spelling.
            Sym::Lin {
                atoms: [x[0].max(y[0]), x[0].min(y[0])],
                c: cx.wrapping_add(cy),
            }
        }
        _ => Sym::Top,
    }
}

/// `may_move_sp` — may executing this op change SP, or is its SP effect
/// UNAUDITED? Either way the answer is `true` and the caller gives up.
///
/// Both call sites use this as a *give-up* predicate: loop regions refuse any SP
/// motion, and the function-level walk re-bases only on the immediate
/// push/pop/add/sub forms. So `true` is the SOUND direction — it can only cost a
/// bound, never invent one — and `false` is the direction that must be EARNED.
///
/// (#946) EXHAUSTIVE — no wildcard, no bare-identifier catch-all. It previously
/// named 47 of `ArmOp`'s 222 variants and let a `_ => false` absorb the other
/// 175, i.e. it *claimed* exhaustiveness over the priced instruction set while
/// silently answering "does not touch SP" for 79 % of the enum — the same shape
/// as the #615 A32 silent-NOP class. Three of those 175 (`I64Popcnt`,
/// `I64Rotl`, `I64Rotr`) are PRICED by `op_cost`, so they really do reach here,
/// and their encoder expansions really do emit `PUSH`/`POP` — the wildcard's
/// `false` was an UNJUSTIFIED answer, not merely an absent one. It happened to
/// be the right answer, but only because of a property nothing enforced; that
/// property is now a `WalkState` invariant (see the net-zero group below), so
/// the same `false` is now EARNED and the bounds are kept. The wildcard's own
/// doc comment excused `I64Popcnt` as "a whole-function `LoopedExpansion`
/// decline anyway", which was FALSE: `op_cost` prices it `Cycles`.
/// Structurally pinned by `tests/wcet_sp_no_wildcard_946.rs`.
///
/// REACHABILITY (why the `true` bucket below is behaviourally free): the sole
/// caller of [`analyze_loops`] is `wcet::function_wcet_intermediate`, which runs
/// `scan_for_decline` FIRST. That scan declines every op `op_cost` classifies
/// `Unmodeled` or `LoopedExpansion`, plus indirect/external calls and residual
/// label branches. So a stream that reaches this predicate contains ONLY
/// `OpCost::Cycles` ops and direct calls. The one variant NOT covered by that
/// argument is `ArmOp::Call`: `classify_call` returns `Direct` for it and
/// `continue`s, so it never reaches the `op_cost` check at all. It is
/// unreachable for a different reason — `encode_thumb` REFUSES it with a typed
/// `Err`, so a compile carrying one has already failed.
///
/// #1289: UNTIL #1272 THIS PREMISE WAS FALSE ON THE TARGET IT RUNS ON. The
/// refusal it cited (#615) existed only in `encode_arm`, the A32 path. On
/// Thumb-2 — the default target, and the only one this WCET model prices — an
/// `ArmOp::Call` reached a `_ =>` catch-all that returned a NOP as `Ok`, so the
/// compile SUCCEEDED and this predicate's argument did not hold. #1272 replaced
/// the catch-all with a typed refusal, which is what makes the sentence above
/// true; `thumb2_refuses_call_pseudo_op_so_the_wcet_premise_holds`
/// (crates/synth-backend/tests/a32_no_silent_nop_615.rs) pins it, and goes red
/// against the pre-#1272 encoder.
#[allow(clippy::match_same_arms)] // grouped by REASON, not by answer
pub(crate) fn may_move_sp(op: &ArmOp) -> bool {
    use ArmOp::*;
    match op {
        // RQ-67-VFPREACH (#1267): VPUSH/VPOP {d8-d15} are the `sp!`
        // writeback forms — they move SP by 64 bytes. Answering `true`
        // is both correct and the conservative direction here.
        VPushCalleeSavedVfp | VPopCalleeSavedVfp => true,
        // ---- Defines a named destination register: SP iff that register is SP ----
        Add { rd, .. }
        | Sub { rd, .. }
        | Adds { rd, .. }
        | Subs { rd, .. }
        | Adc { rd, .. }
        | Sbc { rd, .. }
        | Mov { rd, .. }
        | Mvn { rd, .. }
        | Movs { rd, .. }
        | Mvns { rd, .. }
        | Ands { rd, .. }
        | Orrs { rd, .. }
        | Eors { rd, .. }
        | Lsls { rd, .. }
        | Lsrs { rd, .. }
        | Asrs { rd, .. }
        | Muls { rd, .. }
        | Movw { rd, .. }
        | Movt { rd, .. }
        | MovwSym { rd, .. }
        | MovtSym { rd, .. }
        | And { rd, .. }
        | Orr { rd, .. }
        | Eor { rd, .. }
        | Rsb { rd, .. }
        | Clz { rd, .. }
        | Rbit { rd, .. }
        | Sxtb { rd, .. }
        | Sxth { rd, .. }
        | Uxtb { rd, .. }
        | Uxth { rd, .. }
        | Lsl { rd, .. }
        | Lsr { rd, .. }
        | Asr { rd, .. }
        | Ror { rd, .. }
        | LslReg { rd, .. }
        | LsrReg { rd, .. }
        | AsrReg { rd, .. }
        | RorReg { rd, .. }
        | Mul { rd, .. }
        | Mla { rd, .. }
        | Mls { rd, .. }
        | Sdiv { rd, .. }
        | Udiv { rd, .. }
        | Popcnt { rd, .. }
        | Ldr { rd, .. }
        | Ldrb { rd, .. }
        | Ldrh { rd, .. }
        | Ldrsb { rd, .. }
        | Ldrsh { rd, .. }
        | LdrSym { rd, .. }
        | SetCond { rd, .. }
        | SelectMove { rd, .. } => *rd == Reg::SP,
        Umull { rdlo, rdhi, .. } => *rdlo == Reg::SP || *rdhi == Reg::SP,

        // ---- PRICED i64 expansions with a register destination (#946) ----
        // Reachable (`op_cost` → `Cycles(straightline_expansion(..))`), so these
        // get the SAME precise `rd == SP` test as their i32 counterparts above
        // rather than the wildcard's unconditional `false`. `I64Const`/`I64Ldr`
        // are the #936 ops: pricing them made them reachable here, where they
        // silently inherited the wildcard.
        I64SetCond { rd, .. } | I64SetCondZ { rd, .. } | I64Clz { rd, .. } | I64Ctz { rd, .. } => {
            *rd == Reg::SP
        }
        I64Const { rdlo, rdhi, .. }
        | I64Ldr { rdlo, rdhi, .. }
        | I64Extend8S { rdlo, rdhi, .. }
        | I64Extend16S { rdlo, rdhi, .. }
        | I64Extend32S { rdlo, rdhi, .. } => *rdlo == Reg::SP || *rdhi == Reg::SP,
        I64Mul { rd_lo, rd_hi, .. }
        | I64Shl { rd_lo, rd_hi, .. }
        | I64ShrU { rd_lo, rd_hi, .. }
        | I64ShrS { rd_lo, rd_hi, .. } => *rd_lo == Reg::SP || *rd_hi == Reg::SP,

        // ---- Moves SP outright ----
        Push { .. } | Pop { .. } => true,

        // ---- Expansions that transiently PUSH/POP, net-zero — EARNED `false` ----
        // Each of these expands (arm_encoder.rs) to a fixed-register core
        // wrapped in a `PUSH`/`POP` pair: `I64Popcnt`'s `0xB438`/`0xBC38`, and
        // `I64Rotl`/`I64Rotr`/`I64Div*`/`I64Rem*` via
        // `emit_i64_fixed_abi_entry`/`_exit` (`PUSH {R0-R3}` + `STR src,[SP,#-4]!`
        // marshalling, then a matching pop/`ADD SP,#4` for all four words).
        //
        // TWO facts make `false` sound, both checked rather than assumed:
        //  1. NET-ZERO: SP is restored exactly before the next op, so no
        //     tracked offset needs re-basing (verified by reading each arm:
        //     entry −16−12+12 = −16, exit +16).
        //  2. NO ALIASING: the transient writes land strictly BELOW the
        //     incoming SP, and `read_slot`/`write_slot_word`/`shift_slots`
        //     refuse to track ANY slot at a negative offset (#946), so nothing
        //     the walk believes can live in the region these ops scribble on.
        //
        // Fact 2 used to be an unenforced premise — the walk took `addr.offset`
        // raw and signed. It is now an invariant of `WalkState`, which is why
        // this arm answers `false` (keeping the bound) instead of declining.
        // Weaken those three guards and this answer stops being earned.
        I64Popcnt { .. }
        | I64Rotl { .. }
        | I64Rotr { .. }
        | I64DivS { .. }
        | I64DivU { .. }
        | I64RemS { .. }
        | I64RemU { .. } => false,

        // ---- Reachable and provably NOT an SP definition ----
        // Each of these is PRICED, so it really does reach here, and `true`
        // would be a live regression: the proven counter lives in an SP-relative
        // slot written by `Str`, the exit predicate is `Cmp`, and the region
        // closers/exits are `BOffset`/`BCondOffset` — declining any of them
        // would decline EVERY proven loop.
        //
        //  - `Cmp`/`Cmn` write flags only, no register.
        //  - `Str`/`Strb`/`Strh`/`I64Str`: `rd` (`rdlo`/`rdhi`) is the stored
        //    VALUE, a SOURCE. `MemAddr` has base/offset/offset_reg and NO
        //    writeback field, so the base register is never updated either.
        //  - `Label`/`Nop` have no register effect (`op_cost` prices both 0).
        //  - `Udf` traps.
        //  - `Bx`/`Bl`/`BOffset`/`BCondOffset` write PC (and `Bl` also LR); an
        //    AAPCS callee restores SP before returning. NOTE: `Bx` MUST stay
        //    `false` — `resolve_toplevel_inits` matches its `may_move_sp` guard
        //    arm BEFORE its `ArmOp::Bx` arm, so a `true` here would silently
        //    shadow the return handling (no unreachable-pattern warning).
        Cmp { .. }
        | Cmn { .. }
        | Str { .. }
        | Strb { .. }
        | Strh { .. }
        | I64Str { .. }
        | Label { .. }
        | Nop
        | Udf { .. }
        | Bx { .. }
        | Bl { .. }
        | BOffset { .. }
        | BCondOffset { .. } => false,

        // ---- Not reachable here — answered `true` (give up), not `false` ----
        // `op_cost` classifies every variant below `Unmodeled` (VFP scalar, MVE
        // vector, the i64 pseudo binops/compares/extends, and the off-path
        // pseudo-ops `encode_thumb` REFUSES with a typed `Err`) or, for the
        // indirect calls and residual label branches, `scan_for_decline`
        // declines them outright. `Call` is the one exception to that chain —
        // `classify_call` calls it `Direct` and skips the `op_cost` check — but
        // `encode_thumb` refuses it too, so it is equally unreachable. Per the
        // REACHABILITY note on this function, none can appear in a stream that
        // reaches here. They answer `true` rather than `false` deliberately:
        //
        //  1. SOUNDNESS: `true` is the give-up direction at both call sites, so
        //     an unaudited op can only cost a bound, never fabricate one.
        //  2. FUTURE-PROOFING: #936 priced `I64Const`/`I64Ldr`/`I64Str` and they
        //     instantly became reachable here, inheriting the wildcard's
        //     unaudited `false` with nobody revisiting this function. With
        //     `true` as the default, pricing an op produces a LOUD decline until
        //     its SP behaviour is consciously audited and moved to a group above.
        //  3. TRIPWIRE POTENCY: a re-added `_ => false` flips all 142 of these
        //     answers, so the #946 behavioural pins can actually fail. A bucket
        //     of `false`s would make the wildcard behaviourally identical and
        //     the tripwire vacuous.
        MemorySize { .. }
        | MemoryGrow { .. }
        | B { .. }
        | Bhs { .. }
        | Blo { .. }
        | Bcc { .. }
        | Blx { .. }
        | Select { .. }
        | LocalGet { .. }
        | LocalSet { .. }
        | LocalTee { .. }
        | GlobalGet { .. }
        | GlobalSet { .. }
        | BrTable { .. }
        | Call { .. }
        | CallIndirect { .. }
        | I64Add { .. }
        | I64Sub { .. }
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
        | I64GeU { .. }
        | I64ExtendI32S { .. }
        | I64ExtendI32U { .. }
        | I32WrapI64 { .. }
        | F32Add { .. }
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
        | MveSqrtF32 { .. } => true,
    }
}

// ---------------------------------------------------------------------------
// Function-level walk (init resolution for top-level regions)
// ---------------------------------------------------------------------------

/// Walk the function from index 0, tracking const stores into the SP frame and
/// linear register values, to resolve what each TOP-LEVEL region needs from its
/// entry state: a slot counter's const init, or (#1846) a register counter's
/// const `end - counter` distance. Regions are skipped opaquely (their effects
/// killed). SP motion outside regions (prologue push/sub) re-bases the tracked
/// offsets. Returns false when an entry fact cannot be proven const.
///
/// (#1846) Code outside regions may now FORK: the branch discipline admits
/// forward branches there. The walk is a forward dataflow over that acyclic
/// control flow, in index order (every admitted branch goes forward, so each
/// instruction is visited after all of its predecessors):
///
/// - a taken-branch state is parked at its target and JOINED there with the
///   fall-through state by [`WalkState::merge`] — a fact survives only if every
///   incoming path agrees on it;
/// - an unconditional branch and a return (`pop {…, pc}` / `bx lr`) END the
///   fall-through path: the instructions after them are reached only through a
///   parked state, never with the pre-return state;
/// - a region head that no path reaches cannot have its entry resolved →
///   false.
///
/// One atom counter serves every path, so an unknown defined on one arm can
/// never be mistaken for an unknown defined on another.
fn resolve_toplevel_inits(
    regions: &mut [Region],
    instrs: &[ArmInstruction],
    positions: &[i64],
    idx_at: &BTreeMap<i64, usize>,
    single: &[bool],
) -> bool {
    let mut next_atom = FIRST_FREE_ATOM;
    // `None` = not reachable by fall-through from the previous instruction.
    let mut cur: Option<WalkState> = Some(WalkState::fresh());
    // States parked at forward-branch targets, by target instruction index.
    let mut parked: BTreeMap<usize, Vec<WalkState>> = BTreeMap::new();
    let mut events: Vec<(i64, Sym)> = Vec::new();
    let mut i = 0usize;
    while i < instrs.len() {
        // Join every path that arrives here by a forward branch.
        if let Some(incoming) = parked.remove(&i) {
            for inc in incoming {
                cur = Some(match cur.take() {
                    None => inc,
                    Some(c) => match c.merge(&inc) {
                        Some(m) => m,
                        None => return false, // paths disagree on SP depth
                    },
                });
            }
            if let Some(st) = cur.as_mut() {
                st.name_unknowns(&mut next_atom);
            }
        }

        // Top-level region head?
        if let Some(k) =
            (0..regions.len()).find(|&k| !regions[k].has_parent && regions[k].head == i)
        {
            let Some(st) = cur.as_mut() else {
                // (#1828) No walked path reaches this loop. The walk follows
                // every path except a branch whose direction `const_cond`
                // decided, so the loop and everything nested in it never run:
                // trip 0 (each instruction is still priced once).
                let (h, c) = (regions[k].head, regions[k].closer);
                for r in regions.iter_mut() {
                    if h <= r.head && r.closer <= c {
                        r.unreached = true;
                    }
                }
                i = c + 1;
                continue;
            };
            if !resolve_region_entry(st, &mut regions[k]) {
                return false;
            }
            // Skip the region opaquely.
            st.kill_all_regs();
            st.name_unknowns(&mut next_atom);
            st.flags = None;
            for instr in &instrs[regions[k].head..=regions[k].closer] {
                match &instr.op {
                    ArmOp::Str { addr, .. } if addr.base == Reg::SP => {
                        st.taint_range(addr.offset as i64, 4);
                    }
                    ArmOp::Strb { addr, .. } if addr.base == Reg::SP => {
                        st.taint_range(addr.offset as i64, 1);
                    }
                    ArmOp::Strh { addr, .. } if addr.base == Reg::SP => {
                        st.taint_range(addr.offset as i64, 2);
                    }
                    _ => {}
                }
            }
            if let Some((r, v)) = dec_exit(&regions[k]) {
                st.regs[r] = v;
            }
            i = regions[k].closer + 1;
            continue;
        }

        // Not reachable on any path walked so far (code after a return or an
        // unconditional branch, before the next branch target): nothing to do.
        let Some(st) = cur.as_mut() else {
            i += 1;
            continue;
        };

        let instr = &instrs[i];
        match &instr.op {
            // SP motion outside regions: re-base tracked slot offsets. After
            // `sub sp,#k` an address SP_old+off is SP_new+(off+k).
            ArmOp::Push { regs } => shift_slots(st, 4 * regs.len() as i64),
            ArmOp::Pop { regs } => {
                if regs.contains(&Reg::PC) {
                    // (#1846) `pop {…, pc}` is a RETURN: the path ends here.
                    cur = None;
                    i += 1;
                    continue;
                }
                shift_slots(st, -4 * (regs.len() as i64));
                // The popped registers hold whatever the stack held.
                for r in regs {
                    st.set_reg(*r, Sym::Top);
                }
            }
            ArmOp::Sub { rd, rn, op2 } | ArmOp::Subs { rd, rn, op2 }
                if *rd == Reg::SP && *rn == Reg::SP =>
            {
                match op2 {
                    Operand2::Imm(k) => shift_slots(st, *k as i64),
                    _ => return false, // dynamic SP adjust — give up
                }
            }
            ArmOp::Add { rd, rn, op2 } | ArmOp::Adds { rd, rn, op2 }
                if *rd == Reg::SP && *rn == Reg::SP =>
            {
                match op2 {
                    Operand2::Imm(k) => shift_slots(st, -(*k as i64)),
                    _ => return false,
                }
            }
            // NOTE: this guard arm is matched BEFORE the `ArmOp::Bx` arm below,
            // so `may_move_sp(Bx) == false` is load-bearing — a `true` there
            // would shadow the return handling with no compiler warning (#946).
            op if may_move_sp(op) => return false, // any other SP motion — give up
            // (#1828) `udf` traps and never falls through: the path ends here,
            // like a return. (Joining its killed state into the next
            // instruction would only lose facts the other paths agree on —
            // the software bounds guard's `bcc ok; udf; ok:` shape.)
            ArmOp::Udf { .. } => {
                cur = None;
                i += 1;
                continue;
            }
            ArmOp::Bx { rm } => {
                // `bx lr` is a RETURN: the path ends here. Any other register
                // is an indirect jump whose target this walk cannot follow.
                if *rm != Reg::LR {
                    return false;
                }
                cur = None;
                i += 1;
                continue;
            }
            // (#1846) Forward branches outside regions (admitted by the global
            // discipline, which also proved the target is an instruction start
            // outside every region body): park the taken-path state at the
            // target. Region closers/exits are inside regions (skipped above).
            ArmOp::BCondOffset { offset, .. } | ArmOp::BOffset { offset } => {
                let tgt = positions[i] + 4 + (*offset as i64) * 2;
                let Some(&t) = idx_at.get(&tgt) else {
                    return false;
                };
                if t <= i {
                    return false; // not forward — the discipline excludes this
                }
                // (#1828) A conditional branch over two constants goes the same
                // way on every execution: follow only that direction.
                let decided = match &instr.op {
                    ArmOp::BCondOffset { cond, .. } => const_cond(*cond, &st.flags),
                    _ => Some(true),
                };
                if decided == Some(false) {
                    i += 1; // never taken: fall through only
                    if let Some(st) = cur.as_mut() {
                        st.name_unknowns(&mut next_atom);
                    }
                    continue;
                }
                if decided == Some(true) {
                    // Always taken (or unconditional): no fall-through.
                    if let Some(taken) = cur.take() {
                        parked.entry(t).or_default().push(taken);
                    }
                    i += 1;
                    continue;
                }
                parked.entry(t).or_default().push(st.clone());
            }
            op => {
                sym_step(op, st, &mut events);
                if !single[i] {
                    st.forget_lin();
                }
            }
        }
        if let Some(st) = cur.as_mut() {
            st.name_unknowns(&mut next_atom);
        }
        i += 1;
    }
    true
}

/// Re-base every tracked slot offset by `delta` (SP moved down by `delta`).
fn shift_slots(st: &mut WalkState, delta: i64) {
    if delta == 0 {
        return;
    }
    st.sp_depth += delta;
    st.written = st
        .written
        .iter()
        .map(|(&off, &v)| (off + delta, v))
        .collect();
    st.tainted = st.tainted.iter().map(|&off| off + delta).collect();
    // (#946) A re-base can push a tracked offset BELOW the new SP — an epilogue
    // `pop {r4-r7}` shifts by −16. Those words are scratch from here on, so
    // drop the remembered value and taint the slot rather than keep believing
    // it. This is what makes `read_slot`'s "nothing below SP is ever tracked"
    // invariant hold for the WHOLE walk, not just at the moment of the store —
    // and it is the invariant `may_move_sp` relies on to answer `false` for the
    // priced PUSH/POP-wrapping expansions. Conservative in one direction only.
    let below: Vec<i64> = st.written.keys().copied().filter(|&o| o < 0).collect();
    for off in below {
        st.written.remove(&off);
        st.tainted.insert(off);
    }
    // Symbolic Slot{off} identities in registers refer to pre-shift offsets —
    // drop them (registers holding loaded values stay valid as Const/Top, but a
    // Slot identity is offset-relative).
    for r in st.regs.iter_mut() {
        if matches!(r, Sym::Slot { .. } | Sym::Bool(_)) {
            *r = Sym::Top;
        }
    }
    st.flags = None;
}

// ---------------------------------------------------------------------------
// Trip-count arithmetic
// ---------------------------------------------------------------------------

/// Smallest `n ≥ 0` such that `(init + n·step + p.add) p.rel p.rhs` holds —
/// i.e. the head evaluation index at which the exit predicate first fires —
/// with STATIC no-overflow checks over the whole counter walk in the
/// predicate's signedness domain. Returns `(n, requires_hint)`; equality exits
/// set `requires_hint` (consumed only under a verified `--wcet-hints` entry).
/// (#778 phase 5) Trip count for an exit predicate that may carry a
/// DATA-DEPENDENT masked bound. For a normal const bound (`masked_ceiling ==
/// None`) this is exactly [`exit_index`]. For a masked bound `x & K ∈ [0, K]`
/// the real per-iteration bound is somewhere in `[0, K]` for ANY runtime input,
/// so the sound trip is the MAXIMUM over the whole bound domain:
///
/// - A single endpoint is UNSOUND. For a count-UP loop (`i < bound`) the worst
///   case is the LARGEST bound (`K`); for a count-DOWN loop (`i > bound`) the
///   worst case is the SMALLEST bound (`0`). Seeding only `rhs = K` would emit a
///   bound BELOW a real count-down execution — the fatal class.
/// - We evaluate `exit_index` at BOTH endpoints (`rhs = K` and `rhs = 0`),
///   require BOTH to terminate (else the loop is not guaranteed-terminating for
///   every masked value), and take the MAX trip. Because the trip is monotone in
///   the bound for a threshold relation, the max over the two endpoints bounds
///   the max over the whole `[0, K]` interval (and per-iteration-varying bounds,
///   each `m_j ≤ K`, are covered too: a count-up exits by `counter = K`, a
///   count-down's worst case is the `rhs = 0` endpoint).
/// - For an Eq/Ne exit, an interior bound value can be MISSED by a step that does
///   not divide the distance (the divisibility-divergence trap), so endpoint
///   reasoning holds only when EVERY value in `[0, K]` is reachable — i.e.
///   `|step| == 1`. A larger step with an Eq/Ne masked bound is declined.
///
/// The masked trip is ALWAYS hint-gated (the returned bool is forced true): a
/// bound resting on a data-dependent ceiling is opt-in, mirroring the
/// equality-exit gate. `None` propagates (unproven) whenever either endpoint
/// fails to terminate or wraps.
fn masked_exit_index(init: i32, step: i64, p: &Pred) -> Option<(u64, bool)> {
    let Some(ceiling) = p.masked_ceiling else {
        return exit_index(init, step, p);
    };
    debug_assert!(ceiling >= 0);
    // Eq/Ne masked bound: only |step| == 1 keeps every interior value reachable.
    if matches!(p.rel, Rel::Eq | Rel::Ne) && step.abs() != 1 {
        return None;
    }
    let at = |rhs: i32| -> Option<u64> {
        let pr = Pred {
            rhs,
            masked_ceiling: None,
            ..*p
        };
        exit_index(init, step, &pr).map(|(k, _)| k)
    };
    let (hi, lo) = (at(ceiling)?, at(0)?);
    // Force hint-gated: a data-dependent ceiling is only ever consumed under a
    // verified --wcet-hints entry.
    Some((hi.max(lo), true))
}

/// `None` = exit not statically guaranteed (or a possible wrap) → unproven.
pub(crate) fn exit_index(init: i32, step: i64, p: &Pred) -> Option<(u64, bool)> {
    let s = step;
    debug_assert!(s != 0);
    let signed = matches!(
        p.rel,
        Rel::LtS | Rel::LeS | Rel::GtS | Rel::GeS | Rel::Eq | Rel::Ne
    );
    // Counter values in the comparison domain.
    let (v0, lo, hi): (i128, i128, i128) = if signed {
        (init as i128, i32::MIN as i128, i32::MAX as i128)
    } else {
        (init as u32 as i128, 0, u32::MAX as i128)
    };
    let (rhs, add) = if signed {
        (p.rhs as i128, p.add as i128)
    } else {
        (p.rhs as u32 as i128, p.add as i128)
    };
    let s = s as i128;

    // Exit threshold as "counter value C where (C + add) rel rhs first holds
    // along the walk direction", normalized to v ≥ T (for s > 0) or v ≤ T
    // (for s < 0); equality handled separately.
    let k: i128 = match p.rel {
        Rel::Eq | Rel::Ne => {
            let target = rhs - add;
            if p.rel == Rel::Ne {
                // Exit when v ≠ target: fires at n=0 unless v0 == target, in
                // which case n=1 (one step moves off the target; no-wrap is
                // checked below).
                let n = if v0 == target { 1 } else { 0 };
                return finish(n, v0, s, add, lo, hi, false);
            }
            // Exit when v == target: reachable iff the walk lands exactly on it.
            let d = target - v0;
            if d % s != 0 || d / s < 0 {
                return None; // steps over or walks away — may never terminate
            }
            return finish(d / s, v0, s, add, lo, hi, true);
        }
        Rel::GeS | Rel::HsU => rhs - add,     // exit when v ≥ T
        Rel::GtS | Rel::HiU => rhs - add + 1, // exit when v > T-  ⇔ v ≥ T+1
        Rel::LeS | Rel::LsU => rhs - add,     // exit when v ≤ T
        Rel::LtS | Rel::LoU => rhs - add - 1, // exit when v < T  ⇔ v ≤ T-1
    };
    let upward_exit = matches!(p.rel, Rel::GeS | Rel::GtS | Rel::HsU | Rel::HiU);
    if upward_exit {
        if v0 >= k {
            return finish(0, v0, s, add, lo, hi, false);
        }
        if s <= 0 {
            return None; // walking away from the exit threshold
        }
        let n = ceil_div_pos(k - v0, s);
        finish(n, v0, s, add, lo, hi, false)
    } else {
        if v0 <= k {
            return finish(0, v0, s, add, lo, hi, false);
        }
        if s >= 0 {
            return None;
        }
        let n = ceil_div_pos(v0 - k, -s);
        finish(n, v0, s, add, lo, hi, false)
    }
}

/// `ceil(num / den)` for `num ≥ 0`, `den > 0` (i128 `div_ceil` is unstable).
fn ceil_div_pos(num: i128, den: i128) -> i128 {
    debug_assert!(num >= 0 && den > 0);
    (num + den - 1) / den
}

/// Final static checks for exit index `n`: every counter value touched on the
/// walk (`v0 .. v0+n·s`, monotone) and every compared value (`+add`) must stay
/// exactly representable in the comparison domain — otherwise the hardware
/// would wrap and the affine model would diverge from the machine.
fn finish(
    n: i128,
    v0: i128,
    s: i128,
    add: i128,
    lo: i128,
    hi: i128,
    requires_hint: bool,
) -> Option<(u64, bool)> {
    if n < 0 {
        return None;
    }
    let vn = v0.checked_add(n.checked_mul(s)?)?;
    for v in [v0, vn, v0 + add, vn + add] {
        if v < lo || v > hi {
            return None;
        }
    }
    Some((u64::try_from(n).ok()?, requires_hint))
}

#[cfg(test)]
mod tests {
    use super::*;

    // -----------------------------------------------------------------------
    // #1846 — forward control flow outside regions (the path merge) and the
    // register-counter (`memory.fill`) proof, on synthetic streams.
    // -----------------------------------------------------------------------

    /// One line of a tiny test assembler: branch offsets are resolved against
    /// the REAL encoder's sizes, the same way the shipped pipeline lays them out.
    enum Asm {
        Op(ArmOp),
        Label(&'static str),
        B(&'static str),
        Bc(Condition, &'static str),
    }

    fn assemble(items: Vec<Asm>) -> Vec<ArmInstruction> {
        let encoder = crate::arm_encoder::ArmEncoder::new_thumb2();
        let build = |offsets: &[i32]| -> Vec<ArmOp> {
            items
                .iter()
                .zip(offsets)
                .map(|(it, &offset)| match it {
                    Asm::Op(op) => op.clone(),
                    Asm::Label(name) => ArmOp::Label {
                        name: (*name).to_string(),
                    },
                    Asm::B(_) => ArmOp::BOffset { offset },
                    Asm::Bc(cond, _) => ArmOp::BCondOffset {
                        cond: *cond,
                        offset,
                    },
                })
                .collect()
        };
        let mut offsets = vec![0i32; items.len()];
        // Sizes depend on offsets only through the branch width; iterate to a
        // fixed point (every test here settles on the first pass).
        for _ in 0..4 {
            let ops = build(&offsets);
            let mut pos = Vec::with_capacity(ops.len());
            let mut at = 0i64;
            for op in &ops {
                pos.push(at);
                at += encoder.encode(op).expect("test op must encode").len() as i64;
            }
            let label_pos = |name: &str| -> i64 {
                items
                    .iter()
                    .zip(&pos)
                    .find_map(|(it, &p)| match it {
                        Asm::Label(n) if *n == name => Some(p),
                        _ => None,
                    })
                    .unwrap_or_else(|| panic!("no label {name}"))
            };
            let next: Vec<i32> = items
                .iter()
                .zip(&pos)
                .map(|(it, &p)| match it {
                    Asm::B(l) | Asm::Bc(_, l) => ((label_pos(l) - p - 4) / 2) as i32,
                    _ => 0,
                })
                .collect();
            if next == offsets {
                break;
            }
            offsets = next;
        }
        build(&offsets)
            .into_iter()
            .map(|op| ArmInstruction {
                op,
                source_line: None,
            })
            .collect()
    }

    fn mov(rd: Reg, rm: Reg) -> Asm {
        Asm::Op(ArmOp::Mov {
            rd,
            op2: Operand2::Reg(rm),
        })
    }
    fn movw(rd: Reg, imm16: u16) -> Asm {
        Asm::Op(ArmOp::Movw { rd, imm16 })
    }
    fn add_rr(rd: Reg, rn: Reg, rm: Reg) -> Asm {
        Asm::Op(ArmOp::Add {
            rd,
            rn,
            op2: Operand2::Reg(rm),
        })
    }
    fn add_ri(rd: Reg, rn: Reg, imm: i32) -> Asm {
        Asm::Op(ArmOp::Add {
            rd,
            rn,
            op2: Operand2::Imm(imm),
        })
    }
    fn cmp_rr(rn: Reg, rm: Reg) -> Asm {
        Asm::Op(ArmOp::Cmp {
            rn,
            op2: Operand2::Reg(rm),
        })
    }
    fn cmp_ri(rn: Reg, imm: i32) -> Asm {
        Asm::Op(ArmOp::Cmp {
            rn,
            op2: Operand2::Imm(imm),
        })
    }
    fn strb(rd: Reg, base: Reg) -> Asm {
        Asm::Op(ArmOp::Strb {
            rd,
            addr: synth_synthesis::MemAddr::imm(base, 0),
        })
    }
    fn str_sp(rd: Reg, off: i32) -> Asm {
        Asm::Op(ArmOp::Str {
            rd,
            addr: synth_synthesis::MemAddr::imm(Reg::SP, off),
        })
    }
    fn ldr_sp(rd: Reg, off: i32) -> Asm {
        Asm::Op(ArmOp::Ldr {
            rd,
            addr: synth_synthesis::MemAddr::imm(Reg::SP, off),
        })
    }
    fn ret() -> Asm {
        Asm::Op(ArmOp::Bx { rm: Reg::LR })
    }

    /// synth's own `memory.fill` lowering, `len` bytes from the unknown wasm
    /// address in R2: `end = R11 + (R2 + len)`, `ptr = R11 + R2`, then the byte
    /// loop stepping `ptr` by `step` until the unsigned `ptr >= end`.
    fn fill_setup(len: u16) -> Vec<Asm> {
        vec![
            movw(Reg::R4, len),
            mov(Reg::R5, Reg::R2),
            mov(Reg::R7, Reg::R4),
            add_rr(Reg::R12, Reg::R5, Reg::R7),
            add_rr(Reg::R12, Reg::R11, Reg::R12),
            add_rr(Reg::R5, Reg::R11, Reg::R5),
        ]
    }
    fn fill_loop(step: i32, tag: (&'static str, &'static str)) -> Vec<Asm> {
        vec![
            Asm::Label(tag.0),
            cmp_rr(Reg::R5, Reg::R12),
            Asm::Bc(Condition::HS, tag.1),
            strb(Reg::R6, Reg::R5),
            add_ri(Reg::R5, Reg::R5, step),
            Asm::B(tag.0),
            Asm::Label(tag.1),
        ]
    }
    fn fill(len: u16, step: i32) -> Vec<ArmInstruction> {
        let mut v = fill_setup(len);
        v.extend(fill_loop(step, ("loop", "done")));
        v.push(ret());
        assemble(v)
    }

    fn hints(bounds: &[u64]) -> WcetFunctionHints {
        WcetFunctionHints {
            loop_bounds: bounds.iter().map(|&b| Some(b)).collect(),
            ..Default::default()
        }
    }

    /// `(trip, source)` of every loop when the function is fully proven.
    fn proven(a: &LoopAnalysis) -> Option<Vec<(u64, WcetLoopBoundSource)>> {
        match a {
            LoopAnalysis::Proven { loops, .. } => {
                Some(loops.iter().map(|l| (l.trip_count, l.source)).collect())
            }
            _ => None,
        }
    }
    fn rejections(a: &LoopAnalysis) -> Vec<(usize, u64, WcetHintReject)> {
        let r = match a {
            LoopAnalysis::NoLoops { hint_rejections }
            | LoopAnalysis::Proven {
                hint_rejections, ..
            }
            | LoopAnalysis::Unproven { hint_rejections } => hint_rejections,
        };
        r.iter()
            .map(|x| (x.loop_index, x.hint, x.reason.clone()))
            .collect()
    }

    #[test]
    fn fill_1846_byte_loop_is_bounded_by_its_const_length() {
        for len in [40u16, 64, 1, 0] {
            let a = analyze_loops(&fill(len, 1), None);
            assert_eq!(
                proven(&a),
                Some(vec![(len as u64, WcetLoopBoundSource::Static)]),
                "fill of {len} bytes must be statically bounded at {len} trips"
            );
        }
    }

    #[test]
    fn fill_1846_multiplier_is_trip_plus_one_on_the_head_and_one_outside() {
        let instrs = fill(40, 1);
        let LoopAnalysis::Proven { multipliers, .. } = analyze_loops(&instrs, None) else {
            panic!("fill must be proven");
        };
        for (i, instr) in instrs.iter().enumerate() {
            // The head label shares the loop's first byte: region = 6..=11.
            let in_region = (6..=11).contains(&i);
            let want = if in_region { 41 } else { 1 };
            assert_eq!(multipliers[i], want, "instr {i} {:?}", instr.op);
        }
    }

    #[test]
    fn fill_1846_step_must_divide_the_distance_exactly() {
        // 40 / 2, 40 / 8, 40 / 40: exact — bounded at the quotient.
        for (step, trip) in [(2, 20u64), (8, 5), (40, 1)] {
            assert_eq!(
                proven(&analyze_loops(&fill(40, step), None)),
                Some(vec![(trip, WcetLoopBoundSource::Static)]),
                "step {step}"
            );
        }
        // A step with a remainder can jump OVER `end` and wrap: refused, and a
        // hint for it is unverifiable — never rounded up into a bound.
        for step in [3, 7, 16, 41, 64] {
            let a = analyze_loops(&fill(40, step), Some(&hints(&[1 << 20])));
            assert!(proven(&a).is_none(), "step {step} must NOT be bounded");
            assert_eq!(
                rejections(&a),
                vec![(0, 1 << 20, WcetHintReject::HintUnverifiableInduction)],
                "step {step}"
            );
        }
        assert_eq!(reg_trip(40, 3), None);
        assert_eq!(reg_trip(40, 0), None);
        assert_eq!(reg_trip(0, 7), Some(0));
        assert_eq!(reg_trip(u32::MAX, 1), Some(u32::MAX as u64));
    }

    #[test]
    fn fill_1846_hint_is_cross_checked_against_the_derived_trip() {
        for (len, ok, low) in [(40u16, 40u64, 39u64), (64, 64, 63)] {
            let a = analyze_loops(&fill(len, 1), Some(&hints(&[ok])));
            assert_eq!(
                proven(&a),
                Some(vec![(len as u64, WcetLoopBoundSource::Static)])
            );
            assert!(rejections(&a).is_empty(), "hint {ok} == derived: accepted");
            let a = analyze_loops(&fill(len, 1), Some(&hints(&[1 << 20])));
            assert!(rejections(&a).is_empty(), "a loose hint is accepted");
            assert_eq!(
                proven(&a),
                Some(vec![(len as u64, WcetLoopBoundSource::Static)]),
                "the emitted trip is the DERIVED one, never the hint"
            );
            let a = analyze_loops(&fill(len, 1), Some(&hints(&[low])));
            assert_eq!(
                rejections(&a),
                vec![(0, low, WcetHintReject::HintBelowDerivedTrip)],
                "hint {low} < derived {len}"
            );
        }
    }

    /// The fill proof must fail when anything it rests on is not there.
    #[test]
    fn fill_1846_negative_shapes_stay_declined() {
        let declined = |name: &str, items: Vec<Asm>| {
            let a = analyze_loops(&assemble(items), None);
            assert!(proven(&a).is_none(), "{name}: must NOT be bounded");
        };
        let with_loop = |setup: Vec<Asm>, body: Vec<Asm>| {
            let mut v = setup;
            v.push(Asm::Label("loop"));
            v.extend(body);
            v.push(Asm::B("loop"));
            v.push(Asm::Label("done"));
            v.push(ret());
            v
        };
        let head = || vec![cmp_rr(Reg::R5, Reg::R12), Asm::Bc(Condition::HS, "done")];

        // `end` is not `ptr + const`: the length is an unknown register.
        let mut setup = fill_setup(40);
        setup[0] = mov(Reg::R4, Reg::R1);
        let mut body = head();
        body.extend([strb(Reg::R6, Reg::R5), add_ri(Reg::R5, Reg::R5, 1)]);
        declined("unknown length", with_loop(setup, body));

        // `end` moves inside the body.
        let mut body = head();
        body.extend([add_ri(Reg::R12, Reg::R12, 1), add_ri(Reg::R5, Reg::R5, 1)]);
        declined("end written in the body", with_loop(fill_setup(40), body));

        // The pointer is reloaded from memory inside the body.
        let mut body = head();
        body.extend([
            Asm::Op(ArmOp::Ldr {
                rd: Reg::R5,
                addr: synth_synthesis::MemAddr::imm(Reg::R6, 0),
            }),
            add_ri(Reg::R5, Reg::R5, 1),
        ]);
        declined("pointer reloaded", with_loop(fill_setup(40), body));

        // The pointer counts DOWN.
        let mut body = head();
        body.push(Asm::Op(ArmOp::Sub {
            rd: Reg::R5,
            rn: Reg::R5,
            op2: Operand2::Imm(1),
        }));
        declined("negative step", with_loop(fill_setup(40), body));

        // A call in the body may change every register.
        let mut body = head();
        body.extend([
            add_ri(Reg::R5, Reg::R5, 1),
            Asm::Op(ArmOp::Bl {
                label: "func_9".to_string(),
            }),
        ]);
        declined("call in the body", with_loop(fill_setup(40), body));

        // Exit relations other than the unsigned `>=` are not this proof.
        for cond in [Condition::HI, Condition::GE, Condition::EQ, Condition::LS] {
            let body = vec![
                cmp_rr(Reg::R5, Reg::R12),
                Asm::Bc(cond, "done"),
                add_ri(Reg::R5, Reg::R5, 1),
            ];
            declined("exit relation", with_loop(fill_setup(40), body));
        }

        // The compare is swapped: `end >= ptr` leaves at once or never.
        let body = vec![
            cmp_rr(Reg::R12, Reg::R5),
            Asm::Bc(Condition::HS, "done"),
            add_ri(Reg::R5, Reg::R5, 1),
        ];
        declined("swapped compare", with_loop(fill_setup(40), body));
    }

    /// An encoder EXPANSION in the body drops every register fact, because it
    /// may write a scratch register it does not name.
    #[test]
    fn fill_1846_expansion_in_the_body_declines() {
        let encoder = crate::arm_encoder::ArmEncoder::new_thumb2();
        let expansion = ArmOp::SetCond {
            rd: Reg::R1,
            cond: Condition::NE,
        };
        assert!(
            !is_single_machine_insn(&encoder.encode(&expansion).unwrap()),
            "SetCond must be a multi-instruction expansion for this test to bite"
        );
        let mut v = fill_setup(40);
        v.extend([
            Asm::Label("loop"),
            cmp_rr(Reg::R5, Reg::R12),
            Asm::Bc(Condition::HS, "done"),
            Asm::Op(expansion),
            add_ri(Reg::R5, Reg::R5, 1),
            Asm::B("loop"),
            Asm::Label("done"),
            ret(),
        ]);
        assert!(proven(&analyze_loops(&assemble(v), None)).is_none());
        // Every op of the real fill body is one machine instruction.
        for instr in fill(40, 1) {
            if !matches!(instr.op, ArmOp::BCondOffset { .. }) {
                assert!(
                    is_single_machine_insn(&encoder.encode(&instr.op).unwrap()),
                    "{:?}",
                    instr.op
                );
            }
        }
        assert!(is_single_machine_insn(&[]));
        assert!(is_single_machine_insn(&[0x00, 0xBF]));
        assert!(is_single_machine_insn(&[0x00, 0xF0, 0x00, 0xF8]));
        assert!(!is_single_machine_insn(&[0x00, 0xBF, 0x00, 0xBF]));
        assert!(!is_single_machine_insn(&[0; 6]));
    }

    /// A constant held in R12 does not survive an encoder expansion: R12 is
    /// the encoder's unnamed scratch. Here `ldrb r6, [r11, r0, #4]` expands to
    /// `add r12, r0, #4; ldrb r6, [r11, r12]`, so the `len` that `movw r12, #40`
    /// put there is gone before `end` is computed from it.
    #[test]
    fn fill_1846_r12_constant_does_not_survive_an_expansion() {
        let build = |clobber: bool| {
            let mut v = vec![movw(Reg::R12, 40)];
            if clobber {
                v.push(Asm::Op(ArmOp::Ldrb {
                    rd: Reg::R6,
                    addr: synth_synthesis::MemAddr::reg_imm(Reg::R11, Reg::R0, 4),
                }));
            }
            v.extend([
                mov(Reg::R5, Reg::R2),
                add_rr(Reg::R12, Reg::R5, Reg::R12),
                add_rr(Reg::R12, Reg::R11, Reg::R12),
                add_rr(Reg::R5, Reg::R11, Reg::R5),
            ]);
            v.extend(fill_loop(1, ("loop", "done")));
            v.push(ret());
            assemble(v)
        };
        assert_eq!(
            proven(&analyze_loops(&build(false), None)),
            Some(vec![(40, WcetLoopBoundSource::Static)]),
            "control: no expansion between `movw r12` and its use"
        );
        let clobbered = build(true);
        let encoder = crate::arm_encoder::ArmEncoder::new_thumb2();
        assert!(
            !is_single_machine_insn(&encoder.encode(&clobbered[1].op).unwrap()),
            "the ldrb must be an R12-writing expansion for this test to bite"
        );
        assert!(
            proven(&analyze_loops(&clobbered, None)).is_none(),
            "a len read from R12 after an expansion must not seed a fill"
        );
    }

    /// SP never carries a linear form: the walk re-bases slots on SP motion but
    /// does not update a value held for SP. `ptr = sp` is taken BEFORE a
    /// `pop {r4, r6}` (SP rises by 8) and `end = sp + 40` AFTER it, so the real
    /// distance is 48; a stale SP atom would claim 40.
    #[test]
    fn fill_1846_sp_derived_values_are_not_tracked() {
        let v = vec![
            Asm::Op(ArmOp::Push {
                regs: vec![Reg::R4, Reg::R6],
            }),
            mov(Reg::R5, Reg::SP),
            Asm::Op(ArmOp::Pop {
                regs: vec![Reg::R4, Reg::R6],
            }),
            add_ri(Reg::R12, Reg::SP, 40),
            Asm::Label("loop"),
            cmp_rr(Reg::R5, Reg::R12),
            Asm::Bc(Condition::HS, "done"),
            add_ri(Reg::R5, Reg::R5, 1),
            Asm::B("loop"),
            Asm::Label("done"),
            ret(),
        ];
        assert!(proven(&analyze_loops(&assemble(v), None)).is_none());
        assert_eq!(WalkState::fresh().reg(Reg::SP), Sym::Top);
        assert_eq!(WalkState::fresh().reg(Reg::PC), Sym::Top);
    }

    /// The fixture shape: a fill sits behind a forward `if` that skips it.
    #[test]
    fn fill_1846_behind_a_forward_branch_is_bounded() {
        let mut v = vec![cmp_ri(Reg::R0, 0), Asm::Bc(Condition::NE, "skip")];
        v.extend(fill_setup(40));
        v.extend(fill_loop(1, ("loop", "done")));
        v.extend(fill_setup(64));
        v.extend(fill_loop(1, ("loop2", "done2")));
        v.extend([Asm::Label("skip"), ret()]);
        assert_eq!(
            proven(&analyze_loops(&assemble(v), None)),
            Some(vec![
                (40, WcetLoopBoundSource::Static),
                (64, WcetLoopBoundSource::Static)
            ])
        );
    }

    /// PATH MERGE, registers: `end` gets its `+ len` on ONE arm only, and the
    /// two arms rejoin AT the loop head. Keeping either side's value would
    /// claim a distance of 40 (or 0) for a loop that can run 2^32 − … times.
    #[test]
    fn merge_1846_one_armed_register_value_does_not_seed_a_fill() {
        // `first` / `second`: the arm before / after the `b join`. The join
        // meets the second arm by fall-through and the first by a branch, so
        // both orders are needed: a merge that kept EITHER side's value is
        // caught by one of them.
        let build = |first: Asm, second: Asm| {
            let mut v = vec![
                mov(Reg::R5, Reg::R2),
                add_rr(Reg::R12, Reg::R11, Reg::R5),
                add_rr(Reg::R5, Reg::R11, Reg::R5),
                cmp_ri(Reg::R0, 0),
                Asm::Bc(Condition::NE, "other"),
                first,
                Asm::B("join"),
                Asm::Label("other"),
                second,
                Asm::Label("join"),
            ];
            v.extend(fill_loop(1, ("loop", "done")));
            v.push(ret());
            assemble(v)
        };
        let plus40 = || add_ri(Reg::R12, Reg::R12, 40);
        let other = || mov(Reg::R12, Reg::R3);
        assert_eq!(
            proven(&analyze_loops(&build(plus40(), plus40()), None)),
            Some(vec![(40, WcetLoopBoundSource::Static)]),
            "control: the same distance on BOTH arms is a fact after the join"
        );
        for (name, instrs) in [
            ("+40 on the branched-to-join arm", build(plus40(), other())),
            ("+40 on the fall-through arm", build(other(), plus40())),
        ] {
            assert!(
                proven(&analyze_loops(&instrs, None)).is_none(),
                "{name}: a distance established on one arm only must not survive the join"
            );
        }
    }

    /// The slot-counter loop `for (i = [sp]; i < 10; i++)`.
    fn slot_loop() -> Vec<Asm> {
        vec![
            Asm::Label("loop"),
            ldr_sp(Reg::R1, 0),
            cmp_ri(Reg::R1, 10),
            Asm::Bc(Condition::GE, "done"),
            ldr_sp(Reg::R1, 0),
            add_ri(Reg::R1, Reg::R1, 1),
            str_sp(Reg::R1, 0),
            Asm::B("loop"),
            Asm::Label("done"),
            ret(),
        ]
    }

    /// PATH MERGE, frame slots — the planted case. The counter slot is
    /// initialised to 0, then one arm overwrites it with 5. Fall-through value
    /// 5 would give trip 5; the other path really runs 10.
    #[test]
    fn merge_1846_one_armed_slot_store_does_not_seed_a_counter() {
        let build = |one_armed: bool| {
            let mut v = vec![
                movw(Reg::R1, 0),
                str_sp(Reg::R1, 0),
                cmp_ri(Reg::R0, 0),
                Asm::Bc(Condition::EQ, "join"),
            ];
            if one_armed {
                v.extend([movw(Reg::R1, 5), str_sp(Reg::R1, 0)]);
            } else {
                v.extend([movw(Reg::R2, 5), str_sp(Reg::R2, 4)]);
            }
            v.push(Asm::Label("join"));
            v.extend(slot_loop());
            assemble(v)
        };
        assert_eq!(
            proven(&analyze_loops(&build(false), None)),
            Some(vec![(10, WcetLoopBoundSource::Static)]),
            "control: an arm that leaves the counter alone keeps the const init"
        );
        let a = analyze_loops(&build(true), Some(&hints(&[5])));
        assert!(
            proven(&a).is_none(),
            "a counter init written on ONE arm must become unknown at the join"
        );
        assert_eq!(
            rejections(&a),
            vec![(0, 5, WcetHintReject::HintUnverifiableInduction)]
        );
    }

    /// An if/else whose two arms store DIFFERENT inits: neither may be kept.
    /// The same init on both arms is a fact.
    #[test]
    fn merge_1846_if_else_arms_must_agree() {
        let build = |a: u16, b: u16| {
            let mut v = vec![
                cmp_ri(Reg::R0, 0),
                Asm::Bc(Condition::EQ, "else"),
                movw(Reg::R1, a),
                str_sp(Reg::R1, 0),
                Asm::B("join"),
                Asm::Label("else"),
                movw(Reg::R1, b),
                str_sp(Reg::R1, 0),
                Asm::Label("join"),
            ];
            v.extend(slot_loop());
            assemble(v)
        };
        assert_eq!(
            proven(&analyze_loops(&build(3, 3), None)),
            Some(vec![(7, WcetLoopBoundSource::Static)])
        );
        assert!(proven(&analyze_loops(&build(3, 8), None)).is_none());
        assert!(proven(&analyze_loops(&build(8, 3), None)).is_none());
    }

    /// A return ENDS its path: the state before it must not flow into the code
    /// after it. Here the only way to the loop is the branch taken BEFORE the
    /// counter is set to 5, so the init is the earlier 0 (trip 10) — a walk
    /// that ran straight through the return would read 5 (trip 5).
    #[test]
    fn merge_1846_a_return_ends_the_path() {
        for returning in [
            ArmOp::Bx { rm: Reg::LR },
            ArmOp::Pop {
                regs: vec![Reg::PC],
            },
        ] {
            let pops = matches!(returning, ArmOp::Pop { .. });
            let mut v = vec![];
            if pops {
                v.push(Asm::Op(ArmOp::Push {
                    regs: vec![Reg::LR],
                }));
            }
            v.extend([
                movw(Reg::R1, 0),
                str_sp(Reg::R1, 0),
                cmp_ri(Reg::R0, 0),
                Asm::Bc(Condition::EQ, "tail"),
                movw(Reg::R1, 5),
                str_sp(Reg::R1, 0),
                Asm::Op(returning),
                Asm::Label("tail"),
            ]);
            let mut tail = slot_loop();
            if pops {
                // Keep SP balanced on the path that reaches the loop.
                let ret_at = tail.len() - 1;
                tail[ret_at] = Asm::Op(ArmOp::Pop {
                    regs: vec![Reg::PC],
                });
            }
            v.extend(tail);
            assert_eq!(
                proven(&analyze_loops(&assemble(v), None)),
                Some(vec![(10, WcetLoopBoundSource::Static)])
            );
        }
        // A loop NO path reaches never runs (#1828: trip 0, each of its
        // instructions still priced once). Before #1828 this declined; the
        // walk drops a path only at a return, a `udf`, an unconditional branch
        // (parked at its target) or a `const_cond`-decided branch, and the
        // discipline refuses every other control transfer.
        let mut v = vec![movw(Reg::R1, 0), str_sp(Reg::R1, 0), ret()];
        v.extend(slot_loop());
        assert_eq!(
            proven(&analyze_loops(&assemble(v), None)),
            Some(vec![(0, WcetLoopBoundSource::Static)])
        );
    }

    /// (#1828) The down-counting bottom-test register loop: `bhs` runs
    /// floor(e/s)+1 times, `bne` e/s times only when s divides a non-zero e;
    /// a `bne` that would step past zero (41 by 4 wraps) and a runtime entry
    /// length both decline.
    #[test]
    fn dec_1828_down_counting_register_loop() {
        let build = |len: Option<u16>, cond: Condition| {
            let mut v = vec![match len {
                Some(n) => movw(Reg::R2, n),
                None => ldr_sp(Reg::R2, 0),
            }];
            v.extend([
                Asm::Label("h"),
                add_ri(Reg::R0, Reg::R0, 4),
                Asm::Op(ArmOp::Subs {
                    rd: Reg::R2,
                    rn: Reg::R2,
                    op2: Operand2::Imm(4),
                }),
                Asm::Bc(cond, "h"),
                ret(),
            ]);
            proven(&analyze_loops(&assemble(v), None))
        };
        let st = |k| Some(vec![(k, WcetLoopBoundSource::Static)]);
        assert_eq!(build(Some(36), Condition::HS), st(10));
        assert_eq!(build(Some(0), Condition::HS), st(1));
        assert_eq!(build(Some(40), Condition::NE), st(10));
        assert_eq!(build(Some(41), Condition::NE), None);
        assert_eq!(build(Some(0), Condition::NE), None);
        assert_eq!(build(Some(40), Condition::GE), None);
        assert_eq!(build(None, Condition::HS), None);
    }

    /// The discipline still refuses a branch INTO a region body, and paths that
    /// meet at different SP depths.
    #[test]
    fn discipline_1846_still_refuses_entry_past_a_head_and_unbalanced_joins() {
        let mut v = vec![
            movw(Reg::R1, 0),
            str_sp(Reg::R1, 0),
            cmp_ri(Reg::R0, 0),
            Asm::Bc(Condition::EQ, "inside"),
            Asm::Label("loop"),
            ldr_sp(Reg::R1, 0),
            cmp_ri(Reg::R1, 10),
            Asm::Bc(Condition::GE, "done"),
            Asm::Label("pad"),
            Asm::Op(ArmOp::Nop),
            Asm::Label("inside"),
            ldr_sp(Reg::R1, 0),
            add_ri(Reg::R1, Reg::R1, 1),
            str_sp(Reg::R1, 0),
            Asm::B("loop"),
            Asm::Label("done"),
            ret(),
        ];
        assert!(proven(&analyze_loops(&assemble(v.split_off(0)), None)).is_none());

        let mut v = vec![
            movw(Reg::R1, 0),
            str_sp(Reg::R1, 0),
            cmp_ri(Reg::R0, 0),
            Asm::Bc(Condition::EQ, "join"),
            Asm::Op(ArmOp::Sub {
                rd: Reg::SP,
                rn: Reg::SP,
                op2: Operand2::Imm(8),
            }),
            movw(Reg::R1, 0),
            str_sp(Reg::R1, 0),
            Asm::Label("join"),
        ];
        v.extend(slot_loop());
        assert!(proven(&analyze_loops(&assemble(v), None)).is_none());
    }

    #[test]
    fn merge_1846_join_keeps_only_what_both_paths_agree_on() {
        let mut a = WalkState::fresh();
        let mut b = WalkState::fresh();
        a.set_reg(Reg::R0, Sym::Const(1));
        b.set_reg(Reg::R0, Sym::Const(1));
        a.set_reg(Reg::R1, Sym::Const(1));
        b.set_reg(Reg::R1, Sym::Const(2));
        a.write_slot_word(0, Sym::Const(7));
        b.write_slot_word(0, Sym::Const(7));
        a.write_slot_word(4, Sym::Const(7)); // one side only
        a.write_slot_word(8, Sym::Const(1));
        b.write_slot_word(8, Sym::Const(2));
        b.taint_range(12, 4);
        a.flags = Some((Sym::Const(1), Sym::Const(2)));
        let m = a.merge(&b).unwrap();
        assert_eq!(m.reg(Reg::R0), Sym::Const(1));
        assert_eq!(m.reg(Reg::R1), Sym::Top);
        assert_eq!(m.reg(Reg::R2), lin_atom(3), "untouched entry value");
        assert_eq!(m.read_slot(0), Sym::Const(7));
        assert_eq!(m.read_slot(4), Sym::Top, "written on one side only");
        assert_eq!(m.read_slot(8), Sym::Top, "written differently");
        assert_eq!(m.read_slot(12), Sym::Top, "tainted on one side");
        assert_eq!(m.flags, None);
        // Symmetric.
        let n = b.merge(&a).unwrap();
        assert_eq!(n.read_slot(4), Sym::Top);
        assert_eq!(n.reg(Reg::R1), Sym::Top);
        // Different SP depths cannot be joined at all.
        shift_slots(&mut b, 8);
        assert!(a.merge(&b).is_none());
    }

    #[test]
    fn lin_1846_arithmetic_is_modular_and_atom_exact() {
        let (x, y) = (lin_atom(20), lin_atom(21));
        let sum = sym_add(x, y, 1);
        assert_eq!(sum, sym_add(y, x, 1), "atom order has one spelling");
        assert_eq!(lin_diff(sym_add(sum, Sym::Const(40), 1), sum), Some(40));
        assert_eq!(
            lin_diff(sum, sym_add(sum, Sym::Const(40), 1)),
            Some(-40i32 as u32)
        );
        assert_eq!(
            lin_diff(sym_add(x, Sym::Const(40), 1), y),
            None,
            "different atoms"
        );
        assert_eq!(lin_diff(x, Sym::Top), None);
        // Wrapping is the model, not a failure.
        let near = sym_add(x, Sym::Const(i32::MAX), 1);
        assert_eq!(
            lin_diff(sym_add(near, Sym::Const(i32::MAX), 1), x),
            Some(0xFFFF_FFFE)
        );
        // Three atoms do not fit: unknown, never a wrong form.
        assert_eq!(sym_add(sum, x, 1), Sym::Top);
        assert_eq!(sym_add(x, y, -1), Sym::Top);
        // Fresh names never collide with entry atoms or each other.
        let mut st = WalkState::fresh();
        let mut next = FIRST_FREE_ATOM;
        st.set_reg(Reg::R0, Sym::Top);
        st.set_reg(Reg::R1, Sym::Top);
        st.name_unknowns(&mut next);
        assert_eq!(st.reg(Reg::R0), lin_atom(17));
        assert_eq!(st.reg(Reg::R1), lin_atom(18));
        assert_eq!(next, 19);
        assert_eq!(entry_reg(st.reg(Reg::R2)), Some(2));
        assert_eq!(entry_reg(st.reg(Reg::R0)), None);
        assert_eq!(entry_reg(lin_atom(Reg::SP as u32 + 1)), None);
    }

    fn pred(rel: Rel, rhs: i32, add: i64) -> Pred {
        Pred {
            off: 0,
            add,
            rel,
            rhs,
            masked_ceiling: None,
        }
    }

    #[test]
    fn head_test_up_count() {
        // for v in 0..10 step 1, exit when v >= 10 → 10 full iterations.
        assert_eq!(exit_index(0, 1, &pred(Rel::GeS, 10, 0)), Some((10, false)));
        // init 3, step 2, exit when v >= 10 → v: 3,5,7,9,11 → n=4.
        assert_eq!(exit_index(3, 2, &pred(Rel::GeS, 10, 0)), Some((4, false)));
        // already at/above the bound → 0 iterations.
        assert_eq!(exit_index(10, 1, &pred(Rel::GeS, 10, 0)), Some((0, false)));
        // compared value is v+1 (bottom-test increment-then-compare shape).
        assert_eq!(exit_index(0, 1, &pred(Rel::GeS, 10, 1)), Some((9, false)));
    }

    #[test]
    fn down_count_and_unsigned() {
        // v from 10 down to 0, exit when v <= 0 → n = 10.
        assert_eq!(exit_index(10, -1, &pred(Rel::LeS, 0, 0)), Some((10, false)));
        // unsigned: exit when v >=u 8, from 0 step 1 → 8.
        assert_eq!(exit_index(0, 1, &pred(Rel::HsU, 8, 0)), Some((8, false)));
        // step walks AWAY from the exit → not guaranteed.
        assert_eq!(exit_index(0, -1, &pred(Rel::GeS, 10, 0)), None);
    }

    #[test]
    fn equality_exit_is_hint_gated() {
        // exact landing: 0,1,..,8 → n=8, requires_hint.
        assert_eq!(exit_index(0, 1, &pred(Rel::Eq, 8, 0)), Some((8, true)));
        // step 2 over an odd distance NEVER lands → None (may not terminate).
        assert_eq!(exit_index(0, 2, &pred(Rel::Eq, 9, 0)), None);
    }

    // -----------------------------------------------------------------------
    // #946 — `may_move_sp` behavioural pins.
    //
    // The STRUCTURAL half of the tripwire (no wildcard may regrow, every one of
    // the 222 `ArmOp` variants must be named) lives in
    // `tests/wcet_sp_no_wildcard_946.rs`. These pins are the BEHAVIOURAL half:
    // they fix the answers a re-added `_ => false` would change, and the
    // reachable answers a careless `_ => true` would change. Both directions
    // matter — `true` is the sound/give-up direction, but on a REACHABLE op it
    // is a live regression (declining `Str`/`Cmp`/`BOffset` would decline every
    // proven loop, since those are what a canonical counted loop is built from).
    // -----------------------------------------------------------------------

    use synth_synthesis::{MemAddr, QReg, VfpReg};

    /// Ops whose answer is `true` but which a `_ => false` wildcard would have
    /// answered `false`. NON-VACUITY: this list must be non-empty, otherwise the
    /// wildcard is behaviourally identical to the explicit arms and the tripwire
    /// cannot fail. (`Push`/`Pop` are excluded — they were already explicit.)
    fn true_but_absorbed_by_a_false_wildcard() -> Vec<ArmOp> {
        vec![
            // Pre-declined families — `true` is the decline-honest default so a
            // future pricing change (cf. #936) gets a loud decline, not a
            // silently inherited `false`.
            ArmOp::I64Add {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                rnlo: Reg::R2,
                rnhi: Reg::R3,
                rmlo: Reg::R4,
                rmhi: Reg::R5,
            },
            ArmOp::F64Add {
                dd: VfpReg::D0,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            },
            ArmOp::MveAddF32 {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
            },
            ArmOp::Select {
                rd: Reg::R0,
                rval1: Reg::R1,
                rval2: Reg::R2,
                rcond: Reg::R3,
            },
            ArmOp::B {
                label: "L".to_string(),
            },
        ]
    }

    #[test]
    fn may_move_sp_true_answers_are_not_reproducible_by_a_false_wildcard() {
        let ops = true_but_absorbed_by_a_false_wildcard();
        assert!(
            !ops.is_empty(),
            "non-vacuity: with an empty list a re-added `_ => false` would be \
             behaviourally identical and this tripwire could never fail"
        );
        for op in &ops {
            assert!(
                may_move_sp(op),
                "{op:?}: must answer `true`; a `_ => false` wildcard would say `false`"
            );
        }
    }

    #[test]
    fn may_move_sp_true_on_real_sp_definitions() {
        // The unconditional stack ops.
        assert!(may_move_sp(&ArmOp::Push {
            regs: vec![Reg::R4]
        }));
        assert!(may_move_sp(&ArmOp::Pop {
            regs: vec![Reg::R4]
        }));
        // A destination register that IS SP, across every destination shape.
        assert!(may_move_sp(&ArmOp::Add {
            rd: Reg::SP,
            rn: Reg::SP,
            op2: Operand2::Imm(8)
        }));
        assert!(may_move_sp(&ArmOp::Umull {
            rdlo: Reg::SP,
            rdhi: Reg::R1,
            rn: Reg::R2,
            rm: Reg::R3
        }));
        // #946: the i64 destination shapes the wildcard used to absorb.
        assert!(may_move_sp(&ArmOp::I64Const {
            rdlo: Reg::R0,
            rdhi: Reg::SP,
            value: 1
        }));
        assert!(may_move_sp(&ArmOp::I64Mul {
            rd_lo: Reg::SP,
            rd_hi: Reg::R1,
            rn_lo: Reg::R2,
            rn_hi: Reg::R3,
            rm_lo: Reg::R4,
            rm_hi: Reg::R5
        }));
        assert!(may_move_sp(&ArmOp::I64Clz {
            rd: Reg::SP,
            rnlo: Reg::R1,
            rnhi: Reg::R2
        }));
    }

    #[test]
    fn may_move_sp_false_on_the_reachable_counted_loop_vocabulary() {
        // These are exactly the ops a canonical counted loop is built from. A
        // `true` here would decline EVERY proven loop — the regression a
        // blanket "be conservative" sweep would have caused.
        let must_be_false = vec![
            // The counter's slot store (`rd` is the stored VALUE, a source; and
            // `MemAddr` has no writeback so the SP base is never updated).
            ArmOp::Str {
                rd: Reg::R0,
                addr: MemAddr::imm(Reg::SP, 4),
            },
            ArmOp::I64Str {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::imm(Reg::SP, 8),
            },
            // The exit predicate.
            ArmOp::Cmp {
                rn: Reg::R0,
                op2: Operand2::Imm(10),
            },
            // The region closer and its exit branch.
            ArmOp::BOffset { offset: -6 },
            ArmOp::BCondOffset {
                cond: Condition::GE,
                offset: 4,
            },
            // `Bx` MUST be false: `resolve_toplevel_inits` matches the
            // `may_move_sp` guard arm BEFORE its `ArmOp::Bx` arm, so a `true`
            // would silently shadow the return handling.
            ArmOp::Bx { rm: Reg::LR },
            ArmOp::Bl {
                label: "func_1".to_string(),
            },
            ArmOp::Label {
                name: "L".to_string(),
            },
            ArmOp::Nop,
            ArmOp::Udf { imm: 0 },
            // A non-SP destination still answers false.
            ArmOp::Add {
                rd: Reg::R0,
                rn: Reg::R1,
                op2: Operand2::Imm(1),
            },
            ArmOp::I64Const {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                value: 1,
            },
            // The net-zero PUSH/POP group. `false` here is EARNED by the
            // `WalkState` non-negative-slot invariant (`read_slot`,
            // `write_slot_word`, `shift_slots`), not assumed — see the arm's
            // comment. Weaken those guards and this answer must go back to
            // `true`, costing the `rot`/`pc` bounds in `wcet_bound_gate.rs`.
            ArmOp::I64Popcnt {
                rd: Reg::R0,
                rnlo: Reg::R1,
                rnhi: Reg::R2,
            },
            ArmOp::I64Rotl {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                rnlo: Reg::R2,
                rnhi: Reg::R3,
                shift: Reg::R4,
            },
        ];
        for op in &must_be_false {
            assert!(
                !may_move_sp(op),
                "{op:?}: must answer `false` — it is PRICED (so it really reaches \
                 this predicate) and declining it would decline proven loops"
            );
        }
    }

    /// (#946) The invariant that EARNS `may_move_sp(I64Rotl) == false`: nothing
    /// below SP is ever tracked, at store time or after a re-base. Without it,
    /// the transient `PUSH {R0-R3}` inside those expansions could alias a slot
    /// the walk believes it knows.
    #[test]
    fn walk_state_never_tracks_a_slot_below_sp() {
        let mut st = WalkState::fresh();

        // A store below SP is not remembered, and reads there are opaque.
        st.write_slot_word(-4, Sym::Const(7));
        assert_eq!(st.read_slot(-4), Sym::Top, "a slot below SP must not track");
        assert!(!st.written.contains_key(&-4));
        // ...and no `Slot` identity is ever minted below SP, so it can never
        // become a counter candidate.
        assert_eq!(st.read_slot(-8), Sym::Top);

        // A normal frame slot tracks as before.
        st.write_slot_word(8, Sym::Const(3));
        assert_eq!(st.read_slot(8), Sym::Const(3));

        // A re-base that pushes it below SP (an epilogue `pop {r4-r7}`) drops
        // the remembered value rather than carrying it into scratch space.
        shift_slots(&mut st, -16);
        assert!(
            !st.written.contains_key(&-8),
            "a re-based slot that fell below SP must be dropped, not believed"
        );
        assert_eq!(st.read_slot(-8), Sym::Top);
    }

    #[test]
    fn overflow_wraps_decline() {
        // init MAX−1, step 2, exit when v ≥ MAX: the walk goes MAX−1 → MAX+1,
        // i.e. the hardware would wrap past the threshold → None.
        assert_eq!(
            exit_index(i32::MAX - 1, 2, &pred(Rel::GeS, i32::MAX, 0)),
            None
        );
        // Same shape one step earlier lands exactly on MAX → proven, 1 trip.
        assert_eq!(
            exit_index(i32::MAX - 2, 1, &pred(Rel::GeS, i32::MAX, 0)),
            Some((2, false))
        );
    }
}
