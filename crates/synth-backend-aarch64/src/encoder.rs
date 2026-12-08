//! Minimal AArch64 (A64) instruction encoder — #538 integer subset.
//!
//! Every A64 instruction is a fixed 32-bit little-endian word. Milestone 1
//! covered the 32-bit `w` register data-processing core (`add/sub/mul/and/or/
//! xor`, `movz/movk`, `ret`); **milestone 2** broadens this to the full i32 and
//! i64 integer ALU: 64-bit `x`-forms (the `sf` bit), variable shifts/rotates,
//! `clz`/`ctz`, and the compare→`cset` family. Float, SIMD, division (A64
//! `SDIV`/`UDIV` do not trap — the WASM trap-on-zero/`INT_MIN÷-1` guards are a
//! later, deliberately-declined milestone), popcnt, and control-flow remain out
//! of scope. Each encoding is cross-checked against ground truth produced by
//! `clang -target aarch64-linux-gnu` (see `tests`), so the bit-twiddling is
//! verified, not asserted.
//!
//! Register numbering is the A64 architectural number 0..=30 (`w0..w30` /
//! `x0..x30`; the register *number* is width-agnostic — the `sf` bit selects the
//! 32- vs 64-bit view). 31 is `wzr`/`xzr` (or `wsp`/`sp`) depending on context.

/// A general register operand (`0..=30`; 31 = `wzr`/`xzr`).
pub type Reg = u8;

pub const WZR: Reg = 31;
pub const XZR: Reg = 31;

/// The `sf` bit (bit 31) that promotes a 32-bit `w`-form data-processing /
/// shift / bit op to its 64-bit `x`-form. Arithmetic, logical, shift-variable,
/// `clz`, `rbit`, `cmp` and `cset` all share this single-bit convention.
const SF64: u32 = 0x8000_0000;

/// A binary `Rd = Rn OP Rm` data-processing op over the shifted-register form
/// (shift = 0). The `base` is the 32-bit opcode with all operand fields zero;
/// `sf` sets the 64-bit width bit.
fn dp3_sf(base: u32, sf: bool, rd: Reg, rn: Reg, rm: Reg) -> u32 {
    let w = base | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32);
    if sf { w | SF64 } else { w }
}

/// A binary `Wd = Wn OP Wm` data-processing op (32-bit form).
fn dp3(base: u32, rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(base, false, rd, rn, rm)
}

/// `add wd, wn, wm`
pub fn add(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3(0x0B00_0000, rd, rn, rm)
}
/// `sub wd, wn, wm`
pub fn sub(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3(0x4B00_0000, rd, rn, rm)
}
/// `and wd, wn, wm`
pub fn and(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3(0x0A00_0000, rd, rn, rm)
}
/// `orr wd, wn, wm`
pub fn orr(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3(0x2A00_0000, rd, rn, rm)
}
/// `eor wd, wn, wm`
pub fn eor(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3(0x4A00_0000, rd, rn, rm)
}

/// `mul wd, wn, wm` — `madd wd, wn, wm, wzr` (Ra = 31).
pub fn mul(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    0x1B00_0000 | ((rm as u32) << 16) | (0x1F << 10) | ((rn as u32) << 5) | (rd as u32)
}

// ---------------------------------------------------------------------------
// 64-bit (`x`-form) arithmetic/logical: the same base opcodes with `sf` set.
// A64 is natively 64-bit so i64 add/sub/mul/and/or/xor cost exactly one insn.
// ---------------------------------------------------------------------------

/// `add xd, xn, xm`
pub fn add64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(0x0B00_0000, true, rd, rn, rm)
}
/// `sub xd, xn, xm`
pub fn sub64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(0x4B00_0000, true, rd, rn, rm)
}
/// `and xd, xn, xm`
pub fn and64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(0x0A00_0000, true, rd, rn, rm)
}
/// `orr xd, xn, xm`
pub fn orr64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(0x2A00_0000, true, rd, rn, rm)
}
/// `eor xd, xn, xm`
pub fn eor64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(0x4A00_0000, true, rd, rn, rm)
}
/// `mul xd, xn, xm` — `madd xd, xn, xm, xzr` (Ra = 31).
pub fn mul64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    0x9B00_0000 | ((rm as u32) << 16) | (0x1F << 10) | ((rn as u32) << 5) | (rd as u32)
}

// ---------------------------------------------------------------------------
// #851 — integer divide and multiply-subtract, the lowering targets for WASM
// `i32/i64.{div,rem}_{s,u}`. A64 `SDIV`/`UDIV` round toward zero (matching
// WASM `idiv`), and remainder is `a − (a/b)·b` via `MSUB rd, q, b, a`. NOTE:
// A64 SDIV/UDIV are TOTAL — `x/0 = 0` and `INT_MIN/−1 = INT_MIN` in hardware,
// NEITHER of which traps. WASM REQUIRES a trap in both cases, so the selector
// emits an explicit divisor-zero guard (all four div/rem forms) and, for
// signed DIV only, an INT_MIN/−1 overflow guard. The encoders below are the
// bare arithmetic; the guards live in the selector (see the `divrem` closure).
// clang/llvm-mc ground truth:
//   sdiv w0,w1,w2 = 0x1AC20C20   udiv w0,w1,w2 = 0x1AC20820
//   msub w0,w1,w2,w3 = 0x1B028C20   (x-forms set SF64)

/// `sdiv wd, wn, wm` — signed divide, round toward zero.
pub fn sdiv(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    0x1AC0_0C00 | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32)
}
/// `sdiv xd, xn, xm`
pub fn sdiv64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    sdiv(rd, rn, rm) | SF64
}
/// `udiv wd, wn, wm` — unsigned divide, round toward zero.
pub fn udiv(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    0x1AC0_0800 | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32)
}
/// `udiv xd, xn, xm`
pub fn udiv64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    udiv(rd, rn, rm) | SF64
}
/// `msub wd, wn, wm, wa` — `wd = wa − wn·wm`. Used for remainder:
/// `rem = a − (a/b)·b` = `msub rd, quotient, divisor, dividend`.
pub fn msub(rd: Reg, rn: Reg, rm: Reg, ra: Reg) -> u32 {
    0x1B00_8000 | ((rm as u32) << 16) | ((ra as u32) << 10) | ((rn as u32) << 5) | (rd as u32)
}
/// `msub xd, xn, xm, xa`
pub fn msub64(rd: Reg, rn: Reg, rm: Reg, ra: Reg) -> u32 {
    msub(rd, rn, rm, ra) | SF64
}

// ---------------------------------------------------------------------------
// Variable shifts / rotates (register shift amount). Base = `0x1AC0_2000`
// with the op2 field selecting LSL/LSR/ASR/ROR at bits [11:10]:
//   00 = LSLV, 01 = LSRV, 10 = ASRV, 11 = RORV.
// A64 masks the shift amount mod 32 (w) / mod 64 (x) — EXACTLY WASM's
// shift/rotate-count semantics, so the register forms are correct for free
// (unlike the immediate forms, which we deliberately avoid).
// ---------------------------------------------------------------------------

fn shiftv(op2: u32, sf: bool, rd: Reg, rn: Reg, rm: Reg) -> u32 {
    let w = 0x1AC0_2000 | ((rm as u32) << 16) | (op2 << 10) | ((rn as u32) << 5) | (rd as u32);
    if sf { w | SF64 } else { w }
}
/// `lslv wd, wn, wm` (i32 `shl`)
pub fn lslv(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(0, false, rd, rn, rm)
}
/// `lsrv wd, wn, wm` (i32 `shr_u`)
pub fn lsrv(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(1, false, rd, rn, rm)
}
/// `asrv wd, wn, wm` (i32 `shr_s`)
pub fn asrv(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(2, false, rd, rn, rm)
}
/// `rorv wd, wn, wm` (i32 `rotr`)
pub fn rorv(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(3, false, rd, rn, rm)
}
/// `lslv xd, xn, xm` (i64 `shl`)
pub fn lslv64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(0, true, rd, rn, rm)
}
/// `lsrv xd, xn, xm` (i64 `shr_u`)
pub fn lsrv64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(1, true, rd, rn, rm)
}
/// `asrv xd, xn, xm` (i64 `shr_s`)
pub fn asrv64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(2, true, rd, rn, rm)
}
/// `rorv xd, xn, xm` (i64 `rotr`)
pub fn rorv64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    shiftv(3, true, rd, rn, rm)
}

// ---------------------------------------------------------------------------
// One-operand data processing: `clz` and `rbit` (base `0x5AC0_0000`, opcode
// field at [11:10]: 00 = RBIT, 100 (bit 12) = CLZ → `0x5AC0_1000`). `ctz` is
// `rbit` then `clz`; A64 has no direct scalar CTZ.
// ---------------------------------------------------------------------------

/// `clz wd, wn`
pub fn clz(rd: Reg, rn: Reg) -> u32 {
    0x5AC0_1000 | ((rn as u32) << 5) | (rd as u32)
}
/// `clz xd, xn`
pub fn clz64(rd: Reg, rn: Reg) -> u32 {
    clz(rd, rn) | SF64
}
/// `rbit wd, wn` — reverse bit order (paired with `clz` to synthesize `ctz`).
pub fn rbit(rd: Reg, rn: Reg) -> u32 {
    0x5AC0_0000 | ((rn as u32) << 5) | (rd as u32)
}
/// `rbit xd, xn`
pub fn rbit64(rd: Reg, rn: Reg) -> u32 {
    rbit(rd, rn) | SF64
}

/// `neg wd, wn` — `sub wd, wzr, wn`. Used for `rotl` = `rorv wd, wn, (−k)`.
pub fn neg(rd: Reg, rn: Reg) -> u32 {
    sub(rd, WZR, rn)
}
/// `neg xd, xn`
pub fn neg64(rd: Reg, rn: Reg) -> u32 {
    sub64(rd, XZR, rn)
}

// ---------------------------------------------------------------------------
// Compare (`subs …, wzr` = `cmp`) + conditional set (`cset`). WASM comparisons
// lower to `cmp rn, rm` then `cset rd, <cond>`. `cset rd, cond` is the alias
// `csinc rd, wzr, wzr, invert(cond)`; base word `0x1A9F_07E0` carries the
// already-inverted condition at bits [15:12], so we table each WASM predicate
// to its A64 condition field directly (clang-verified).
// ---------------------------------------------------------------------------

/// A64 condition codes as encoded in a `cset` (already the *inverted* form the
/// hardware wants, matching clang's `cset wd, <cond>` output).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    Lo,
    Hi,
    Ls,
    Hs,
    /// `mi` — N set. WASM float `lt` lowers to `cset mi` after `fcmp`: ordered
    /// less-than sets N=1, while an unordered (NaN) compare sets C=1,V=1 ⇒ N=0,
    /// so `mi` correctly yields 0 (matching clang's f32/f64 `<` lowering).
    Mi,
}

impl Cond {
    /// The bits [15:12] field of the `cset` encoding for this condition, as
    /// emitted by clang (`0x1A9F_07E0` is `cset wd, ne`).
    fn cset_field(self) -> u32 {
        match self {
            Cond::Ne => 0x0,
            Cond::Eq => 0x1,
            Cond::Hs => 0x3,
            Cond::Lo => 0x2,
            Cond::Hi => 0x9,
            Cond::Ls => 0x8,
            Cond::Ge => 0xB,
            Cond::Lt => 0xA,
            Cond::Gt => 0xD,
            Cond::Le => 0xC,
            Cond::Mi => 0x5,
        }
    }

    /// The ARCHITECTURAL condition encoding (`b.<cond>` bits [3:0]) — the
    /// NON-inverted form, i.e. `cset_field() ^ 1`. Clang ground truth:
    /// `b.mi` = cond 0x4, `b.ge` = 0xA, `b.gt` = 0xC.
    fn bcond_field(self) -> u32 {
        self.cset_field() ^ 1
    }
}

/// `cmp wn, wm` — `subs wzr, wn, wm` (flags only).
pub fn cmp(rn: Reg, rm: Reg) -> u32 {
    0x6B00_0000 | ((rm as u32) << 16) | ((rn as u32) << 5) | (WZR as u32)
}
/// `cmp xn, xm`
pub fn cmp64(rn: Reg, rm: Reg) -> u32 {
    cmp(rn, rm) | SF64
}
/// `cset wd, <cond>` — set `wd` to 1 if the condition holds, else 0. Width is
/// immaterial for a 0/1 result (both forms produce the same low 32 bits); we
/// emit the 32-bit form.
pub fn cset(rd: Reg, cond: Cond) -> u32 {
    0x1A9F_07E0 | (cond.cset_field() << 12) | (rd as u32)
}

/// `csel wd, wn, wm, <cond>` — conditional select: `wd = cond ? wn : wm`.
/// The cond field is the ARCHITECTURAL (non-inverted) encoding, same as
/// `b.<cond>`. Clang ground truth: `csel w9, w10, w11, ne` = 0x1A8B1149.
pub fn csel(rd: Reg, rn: Reg, rm: Reg, cond: Cond) -> u32 {
    0x1A80_0000
        | ((rm as u32) << 16)
        | (cond.bcond_field() << 12)
        | ((rn as u32) << 5)
        | (rd as u32)
}
/// `csel xd, xn, xm, <cond>` — 64-bit form. Clang: `csel x9, x10, x11, ne` =
/// 0x9A8B1149. Width-agnostic for the wasm `select` lowering: an i32 result is
/// consumed through its low 32 bits (w-form readers), so carrying the full X
/// register is correct for both i32 and i64 operands.
pub fn csel64(rd: Reg, rn: Reg, rm: Reg, cond: Cond) -> u32 {
    csel(rd, rn, rm, cond) | SF64
}
/// `fcsel sd, sn, sm, <cond>` — FP conditional select, single precision.
/// Clang ground truth: `fcsel s16, s17, s18, ne` = 0x1E321E30.
pub fn fcsel_s(rd: FReg, rn: FReg, rm: FReg, cond: Cond) -> u32 {
    0x1E20_0C00
        | ((rm as u32) << 16)
        | (cond.bcond_field() << 12)
        | ((rn as u32) << 5)
        | (rd as u32)
}
/// `fcsel dd, dn, dm, <cond>` — double-precision form. Clang: `fcsel d16, d17,
/// d18, ne` = 0x1E721E30. Used width-agnostically for the wasm `select` on FP
/// operands (an f32 lives in the low 32 bits of the D view; consumers read the
/// S view — the same convention as the epilogue's `fmov d0, dN`).
pub fn fcsel_d(rd: FReg, rn: FReg, rm: FReg, cond: Cond) -> u32 {
    fcsel_s(rd, rn, rm, cond) | 0x0040_0000
}

/// `sxtb wd, wn` — sign-extend byte to 32 bits (`SBFM` alias). Clang ground
/// truth: `sxtb w9, w10` = 0x13001D49.
pub fn sxtb(rd: Reg, rn: Reg) -> u32 {
    0x1300_1C00 | ((rn as u32) << 5) | (rd as u32)
}
/// `sxth wd, wn` — sign-extend halfword to 32 bits. Clang: `sxth w9, w10` =
/// 0x13003D49.
pub fn sxth(rd: Reg, rn: Reg) -> u32 {
    0x1300_3C00 | ((rn as u32) << 5) | (rd as u32)
}
/// `sxtb xd, wn` — sign-extend byte to 64 bits. Clang: `sxtb x9, w10` =
/// 0x93401D49.
pub fn sxtb64(rd: Reg, rn: Reg) -> u32 {
    0x9340_1C00 | ((rn as u32) << 5) | (rd as u32)
}
/// `sxth xd, wn` — sign-extend halfword to 64 bits. Clang: `sxth x9, w10` =
/// 0x93403D49.
pub fn sxth64(rd: Reg, rn: Reg) -> u32 {
    0x9340_3C00 | ((rn as u32) << 5) | (rd as u32)
}
/// `sxtw xd, wn` — sign-extend word to 64 bits (i64.extend_i32_s /
/// i64.extend32_s). Clang: `sxtw x9, w10` = 0x93407D49.
pub fn sxtw(rd: Reg, rn: Reg) -> u32 {
    0x9340_7C00 | ((rn as u32) << 5) | (rd as u32)
}

/// `mov wd, wn` — architectural alias `orr wd, wzr, wn`.
pub fn mov_reg(rd: Reg, rn: Reg) -> u32 {
    orr(rd, WZR, rn)
}
/// `mov xd, xn` — `orr xd, xzr, xn`. Zeroes nothing; used to funnel a 64-bit
/// result to `x0`. Correct for i32 too: w-form producers zero the upper half.
pub fn mov_reg64(rd: Reg, rn: Reg) -> u32 {
    orr64(rd, XZR, rn)
}

/// `movz wd, #imm16` — zero the register and set bits [15:0].
pub fn movz(rd: Reg, imm16: u16) -> u32 {
    0x5280_0000 | ((imm16 as u32) << 5) | (rd as u32)
}

/// `movz wd, #imm16, lsl #(16*hw)` — zero the register and set the `hw`-th
/// halfword. The shifted form the leading write of [`mov_imm64`] needs when the
/// first non-zero halfword is NOT halfword 0 (e.g. f64 `-0.0` =
/// `0x8000_0000_0000_0000`).
pub fn movz_hw(rd: Reg, imm16: u16, hw: u8) -> u32 {
    movz(rd, imm16) | ((hw as u32) << 21)
}

/// `movk wd, #imm16, lsl #(16*hw)` — keep other bits, set the `hw`-th halfword.
pub fn movk(rd: Reg, imm16: u16, hw: u8) -> u32 {
    0x7280_0000 | ((hw as u32) << 21) | ((imm16 as u32) << 5) | (rd as u32)
}

/// `ret` (`ret x30`).
pub fn ret() -> u32 {
    0xD65F_03C0
}

/// The stack-pointer register operand (architectural number 31 in the
/// base-register position of a load/store or an add/sub-immediate, where 31
/// means SP rather than the zero register).
pub const SP: Reg = 31;

/// `str xt, [xn, #imm]` — 64-bit store, unsigned scaled offset. `imm` is a BYTE
/// offset that must be a multiple of 8 (the 64-bit access size); the encoded
/// `imm12` field is `imm/8`. Used to zero-init and write non-param local frame
/// slots (#851). Clang ground truth: `str x9, [sp, #8]` = 0xF90007E9.
pub fn str_x_imm(rt: Reg, rn: Reg, imm: u32) -> u32 {
    debug_assert!(imm.is_multiple_of(8), "str x offset must be 8-byte aligned");
    let imm12 = imm / 8;
    debug_assert!(imm12 < 0x1000, "str x offset out of unsigned-imm12 range");
    0xF900_0000 | (imm12 << 10) | ((rn as u32) << 5) | (rt as u32)
}

/// `ldr xt, [xn, #imm]` — 64-bit load, unsigned scaled offset (byte offset,
/// multiple of 8). The copy-semantics read of a non-param local frame slot
/// (#851): each `local.get` loads a FRESH register so a later `local.set` to the
/// same index cannot alias a value already on the stack. Clang ground truth:
/// `ldr x9, [sp, #8]` = 0xF94007E9.
pub fn ldr_x_imm(rt: Reg, rn: Reg, imm: u32) -> u32 {
    debug_assert!(imm.is_multiple_of(8), "ldr x offset must be 8-byte aligned");
    let imm12 = imm / 8;
    debug_assert!(imm12 < 0x1000, "ldr x offset out of unsigned-imm12 range");
    0xF940_0000 | (imm12 << 10) | ((rn as u32) << 5) | (rt as u32)
}

/// `sub xd, xn, #imm12` — 64-bit subtract of an unsigned 12-bit immediate (no
/// shift). Used to LOWER the stack pointer by the non-param-local frame size at
/// prologue. Clang ground truth: `sub sp, sp, #16` = 0xD10043FF.
pub fn sub_imm64(rd: Reg, rn: Reg, imm12: u32) -> u32 {
    debug_assert!(imm12 < 0x1000, "sub imm12 out of range");
    0xD100_0000 | (imm12 << 10) | ((rn as u32) << 5) | (rd as u32)
}

/// `add xd, xn, #imm12` — 64-bit add of an unsigned 12-bit immediate (no shift).
/// RAISES the stack pointer back at epilogue. Clang: `add sp, sp, #16` = 0x910043FF.
pub fn add_imm64(rd: Reg, rn: Reg, imm12: u32) -> u32 {
    debug_assert!(imm12 < 0x1000, "add imm12 out of range");
    0x9100_0000 | (imm12 << 10) | ((rn as u32) << 5) | (rd as u32)
}

/// `brk #imm16` — A64 breakpoint/trap. Used for wasm `unreachable` (#665) and
/// the m4 trunc-guard trap path: WASM §4.4.5 requires an unconditional trap,
/// the A64 analogue of Thumb-2 `udf #0` / RV32 `ebreak`.
pub fn brk(imm16: u16) -> u32 {
    0xD420_0000 | ((imm16 as u32) << 5)
}

/// `b.<cond> #(imm19*4)` — conditional branch, PC-relative in words. Used by
/// the m4 trunc domain guards to SKIP the `brk` trap when the operand is
/// proven in-range (`b.mi +2` hops exactly over the following `brk`). Clang
/// ground truth: `b.mi .+8` = 0x5400_0044 (imm19 = 2, cond = MI = 0x4).
pub fn bcond(cond: Cond, imm19: i32) -> u32 {
    0x5400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | cond.bcond_field()
}

/// `b #(imm26*4)` — unconditional PC-relative branch, offset in words (signed
/// 26-bit). Used by the void-block control lowering to reach a forward block-end
/// label. Clang ground truth: `b .+8` = 0x1400_0002 (imm26 = 2).
pub fn b_uncond(imm26: i32) -> u32 {
    0x1400_0000 | ((imm26 as u32) & 0x03FF_FFFF)
}

/// `blr xn` — branch-with-link to the address in `xn`, sets `x30`/LR. The
/// indirect-call primitive: `call_indirect` funnels its verified slot address
/// through this (#851). Clang ground truth: `blr x16` = 0xD63F_0200.
pub fn blr(rn: Reg) -> u32 {
    0xD63F_0000 | ((rn as u32) << 5)
}

/// `adrp xd, <sym>` — form the PC-relative address of the 4 KiB PAGE containing
/// `sym` (the low 12 bits come from a following `add xd, xd, :lo12:sym`). The
/// 21-bit page delta lives in `immlo` [30:29] + `immhi` [23:5]; emitting `adrp
/// xd, #0` and recording an `R_AARCH64_ADR_PREL_PG_HI21` relocation lets the
/// linker (or the differential harness's own resolver) fill it in.
///
/// This is the aarch64 answer to "how does the code reach a synth-EMITTED data
/// region": PC-relative + a link-time relocation, with NO dedicated base
/// register — so neither globals nor the funcref table adds a precondition
/// alongside `x28` (see `selector::LINMEM_BASE`). Clang: `adrp x16, sym` =
/// 0x9000_0010.
pub fn adrp(rd: Reg, imm21_pages: i32) -> u32 {
    let v = (imm21_pages as u32) & 0x1F_FFFF;
    0x9000_0000 | ((v & 0x3) << 29) | (((v >> 2) & 0x7_FFFF) << 5) | (rd as u32)
}

/// `adr xd, #imm21` — the PC-relative BYTE address `pc + imm21` (signed, ±1 MiB).
/// Same field split as [`adrp`] (`immlo` [30:29], `immhi` [23:5]) without the
/// page scaling and with bit 31 clear. The data-segment initializer
/// (`crate::data_init`) uses it to reach its record blob, which it places in
/// its OWN body right after the code — so no relocation is involved. Clang
/// ground truth: `adr x1, .+16` = 0x1000_0081.
pub fn adr(rd: Reg, imm21: i32) -> u32 {
    let v = (imm21 as u32) & 0x1F_FFFF;
    0x1000_0000 | ((v & 0x3) << 29) | (((v >> 2) & 0x7_FFFF) << 5) | (rd as u32)
}

/// `cmp wn, #imm12` — `subs wzr, wn, #imm12` (flags only). Compares against an
/// unsigned 12-bit immediate without burning a scratch register. Clang ground
/// truth: `cmp w17, #7` = 0x7100_1E3F.
///
/// RQ-61-IMMRANGE (#1072): the `debug_assert` below is COMPILED OUT in
/// release, where an out-of-range immediate shifts its overflow bits into the
/// `sh` field (bit 22) and beyond — measured: imm 4096 encoded 0x7140_023F =
/// `cmp w17, #0, lsl #12`, a silently wrong compare. Every in-tree caller is
/// bounded by a LOUD upstream decline, each tripped by a test: the br_table
/// chain index by `BR_TABLE_MAX_TARGETS` (selector,
/// `br_table_residuals_loud_decline_by_name`), the dispatch OOB guard's table
/// size by `substrate::plan`'s `MAX_TABLE_SLOTS`
/// (`oversized_table_declines`), and the type guard's expected class id by
/// the selector's `MAX_CLASS_ID` decline
/// (`call_indirect_declines_expected_class_id_past_cmp_imm12`) — the last was
/// UNGUARDED until #1072. A new caller must bound its immediate the same way.
pub fn cmp_imm(rn: Reg, imm12: u32) -> u32 {
    debug_assert!(imm12 < 0x1000, "cmp imm12 out of range");
    0x7100_0000 | (imm12 << 10) | ((rn as u32) << 5) | (WZR as u32)
}

/// `cmp xn, #imm12` — 64-bit form. Clang: `cmp x17, #7` = 0xF100_1E3F.
pub fn cmp_imm64(rn: Reg, imm12: u32) -> u32 {
    cmp_imm(rn, imm12) | SF64
}

/// `add xd, xn, wm, uxtw #shift` — [`add_ext_uxtw`] with a left-shift applied to
/// the zero-extended operand (extend-shift field [12:10], 0..=4). Used to scale a
/// zero-extended i32 table index by the slot size. Clang ground truth:
/// `add x16, x16, w9, uxtw #3` = 0x8B29_4E10.
///
/// RQ-61-IMMRANGE (#1072) reachability verdict: the `debug_assert` below is
/// compiled out in release (a shift of 5..=7 encodes an architecturally
/// UNDEFINED extend amount, and >= 8 overflows imm3 [12:10] into the option
/// field [15:13], mutating UXTW into a different extend), but the SOLE in-tree caller
/// is the `call_indirect` dispatch's index scale, which passes the LITERAL 3
/// (`TABLE_SLOT_BYTES = 8`); no module-derived value reaches this parameter.
/// A caller taking the shift from input must bound it with a loud decline
/// first, per the `cmp_imm` pattern above.
pub fn add_ext_uxtw_sh(rd: Reg, rn: Reg, rm: Reg, shift: u32) -> u32 {
    debug_assert!(shift <= 4, "uxtw extend-shift out of range");
    add_ext_uxtw(rd, rn, rm) | (shift << 10)
}

/// `bl #(imm26*4)` — branch-with-link, PC-relative in words (signed 26-bit),
/// sets `x30`/LR to the return address. WASM direct `call` lowers to `bl func_N`
/// (#851). When the callee's `.text` offset is not known at selection time (the
/// common case), emit `bl #0` (offset 0) and record an `R_AARCH64_CALL26`
/// relocation against the callee symbol; the linker patches the imm26 field.
/// Clang ground truth: `bl .+8` = 0x9400_0002 (imm26 = 2). The op is `b` with
/// bit 31 set (0x9400_0000 vs `b`'s 0x1400_0000).
pub fn bl(imm26: i32) -> u32 {
    0x9400_0000 | ((imm26 as u32) & 0x03FF_FFFF)
}

/// `stp x29, x30, [sp, #-16]!` — pre-indexed store-pair, the non-leaf function
/// prologue that saves FP/LR and lowers SP by 16 (staying 16-byte aligned). A
/// function that emits a `bl` clobbers `x30` and can no longer `ret` without
/// first preserving the incoming LR. Clang ground truth:
/// `stp x29, x30, [sp, #-16]!` = 0xA9BF7BFD.
pub fn stp_fp_lr_pre16() -> u32 {
    0xA9BF_7BFD
}

/// `ldp x29, x30, [sp], #16` — post-indexed load-pair, the matching non-leaf
/// epilogue: restore FP/LR and raise SP by 16. Emitted just before `ret`. Clang
/// ground truth: `ldp x29, x30, [sp], #16` = 0xA8C17BFD.
pub fn ldp_fp_lr_post16() -> u32 {
    0xA8C1_7BFD
}

/// `cbnz wt, #(imm19*4)` — compare-and-branch-if-nonzero, 32-bit form, offset in
/// words (signed 19-bit). WASM `br_if` branches when the popped i32 condition is
/// nonzero, so `cbnz w_cond, <block-end>` is the exact lowering. Clang ground
/// truth: `cbnz w9, .+8` = 0x3500_0049 (imm19 = 2, Rt = 9).
pub fn cbnz(rt: Reg, imm19: i32) -> u32 {
    0x3500_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt as u32)
}
/// `cbnz xt, #(imm19*4)` — 64-bit form (tests the FULL 64-bit register). #851:
/// the i64 div/rem divisor-zero guard MUST test all 64 bits — a 32-bit `cbnz w`
/// on a divisor like `0x1_0000_0000` (nonzero, low word 0) would falsely take
/// the "nonzero" path and let a divide-by-zero through. llvm-mc: `cbnz x2, #8`
/// = 0xB5000042 (= the w-form with SF64 set).
pub fn cbnz64(rt: Reg, imm19: i32) -> u32 {
    cbnz(rt, imm19) | SF64
}

/// `cbz wt, #(imm19*4)` — compare-and-branch-if-zero, 32-bit form. Symmetric
/// partner of [`cbnz`]; kept for completeness. Clang: `cbz w9, .+8` = 0x3400_0049.
pub fn cbz(rt: Reg, imm19: i32) -> u32 {
    0x3400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt as u32)
}

/// `bic wd, wn, wm` — AND with complement (`wd = wn & !wm`). Used by the
/// copysign lowering to clear the sign bit with the SAME mask register that
/// isolates the source sign (one materialized mask instead of two).
pub fn bic(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3(0x0A20_0000, rd, rn, rm)
}
/// `bic xd, xn, xm`
pub fn bic64(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    dp3_sf(0x0A20_0000, true, rd, rn, rm)
}

/// Materialize a 32-bit constant into `wd` with `movz` + optional `movk`.
/// Returns 1 or 2 words.
pub fn mov_imm32(rd: Reg, value: u32) -> Vec<u32> {
    let lo = (value & 0xFFFF) as u16;
    let hi = ((value >> 16) & 0xFFFF) as u16;
    let mut out = vec![movz(rd, lo)];
    if hi != 0 {
        out.push(movk(rd, hi, 1));
    }
    out
}

/// Materialize a 64-bit constant into `xd` with `movz` + up to three `movk`s.
/// Emits only the non-zero halfwords (a leading `movz` is always emitted so the
/// register is fully written even for value 0). `movz`/`movk` set the `sf` bit
/// via the 0x8000_0000 promotion the 32-bit `movz`/`movk` share.
pub fn mov_imm64(rd: Reg, value: u64) -> Vec<u32> {
    let hw = [
        (value & 0xFFFF) as u16,
        ((value >> 16) & 0xFFFF) as u16,
        ((value >> 32) & 0xFFFF) as u16,
        ((value >> 48) & 0xFFFF) as u16,
    ];
    // First non-zero halfword becomes the movz; if all zero, movz #0. The movz
    // MUST carry the halfword's shift (`lsl #(16*first)`) — a plain `movz`
    // would deposit it in halfword 0 (the latent m3 bug that hit every constant
    // whose low halfwords are all zero, e.g. f64 -0.0 = 0x8000_0000_0000_0000
    // and the 2^31 trunc-guard boundary 0x41E0_0000_0000_0000; clang ground
    // truth: `movz x0, #0x8000, lsl #48` = 0xD2F0_0000, not 0xD290_0000).
    let first = hw.iter().position(|&h| h != 0).unwrap_or(0);
    let mut out = vec![movz_hw(rd, hw[first], first as u8) | SF64];
    for (i, &h) in hw.iter().enumerate() {
        if i != first && h != 0 {
            out.push(movk(rd, h, i as u8) | SF64);
        }
    }
    out
}

// ===========================================================================
// #851 — linear-memory load/store (unsigned-offset addressing form).
//
// WASM linear-memory ops lower to A64 LDR/STR against a base register plus the
// static `memarg` byte offset. All encodings below are the "unsigned offset"
// form `<op> Rt, [Xn, #imm12*size]`: the shared `LDR/STR (immediate, unsigned
// offset)` family, where the `size` field [31:30] selects the access width
// (00=byte, 01=half, 10=word, 11=dword) and `opc` [23:22] selects load vs store
// vs signed-load, and the 12-bit immediate is SCALED by the access size. Ground
// truth from `clang -target aarch64-linux-gnu` (see the `mem_*` tests).
//
// The `imm12` is the byte offset RIGHT-SHIFTED by the size-log2 (`str w,[x0,#16]`
// → imm12 = 4). The caller is responsible for verifying the offset is a multiple
// of the access size and fits in 12 bits (else it must materialize the address).
// ===========================================================================

/// A `LDR/STR (immediate, unsigned offset)` word. `base` carries size[31:30] +
/// opc[23:22] + the fixed `0x3900_0000` load/store bit; `imm12` is the
/// size-scaled offset (already divided by the access size), `rn` the base, `rt`
/// the data register.
fn ldst_uimm(base: u32, imm12: u32, rn: Reg, rt: Reg) -> u32 {
    base | ((imm12 & 0xFFF) << 10) | ((rn as u32) << 5) | (rt as u32)
}

/// `str wt, [xn, #imm12*4]` — store 32-bit word.
pub fn str_w(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xB900_0000, imm12, rn, rt)
}
/// `ldr wt, [xn, #imm12*4]` — load 32-bit word (zero-extended into x).
pub fn ldr_w(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xB940_0000, imm12, rn, rt)
}
/// `str xt, [xn, #imm12*8]` — store 64-bit doubleword.
pub fn str_x(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xF900_0000, imm12, rn, rt)
}
/// `ldr xt, [xn, #imm12*8]` — load 64-bit doubleword.
pub fn ldr_x(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xF940_0000, imm12, rn, rt)
}
/// `strh wt, [xn, #imm12*2]` — store low 16 bits.
pub fn strh(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x7900_0000, imm12, rn, rt)
}
/// `ldrh wt, [xn, #imm12*2]` — load 16 bits, zero-extended.
pub fn ldrh(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x7940_0000, imm12, rn, rt)
}
/// `strb wt, [xn, #imm12]` — store low 8 bits.
pub fn strb(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x3900_0000, imm12, rn, rt)
}
/// `ldrb wt, [xn, #imm12]` — load 8 bits, zero-extended.
pub fn ldrb(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x3940_0000, imm12, rn, rt)
}
/// `ldrsb wt, [xn, #imm12]` — load 8 bits, SIGN-extended to 32.
pub fn ldrsb_w(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x39C0_0000, imm12, rn, rt)
}
/// `ldrsh wt, [xn, #imm12*2]` — load 16 bits, SIGN-extended to 32.
pub fn ldrsh_w(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x79C0_0000, imm12, rn, rt)
}
/// `ldrsb xt, [xn, #imm12]` — load 8 bits, SIGN-extended to 64.
pub fn ldrsb_x(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x3980_0000, imm12, rn, rt)
}
/// `ldrsh xt, [xn, #imm12*2]` — load 16 bits, SIGN-extended to 64.
pub fn ldrsh_x(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0x7980_0000, imm12, rn, rt)
}
/// `ldrsw xt, [xn, #imm12*4]` — load 32 bits, SIGN-extended to 64.
pub fn ldrsw(rt: Reg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xB980_0000, imm12, rn, rt)
}

/// `add xd, xn, wm, uxtw` — 64-bit add of `xn` and the zero-extended 32-bit
/// `wm` (the WASM address operand is an unsigned i32, so `uxtw` gives the
/// architecturally-correct 33-bit-clean effective address). Extend option UXTW
/// = 0b010 at [15:13], shift amount 0. Ground truth: `add x2,x0,w1,uxtw` =
/// 0x8B21_4002.
pub fn add_ext_uxtw(rd: Reg, rn: Reg, rm: Reg) -> u32 {
    0x8B20_4000 | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32)
}

// ===========================================================================
// Milestone 3 — scalar floating point (V/D/S register file).
//
// A64 keeps floats in a SEPARATE register file (V0..V31; the `s`/`d` views are
// the low 32/64 bits). Data-processing float ops name V registers by number in
// the same [20:16]/[9:5]/[4:0] fields as the integer forms, but the opcode's
// `ftype` field at bits [23:22] selects single (00) vs double (01) precision —
// NOT the `sf` bit. `FMOV` between the GP and FP files is the only bridge.
//
// Every base below is derived from `clang -target aarch64-linux-gnu` ground
// truth (see the `fp_*` tests): assemble the mnemonic, read the 32-bit word,
// subtract the operand fields.
//
// SOUNDNESS: the float→int truncations that TRAP in WASM on out-of-range /NaN
// (`i32.trunc_f32_s` and friends) are NOT encoded here — A64 `FCVTZS`/`FCVTZU`
// SATURATE instead of trapping (the #709 "more-total-than-WASM" class), so the
// selector loud-declines them rather than emit a silently-wrong saturating
// result. Only the total, non-trapping float ops live here.
// ===========================================================================

/// A float register operand (`0..=31`; the `s`/`d` view is width-selected by the
/// op's `ftype` field, not by the register number).
pub type FReg = u8;

/// A two-source float data-processing op (`Fd = Fn OP Fm`). `base` is the 32-bit
/// single-precision opcode with all operand fields zero; the double-precision
/// twin sets `ftype=01` (bit 22).
fn fp3(base: u32, rd: FReg, rn: FReg, rm: FReg) -> u32 {
    base | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32)
}
/// A one-source float op (`Fd = OP Fn`).
fn fp2(base: u32, rd: FReg, rn: FReg) -> u32 {
    base | ((rn as u32) << 5) | (rd as u32)
}

/// `fadd sd, sn, sm`
pub fn fadd_s(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E20_2800, rd, rn, rm)
}
/// `fsub sd, sn, sm`
pub fn fsub_s(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E20_3800, rd, rn, rm)
}
/// `fmul sd, sn, sm`
pub fn fmul_s(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E20_0800, rd, rn, rm)
}
/// `fdiv sd, sn, sm`
pub fn fdiv_s(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E20_1800, rd, rn, rm)
}
/// `fadd dd, dn, dm`
pub fn fadd_d(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E60_2800, rd, rn, rm)
}
/// `fsub dd, dn, dm`
pub fn fsub_d(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E60_3800, rd, rn, rm)
}
/// `fmul dd, dn, dm`
pub fn fmul_d(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E60_0800, rd, rn, rm)
}
/// `fdiv dd, dn, dm`
pub fn fdiv_d(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E60_1800, rd, rn, rm)
}

/// `fabs sd, sn`
pub fn fabs_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E20_C000, rd, rn)
}
/// `fneg sd, sn`
pub fn fneg_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E21_4000, rd, rn)
}
/// `fsqrt sd, sn`
pub fn fsqrt_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E21_C000, rd, rn)
}
/// `fabs dd, dn`
pub fn fabs_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E60_C000, rd, rn)
}
/// `fneg dd, dn`
pub fn fneg_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E61_4000, rd, rn)
}
/// `fsqrt dd, dn`
pub fn fsqrt_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E61_C000, rd, rn)
}

/// `fcmp sn, sm` — sets NZCV (unordered ⇒ C=1,V=1). The WASM float predicate is
/// then materialized with a `cset` of the clang-matched condition (see selector).
pub fn fcmp_s(rn: FReg, rm: FReg) -> u32 {
    0x1E20_2000 | ((rm as u32) << 16) | ((rn as u32) << 5)
}
/// `fcmp dn, dm`
pub fn fcmp_d(rn: FReg, rm: FReg) -> u32 {
    0x1E60_2000 | ((rm as u32) << 16) | ((rn as u32) << 5)
}

// ---------------------------------------------------------------------------
// Milestone 4 — min/max + guarded trapping truncation.
//
// `FMIN`/`FMAX` (NOT the `NM` variants) implement IEEE 754-2019
// minimum/maximum: either-NaN ⇒ NaN, and -0.0 < +0.0 — EXACTLY WASM
// `f{32,64}.{min,max}` semantics (`FMINNM`/`FMAXNM` are minNum/maxNum, which
// RETURN THE NUMBER when one operand is NaN — the wrong semantics). Verified
// by execution against wasmtime in aarch64_m4_trunc_minmax_538_differential.py
// (NaN + ±0 matrix), not assumed.
//
// `FCVTZS`/`FCVTZU` SATURATE on out-of-range/NaN where WASM TRAPS (#709), so
// they are ONLY emitted behind the selector's fcmp+b.cond+brk domain guard —
// on the guarded path every reachable input is in-range, where the two
// semantics agree.
// ---------------------------------------------------------------------------

/// `fmin sd, sn, sm` — IEEE 754-2019 minimum (NaN-propagating, -0 < +0).
pub fn fmin_s(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E20_5800, rd, rn, rm)
}
/// `fmax sd, sn, sm` — IEEE 754-2019 maximum (NaN-propagating, -0 < +0).
pub fn fmax_s(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E20_4800, rd, rn, rm)
}
/// `fmin dd, dn, dm`
pub fn fmin_d(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E60_5800, rd, rn, rm)
}
/// `fmax dd, dn, dm`
pub fn fmax_d(rd: FReg, rn: FReg, rm: FReg) -> u32 {
    fp3(0x1E60_4800, rd, rn, rm)
}

/// `fcvtzs wd, sn` — f32 → signed i32, round-toward-zero. SATURATES: emit only
/// behind the trunc domain guard.
pub fn fcvtzs_w_from_s(rd: Reg, rn: FReg) -> u32 {
    fp2(0x1E38_0000, rd, rn)
}
/// `fcvtzu wd, sn` — f32 → unsigned i32, round-toward-zero. Saturating; guarded.
pub fn fcvtzu_w_from_s(rd: Reg, rn: FReg) -> u32 {
    fp2(0x1E39_0000, rd, rn)
}
/// `fcvtzs wd, dn` — f64 → signed i32, round-toward-zero. Saturating; guarded.
pub fn fcvtzs_w_from_d(rd: Reg, rn: FReg) -> u32 {
    fp2(0x1E78_0000, rd, rn)
}
/// `fcvtzu wd, dn` — f64 → unsigned i32, round-toward-zero. Saturating; guarded.
pub fn fcvtzu_w_from_d(rd: Reg, rn: FReg) -> u32 {
    fp2(0x1E79_0000, rd, rn)
}

// #782a: the 64-bit-destination (`x`) FCVTZ forms (sf=1). The saturating
// behavior (NaN → 0, out-of-range → INT64_MIN/MAX / 0/UINT64_MAX) that the
// TRAPPING trunc lowerings must guard against is EXACTLY the WASM §4.3.2
// `trunc_sat` semantics, so the i64 trunc_sat lowerings emit these bare.
/// `fcvtzs xd, sn` — f32 → signed i64, round-toward-zero, saturating.
pub fn fcvtzs_x_from_s(rd: Reg, rn: FReg) -> u32 {
    fp2(0x9E38_0000, rd, rn)
}
/// `fcvtzu xd, sn` — f32 → unsigned i64, round-toward-zero, saturating.
pub fn fcvtzu_x_from_s(rd: Reg, rn: FReg) -> u32 {
    fp2(0x9E39_0000, rd, rn)
}
/// `fcvtzs xd, dn` — f64 → signed i64, round-toward-zero, saturating.
pub fn fcvtzs_x_from_d(rd: Reg, rn: FReg) -> u32 {
    fp2(0x9E78_0000, rd, rn)
}
/// `fcvtzu xd, dn` — f64 → unsigned i64, round-toward-zero, saturating.
pub fn fcvtzu_x_from_d(rd: Reg, rn: FReg) -> u32 {
    fp2(0x9E79_0000, rd, rn)
}

/// `fmov sd, wn` — reinterpret the 32-bit GP register `wn` into `sd` (no numeric
/// conversion). Bridges the GP→FP files; used for `f32.reinterpret_i32`, moving a
/// materialized f32 const bit-pattern into an S register, and float param setup.
pub fn fmov_s_from_w(rd: FReg, rn: Reg) -> u32 {
    fp2(0x1E27_0000, rd, rn)
}
/// `fmov wd, sn` — reinterpret `sn`'s 32 bits into GP `wd` (`i32.reinterpret_f32`,
/// and funneling a float result to `w0`).
pub fn fmov_w_from_s(rd: Reg, rn: FReg) -> u32 {
    fp2(0x1E26_0000, rd, rn)
}
/// `fmov dd, xn` — reinterpret 64-bit GP `xn` into `dd` (`f64.reinterpret_i64`).
pub fn fmov_d_from_x(rd: FReg, rn: Reg) -> u32 {
    fp2(0x9E67_0000, rd, rn)
}
/// `fmov xd, dn` — reinterpret `dn` into GP `xd` (`i64.reinterpret_f64`, and
/// funneling an f64 result to `x0`).
pub fn fmov_x_from_d(rd: Reg, rn: FReg) -> u32 {
    fp2(0x9E66_0000, rd, rn)
}
/// `fmov sd, sn` — copy between S registers.
pub fn fmov_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E20_4000, rd, rn)
}
/// `fmov dd, dn` — copy between D registers.
pub fn fmov_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E60_4000, rd, rn)
}

// ---------------------------------------------------------------------------
// #851 — the two SIMD (Advanced-SIMD) ops used to synthesize a scalar popcount
// (A64 has no scalar POPCNT). The sequence is:
//   fmov d_n, x/w_a        (move the integer into the low lane of a V register)
//   cnt  v_n.8b, v_n.8b    (per-BYTE population count into 8 byte lanes)
//   addv b_n, v_n.8b       (horizontal ADD of the 8 byte counts → one byte)
//   fmov w_d, s_n          (move the scalar result back to a GP register)
// For an i32 input, `fmov s_n, w_a` writes only the low 32 bits and zeroes the
// rest of the V register, so `cnt.8b` sees 4 value bytes + 4 zero bytes — the
// count is correct without masking. For i64, `fmov d_n, x_a` fills 8 bytes.
// clang/llvm-mc ground truth:
//   cnt v0.8b, v0.8b = 0x0E205800   addv b0, v0.8b = 0x0E31B800

/// `cnt vd.8b, vn.8b` — per-byte population count (8 byte lanes).
pub fn cnt_8b(rd: FReg, rn: FReg) -> u32 {
    0x0E20_5800 | ((rn as u32) << 5) | (rd as u32)
}
/// `addv bd, vn.8b` — horizontal add of the 8 byte lanes into scalar byte `bd`.
pub fn addv_8b(rd: FReg, rn: FReg) -> u32 {
    0x0E31_B800 | ((rn as u32) << 5) | (rd as u32)
}

/// `fcvt dd, sn` — single→double (`f64.promote_f32`). Exact, never traps.
pub fn fcvt_d_from_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E22_C000, rd, rn)
}
/// `fcvt sd, dn` — double→single (`f32.demote_f64`). Round-to-nearest, never
/// traps (overflow ⇒ ±inf, matching WASM demote).
pub fn fcvt_s_from_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E62_4000, rd, rn)
}

/// `scvtf sd, wn` — signed i32 → f32 (`f32.convert_i32_s`). Total.
pub fn scvtf_s_from_w(rd: FReg, rn: Reg) -> u32 {
    fp2(0x1E22_0000, rd, rn)
}
/// `ucvtf sd, wn` — unsigned i32 → f32 (`f32.convert_i32_u`). Total.
pub fn ucvtf_s_from_w(rd: FReg, rn: Reg) -> u32 {
    fp2(0x1E23_0000, rd, rn)
}
/// `scvtf dd, wn` — signed i32 → f64 (`f64.convert_i32_s`). Exact, total.
pub fn scvtf_d_from_w(rd: FReg, rn: Reg) -> u32 {
    fp2(0x1E62_0000, rd, rn)
}
/// `ucvtf dd, wn` — unsigned i32 → f64 (`f64.convert_i32_u`). Exact, total.
pub fn ucvtf_d_from_w(rd: FReg, rn: Reg) -> u32 {
    fp2(0x1E63_0000, rd, rn)
}

// ---------------------------------------------------------------------------
// v0.54 L2 (#851) — the 64-bit-SOURCE integer→float converts (`sf` = 1). Same
// opcodes as the `w`-source forms above with bit 31 set, exactly as the
// `sdiv`/`sdiv64` pair. All four are TOTAL (every i64 has a nearest f32/f64;
// f32 rounds, f64 rounds above 2^53 — both round-to-nearest-even, which is
// WASM §4.3.2 `convert` semantics). Ground truth from
// `clang -target aarch64-linux-gnu` (see `fp_convert_i64_encodings_match_clang`).
// ---------------------------------------------------------------------------

/// `scvtf sd, xn` — signed i64 → f32 (`f32.convert_i64_s`). Total.
pub fn scvtf_s_from_x(rd: FReg, rn: Reg) -> u32 {
    scvtf_s_from_w(rd, rn) | SF64
}
/// `ucvtf sd, xn` — unsigned i64 → f32 (`f32.convert_i64_u`). Total.
pub fn ucvtf_s_from_x(rd: FReg, rn: Reg) -> u32 {
    ucvtf_s_from_w(rd, rn) | SF64
}
/// `scvtf dd, xn` — signed i64 → f64 (`f64.convert_i64_s`). Total.
pub fn scvtf_d_from_x(rd: FReg, rn: Reg) -> u32 {
    scvtf_d_from_w(rd, rn) | SF64
}
/// `ucvtf dd, xn` — unsigned i64 → f64 (`f64.convert_i64_u`). Total.
pub fn ucvtf_d_from_x(rd: FReg, rn: Reg) -> u32 {
    ucvtf_d_from_w(rd, rn) | SF64
}

// ---------------------------------------------------------------------------
// v0.54 L2 (#851) — `FRINT<mode>`, the float→float round-to-integral family
// that implements WASM `ceil`/`floor`/`trunc`/`nearest`.
//
// SEMANTICS (why these four and not the FPCR-rounding `FRINTI`/`FRINTX`): each
// FRINT variant pins its rounding mode in the OPCODE, so the lowering does not
// depend on the ambient FPCR.RMode the embedder happens to have set.
//   * `FRINTP` = round toward +inf   = WASM `ceil`
//   * `FRINTM` = round toward -inf   = WASM `floor`
//   * `FRINTZ` = round toward zero   = WASM `trunc`
//   * `FRINTN` = round to nearest, TIES TO EVEN = WASM `nearest` (§4.3.3
//     `fnearest` is roundTiesToEven — NOT ties-away, which would be `FRINTA`).
// All four are TOTAL (no WASM trap, no A64 exception): ±inf and NaN pass
// through (NaN quieted), and -0.5 <= x < 0 yields -0.0 for `nearest`/`ceil`
// exactly as WASM requires. Execution-verified against wasmtime over a
// halfway/tie + ±0 + ±inf + NaN table in
// `scripts/repro/aarch64_float_completion_851_differential.py` — the
// ties-to-even claim is CHECKED, not assumed.
// ---------------------------------------------------------------------------

/// `frintp sd, sn` — round toward +inf (WASM `f32.ceil`).
pub fn frintp_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E24_C000, rd, rn)
}
/// `frintm sd, sn` — round toward -inf (WASM `f32.floor`).
pub fn frintm_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E25_4000, rd, rn)
}
/// `frintz sd, sn` — round toward zero (WASM `f32.trunc`).
pub fn frintz_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E25_C000, rd, rn)
}
/// `frintn sd, sn` — round to nearest, ties to EVEN (WASM `f32.nearest`).
pub fn frintn_s(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E24_4000, rd, rn)
}
/// `frintp dd, dn` — WASM `f64.ceil`.
pub fn frintp_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E64_C000, rd, rn)
}
/// `frintm dd, dn` — WASM `f64.floor`.
pub fn frintm_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E65_4000, rd, rn)
}
/// `frintz dd, dn` — WASM `f64.trunc`.
pub fn frintz_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E65_C000, rd, rn)
}
/// `frintn dd, dn` — WASM `f64.nearest` (ties to even).
pub fn frintn_d(rd: FReg, rn: FReg) -> u32 {
    fp2(0x1E64_4000, rd, rn)
}

// ---------------------------------------------------------------------------
// v0.54 L2 (#851) — `LDR/STR (SIMD&FP, immediate, unsigned offset)`: the
// linear-memory access forms for f32/f64. Same shape as the GP
// [`ldst_uimm`] family (size[31:30] + opc[23:22] + scaled imm12), with the
// V-register bit 26 set, so an `s`/`d` register is the data operand.
//
// WIDTH: `ldr s` / `str s` move exactly 4 bytes (imm12 scaled by 4); `ldr d` /
// `str d` exactly 8 (scaled by 8). `ldr s` ZEROES the rest of the V register,
// so a subsequently-read `d` view is clean — but the selector never relies on
// that: widths are carried by the op, as everywhere else in this backend.
//
// SOUNDNESS: like the GP forms these are emitted only AFTER the #865 bounds
// check has proven `uxtw(addr) + offset + size <= limit` (or trapped) — an FP
// access is bounds-checked by exactly the same `form_ea` path.
// ---------------------------------------------------------------------------

/// `ldr st, [xn, #imm12*4]` — load 32 bits into the `s` view of `V<t>`.
pub fn ldr_s(rt: FReg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xBD40_0000, imm12, rn, rt)
}
/// `str st, [xn, #imm12*4]` — store the low 32 bits of `V<t>`.
pub fn str_s(rt: FReg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xBD00_0000, imm12, rn, rt)
}
/// `ldr dt, [xn, #imm12*8]` — load 64 bits into the `d` view of `V<t>`.
pub fn ldr_d(rt: FReg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xFD40_0000, imm12, rn, rt)
}
/// `str dt, [xn, #imm12*8]` — store the low 64 bits of `V<t>`.
pub fn str_d(rt: FReg, rn: Reg, imm12: u32) -> u32 {
    ldst_uimm(0xFD00_0000, imm12, rn, rt)
}

/// Append a 32-bit instruction word to a little-endian byte buffer.
pub fn emit(buf: &mut Vec<u8>, word: u32) {
    buf.extend_from_slice(&word.to_le_bytes());
}

/// `stp xt, xt2, [xn, #imm]` — 64-bit store-pair, signed offset (`imm` is a
/// BYTE offset, a multiple of 8 in `-512..=504`). RQ-92-A64REGLOCAL: saves a
/// pair of callee-saved register homes in the frame. Clang ground truth:
/// `stp x19, x20, [sp, #16]` = 0xA90153F3.
pub fn stp_x(rt: Reg, rt2: Reg, rn: Reg, imm: u32) -> u32 {
    debug_assert!(imm.is_multiple_of(8), "stp offset must be 8-byte aligned");
    debug_assert!(imm / 8 < 64, "stp offset out of signed-imm7 range");
    0xA900_0000 | ((imm / 8) << 15) | ((rt2 as u32) << 10) | ((rn as u32) << 5) | (rt as u32)
}

/// `ldp xt, xt2, [xn, #imm]` — the matching load-pair. Clang ground truth:
/// `ldp x19, x20, [sp, #16]` = 0xA94153F3.
pub fn ldp_x(rt: Reg, rt2: Reg, rn: Reg, imm: u32) -> u32 {
    debug_assert!(imm.is_multiple_of(8), "ldp offset must be 8-byte aligned");
    debug_assert!(imm / 8 < 64, "ldp offset out of signed-imm7 range");
    0xA940_0000 | ((imm / 8) << 15) | ((rt2 as u32) << 10) | ((rn as u32) << 5) | (rt as u32)
}

/// RQ-92-A64REGLOCAL: if `word` is a single instruction whose ONLY use of
/// bits `[4:0]` is its destination register and that register is `old`,
/// return the same instruction writing `new` instead; otherwise `None`.
///
/// Recognized, by encoding class (Arm ARM C4.1):
/// - data processing, register (`op0 = x101`): add/sub, logical, shifts,
///   multiply/divide, `clz`/`rbit`, `csel`/`cset`. Conditional compare is in
///   this class and is REFUSED: its bits `[4:0]` are flags, not a register.
/// - load register, unsigned immediate (integer `ldr`/`ldrb`/`ldrh`/`ldrs*`):
///   bits `[4:0]` are `Rt`, the loaded register. Stores are refused (`Rt` is
///   a source there), as are the SIMD&FP forms.
/// - `movz`/`movn` (a one-instruction constant). `movk` is refused: it reads
///   its destination.
///
/// The caller must know `old` is dead after `word` (the selector's popped
/// temp); this function only proves the rewrite keeps the instruction's
/// sources.
pub fn retarget_rd(word: u32, old: Reg, new: Reg) -> Option<u32> {
    if new > 30 || old > 30 || (word & 0x1F) != old as u32 {
        return None;
    }
    let data_reg = (word >> 25) & 0x7 == 0b101;
    let cond_compare = (word >> 21) & 0xFF == 0b1101_0010;
    // The add/sub-with-carry row (28:21 = 11010000) also holds RMIF and
    // SETF8/SETF16, whose bits [4:0] are a flag mask or a fixed pattern.
    // ADC/SBC themselves have bits [15:10] all zero.
    let carry_row_not_adc = (word >> 21) & 0xFF == 0b1101_0000 && (word >> 10) & 0x3F != 0;
    // size(31:30) 111(29:27) V(26)=0 01(25:24) opc(23:22) — opc 00 is a store,
    // and size 11 with opc 10 is PRFM, whose bits [4:0] are the prefetch op.
    let prfm = (word >> 30) == 0b11 && (word >> 22) & 0x3 == 0b10;
    let int_load_uimm = (word >> 24) & 0x3F == 0b11_1001 && (word >> 22) & 0x3 != 0 && !prfm;
    // sf(31) opc(30:29) 100101(28:23) — opc 00 movn, 10 movz, 11 movk.
    let move_wide = (word >> 23) & 0x3F == 0b10_0101;
    let movz_movn = move_wide && matches!((word >> 29) & 0x3, 0b00 | 0b10);
    if (data_reg && !cond_compare && !carry_row_not_adc) || int_load_uimm || movz_movn {
        Some((word & !0x1F) | new as u32)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // RQ-92-A64REGLOCAL. Ground truth from `clang -arch arm64` (Apple clang,
    // 2026-12-08), disassembled with llvm-objdump.
    #[test]
    fn stp_ldp_pair_forms_match_clang() {
        assert_eq!(stp_x(19, 20, SP, 16), 0xA901_53F3);
        assert_eq!(ldp_x(19, 20, SP, 16), 0xA941_53F3);
        assert_eq!(stp_x(21, 22, SP, 496), 0xA91F_5BF5);
        assert_eq!(ldp_x(27, 19, SP, 0), 0xA940_4FFB);
    }

    #[test]
    fn retarget_rd_rewrites_only_a_pure_destination() {
        // add w9, w9, w10 -> add w19, w9, w10 (sources kept)
        assert_eq!(retarget_rd(add(9, 9, 10), 9, 19), Some(0x0B0A_0133));
        // ldrb w10, [x10] -> ldrb w19, [x10]
        assert_eq!(retarget_rd(0x3940_014A, 10, 19), Some(0x3940_0153));
        // ldrsw x9, [x9, #8] -> ldrsw x19, [x9, #8]
        assert_eq!(retarget_rd(0xB980_0929, 9, 19), Some(0xB980_0933));
        // cset w9, lo -> cset w19, lo
        assert_eq!(retarget_rd(cset(9, Cond::Lo), 9, 19), Some(0x1A9F_27F3));
        // mov w9, #4 (movz) -> mov w19, #4
        assert_eq!(retarget_rd(movz(9, 4), 9, 19), Some(0x5280_0093));
        // udiv / clz
        assert_eq!(retarget_rd(0x1ACA_0929, 9, 19), Some(0x1ACA_0933));
        assert_eq!(retarget_rd(0x5AC0_1129, 9, 19), Some(0x5AC0_1133));
        // mov x9, x19 (orr) -> mov x20, x19
        assert_eq!(
            retarget_rd(mov_reg64(9, 19), 9, 20),
            Some(mov_reg64(20, 19))
        );
        // REFUSED: the word does not write `old`.
        assert_eq!(retarget_rd(add(10, 9, 10), 9, 19), None);
        // REFUSED: a store's Rt is a source (str w9, [x10]).
        assert_eq!(retarget_rd(0xB900_0149, 9, 19), None);
        // REFUSED: ccmp w9, w10, #9, eq — bits [4:0] are flags.
        assert_eq!(retarget_rd(0x7A4A_0129, 9, 19), None);
        // REFUSED: movk reads its destination.
        assert_eq!(retarget_rd(movk(9, 1, 1), 9, 19), None);
        // REFUSED: a branch, a compare-and-branch, an FP load.
        assert_eq!(retarget_rd(cbnz(9, 2), 9, 19), None);
        assert_eq!(retarget_rd(ldr_d(9, 10, 0), 9, 19), None);
        // REFUSED: prfm pldl1keep, [x10] (bits [4:0] = prefetch op 0 = "x0"),
        // setf8 w9 (fixed 0b01101 = "x13"), rmif x9, #1, #9 (flag mask).
        assert_eq!(retarget_rd(0xF980_0140, 0, 19), None);
        assert_eq!(retarget_rd(0x3A00_092D, 13, 19), None);
        assert_eq!(retarget_rd(0xBA00_8529, 9, 19), None);
        // REFUSED: SP/ZR as either register.
        assert_eq!(retarget_rd(add(9, 9, 10), 9, 31), None);
    }

    // Ground truth from `clang -target aarch64-linux-gnu` (see the #538 build log).
    #[test]
    fn encodings_match_clang() {
        assert_eq!(add(0, 0, 1), 0x0B01_0000);
        assert_eq!(sub(2, 3, 4), 0x4B04_0062);
        assert_eq!(mul(5, 6, 7), 0x1B07_7CC5);
        assert_eq!(and(0, 1, 2), 0x0A02_0020);
        assert_eq!(orr(3, 4, 5), 0x2A05_0083);
        assert_eq!(eor(6, 7, 0), 0x4A00_00E6);
        assert_eq!(movz(9, 5), 0x5280_00A9);
        assert_eq!(movk(9, 1, 1), 0x72A0_0029);
        assert_eq!(mov_reg(0, 9), 0x2A09_03E0);
        assert_eq!(ret(), 0xD65F_03C0);
    }

    /// #851 lane L3 — the `call_indirect` + globals addressing primitives.
    /// Ground truth from `clang -c -target aarch64-linux-gnu` on:
    /// ```text
    ///   adrp x16, sym            -> 90000010
    ///   add  x16, x16, #0        -> 91000210
    ///   add  x16, x16, w9, uxtw #3 -> 8b294e10
    ///   ldr  w17, [x16]          -> b9400211
    ///   cmp  w17, #7             -> 71001e3f
    ///   cmp  x17, #7             -> f1001e3f
    ///   blr  x16                 -> d63f0200
    ///   adrp x0, sym             -> 90000000
    /// ```
    #[test]
    fn indirect_and_globals_encodings_match_clang() {
        assert_eq!(adrp(16, 0), 0x9000_0010);
        assert_eq!(adrp(0, 0), 0x9000_0000);
        assert_eq!(add_imm64(16, 16, 0), 0x9100_0210);
        assert_eq!(add_ext_uxtw_sh(16, 16, 9, 3), 0x8B29_4E10);
        assert_eq!(ldr_w(17, 16, 0), 0xB940_0211);
        assert_eq!(cmp_imm(17, 7), 0x7100_1E3F);
        assert_eq!(cmp_imm64(17, 7), 0xF100_1E3F);
        assert_eq!(blr(16), 0xD63F_0200);
    }

    /// The `adrp` page-delta immediate splits ACROSS two disjoint fields —
    /// `immlo`[30:29] and `immhi`[23:5] — so a naive contiguous placement is
    /// silently wrong for every delta ≥ 1. A relocation normally supplies the
    /// delta, but the harness/linker patches these same fields, so the split
    /// must be pinned. Ground truth (capstone `CS_ARCH_ARM64` decode of the
    /// literal word):
    /// ```text
    ///   0xF0000000 -> adrp x0, #0x3000      (3 pages: immlo=3, immhi=0)
    ///   0x90000020 -> adrp x0, #0x4000      (4 pages: immlo=0, immhi=1)
    ///   0xF0FFFFE0 -> adrp x0, #-0x1000     (-1 page: all field bits set)
    /// ```
    #[test]
    fn adrp_page_delta_splits_immlo_immhi() {
        assert_eq!(adrp(0, 3), 0xF000_0000);
        assert_eq!(adrp(0, 4), 0x9000_0020);
        assert_eq!(adrp(0, -1), 0xF0FF_FFE0);
    }

    // #851 — divide / multiply-subtract / SIMD popcount building blocks.
    // Ground truth from `llvm-mc -triple=aarch64 -show-encoding`.
    #[test]
    fn divrem_and_popcnt_encodings_match_llvm_mc() {
        // sdiv w0,w1,w2 = [0x20,0x0c,0xc2,0x1a]  (LE) → 0x1AC20C20
        assert_eq!(sdiv(0, 1, 2), 0x1AC2_0C20);
        // udiv w0,w1,w2 = 0x1AC20820
        assert_eq!(udiv(0, 1, 2), 0x1AC2_0820);
        // msub w0,w1,w2,w3 = 0x1B028C20
        assert_eq!(msub(0, 1, 2, 3), 0x1B02_8C20);
        // x-forms set SF64 (bit 31)
        assert_eq!(sdiv64(0, 1, 2), 0x9AC2_0C20);
        assert_eq!(udiv64(0, 1, 2), 0x9AC2_0820);
        assert_eq!(msub64(0, 1, 2, 3), 0x9B02_8C20);
        // cnt v0.8b, v0.8b = 0x0E205800
        assert_eq!(cnt_8b(0, 0), 0x0E20_5800);
        // addv b0, v0.8b = 0x0E31B800
        assert_eq!(addv_8b(0, 0), 0x0E31_B800);
    }

    #[test]
    fn mov_imm32_uses_movz_then_movk() {
        assert_eq!(mov_imm32(0, 5), vec![movz(0, 5)]);
        assert_eq!(mov_imm32(0, 0x1234), vec![movz(0, 0x1234)]);
        assert_eq!(
            mov_imm32(3, 0x0001_2345),
            vec![movz(3, 0x2345), movk(3, 1, 1)]
        );
    }

    // #851 non-param-local frame ops. Ground truth from
    // `clang -target aarch64-linux-gnu` (assemble, objdump, read the word).
    #[test]
    fn local_frame_encodings_match_clang() {
        // str x9, [sp]        = f90003e9 ; str x9, [sp, #8]  = f90007e9
        assert_eq!(str_x_imm(9, SP, 0), 0xF900_03E9);
        assert_eq!(str_x_imm(9, SP, 8), 0xF900_07E9);
        // str xzr, [sp]       = f90003ff ; str xzr, [sp, #16] = f9000bff
        assert_eq!(str_x_imm(XZR, SP, 0), 0xF900_03FF);
        assert_eq!(str_x_imm(XZR, SP, 16), 0xF900_0BFF);
        // ldr x9, [sp]        = f94003e9 ; ldr x10, [sp, #8]  = f94007ea
        assert_eq!(ldr_x_imm(9, SP, 0), 0xF940_03E9);
        assert_eq!(ldr_x_imm(10, SP, 8), 0xF940_07EA);
        // sub sp, sp, #16     = d10043ff ; add sp, sp, #16     = 910043ff
        assert_eq!(sub_imm64(SP, SP, 16), 0xD100_43FF);
        assert_eq!(add_imm64(SP, SP, 16), 0x9100_43FF);
        // sub sp, sp, #32     = d10083ff
        assert_eq!(sub_imm64(SP, SP, 32), 0xD100_83FF);
    }

    // Milestone-2 broadening. Ground truth from `clang -target aarch64-linux-gnu`
    // (assemble the mnemonic, `objdump -d`, read the 32-bit word).
    #[test]
    fn i64_arith_logical_encodings_match_clang() {
        assert_eq!(add64(0, 1, 2), 0x8B02_0020);
        assert_eq!(sub64(3, 4, 5), 0xCB05_0083);
        assert_eq!(and64(6, 7, 8), 0x8A08_00E6);
        assert_eq!(orr64(9, 10, 11), 0xAA0B_0149);
        assert_eq!(eor64(12, 13, 14), 0xCA0E_01AC);
        assert_eq!(mul64(0, 1, 2), 0x9B02_7C20);
        assert_eq!(mov_reg64(0, 9), 0xAA09_03E0);
    }

    #[test]
    fn csel_fcsel_encodings_match_clang() {
        // clang -arch arm64 ground truth (see doc comments).
        assert_eq!(csel(9, 10, 11, Cond::Ne), 0x1A8B_1149);
        assert_eq!(csel64(9, 10, 11, Cond::Ne), 0x9A8B_1149);
        assert_eq!(csel64(0, 1, 2, Cond::Eq), 0x9A82_0020);
        assert_eq!(fcsel_s(16, 17, 18, Cond::Ne), 0x1E32_1E30);
        assert_eq!(fcsel_d(16, 17, 18, Cond::Ne), 0x1E72_1E30);
        assert_eq!(fcsel_d(0, 1, 2, Cond::Eq), 0x1E62_0C20);
    }

    #[test]
    fn sign_extend_encodings_match_clang() {
        // clang -arch arm64 ground truth (see doc comments).
        assert_eq!(sxtb(9, 10), 0x1300_1D49);
        assert_eq!(sxth(9, 10), 0x1300_3D49);
        assert_eq!(sxtb64(9, 10), 0x9340_1D49);
        assert_eq!(sxth64(9, 10), 0x9340_3D49);
        assert_eq!(sxtw(9, 10), 0x9340_7D49);
    }

    #[test]
    fn variable_shift_encodings_match_clang() {
        // 32-bit forms
        assert_eq!(lslv(5, 6, 7), 0x1AC7_20C5);
        assert_eq!(lsrv(5, 6, 7), 0x1AC7_24C5);
        assert_eq!(asrv(5, 6, 7), 0x1AC7_28C5);
        assert_eq!(rorv(5, 6, 7), 0x1AC7_2CC5);
        // 64-bit forms
        assert_eq!(lslv64(5, 6, 7), 0x9AC7_20C5);
        assert_eq!(lsrv64(5, 6, 7), 0x9AC7_24C5);
        assert_eq!(asrv64(5, 6, 7), 0x9AC7_28C5);
        assert_eq!(rorv64(5, 6, 7), 0x9AC7_2CC5);
    }

    #[test]
    fn clz_rbit_neg_encodings_match_clang() {
        assert_eq!(clz(0, 1), 0x5AC0_1020);
        assert_eq!(clz64(0, 1), 0xDAC0_1020);
        assert_eq!(rbit(0, 1), 0x5AC0_0020);
        assert_eq!(rbit64(0, 1), 0xDAC0_0020);
        assert_eq!(neg(0, 1), 0x4B01_03E0);
        assert_eq!(neg64(0, 1), 0xCB01_03E0);
    }

    #[test]
    fn cmp_and_cset_encodings_match_clang() {
        assert_eq!(cmp(0, 1), 0x6B01_001F);
        assert_eq!(cmp64(0, 1), 0xEB01_001F);
        assert_eq!(cset(0, Cond::Eq), 0x1A9F_17E0);
        assert_eq!(cset(0, Cond::Ne), 0x1A9F_07E0);
        assert_eq!(cset(0, Cond::Lt), 0x1A9F_A7E0);
        assert_eq!(cset(0, Cond::Gt), 0x1A9F_D7E0);
        assert_eq!(cset(0, Cond::Le), 0x1A9F_C7E0);
        assert_eq!(cset(0, Cond::Ge), 0x1A9F_B7E0);
        assert_eq!(cset(0, Cond::Lo), 0x1A9F_27E0);
        assert_eq!(cset(0, Cond::Hi), 0x1A9F_97E0);
        assert_eq!(cset(0, Cond::Ls), 0x1A9F_87E0);
        assert_eq!(cset(0, Cond::Hs), 0x1A9F_37E0);
    }

    // #851 — linear-memory load/store. Ground truth from `clang -target
    // aarch64-linux-gnu` (`str w1,[x0,#16]` etc; the imm12 arg is the
    // size-SCALED offset, so #16 on a word access is imm12 = 4).
    #[test]
    fn mem_ldst_encodings_match_clang() {
        assert_eq!(str_w(1, 0, 4), 0xB900_1001); // str w1,[x0,#16]
        assert_eq!(ldr_w(1, 0, 4), 0xB940_1001); // ldr w1,[x0,#16]
        assert_eq!(strh(1, 0, 4), 0x7900_1001); // strh w1,[x0,#8]
        assert_eq!(ldrh(1, 0, 4), 0x7940_1001); // ldrh w1,[x0,#8]
        assert_eq!(strb(1, 0, 4), 0x3900_1001); // strb w1,[x0,#4]
        assert_eq!(ldrb(1, 0, 4), 0x3940_1001); // ldrb w1,[x0,#4]
        assert_eq!(ldrsb_w(1, 0, 4), 0x39C0_1001); // ldrsb w1,[x0,#4]
        assert_eq!(ldrsh_w(1, 0, 4), 0x79C0_1001); // ldrsh w1,[x0,#8]
        assert_eq!(str_x(1, 0, 2), 0xF900_0801); // str x1,[x0,#16]
        assert_eq!(ldr_x(1, 0, 2), 0xF940_0801); // ldr x1,[x0,#16]
        assert_eq!(ldrsw(1, 0, 4), 0xB980_1001); // ldrsw x1,[x0,#16]
        assert_eq!(ldrsb_x(1, 0, 4), 0x3980_1001); // ldrsb x1,[x0,#4]
        assert_eq!(ldrsh_x(1, 0, 4), 0x7980_1001); // ldrsh x1,[x0,#8]
        assert_eq!(str_w(1, 0, 0), 0xB900_0001); // str w1,[x0]
        assert_eq!(add_ext_uxtw(2, 0, 1), 0x8B21_4002); // add x2,x0,w1,uxtw
    }

    // Milestone 3 — scalar float. Ground truth from `clang -target
    // aarch64-linux-gnu` (assemble mnemonic, `objdump -d`, read the word).
    #[test]
    fn fp_arith_encodings_match_clang() {
        assert_eq!(fadd_s(0, 1, 2), 0x1E22_2820);
        assert_eq!(fsub_s(3, 4, 5), 0x1E25_3883);
        assert_eq!(fmul_s(6, 7, 8), 0x1E28_08E6);
        assert_eq!(fdiv_s(9, 10, 11), 0x1E2B_1949);
        assert_eq!(fadd_d(0, 1, 2), 0x1E62_2820);
        assert_eq!(fsub_d(3, 4, 5), 0x1E65_3883);
        assert_eq!(fmul_d(6, 7, 8), 0x1E68_08E6);
        assert_eq!(fdiv_d(9, 10, 11), 0x1E6B_1949);
    }

    #[test]
    fn fp_unary_encodings_match_clang() {
        assert_eq!(fabs_s(0, 1), 0x1E20_C020);
        assert_eq!(fneg_s(2, 3), 0x1E21_4062);
        assert_eq!(fsqrt_s(4, 5), 0x1E21_C0A4);
        assert_eq!(fabs_d(0, 1), 0x1E60_C020);
        assert_eq!(fneg_d(2, 3), 0x1E61_4062);
        assert_eq!(fsqrt_d(4, 5), 0x1E61_C0A4);
    }

    #[test]
    fn fp_cmp_and_mi_cond_match_clang() {
        assert_eq!(fcmp_s(0, 1), 0x1E21_2000);
        assert_eq!(fcmp_d(0, 1), 0x1E61_2000);
        // WASM float `lt` → `cset mi` (clang f32/f64 `<` lowering).
        assert_eq!(cset(0, Cond::Mi), 0x1A9F_57E0);
    }

    #[test]
    fn fmov_bridge_encodings_match_clang() {
        assert_eq!(fmov_s_from_w(0, 1), 0x1E27_0020);
        assert_eq!(fmov_w_from_s(0, 1), 0x1E26_0020);
        assert_eq!(fmov_d_from_x(0, 1), 0x9E67_0020);
        assert_eq!(fmov_x_from_d(0, 1), 0x9E66_0020);
        assert_eq!(fmov_s(5, 6), 0x1E20_40C5);
        assert_eq!(fmov_d(5, 6), 0x1E60_40C5);
    }

    #[test]
    fn fp_convert_encodings_match_clang() {
        assert_eq!(fcvt_d_from_s(0, 1), 0x1E22_C020);
        assert_eq!(fcvt_s_from_d(0, 1), 0x1E62_4020);
        assert_eq!(scvtf_s_from_w(0, 1), 0x1E22_0020);
        assert_eq!(ucvtf_s_from_w(0, 1), 0x1E23_0020);
        assert_eq!(scvtf_d_from_w(0, 1), 0x1E62_0020);
        assert_eq!(ucvtf_d_from_w(0, 1), 0x1E63_0020);
    }

    // v0.54 L2 (#851) — the i64-SOURCE converts. Ground truth from
    // `clang -target aarch64-linux-gnu` (assemble, objdump, read the word):
    //   scvtf s0, x1 = 9e220020   ucvtf s2, x3 = 9e230062
    //   scvtf d4, x5 = 9e6200a4   ucvtf d6, x7 = 9e6300e6
    #[test]
    fn fp_convert_i64_encodings_match_clang() {
        assert_eq!(scvtf_s_from_x(0, 1), 0x9E22_0020);
        assert_eq!(ucvtf_s_from_x(2, 3), 0x9E23_0062);
        assert_eq!(scvtf_d_from_x(4, 5), 0x9E62_00A4);
        assert_eq!(ucvtf_d_from_x(6, 7), 0x9E63_00E6);
        // The x-forms are EXACTLY the w-forms with sf (bit 31) set.
        assert_eq!(scvtf_s_from_x(0, 1), scvtf_s_from_w(0, 1) | SF64);
        assert_eq!(ucvtf_d_from_x(6, 7), ucvtf_d_from_w(6, 7) | SF64);
    }

    // v0.54 L2 (#851) — FRINT round-to-integral. Ground truth from
    // `clang -target aarch64-linux-gnu`:
    //   frintn s0,s1 = 1e244020   frintp s2,s3 = 1e24c062
    //   frintm s4,s5 = 1e2540a4   frintz s6,s7 = 1e25c0e6
    //   frintn d0,d1 = 1e644020   frintp d2,d3 = 1e64c062
    //   frintm d4,d5 = 1e6540a4   frintz d6,d7 = 1e65c0e6
    #[test]
    fn frint_encodings_match_clang() {
        assert_eq!(frintn_s(0, 1), 0x1E24_4020);
        assert_eq!(frintp_s(2, 3), 0x1E24_C062);
        assert_eq!(frintm_s(4, 5), 0x1E25_40A4);
        assert_eq!(frintz_s(6, 7), 0x1E25_C0E6);
        assert_eq!(frintn_d(0, 1), 0x1E64_4020);
        assert_eq!(frintp_d(2, 3), 0x1E64_C062);
        assert_eq!(frintm_d(4, 5), 0x1E65_40A4);
        assert_eq!(frintz_d(6, 7), 0x1E65_C0E6);
        // The double forms are the single forms with ftype bit 22 set.
        assert_eq!(frintn_d(0, 1), frintn_s(0, 1) | 0x0040_0000);
        assert_eq!(frintz_d(6, 7), frintz_s(6, 7) | 0x0040_0000);
    }

    // v0.54 L2 (#851) — FP linear-memory load/store. Ground truth from
    // `clang -target aarch64-linux-gnu`:
    //   ldr s9,[x10,#16] = bd401149   str s9,[x10,#16] = bd001149
    //   ldr d9,[x10,#32] = fd401149   str d9,[x10,#32] = fd001149
    //   ldr s0,[x1]      = bd400020   str d0,[x1]      = fd000020
    #[test]
    fn fp_mem_encodings_match_clang() {
        assert_eq!(ldr_s(9, 10, 16 / 4), 0xBD40_1149);
        assert_eq!(str_s(9, 10, 16 / 4), 0xBD00_1149);
        assert_eq!(ldr_d(9, 10, 32 / 8), 0xFD40_1149);
        assert_eq!(str_d(9, 10, 32 / 8), 0xFD00_1149);
        assert_eq!(ldr_s(0, 1, 0), 0xBD40_0020);
        assert_eq!(str_d(0, 1, 0), 0xFD00_0020);
    }

    #[test]
    fn mov_imm64_emits_movz_then_movks() {
        // 0x2345 → single movz (sf set).
        assert_eq!(mov_imm64(0, 0x2345), vec![0xD284_68A0]);
        // full 64-bit: movz #0x2345 ; movk #1<<16 ; movk #0xdead<<32 ; movk #0xbeef<<48
        assert_eq!(
            mov_imm64(0, 0xBEEF_DEAD_0001_2345),
            vec![0xD284_68A0, 0xF2A0_0020, 0xF2DB_D5A0, 0xF2F7_DDE0]
        );
        // zero → a single `movz x, #0`.
        assert_eq!(mov_imm64(0, 0), vec![movz(0, 0) | 0x8000_0000]);
    }

    #[test]
    fn mov_imm64_leading_movz_carries_the_halfword_shift() {
        // The latent m3 bug: when the FIRST non-zero halfword is not hw 0, the
        // leading movz must be the SHIFTED form. Clang ground truth:
        //   mov x0, #0x8000000000000000  →  movz x0, #0x8000, lsl #48 = 0xD2F0_0000
        //   mov x0, #0x41e0000000000000  →  movz x0, #0x41e0, lsl #48 = 0xD2E8_3C00
        // (f64 -0.0 and the 2^31 f64 trunc-guard boundary, respectively).
        assert_eq!(mov_imm64(0, 0x8000_0000_0000_0000), vec![0xD2F0_0000]);
        assert_eq!(mov_imm64(0, 0x41E0_0000_0000_0000), vec![0xD2E8_3C00]);
        // Mixed: 0x0001_0000 → movz w/ hw=1 then nothing else.
        assert_eq!(mov_imm64(3, 0x0001_0000), vec![movz_hw(3, 1, 1) | SF64]);
    }

    // Milestone 4 — trunc guards + min/max. Ground truth from `clang -target
    // aarch64-linux-gnu` (assemble mnemonic, `objdump -d`, read the word).
    #[test]
    fn m4_fcvtz_encodings_match_clang() {
        assert_eq!(fcvtzs_w_from_s(0, 1), 0x1E38_0020);
        assert_eq!(fcvtzu_w_from_s(0, 1), 0x1E39_0020);
        assert_eq!(fcvtzs_w_from_d(0, 1), 0x1E78_0020);
        assert_eq!(fcvtzu_w_from_d(0, 1), 0x1E79_0020);
        assert_eq!(fcvtzs_w_from_s(5, 6), 0x1E38_00C5);
    }

    // #782a — the x-destination (i64-target) FCVTZ forms. Ground truth from
    // `clang -target aarch64-none-elf` + objdump on this exact operand set.
    #[test]
    fn trunc_sat_782_fcvtz_x_encodings_match_clang() {
        assert_eq!(fcvtzs_x_from_s(0, 1), 0x9E38_0020);
        assert_eq!(fcvtzu_x_from_s(0, 1), 0x9E39_0020);
        assert_eq!(fcvtzs_x_from_d(0, 1), 0x9E78_0020);
        assert_eq!(fcvtzu_x_from_d(0, 1), 0x9E79_0020);
        assert_eq!(fcvtzs_x_from_s(5, 6), 0x9E38_00C5);
        assert_eq!(fcvtzu_x_from_d(9, 15), 0x9E79_01E9);
    }

    #[test]
    fn m4_fmin_fmax_encodings_match_clang() {
        assert_eq!(fmin_s(0, 1, 2), 0x1E22_5820);
        assert_eq!(fmax_s(3, 4, 5), 0x1E25_4883);
        assert_eq!(fmin_d(0, 1, 2), 0x1E62_5820);
        assert_eq!(fmax_d(3, 4, 5), 0x1E65_4883);
    }

    #[test]
    fn m4_bcond_bic_encodings_match_clang() {
        // b.mi .+8 / b.ge .+8 / b.gt .+8 / b.mi .+12
        assert_eq!(bcond(Cond::Mi, 2), 0x5400_0044);
        assert_eq!(bcond(Cond::Ge, 2), 0x5400_004A);
        assert_eq!(bcond(Cond::Gt, 2), 0x5400_004C);
        assert_eq!(bcond(Cond::Mi, 3), 0x5400_0064);
        assert_eq!(bic(0, 1, 2), 0x0A22_0020);
        assert_eq!(bic64(3, 4, 5), 0x8A25_0083);
    }

    #[test]
    fn control_branch_encodings_match_clang() {
        // Void-block control lowering: unconditional b, cbnz, cbz.
        // clang -target aarch64: `b .+8` = 0x14000002; `cbnz w9,.+8` = 0x35000049;
        // `cbz w9,.+8` = 0x34000049. Negative offsets use the signed field.
        assert_eq!(b_uncond(2), 0x1400_0002);
        assert_eq!(b_uncond(-2), 0x17FF_FFFE); // b .-8
        assert_eq!(cbnz(9, 2), 0x3500_0049);
        assert_eq!(cbz(9, 2), 0x3400_0049);
        assert_eq!(cbnz(0, 3), 0x3500_0060); // cbnz w0, .+12
    }

    #[test]
    fn call_and_frame_encodings_match_clang() {
        // #851 direct-call lowering primitives. clang -target aarch64:
        // `bl .+8` = 0x94000002; `bl .-8` = 0x97FFFFFE;
        // `stp x29,x30,[sp,#-16]!` = 0xA9BF7BFD; `ldp x29,x30,[sp],#16` = 0xA8C17BFD.
        assert_eq!(bl(2), 0x9400_0002);
        assert_eq!(bl(-2), 0x97FF_FFFE);
        assert_eq!(bl(0), 0x9400_0000); // reloc placeholder (imm26 patched by linker)
        assert_eq!(stp_fp_lr_pre16(), 0xA9BF_7BFD);
        assert_eq!(ldp_fp_lr_post16(), 0xA8C1_7BFD);
    }
}
