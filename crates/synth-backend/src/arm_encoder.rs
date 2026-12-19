//! ARM Code Encoder - Converts ARM instructions to binary machine code
//!
//! Generates ARM32/Thumb-2 machine code from ARM instruction structures

use synth_core::Result;
use synth_core::target::FPUPrecision;
use synth_synthesis::contracts::encoding as encoding_contracts;
use synth_synthesis::{ArmOp, MemAddr, MveSize, Operand2, QReg, Reg, ShiftType, VfpReg};

/// ARM instruction encoding
pub struct ArmEncoder {
    /// Use Thumb mode (vs ARM mode)
    thumb_mode: bool,
    /// FPU capability for VFP instruction encoding
    #[allow(dead_code)]
    fpu: Option<FPUPrecision>,
    /// RQ-91-M0I32 (#1301): ARMv6-M mode. Set only by [`Self::new_armv6m`];
    /// every other constructor leaves it false, so no other target's bytes
    /// can move. See [`Self::encode_armv6m_narrow`].
    armv6m: bool,
}

impl ArmEncoder {
    /// Whether [`Self::encode`] produces Thumb code.
    pub(crate) fn is_thumb(&self) -> bool {
        self.thumb_mode
    }

    /// Create a new ARM encoder in ARM32 mode
    pub fn new_arm32() -> Self {
        Self {
            thumb_mode: false,
            fpu: None,
            armv6m: false,
        }
    }

    /// Create a new ARM encoder in Thumb-2 mode
    pub fn new_thumb2() -> Self {
        Self {
            thumb_mode: true,
            fpu: None,
            armv6m: false,
        }
    }

    /// Create a new Thumb-2 encoder with FPU capability
    pub fn new_thumb2_with_fpu(fpu: Option<FPUPrecision>) -> Self {
        Self {
            thumb_mode: true,
            fpu,
            armv6m: false,
        }
    }

    /// RQ-91-M0I32 (#1301): the ARMv6-M (Cortex-M0/M0+) encoder. Thumb, no
    /// FPU, and the 16-bit forms of [`Self::encode_armv6m_narrow`] in place
    /// of the Thumb-2 wide forms the default encoder picks for the same ops.
    pub fn new_armv6m() -> Self {
        Self {
            thumb_mode: true,
            fpu: None,
            armv6m: true,
        }
    }

    /// Encode a single ARM instruction to bytes
    pub fn encode(&self, op: &ArmOp) -> Result<Vec<u8>> {
        if self.armv6m
            && let Some(bytes) = self.encode_armv6m_narrow(op)
        {
            return Ok(bytes);
        }
        if self.thumb_mode {
            self.encode_thumb(op)
        } else {
            self.encode_arm(op)
        }
    }

    /// RQ-91-M0I32 (#1301): the ARMv6-M encodings of ops whose default
    /// Thumb-2 encoding is a 32-bit form. `None` falls through to the Thumb
    /// encoder, whose output `armv6m::check_bytes` then accepts or refuses.
    ///
    /// Flags: the 16-bit `ADDS/SUBS rdn,#imm8` and `<shift>S rdn, rm` forms
    /// SET flags, unlike the Thumb-2 forms of the same flag-preserving ops.
    /// That is the existing contract of `Add`/`Sub` in this encoder (it
    /// already emits 16-bit `ADDS rd,rn,#imm3` for them), and the NZCV
    /// verifier holds every such write to "dead afterwards" (rule R1).
    fn encode_armv6m_narrow(&self, op: &ArmOp) -> Option<Vec<u8>> {
        let hw = |h: u16| Some(h.to_le_bytes().to_vec());
        let low = |r: &Reg| reg_to_bits(r) < 8;
        let cond_bits = |c: &synth_synthesis::Condition| -> u16 {
            use synth_synthesis::Condition::*;
            match c {
                EQ => 0x0,
                NE => 0x1,
                HS => 0x2,
                LO => 0x3,
                HI => 0x8,
                LS => 0x9,
                GE => 0xA,
                LT => 0xB,
                GT => 0xC,
                LE => 0xD,
            }
        };
        match op {
            // LDR/STR rt, [SP, #imm8*4] (T2).
            ArmOp::Ldr { rd, addr } | ArmOp::Str { rd, addr }
                if addr.base == Reg::SP
                    && addr.offset_reg.is_none()
                    && low(rd)
                    && (0..=1020).contains(&addr.offset)
                    && addr.offset % 4 == 0 =>
            {
                let base: u16 = if matches!(op, ArmOp::Ldr { .. }) {
                    0x9800
                } else {
                    0x9000
                };
                hw(base | ((reg_to_bits(rd) as u16) << 8) | (addr.offset / 4) as u16)
            }
            // ADD/SUB SP, SP, #imm7*4.
            ArmOp::Add {
                rd: Reg::SP,
                rn: Reg::SP,
                op2: Operand2::Imm(k),
            }
            | ArmOp::Sub {
                rd: Reg::SP,
                rn: Reg::SP,
                op2: Operand2::Imm(k),
            } if (0..=508).contains(k) && k % 4 == 0 => {
                let base: u16 = if matches!(op, ArmOp::Add { .. }) {
                    0xB000
                } else {
                    0xB080
                };
                hw(base | (k / 4) as u16)
            }
            // ADDS/SUBS rdn, #imm8 (T2), for the immediates above imm3.
            ArmOp::Add {
                rd,
                rn,
                op2: Operand2::Imm(k),
            }
            | ArmOp::Sub {
                rd,
                rn,
                op2: Operand2::Imm(k),
            } if rd == rn && low(rd) && (8..=0xFF).contains(k) => {
                let base: u16 = if matches!(op, ArmOp::Add { .. }) {
                    0x3000
                } else {
                    0x3800
                };
                hw(base | ((reg_to_bits(rd) as u16) << 8) | *k as u16)
            }
            // LSLS/LSRS/ASRS/RORS rdn, rm (register).
            ArmOp::LslReg { rd, rn, rm }
            | ArmOp::LsrReg { rd, rn, rm }
            | ArmOp::AsrReg { rd, rn, rm }
            | ArmOp::RorReg { rd, rn, rm }
                if rd == rn && low(rd) && low(rm) =>
            {
                let opc: u16 = match op {
                    ArmOp::LslReg { .. } => 0x2,
                    ArmOp::LsrReg { .. } => 0x3,
                    ArmOp::AsrReg { .. } => 0x4,
                    _ => 0x7,
                };
                hw(0x4000 | (opc << 6) | ((reg_to_bits(rm) as u16) << 3) | reg_to_bits(rd) as u16)
            }
            // A conditional branch beyond the 16-bit B<cond> reach (-256..+254
            // bytes): `b<!c> +0` over a 16-bit `B` (+-2 KB). Four bytes, the
            // size of the B<cond>.W it replaces, so the branch fixed point
            // sizes it identically. The `B` sits 2 bytes later, hence `- 1`.
            ArmOp::BCondOffset { cond, offset }
                if !(-128..=127).contains(offset) && (-1024..=1022).contains(&(*offset - 1)) =>
            {
                let inv = cond_bits(&cond.invert());
                let mut b = (0xD000 | (inv << 8)).to_le_bytes().to_vec();
                b.extend_from_slice(&(0xE000 | ((*offset - 1) as u16 & 0x7FF)).to_le_bytes());
                Some(b)
            }
            _ => None,
        }
    }

    /// Encode an ARM instruction in ARM32 mode (32-bit instructions)
    /// #206 / RQ-63-ARMI64OFF (#1165): encode an ARM32 (A32) word/sub-word
    /// load/store whose effective base must be computed into IP — because the
    /// address carries a register offset (`[rn, rm{, #off}]`, #206) and/or
    /// because its static offset exceeds the form's immediate field (imm12 for
    /// LDR/STR/LDRB/STRB, imm8 for LDRH/STRH/LDRSB/LDRSH; #1165 — the
    /// immediate arms used to MASK such an offset to a wrong address). Returns
    /// `None` for a plain in-range immediate access (the caller falls through
    /// to the immediate-form arms, byte-identical). Otherwise
    /// `a32_effective_base` materializes `ip` and the op is re-encoded against
    /// `[ip, #residual]`, which is uniform for word/byte/halfword/signed forms.
    /// IP (R12) is the scratch register the selector already treats as
    /// clobberable across memory ops.
    fn encode_arm_reg_offset_mem(&self, op: &ArmOp) -> Result<Option<Vec<u8>>> {
        let (addr, imm_max) = match op {
            ArmOp::Ldr { addr, .. }
            | ArmOp::Str { addr, .. }
            | ArmOp::Ldrb { addr, .. }
            | ArmOp::Strb { addr, .. } => (addr, A32_LDST_IMM12_MAX),
            ArmOp::Ldrh { addr, .. }
            | ArmOp::Strh { addr, .. }
            | ArmOp::Ldrsb { addr, .. }
            | ArmOp::Ldrsh { addr, .. } => (addr, A32_LDST_IMM8_MAX),
            _ => return Ok(None),
        };
        if addr.offset_reg.is_none() && (addr.offset as u32) <= imm_max {
            return Ok(None);
        }
        // #1828: the expansion below computes the address IN IP, so a STORE
        // whose value register is IP would store the address, not the value.
        if let ArmOp::Str { rd: Reg::R12, .. }
        | ArmOp::Strb { rd: Reg::R12, .. }
        | ArmOp::Strh { rd: Reg::R12, .. } = op
        {
            return Err(synth_core::Error::synthesis(format!(
                "A32 {op:?}: the address needs the IP scratch, which is also the value \
                 being stored — refusing rather than store the address (#1828)"
            )));
        }
        let mut bytes = Vec::new();
        let (base, residual) = a32_effective_base(&mut bytes, addr, imm_max)?;
        // Re-encode the op against [base, #residual] (immediate form, in range
        // by construction → this recursion hits the immediate arms, not this
        // helper again).
        let imm_addr = MemAddr::imm(base, residual as i32);
        let imm_op = match op {
            ArmOp::Ldr { rd, .. } => ArmOp::Ldr {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Str { rd, .. } => ArmOp::Str {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Ldrb { rd, .. } => ArmOp::Ldrb {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Strb { rd, .. } => ArmOp::Strb {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Ldrh { rd, .. } => ArmOp::Ldrh {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Strh { rd, .. } => ArmOp::Strh {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Ldrsb { rd, .. } => ArmOp::Ldrsb {
                rd: *rd,
                addr: imm_addr,
            },
            ArmOp::Ldrsh { rd, .. } => ArmOp::Ldrsh {
                rd: *rd,
                addr: imm_addr,
            },
            _ => unreachable!(),
        };
        bytes.extend(self.encode_arm(&imm_op)?);
        Ok(Some(bytes))
    }

    /// #594: A32 expansion of `ArmOp::CallIndirect` — mirror of the Thumb-2
    /// arm (same contract: R11 holds the function-pointer table base, entry
    /// `i` is a 4-byte code address, R12 is the encoder-scratch register):
    ///
    /// ```text
    /// MOVW r12, #size        ; #642: table size (compile-time immediate)
    /// [MOVT r12, #size>>16]  ; only when size exceeds 16 bits
    /// CMP  idx, r12          ; bounds guard: index >= size must TRAP
    /// BLO  +1 insn           ; skip the trap when in bounds
    /// UDF                    ; WASM Core §4.4.8 out-of-bounds trap
    /// MOV r12, idx, LSL #2   ; table byte offset
    /// LDR r12, [r11, r12]    ; load function pointer
    /// BLX r12                ; indirect call
    /// ```
    ///
    /// #650, `table_byte_offset != 0` (a non-zero table of the contiguous
    /// R11 region): the pointer load becomes
    /// `ADD r12, r11, r12; LDR r12, [r12, #offset]` — offset 0 keeps the
    /// single-load form (single-table modules byte-identical by
    /// construction).
    ///
    /// #664, `null_check` (the table has null slots, linked as ZERO words
    /// per the layout contract): `CMP r12, #0; BNE +1; UDF` between the
    /// pointer load and the `BLX` — a call reaching an uninitialized slot
    /// traps (§4.4.8). `false` keeps the expansion byte-identical.
    ///
    /// #676, `type_check` (heterogeneous table): the §4.4.8 type check is
    /// discharged at RUNTIME against the type-id sidecar — after the bounds
    /// guard, `MOV r12, idx, LSL #2; ADD r12, r11, r12;
    /// LDR r12, [r12, #type_off]; CMP r12, #expected_id; BEQ +1; UDF`
    /// (mirror of the Thumb-2 arm; the dispatch tail recomputes `idx*4`).
    /// Null slots carry the reserved class id 0, subsuming the #664 null
    /// trap. `None` (every homogeneous table — the verdict discharged at
    /// COMPILE time by the closed-world verification, see the #642 selector
    /// guard) emits nothing and keeps the expansion byte-identical.
    fn encode_arm_call_indirect(
        table_index_reg: &Reg,
        table_size: u32,
        table_byte_offset: u32,
        null_check: bool,
        type_check: Option<(u32, u32)>,
    ) -> Vec<u8> {
        let idx = reg_to_bits(table_index_reg);
        let mut bytes = Vec::with_capacity(32);
        // MOVW r12, #(size & 0xFFFF) — cond=E 0011 0000 imm4 Rd imm12.
        let size_lo = table_size & 0xFFFF;
        let movw: u32 = 0xE300_0000 | ((size_lo >> 12) << 16) | (12 << 12) | (size_lo & 0xFFF);
        bytes.extend_from_slice(&movw.to_le_bytes());
        // MOVT r12, #(size >> 16) — only for a table size above 16 bits.
        let size_hi = table_size >> 16;
        if size_hi != 0 {
            let movt: u32 = 0xE340_0000 | ((size_hi >> 12) << 16) | (12 << 12) | (size_hi & 0xFFF);
            bytes.extend_from_slice(&movt.to_le_bytes());
        }
        // CMP idx, r12 — cond=E, opcode=1010, S=1, Rn=idx, Rm=r12.
        let cmp: u32 = 0xE150_000C | (idx << 16);
        bytes.extend_from_slice(&cmp.to_le_bytes());
        // BLO +1 insn (skip the UDF when index < size) — cond=LO(0011),
        // imm24=0: target = branch + 8.
        bytes.extend_from_slice(&0x3A00_0000u32.to_le_bytes());
        // UDF — permanently undefined (same trap idiom as the A32 div-by-zero
        // guards): call_indirect out-of-bounds trap.
        bytes.extend_from_slice(&0xE7F0_00F0u32.to_le_bytes());
        // #676: runtime type check for a heterogeneous table — load the
        // indexed slot's structural class id from the type-id sidecar and
        // trap on mismatch (§4.4.8). Mirror of the Thumb-2 arm; `None`
        // emits nothing (homogeneous tables byte-identical by construction).
        if let Some((expected_id, type_off)) = type_check {
            // RQ-61-IMMRANGE (#1072): these `debug_assert`s are compiled out
            // in release, where the `& 0xFF` / `& 0xFFF` masks below would
            // silently TRUNCATE an out-of-range value (id 256 compares as 0,
            // letting a NULL slot pass the §4.4.8 check). The enforcement
            // claim is DEMONSTRATED, not assumed: the sole `Some` producer is
            // `resolve_runtime_type_check` (instruction_selector.rs), which
            // loud-declines id > 255 and offset > 4095, and
            // `test_676_call_indirect_runtime_check_range_declines` trips
            // both declines (mutation-checked: disabling either turns it red).
            debug_assert!(expected_id <= 255, "selector enforces the CMP imm8 range");
            debug_assert!(type_off <= 4095, "selector enforces the LDR imm12 range");
            // MOV r12, idx, LSL #2 (same as the dispatch tail's scale).
            bytes.extend_from_slice(&(0xE1A0C000u32 | (2 << 7) | idx).to_le_bytes());
            // ADD r12, r11, r12 — data-processing ADD (register).
            bytes.extend_from_slice(&0xE08BC00Cu32.to_le_bytes());
            // LDR r12, [r12, #type_off] — immediate offset, P=1 U=1 L=1.
            bytes.extend_from_slice(&(0xE59CC000u32 | (type_off & 0xFFF)).to_le_bytes());
            // CMP r12, #expected_id — data-processing CMP (immediate).
            bytes.extend_from_slice(&(0xE35C_0000u32 | (expected_id & 0xFF)).to_le_bytes());
            // BEQ +1 insn (skip the UDF when the class id matches) —
            // cond=EQ(0000), imm24=0: target = branch + 8.
            bytes.extend_from_slice(&0x0A00_0000u32.to_le_bytes());
            // UDF — the §4.4.8 type-mismatch trap.
            bytes.extend_from_slice(&0xE7F0_00F0u32.to_le_bytes());
        }
        // MOV r12, idx, LSL #2 — data-processing MOV, register op2 with
        // imm5=2/LSL: cond=E, opcode=1101, S=0, Rd=r12.
        let mov: u32 = 0xE1A0C000 | (2 << 7) | idx;
        bytes.extend_from_slice(&mov.to_le_bytes());
        if table_byte_offset == 0 {
            // Table 0 (base = R11 itself): the pre-#650 single-load form.
            // LDR r12, [r11, r12] — register offset, P=1 U=1 B=0 W=0 L=1.
            let ldr: u32 = 0xE79BC00C;
            bytes.extend_from_slice(&ldr.to_le_bytes());
        } else {
            // #650: fold the table's compile-time base offset into the
            // pointer load via the LDR imm12 form.
            assert!(
                table_byte_offset <= 4095,
                "call_indirect table base offset {table_byte_offset} exceeds \
                 LDR imm12 — the selector must have declined this (#650)"
            );
            // ADD r12, r11, r12 — data-processing ADD (register).
            bytes.extend_from_slice(&0xE08BC00Cu32.to_le_bytes());
            // LDR r12, [r12, #offset] — immediate offset, P=1 U=1 L=1.
            let ldr: u32 = 0xE59CC000 | (table_byte_offset & 0xFFF);
            bytes.extend_from_slice(&ldr.to_le_bytes());
        }
        // #664: null-slot trap — only when the table image has null slots
        // (zero-linked words). A fully-initialized table keeps the pre-#664
        // bytes identical by construction.
        if null_check {
            // CMP r12, #0 — data-processing CMP (immediate), Rn=r12.
            bytes.extend_from_slice(&0xE35C_0000u32.to_le_bytes());
            // BNE +1 insn (skip the UDF when the pointer is non-null) —
            // cond=NE(0001), imm24=0: target = branch + 8.
            bytes.extend_from_slice(&0x1A00_0000u32.to_le_bytes());
            // UDF — the §4.4.8 uninitialized-element trap (same idiom as
            // the bounds guard).
            bytes.extend_from_slice(&0xE7F0_00F0u32.to_le_bytes());
        }
        // BLX r12 — cond=E, 0001 0010 1111 1111 1111 0011, Rm=r12.
        let blx: u32 = 0xE12FFF3C;
        bytes.extend_from_slice(&blx.to_le_bytes());
        bytes
    }

    /// #615: A32 (ARM-mode) expansions for the multi-instruction ops that the
    /// Thumb-2 encoder expands but the A32 arm previously encoded as a single
    /// literal NOP (`0xE1A00000`) — i64 mul / shifts / rotates / comparisons /
    /// eqz, plus i64 const/load/store/extend/wrap and the i32 SetCond /
    /// SelectMove pseudo-ops. Each expansion mirrors its Thumb-2 twin's
    /// register contract and semantics exactly (A32 conditional execution
    /// replaces the IT blocks). Returns `Ok(None)` for ops this helper does
    /// not handle; the caller's match encodes or loudly rejects those.
    fn encode_arm_expanded(&self, op: &ArmOp) -> Result<Option<Vec<u8>>> {
        use synth_synthesis::Condition;

        /// A32 condition-field bits (instruction bits [31:28]).
        fn cond_bits(cond: &Condition) -> u32 {
            match cond {
                Condition::EQ => 0x0,
                Condition::NE => 0x1,
                Condition::HS => 0x2, // CS: unsigned >=
                Condition::LO => 0x3, // CC: unsigned <
                Condition::HI => 0x8, // unsigned >
                Condition::LS => 0x9, // unsigned <=
                Condition::GE => 0xA,
                Condition::LT => 0xB,
                Condition::GT => 0xC,
                Condition::LE => 0xD,
            }
        }
        fn w(b: &mut Vec<u8>, word: u32) {
            b.extend_from_slice(&word.to_le_bytes());
        }
        /// MOV<cond> rd, #imm (rotated-immediate form; only 0/1 used here).
        fn mov_cond_imm(b: &mut Vec<u8>, cond: u32, rd: u32, imm: u32) {
            w(b, (cond << 28) | 0x03A0_0000 | (rd << 12) | imm);
        }
        /// After a flag-setting pair: MOV<cond> rd,#1 ; MOV<!cond> rd,#0.
        fn set_cond(b: &mut Vec<u8>, cond: &Condition, rd: u32) {
            mov_cond_imm(b, cond_bits(cond), rd, 1);
            mov_cond_imm(b, cond_bits(&cond.invert()), rd, 0);
        }
        /// CMP rn, rm (register form).
        fn cmp_reg(b: &mut Vec<u8>, rn: u32, rm: u32) {
            w(b, 0xE150_0000 | (rn << 16) | rm);
        }
        /// SBCS rd, rn, rm — the 64-bit compare idiom's high-word subtract.
        fn sbcs(b: &mut Vec<u8>, rd: u32, rn: u32, rm: u32) {
            w(b, 0xE0D0_0000 | (rn << 16) | (rd << 12) | rm);
        }
        /// MOVW rd, #imm16.
        fn movw(b: &mut Vec<u8>, rd: u32, v: u32) {
            w(
                b,
                0xE300_0000 | (((v >> 12) & 0xF) << 16) | (rd << 12) | (v & 0xFFF),
            );
        }
        /// MOVT rd, #imm16.
        fn movt(b: &mut Vec<u8>, rd: u32, v: u32) {
            w(
                b,
                0xE340_0000 | (((v >> 12) & 0xF) << 16) | (rd << 12) | (v & 0xFFF),
            );
        }
        /// Register-controlled shift: MOV rd, rn, <LSL|LSR|ASR> rs.
        /// `ty`: 0=LSL, 1=LSR, 2=ASR. A32 uses the bottom byte of rs;
        /// amounts of 32 or more yield 0 (LSL/LSR) or all-sign (ASR) — same
        /// semantics the Thumb-2 expansions rely on.
        fn shift_reg(b: &mut Vec<u8>, ty: u32, rd: u32, rn: u32, rs: u32) {
            w(b, 0xE1A0_0010 | (rd << 12) | (rs << 8) | (ty << 5) | rn);
        }
        const LSL: u32 = 0;
        const LSR: u32 = 1;
        const ASR: u32 = 2;
        /// Immediate-shift move: MOV rd, rn, <LSL|LSR|ASR> #imm.
        fn shift_imm(b: &mut Vec<u8>, ty: u32, rd: u32, rn: u32, imm: u32) {
            w(
                b,
                0xE1A0_0000 | (rd << 12) | ((imm & 0x1F) << 7) | (ty << 5) | rn,
            );
        }
        /// Data-processing register form: `base | rn<<16 | rd<<12 | rm`.
        /// `base` carries cond/opcode/S (e.g. 0xE090_0000 = ADDS).
        fn dp_reg(b: &mut Vec<u8>, base: u32, rd: u32, rn: u32, rm: u32) {
            w(b, base | (rn << 16) | (rd << 12) | rm);
        }
        /// Data-processing with an immediate-shifted register operand:
        /// `<op> rd, rn, rm, <LSL|LSR|ASR> #imm` — the A32 barrel shifter
        /// folds a shift into the second operand for free. #1021 uses this to
        /// run the popcnt SWAR fold on R12 alone (no second scratch, so R11 —
        /// the linear-memory base — is never touched).
        fn dp_reg_shift(b: &mut Vec<u8>, base: u32, rd: u32, rn: u32, rm: u32, ty: u32, imm: u32) {
            w(
                b,
                base | (rn << 16) | (rd << 12) | ((imm & 0x1F) << 7) | (ty << 5) | rm,
            );
        }
        /// ORR rd, rd, rm, LSR #31 — the carry-propagation idiom of the
        /// shift-subtract division loop (bring rm's MSB into rd's bit 0).
        fn orr_lsr31(b: &mut Vec<u8>, rd: u32, rm: u32) {
            w(
                b,
                0xE180_0000 | (rd << 16) | (rd << 12) | (31 << 7) | (1 << 5) | rm,
            );
        }
        /// 64-bit two's-complement negate of the lo:hi pair (MVN/MVN/ADDS/ADC).
        fn negate64(b: &mut Vec<u8>, lo: u32, hi: u32) {
            w(b, 0xE1E0_0000 | (lo << 12) | lo); //           MVN  lo, lo
            w(b, 0xE1E0_0000 | (hi << 12) | hi); //           MVN  hi, hi
            w(b, 0xE290_0001 | (lo << 16) | (lo << 12)); //   ADDS lo, lo, #1
            w(b, 0xE2A0_0000 | (hi << 16) | (hi << 12)); //   ADC  hi, hi, #0
        }
        /// TST x, x ; BPL +4-instructions — the "skip the negate64 when the
        /// sign bit is clear" guard of the signed div/rem arms.
        fn skip_negate_if_positive(b: &mut Vec<u8>, x: u32) {
            w(b, 0xE110_0000 | (x << 16) | x); // TST x, x
            w(b, 0x5A00_0003); //                 BPL +4 insns (past negate64)
        }
        /// The 64-iteration shift-subtract division loop — A32 transcription
        /// of the Thumb-2 #610 core: dividend R0:R1, divisor R2:R3, quotient
        /// R4:R5, remainder R6:R7, loop counter in `counter` (R12 or R8).
        fn div_loop(b: &mut Vec<u8>, counter: u32) {
            w(b, 0xE3A0_0040 | (counter << 12)); // MOV counter, #64
            let loop_start = b.len();
            // quotient <<= 1
            shift_imm(b, LSL, 5, 5, 1);
            orr_lsr31(b, 5, 4);
            shift_imm(b, LSL, 4, 4, 1);
            // remainder <<= 1, OR in dividend MSB
            shift_imm(b, LSL, 7, 7, 1);
            orr_lsr31(b, 7, 6);
            shift_imm(b, LSL, 6, 6, 1);
            orr_lsr31(b, 6, 1);
            // dividend <<= 1
            shift_imm(b, LSL, 1, 1, 1);
            orr_lsr31(b, 1, 0);
            shift_imm(b, LSL, 0, 0, 1);
            // if remainder >= divisor (64-bit unsigned): subtract, set q bit
            w(b, 0xE157_0003); // CMP R7, R3      (high words)
            w(b, 0x8A00_0002); // BHI .subtract   (+2 insns)
            w(b, 0x3A00_0004); // BLO .next       (+4 insns)
            w(b, 0xE156_0002); // CMP R6, R2      (low words, highs equal)
            w(b, 0x3A00_0002); // BLO .next       (+2 insns)
            w(b, 0xE056_6002); // .subtract: SUBS R6, R6, R2
            w(b, 0xE0C7_7003); //            SBC  R7, R7, R3
            w(b, 0xE384_4001); //            ORR  R4, R4, #1
            // .next: decrement and loop
            w(b, 0xE250_0001 | (counter << 16) | (counter << 12)); // SUBS counter, #1
            let diff = (loop_start as i64) - (b.len() as i64 + 8);
            w(b, 0x1A00_0000 | (((diff / 4) as u32) & 0x00FF_FFFF)); // BNE loop
        }
        /// 32-bit population count on working register `x` — A32 transcription
        /// of the Thumb-2 I64Popcnt per-word core (mul-based fold): `c` is the
        /// constant register, R12 the shifted temp. Both are clobbered.
        fn popcnt_word(b: &mut Vec<u8>, x: u32, c: u32) {
            // x = x - ((x >> 1) & 0x55555555)
            shift_imm(b, LSR, 12, x, 1);
            movw(b, c, 0x5555);
            movt(b, c, 0x5555);
            dp_reg(b, 0xE000_0000, 12, 12, c); // AND R12, R12, c
            dp_reg(b, 0xE040_0000, x, x, 12); //  SUB x, x, R12
            // x = (x & 0x33333333) + ((x >> 2) & 0x33333333)
            movw(b, c, 0x3333);
            movt(b, c, 0x3333);
            dp_reg(b, 0xE000_0000, 12, x, c); //  AND R12, x, c
            shift_imm(b, LSR, x, x, 2);
            dp_reg(b, 0xE000_0000, x, x, c); //   AND x, x, c
            dp_reg(b, 0xE080_0000, x, x, 12); //  ADD x, x, R12
            // x = (x + (x >> 4)) & 0x0F0F0F0F
            shift_imm(b, LSR, 12, x, 4);
            dp_reg(b, 0xE080_0000, x, x, 12); //  ADD x, x, R12
            movw(b, c, 0x0F0F);
            movt(b, c, 0x0F0F);
            dp_reg(b, 0xE000_0000, x, x, c); //   AND x, x, c
            // x = (x * 0x01010101) >> 24
            movw(b, c, 0x0101);
            movt(b, c, 0x0101);
            w(b, 0xE000_0090 | (x << 16) | (c << 8) | x); // MUL x, x, c
            shift_imm(b, LSR, x, x, 24);
        }

        let mut b: Vec<u8> = Vec::new();
        match op {
            // SetCond: materialize a flags-predicate as 0/1 — the A32 twin of
            // the Thumb `ITE cond; MOV rd,#1; MOV rd,#0`.
            ArmOp::SetCond { rd, cond } => {
                set_cond(&mut b, cond, reg_to_bits(rd));
            }

            // SelectMove: conditional register move (Thumb: IT cond; MOV).
            ArmOp::SelectMove { rd, rm, cond } => {
                w(
                    &mut b,
                    (cond_bits(cond) << 28)
                        | 0x01A0_0000
                        | (reg_to_bits(rd) << 12)
                        | reg_to_bits(rm),
                );
            }

            // I64SetCond: compare two i64 register pairs, 0/1 into rd.
            // EQ/NE: CMP lo,lo; CMPEQ hi,hi (only if lows equal); set.
            // Ordered: CMP lo,lo; SBCS rd,hi,hi; set — with the same
            // operand-swap + condition mapping as the Thumb-2 arm.
            ArmOp::I64SetCond {
                rd,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi,
                cond,
            } => {
                let rd_b = reg_to_bits(rd);
                let (n_lo, n_hi, m_lo, m_hi) = (
                    reg_to_bits(rn_lo),
                    reg_to_bits(rn_hi),
                    reg_to_bits(rm_lo),
                    reg_to_bits(rm_hi),
                );
                match cond {
                    Condition::EQ | Condition::NE => {
                        cmp_reg(&mut b, n_lo, m_lo);
                        // CMP<EQ> rn_hi, rm_hi — compare highs only if lows equal.
                        w(&mut b, 0x0150_0000 | (n_hi << 16) | m_hi);
                        set_cond(&mut b, cond, rd_b);
                    }
                    // (swap operands?, condition after SBCS) per the Thumb arm:
                    // LT/GE/LO/HS compare (rn, rm); GT/LE/HI/LS swap to (rm, rn).
                    Condition::LT => {
                        cmp_reg(&mut b, n_lo, m_lo);
                        sbcs(&mut b, rd_b, n_hi, m_hi);
                        set_cond(&mut b, &Condition::LT, rd_b);
                    }
                    Condition::GE => {
                        cmp_reg(&mut b, n_lo, m_lo);
                        sbcs(&mut b, rd_b, n_hi, m_hi);
                        set_cond(&mut b, &Condition::GE, rd_b);
                    }
                    Condition::GT => {
                        cmp_reg(&mut b, m_lo, n_lo);
                        sbcs(&mut b, rd_b, m_hi, n_hi);
                        set_cond(&mut b, &Condition::LT, rd_b);
                    }
                    Condition::LE => {
                        cmp_reg(&mut b, m_lo, n_lo);
                        sbcs(&mut b, rd_b, m_hi, n_hi);
                        set_cond(&mut b, &Condition::GE, rd_b);
                    }
                    Condition::LO => {
                        cmp_reg(&mut b, n_lo, m_lo);
                        sbcs(&mut b, rd_b, n_hi, m_hi);
                        set_cond(&mut b, &Condition::LO, rd_b);
                    }
                    Condition::HS => {
                        cmp_reg(&mut b, n_lo, m_lo);
                        sbcs(&mut b, rd_b, n_hi, m_hi);
                        set_cond(&mut b, &Condition::HS, rd_b);
                    }
                    Condition::HI => {
                        cmp_reg(&mut b, m_lo, n_lo);
                        sbcs(&mut b, rd_b, m_hi, n_hi);
                        set_cond(&mut b, &Condition::LO, rd_b);
                    }
                    Condition::LS => {
                        cmp_reg(&mut b, m_lo, n_lo);
                        sbcs(&mut b, rd_b, m_hi, n_hi);
                        set_cond(&mut b, &Condition::HS, rd_b);
                    }
                }
            }

            // I64SetCondZ: ORRS rd, lo, hi sets Z iff the pair is zero.
            ArmOp::I64SetCondZ { rd, rn_lo, rn_hi } => {
                let rd_b = reg_to_bits(rd);
                w(
                    &mut b,
                    0xE190_0000 | (reg_to_bits(rn_lo) << 16) | (rd_b << 12) | reg_to_bits(rn_hi),
                );
                set_cond(&mut b, &Condition::EQ, rd_b);
            }

            // i64 comparison wrappers: delegate to I64SetCond/Z, mirroring the
            // Thumb-2 delegation arms.
            ArmOp::I64Eqz { rd, rnlo, rnhi } => {
                return self
                    .encode_arm(&ArmOp::I64SetCondZ {
                        rd: *rd,
                        rn_lo: *rnlo,
                        rn_hi: *rnhi,
                    })
                    .map(Some);
            }
            ArmOp::I64Eq {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64Ne {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64LtS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64LtU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64LeS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64LeU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64GtS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64GtU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64GeS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64GeU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let cond = match op {
                    ArmOp::I64Eq { .. } => Condition::EQ,
                    ArmOp::I64Ne { .. } => Condition::NE,
                    ArmOp::I64LtS { .. } => Condition::LT,
                    ArmOp::I64LtU { .. } => Condition::LO,
                    ArmOp::I64LeS { .. } => Condition::LE,
                    ArmOp::I64LeU { .. } => Condition::LS,
                    ArmOp::I64GtS { .. } => Condition::GT,
                    ArmOp::I64GtU { .. } => Condition::HI,
                    ArmOp::I64GeS { .. } => Condition::GE,
                    _ => Condition::HS,
                };
                return self
                    .encode_arm(&ArmOp::I64SetCond {
                        rd: *rd,
                        rn_lo: *rnlo,
                        rn_hi: *rnhi,
                        rm_lo: *rmlo,
                        rm_hi: *rmhi,
                        cond,
                    })
                    .map(Some);
            }

            // I64Mul: cross products into R12, then UMULL — same sequence and
            // ordering as the Thumb-2 arm (R12 is encoder scratch, #212).
            ArmOp::I64Mul {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi,
            } => {
                let (dl, dh) = (reg_to_bits(rd_lo), reg_to_bits(rd_hi));
                let (nl, nh) = (reg_to_bits(rn_lo), reg_to_bits(rn_hi));
                let (ml, mh) = (reg_to_bits(rm_lo), reg_to_bits(rm_hi));
                // MUL R12, rn_lo, rm_hi   (R12 = a_lo * b_hi)
                w(&mut b, 0xE000_0090 | (12 << 16) | (mh << 8) | nl);
                // MLA R12, rn_hi, rm_lo, R12  (R12 += a_hi * b_lo)
                w(
                    &mut b,
                    0xE020_0090 | (12 << 16) | (12 << 12) | (ml << 8) | nh,
                );
                // UMULL rd_lo, rd_hi, rn_lo, rm_lo
                w(
                    &mut b,
                    0xE080_0090 | (dh << 16) | (dl << 12) | (ml << 8) | nl,
                );
                // ADD rd_hi, rd_hi, R12
                w(&mut b, 0xE080_0000 | (dh << 16) | (dh << 12) | 12);
            }

            // I64Shl / I64ShrU / I64ShrS: same small/large-shift structure as
            // the Thumb-2 arms. #1048: the expansion must never write its own
            // input operands — the pre-#1048 A32 arms masked the amount in
            // place (`AND ml, ml, #63`) and used the amount's home high
            // register as scratch, identically to the Thumb-2 defect. R12
            // (encoder scratch, never allocatable, #212) is the ONLY
            // temporary; the masked amount is re-derived from the untouched
            // rm_lo where a second live temp would otherwise be needed.
            // Register-controlled shifts >= 32 yield 0, which the small path
            // relies on for n = 0. Same #1039-style loud alias guards as the
            // Thumb-2 arms.
            ArmOp::I64Shl {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi: _,
            } => {
                let (dl, dh) = (reg_to_bits(rd_lo), reg_to_bits(rd_hi));
                let (nl, nh) = (reg_to_bits(rn_lo), reg_to_bits(rn_hi));
                let ml = reg_to_bits(rm_lo);
                if dh == nl || dh == ml {
                    return Err(synth_core::Error::synthesis(format!(
                        "I64Shl (A32): rd_hi {rd_hi:?} aliases an input ({rn_lo:?}/{rm_lo:?}) still live inside the expansion (#1048)"
                    )));
                }
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                w(&mut b, 0xE250_0020 | (12 << 16) | (12 << 12)); // SUBS r12, r12, #32
                w(&mut b, 0x5A00_0007); //                            BPL  .large
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                shift_reg(&mut b, LSL, dh, nh, 12); //               dh = hi << n
                w(&mut b, 0xE260_0020 | (12 << 16) | (12 << 12)); // RSB  r12, r12, #32
                shift_reg(&mut b, LSR, 12, nl, 12); //               r12 = lo >> (32-n)
                w(&mut b, 0xE180_0000 | (dh << 16) | (dh << 12) | 12); // ORR dh, dh, r12
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                shift_reg(&mut b, LSL, dl, nl, 12); //               dl = lo << n
                w(&mut b, 0xEA00_0001); //                            B    .done
                shift_reg(&mut b, LSL, dh, nl, 12); //               .large: dh = lo << (n-32)
                w(&mut b, 0xE3A0_0000 | (dl << 12)); //              MOV  dl, #0
            }
            ArmOp::I64ShrU {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi: _,
            } => {
                let (dl, dh) = (reg_to_bits(rd_lo), reg_to_bits(rd_hi));
                let (nl, nh) = (reg_to_bits(rn_lo), reg_to_bits(rn_hi));
                let ml = reg_to_bits(rm_lo);
                if dl == nh || dl == ml {
                    return Err(synth_core::Error::synthesis(format!(
                        "I64ShrU (A32): rd_lo {rd_lo:?} aliases an input ({rn_hi:?}/{rm_lo:?}) still live inside the expansion (#1048)"
                    )));
                }
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                w(&mut b, 0xE250_0020 | (12 << 16) | (12 << 12)); // SUBS r12, r12, #32
                w(&mut b, 0x5A00_0007); //                            BPL  .large
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                shift_reg(&mut b, LSR, dl, nl, 12); //               dl = lo >> n
                w(&mut b, 0xE260_0020 | (12 << 16) | (12 << 12)); // RSB  r12, r12, #32
                shift_reg(&mut b, LSL, 12, nh, 12); //               r12 = hi << (32-n)
                w(&mut b, 0xE180_0000 | (dl << 16) | (dl << 12) | 12); // ORR dl, dl, r12
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                shift_reg(&mut b, LSR, dh, nh, 12); //               dh = hi >> n
                w(&mut b, 0xEA00_0001); //                            B    .done
                shift_reg(&mut b, LSR, dl, nh, 12); //               .large: dl = hi >> (n-32)
                w(&mut b, 0xE3A0_0000 | (dh << 12)); //              MOV  dh, #0
            }
            ArmOp::I64ShrS {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi: _,
            } => {
                let (dl, dh) = (reg_to_bits(rd_lo), reg_to_bits(rd_hi));
                let (nl, nh) = (reg_to_bits(rn_lo), reg_to_bits(rn_hi));
                let ml = reg_to_bits(rm_lo);
                if dl == nh || dl == ml {
                    return Err(synth_core::Error::synthesis(format!(
                        "I64ShrS (A32): rd_lo {rd_lo:?} aliases an input ({rn_hi:?}/{rm_lo:?}) still live inside the expansion (#1048)"
                    )));
                }
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                w(&mut b, 0xE250_0020 | (12 << 16) | (12 << 12)); // SUBS r12, r12, #32
                w(&mut b, 0x5A00_0007); //                            BPL  .large
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                shift_reg(&mut b, LSR, dl, nl, 12); //               dl = lo >> n
                w(&mut b, 0xE260_0020 | (12 << 16) | (12 << 12)); // RSB  r12, r12, #32
                shift_reg(&mut b, LSL, 12, nh, 12); //               r12 = hi << (32-n)
                w(&mut b, 0xE180_0000 | (dl << 16) | (dl << 12) | 12); // ORR dl, dl, r12
                w(&mut b, 0xE200_003F | (ml << 16) | (12 << 12)); // AND  r12, ml, #63
                shift_reg(&mut b, ASR, dh, nh, 12); //               dh = hi >> n (arith)
                w(&mut b, 0xEA00_0001); //                            B    .done
                shift_reg(&mut b, ASR, dl, nh, 12); //               .large: dl = hi >> (n-32)
                w(&mut b, 0xE1A0_0040 | (dh << 12) | (31 << 7) | nh); // ASR dh, nh, #31
            }

            // I64Rotl / I64Rotr: the #610 fixed-ABI wrapper (A32 form) around
            // the same fixed-register core as the Thumb-2 arms — value in
            // R0:R1, amount in R2, scratch R3 + R12.
            ArmOp::I64Rotl {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                shift,
            } => {
                emit_a32_i64_fixed_abi_entry(&mut b, &[rnlo, rnhi, shift]);
                for word in [
                    0xE202_203Fu32, // AND  R2, R2, #63   (mask amount mod 64)
                    0xE252_3020,    // SUBS R3, R2, #32   (R3 = n-32, sets N)
                    0x5A00_0007,    // BPL  .large        (n >= 32)
                    // --- small rotation (n < 32) ---
                    0xE262_3020, // RSB  R3, R2, #32   (R3 = 32-n)
                    0xE1A0_C330, // LSR  R12, R0, R3   (lo >> (32-n))
                    0xE1A0_3331, // LSR  R3, R1, R3    (hi >> (32-n))
                    0xE1A0_1211, // LSL  R1, R1, R2    (hi << n)
                    0xE181_100C, // ORR  R1, R1, R12   (new_hi)
                    0xE1A0_0210, // LSL  R0, R0, R2    (lo << n)
                    0xE180_0003, // ORR  R0, R0, R3    (new_lo)
                    0xEA00_0007, // B    .done
                    // --- large rotation (n >= 32), R3 = m = n-32 ---
                    0xE263_2020, // RSB  R2, R3, #32   (R2 = 32-m = 64-n)
                    0xE1A0_C231, // LSR  R12, R1, R2   (hi >> (64-n))
                    0xE1A0_2230, // LSR  R2, R0, R2    (lo >> (64-n))
                    0xE1A0_0310, // LSL  R0, R0, R3    (lo << m)
                    0xE1A0_1311, // LSL  R1, R1, R3    (hi << m)
                    0xE180_C00C, // ORR  R12, R0, R12  (new_hi = (lo<<m)|(hi>>(64-n)))
                    0xE181_0002, // ORR  R0, R1, R2    (new_lo = (hi<<m)|(lo>>(64-n)))
                    0xE1A0_100C, // MOV  R1, R12       (new_hi into place)
                ] {
                    w(&mut b, word);
                }
                emit_a32_i64_fixed_abi_exit(&mut b, rdlo, rdhi)?;
            }
            ArmOp::I64Rotr {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                shift,
            } => {
                emit_a32_i64_fixed_abi_entry(&mut b, &[rnlo, rnhi, shift]);
                for word in [
                    0xE202_203Fu32, // AND  R2, R2, #63   (mask amount mod 64)
                    0xE252_3020,    // SUBS R3, R2, #32   (R3 = n-32, sets N)
                    0x5A00_0007,    // BPL  .large        (n >= 32)
                    // --- small rotation (n < 32) ---
                    0xE262_3020, // RSB  R3, R2, #32   (R3 = 32-n)
                    0xE1A0_C311, // LSL  R12, R1, R3   (hi << (32-n))
                    0xE1A0_3310, // LSL  R3, R0, R3    (lo << (32-n))
                    0xE1A0_0230, // LSR  R0, R0, R2    (lo >> n)
                    0xE180_000C, // ORR  R0, R0, R12   (new_lo)
                    0xE1A0_1231, // LSR  R1, R1, R2    (hi >> n)
                    0xE181_1003, // ORR  R1, R1, R3    (new_hi)
                    0xEA00_0007, // B    .done
                    // --- large rotation (n >= 32), R3 = m = n-32 ---
                    0xE263_2020, // RSB  R2, R3, #32   (R2 = 32-m = 64-n)
                    0xE1A0_C210, // LSL  R12, R0, R2   (lo << (64-n))
                    0xE1A0_2211, // LSL  R2, R1, R2    (hi << (64-n))
                    0xE1A0_1331, // LSR  R1, R1, R3    (hi >> m)
                    0xE181_C00C, // ORR  R12, R1, R12  (new_lo = (hi>>m)|(lo<<(64-n)))
                    0xE1A0_1330, // LSR  R1, R0, R3    (lo >> m)
                    0xE181_1002, // ORR  R1, R1, R2    (new_hi = (lo>>m)|(hi<<(64-n)))
                    0xE1A0_000C, // MOV  R0, R12       (new_lo into place)
                ] {
                    w(&mut b, word);
                }
                emit_a32_i64_fixed_abi_exit(&mut b, rdlo, rdhi)?;
            }

            // I64Clz: CLZ(hi), or 32 + CLZ(lo) when hi == 0. Conditional
            // execution replaces the Thumb branches; like the Thumb arm, the
            // high word of the result pair (rnhi) is cleared last.
            ArmOp::I64Clz { rd, rnlo, rnhi } => {
                let (rd_b, lo, hi) = (reg_to_bits(rd), reg_to_bits(rnlo), reg_to_bits(rnhi));
                w(&mut b, 0xE350_0000 | (hi << 16)); //              CMP   rnhi, #0
                w(&mut b, 0x116F_0F10 | (rd_b << 12) | hi); //       CLZNE rd, rnhi
                w(&mut b, 0x016F_0F10 | (rd_b << 12) | lo); //       CLZEQ rd, rnlo
                w(&mut b, 0x0280_0020 | (rd_b << 16) | (rd_b << 12)); // ADDEQ rd, rd, #32
                // #1048: the former trailing `MOV rnhi, #0` is GONE — it
                // wrote the OPERAND's home high register (see the Thumb-2
                // I64Clz comment). Callers that relied on the implicit clear
                // emit their own explicit hi-zero op.
            }

            // I64Ctz: CLZ(RBIT(lo)), or 32 + CLZ(RBIT(hi)) when lo == 0.
            // RBIT/CLZ leave the flags intact, so the CMP's Z survives to the
            // conditional ADD.
            ArmOp::I64Ctz { rd, rnlo, rnhi } => {
                let (rd_b, lo, hi) = (reg_to_bits(rd), reg_to_bits(rnlo), reg_to_bits(rnhi));
                w(&mut b, 0xE350_0000 | (lo << 16)); //              CMP    rnlo, #0
                w(&mut b, 0x16FF_0F30 | (rd_b << 12) | lo); //       RBITNE rd, rnlo
                w(&mut b, 0x06FF_0F30 | (rd_b << 12) | hi); //       RBITEQ rd, rnhi
                w(&mut b, 0xE16F_0F10 | (rd_b << 12) | rd_b); //     CLZ    rd, rd
                w(&mut b, 0x0280_0020 | (rd_b << 16) | (rd_b << 12)); // ADDEQ rd, rd, #32
                // #1048: no trailing `MOV rnhi, #0` — see I64Clz above.
            }

            // I64Const: MOVW/MOVT per half (MOVT elided when the half fits in
            // 16 bits, mirroring the Thumb-2 arm).
            ArmOp::I64Const { rdlo, rdhi, value } => {
                let lo32 = *value as u32;
                let hi32 = (*value >> 32) as u32;
                movw(&mut b, reg_to_bits(rdlo), lo32 & 0xFFFF);
                if lo32 > 0xFFFF {
                    movt(&mut b, reg_to_bits(rdlo), lo32 >> 16);
                }
                movw(&mut b, reg_to_bits(rdhi), hi32 & 0xFFFF);
                if hi32 > 0xFFFF {
                    movt(&mut b, reg_to_bits(rdhi), hi32 >> 16);
                }
            }

            // I64Ldr / I64Str: two word accesses at [base, #off] / #off+4.
            // A register offset is materialized into IP once (the #206/#372
            // hazard: dropping it would read the wrong address).
            // RQ-63-ARMI64OFF (#1165): an offset the pair form cannot hold
            // (> 0xFFB, so the high half's +4 leaves imm12) used to be a loud
            // decline here — 46 of the 110 core-module declines in v0.62's ARM
            // census, all on the `-b arm` (Arm32) default target. It is now
            // MATERIALIZED (MOVW/MOVT + ADD, the A32 mirror of #382's Thumb-2
            // `i64_effective_base`); in-range offsets stay byte-identical.
            ArmOp::I64Ldr { rdlo, rdhi, addr } | ArmOp::I64Str { rdlo, rdhi, addr } => {
                let (base, off) = a32_effective_base(&mut b, addr, A32_I64_PAIR_IMM12_MAX)?;
                let base = reg_to_bits(&base);
                let opc: u32 = if matches!(op, ArmOp::I64Ldr { .. }) {
                    0xE590_0000 // LDR
                } else {
                    0xE580_0000 // STR
                };
                w(&mut b, opc | (base << 16) | (reg_to_bits(rdlo) << 12) | off);
                w(
                    &mut b,
                    opc | (base << 16) | (reg_to_bits(rdhi) << 12) | (off + 4),
                );
            }

            // I64ExtendI32S: rdlo = rn; rdhi = rdlo >> 31 (arithmetic).
            ArmOp::I64ExtendI32S { rdlo, rdhi, rn } => {
                if rdlo != rn {
                    w(
                        &mut b,
                        0xE1A0_0000 | (reg_to_bits(rdlo) << 12) | reg_to_bits(rn),
                    );
                }
                w(
                    &mut b,
                    0xE1A0_0040 | (reg_to_bits(rdhi) << 12) | (31 << 7) | reg_to_bits(rdlo),
                );
            }

            // I64ExtendI32U: rdlo = rn; rdhi = 0.
            ArmOp::I64ExtendI32U { rdlo, rdhi, rn } => {
                if rdlo != rn {
                    w(
                        &mut b,
                        0xE1A0_0000 | (reg_to_bits(rdlo) << 12) | reg_to_bits(rn),
                    );
                }
                w(&mut b, 0xE3A0_0000 | (reg_to_bits(rdhi) << 12));
            }

            // I64Extend8S / I64Extend16S: SXTB/SXTH then sign-fill the high word.
            ArmOp::I64Extend8S { rdlo, rdhi, rnlo } => {
                w(
                    &mut b,
                    0xE6AF_0070 | (reg_to_bits(rdlo) << 12) | reg_to_bits(rnlo),
                );
                w(
                    &mut b,
                    0xE1A0_0040 | (reg_to_bits(rdhi) << 12) | (31 << 7) | reg_to_bits(rdlo),
                );
            }
            ArmOp::I64Extend16S { rdlo, rdhi, rnlo } => {
                w(
                    &mut b,
                    0xE6BF_0070 | (reg_to_bits(rdlo) << 12) | reg_to_bits(rnlo),
                );
                w(
                    &mut b,
                    0xE1A0_0040 | (reg_to_bits(rdhi) << 12) | (31 << 7) | reg_to_bits(rdlo),
                );
            }
            ArmOp::I64Extend32S { rdlo, rdhi, rnlo } => {
                if rdlo != rnlo {
                    w(
                        &mut b,
                        0xE1A0_0000 | (reg_to_bits(rdlo) << 12) | reg_to_bits(rnlo),
                    );
                }
                w(
                    &mut b,
                    0xE1A0_0040 | (reg_to_bits(rdhi) << 12) | (31 << 7) | reg_to_bits(rnlo),
                );
            }

            // I32WrapI64: take the low word. When rd == rnlo this is a genuine
            // no-op (the one case where a NOP word is the correct encoding).
            ArmOp::I32WrapI64 { rd, rnlo } => {
                w(
                    &mut b,
                    0xE1A0_0000 | (reg_to_bits(rd) << 12) | reg_to_bits(rnlo),
                );
            }

            // I64Add / I64Sub: the classic pair — ADDS lo + ADC hi (SUBS/SBC).
            // The selector emits these as separate Adds/Adc ops; the fused
            // variants are verification-constructed, but they encode for real.
            ArmOp::I64Add {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                dp_reg(
                    &mut b,
                    0xE090_0000, // ADDS
                    reg_to_bits(rdlo),
                    reg_to_bits(rnlo),
                    reg_to_bits(rmlo),
                );
                dp_reg(
                    &mut b,
                    0xE0A0_0000, // ADC
                    reg_to_bits(rdhi),
                    reg_to_bits(rnhi),
                    reg_to_bits(rmhi),
                );
            }
            ArmOp::I64Sub {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                dp_reg(
                    &mut b,
                    0xE050_0000, // SUBS
                    reg_to_bits(rdlo),
                    reg_to_bits(rnlo),
                    reg_to_bits(rmlo),
                );
                dp_reg(
                    &mut b,
                    0xE0C0_0000, // SBC
                    reg_to_bits(rdhi),
                    reg_to_bits(rnhi),
                    reg_to_bits(rmhi),
                );
            }

            // I64And / I64Or / I64Xor: two independent word ops.
            ArmOp::I64And {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64Or {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            }
            | ArmOp::I64Xor {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let base = match op {
                    ArmOp::I64And { .. } => 0xE000_0000, // AND
                    ArmOp::I64Or { .. } => 0xE180_0000,  // ORR
                    _ => 0xE020_0000,                    // EOR
                };
                dp_reg(
                    &mut b,
                    base,
                    reg_to_bits(rdlo),
                    reg_to_bits(rnlo),
                    reg_to_bits(rmlo),
                );
                dp_reg(
                    &mut b,
                    base,
                    reg_to_bits(rdhi),
                    reg_to_bits(rnhi),
                    reg_to_bits(rmhi),
                );
            }

            // I64DivU: binary long division — A32 transcription of the Thumb-2
            // #610/#613 arm (fixed-ABI marshal, zero-divisor trap, 64-round
            // shift-subtract core, quotient to R0:R1, result to rd pair).
            ArmOp::I64DivU {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
            } => {
                emit_a32_i64_fixed_abi_entry(&mut b, &[rnlo, rnhi, rmlo, rmhi]);
                // #494 phase 2b: elided only under a certificate-discharged
                // UNSAT(P ∧ divisor == 0) obligation (fact-spec pass).
                if !elide_zero_guard {
                    emit_a32_i64_divisor_zero_trap(&mut b);
                }
                w(&mut b, 0xE92D_00F0); // PUSH {R4-R7}
                for r in 4..8u32 {
                    w(&mut b, 0xE3A0_0000 | (r << 12)); // MOV Rr, #0
                }
                div_loop(&mut b, 12); // counter in R12 (encoder scratch)
                w(&mut b, 0xE1A0_0004); // MOV R0, R4 (quotient lo)
                w(&mut b, 0xE1A0_1005); // MOV R1, R5 (quotient hi)
                w(&mut b, 0xE8BD_00F0); // POP {R4-R7}
                emit_a32_i64_fixed_abi_exit(&mut b, rdlo, rdhi)?;
            }

            // I64DivS: sign-extract, unsigned core, conditional negate —
            // A32 transcription of the Thumb-2 arm.
            ArmOp::I64DivS {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
                elide_overflow_guard,
            } => {
                emit_a32_i64_fixed_abi_entry(&mut b, &[rnlo, rnhi, rmlo, rmhi]);
                // #494 phase 2b: two INDEPENDENT guards, two INDEPENDENT
                // obligations. The zero guard falls to UNSAT(P ∧ divisor == 0);
                // the #633 overflow guard falls ONLY to
                // UNSAT(P ∧ dividend == INT64_MIN ∧ divisor == -1) — a
                // divisor-nonzero fact alone must keep it.
                if !elide_zero_guard {
                    emit_a32_i64_divisor_zero_trap(&mut b);
                }
                if !elide_overflow_guard {
                    // #633: INT64_MIN / -1 overflows — trap like the i32 path
                    // (rem_s stays guard-free: rem_s(INT64_MIN, -1) == 0).
                    emit_a32_i64_divs_overflow_trap(&mut b);
                }
                w(&mut b, 0xE92D_0FF0); // PUSH {R4-R11}
                w(&mut b, 0xE021_9003); // EOR R9, R1, R3 (result sign in MSB)
                skip_negate_if_positive(&mut b, 1);
                negate64(&mut b, 0, 1);
                skip_negate_if_positive(&mut b, 3);
                negate64(&mut b, 2, 3);
                for r in 4..8u32 {
                    w(&mut b, 0xE3A0_0000 | (r << 12)); // MOV Rr, #0
                }
                div_loop(&mut b, 8); // counter in R8 (saved above)
                w(&mut b, 0xE1A0_0004); // MOV R0, R4
                w(&mut b, 0xE1A0_1005); // MOV R1, R5
                skip_negate_if_positive(&mut b, 9);
                negate64(&mut b, 0, 1);
                w(&mut b, 0xE8BD_0FF0); // POP {R4-R11}
                emit_a32_i64_fixed_abi_exit(&mut b, rdlo, rdhi)?;
            }

            // I64RemU: same core as I64DivU, returns the remainder (R6:R7).
            ArmOp::I64RemU {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
            } => {
                emit_a32_i64_fixed_abi_entry(&mut b, &[rnlo, rnhi, rmlo, rmhi]);
                if !elide_zero_guard {
                    emit_a32_i64_divisor_zero_trap(&mut b);
                }
                w(&mut b, 0xE92D_01F0); // PUSH {R4-R8}
                for r in 4..8u32 {
                    w(&mut b, 0xE3A0_0000 | (r << 12)); // MOV Rr, #0
                }
                div_loop(&mut b, 8);
                w(&mut b, 0xE1A0_0006); // MOV R0, R6 (remainder lo)
                w(&mut b, 0xE1A0_1007); // MOV R1, R7 (remainder hi)
                w(&mut b, 0xE8BD_01F0); // POP {R4-R8}
                emit_a32_i64_fixed_abi_exit(&mut b, rdlo, rdhi)?;
            }

            // I64RemS: remainder takes the DIVIDEND's sign (WASM semantics).
            ArmOp::I64RemS {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
            } => {
                emit_a32_i64_fixed_abi_entry(&mut b, &[rnlo, rnhi, rmlo, rmhi]);
                if !elide_zero_guard {
                    emit_a32_i64_divisor_zero_trap(&mut b);
                }
                w(&mut b, 0xE92D_0FF0); // PUSH {R4-R11}
                w(&mut b, 0xE1A0_9001); // MOV R9, R1 (dividend sign)
                skip_negate_if_positive(&mut b, 1);
                negate64(&mut b, 0, 1);
                skip_negate_if_positive(&mut b, 3);
                negate64(&mut b, 2, 3);
                for r in 4..8u32 {
                    w(&mut b, 0xE3A0_0000 | (r << 12)); // MOV Rr, #0
                }
                div_loop(&mut b, 8);
                w(&mut b, 0xE1A0_0006); // MOV R0, R6
                w(&mut b, 0xE1A0_1007); // MOV R1, R7
                skip_negate_if_positive(&mut b, 9);
                negate64(&mut b, 0, 1);
                w(&mut b, 0xE8BD_0FF0); // POP {R4-R11}
                emit_a32_i64_fixed_abi_exit(&mut b, rdlo, rdhi)?;
            }

            // Popcnt (i32): bit-twiddle expansion (no native A32 popcount),
            // mirroring the Thumb-2 arm's #1021 register contract: R12 is the
            // ONLY scratch. The previous transcription copied the old Thumb
            // contract's R11 borrow — but R11 is the linear-memory base on
            // this path too, so it inherited the same live miscompile. A32
            // has no ThumbExpandImm for 0xXYXYXYXY masks, so instead the
            // barrel shifter folds each shift into the mask AND itself
            // (`AND R12, R12, rd, LSR #n`), and step 2 recovers `x & C` from
            // one term via `x - (((x >> 2) & C) << 2) = x & C` — the second
            // temp disappears algebraically. Straight-line, no PUSH/POP,
            // nothing to skip on a trap edge.
            ArmOp::Popcnt { rd, rm } => {
                let rd_b = reg_to_bits(rd);
                // Defensive (#1021), same contract as the Thumb-2 arm.
                if rd_b >= 11 {
                    return Err(synth_core::Error::synthesis(
                        "Popcnt destination must be R0-R10: R11 is the linear-memory \
                         base and R12 is the expansion's scratch (#1021)",
                    ));
                }
                if rd != rm {
                    w(&mut b, 0xE1A0_0000 | (rd_b << 12) | reg_to_bits(rm)); // MOV rd, rm
                }
                // x = x - ((x >> 1) & 0x55555555)
                movw(&mut b, 12, 0x5555);
                movt(&mut b, 12, 0x5555);
                dp_reg_shift(&mut b, 0xE000_0000, 12, 12, rd_b, LSR, 1); // AND R12, R12, rd, LSR #1
                dp_reg(&mut b, 0xE040_0000, rd_b, rd_b, 12); //             SUB rd, rd, R12
                // x = (x & 0x33333333) + ((x >> 2) & 0x33333333), one temp:
                //   R12 = (x >> 2) & C; x - (R12 << 2) = x & C; then + R12.
                movw(&mut b, 12, 0x3333);
                movt(&mut b, 12, 0x3333);
                dp_reg_shift(&mut b, 0xE000_0000, 12, 12, rd_b, LSR, 2); // AND R12, R12, rd, LSR #2
                dp_reg_shift(&mut b, 0xE040_0000, rd_b, rd_b, 12, LSL, 2); // SUB rd, rd, R12, LSL #2
                dp_reg(&mut b, 0xE080_0000, rd_b, rd_b, 12); //              ADD rd, rd, R12
                // x = (x + (x >> 4)) & 0x0F0F0F0F
                dp_reg_shift(&mut b, 0xE080_0000, rd_b, rd_b, rd_b, LSR, 4); // ADD rd, rd, rd, LSR #4
                movw(&mut b, 12, 0x0F0F);
                movt(&mut b, 12, 0x0F0F);
                dp_reg(&mut b, 0xE000_0000, rd_b, rd_b, 12); // AND rd, rd, R12
                // x += x >> 8; x += x >> 16; x &= 0x3F
                dp_reg_shift(&mut b, 0xE080_0000, rd_b, rd_b, rd_b, LSR, 8);
                dp_reg_shift(&mut b, 0xE080_0000, rd_b, rd_b, rd_b, LSR, 16);
                w(&mut b, 0xE200_003F | (rd_b << 16) | (rd_b << 12)); // AND rd, rd, #63
            }

            // I64Popcnt: POPCNT(lo) + POPCNT(hi) — A32 transcription of the
            // Thumb-2 arm (R3/R4/R5 saved, mul-based per-word fold, high
            // result word rnhi cleared last, mirroring the Thumb contract).
            ArmOp::I64Popcnt { rd, rnlo, rnhi } => {
                let hi = reg_to_bits(rnhi);
                w(&mut b, 0xE92D_0038); // PUSH {R3, R4, R5}
                // #632 audit: route rnlo through R12 so a pair living at
                // (R3,R4) cannot read a clobbered R4 (sources read before any
                // scratch register they could occupy is written).
                w(&mut b, 0xE1A0_C000 | reg_to_bits(rnlo)); // MOV R12, rnlo
                w(&mut b, 0xE1A0_5000 | hi); //                MOV R5, rnhi
                w(&mut b, 0xE1A0_400C); //                     MOV R4, R12
                popcnt_word(&mut b, 4, 3);
                popcnt_word(&mut b, 5, 3);
                // #632: carry the count across the scratch restore in R12 —
                // rd is allocator-assigned and can land inside {R3,R4,R5};
                // the old `ADD rd, R4, R5` before the POP was destroyed by
                // the restore. R12 is never allocatable and never restored.
                dp_reg(&mut b, 0xE080_0000, 12, 4, 5); // ADD R12, R4, R5
                w(&mut b, 0xE8BD_0038); // POP {R3, R4, R5}
                w(&mut b, 0xE1A0_0000 | (reg_to_bits(rd) << 12) | 12); // MOV rd, R12
                // #1048: no trailing `MOV rnhi, #0` — the hi-word clear wrote
                // the OPERAND's home high register; callers emit it explicitly.
            }

            _ => return Ok(None),
        }
        Ok(Some(b))
    }

    fn encode_arm(&self, op: &ArmOp) -> Result<Vec<u8>> {
        // #615: A32 multi-instruction expansions (i64 arithmetic/shift/rotate/
        // compare, SetCond/SelectMove, popcnt, ...). These ops were literal
        // NOPs on the A32 path — user-reachable via `--target cortex-r5` —
        // so the value silently vanished. Mirror of the #594 CallIndirect
        // early-return: if the expansion helper covers the op, its bytes are
        // the encoding.
        if let Some(bytes) = self.encode_arm_expanded(op)? {
            return Ok(bytes);
        }
        // #206: ARM32 register-offset loads/stores. `encode_mem_addr` only
        // returns the 12-bit immediate, so the immediate-form arms below
        // silently DROP `addr.offset_reg` — a runtime address index vanished,
        // turning `ldr rd,[rn,rm,#off]` into `ldr rd,[rn,#off]` (the access went
        // to the wrong address). Compute the effective base into IP and re-encode
        // against `[ip, #off]`, which is uniform for word/byte/halfword/signed.
        if let Some(bytes) = self.encode_arm_reg_offset_mem(op)? {
            return Ok(bytes);
        }
        // #594: call_indirect was encoded as a literal NOP on the A32 path
        // (`--target cortex-r5`) — the call never happened and the function
        // silently returned garbage. Emit the same three-instruction expansion
        // as the Thumb-2 path (R11 = function-pointer table base, R12 scratch):
        //   MOV r12, idx, LSL #2 ; LDR r12, [r11, r12] ; BLX r12
        if let ArmOp::CallIndirect {
            table_index_reg,
            table_size,
            table_byte_offset,
            null_check,
            type_check,
            ..
        } = op
        {
            return Ok(Self::encode_arm_call_indirect(
                table_index_reg,
                *table_size,
                *table_byte_offset,
                *null_check,
                *type_check,
            ));
        }
        let instr: u32 = match op {
            // Data processing instructions
            ArmOp::Add { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // ADD encoding: cond(4) | 00 | I(1) | 0100 | S(1) | Rn(4) | Rd(4) | operand2(12)
                0xE0800000 // condition=always(E), opcode=ADD(0100), S=0
                    | (i_flag << 25)
                    | (rn_bits << 16)
                    | (rd_bits << 12)
                    | op2_bits
            }

            ArmOp::Sub { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // SUB encoding: opcode=0010
                0xE0400000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            // i64 support: ADDS, ADC, SUBS, SBC for ARM32
            ArmOp::Adds { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // ADDS encoding: opcode=0100, S=1
                0xE0900000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Adc { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // ADC encoding: opcode=0101
                0xE0A00000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Subs { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // SUBS encoding: opcode=0010, S=1
                0xE0500000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Sbc { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // SBC encoding: opcode=0110
                0xE0C00000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Mul { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);

                // MUL encoding: cond(4) | 000000 | A(1) | S(1) | Rd(4) | Rn(4) | Rs(4) | 1001 | Rm(4)
                0xE0000090 | (rd_bits << 16) | (rn_bits << 8) | rm_bits
            }

            ArmOp::Umull { rdlo, rdhi, rn, rm } => {
                let rdlo_bits = reg_to_bits(rdlo);
                let rdhi_bits = reg_to_bits(rdhi);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);

                // UMULL encoding: cond(4) | 0000 1000 | RdHi(4) | RdLo(4) | Rm(4) | 1001 | Rn(4)
                0xE0800090 | (rdhi_bits << 16) | (rdlo_bits << 12) | (rm_bits << 8) | rn_bits
            }

            ArmOp::Sdiv { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);

                // SDIV encoding: cond(4) | 01110001 | Rd(4) | 1111 | Rm(4) | 0001 | Rn(4)
                // ARMv7-M and above
                0xE710F010 | (rd_bits << 16) | (rm_bits << 8) | rn_bits
            }

            ArmOp::Udiv { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);

                // UDIV encoding: cond(4) | 01110011 | Rd(4) | 1111 | Rm(4) | 0001 | Rn(4)
                // ARMv7-M and above
                0xE730F010 | (rd_bits << 16) | (rm_bits << 8) | rn_bits
            }

            ArmOp::Mls { rd, rn, rm, ra } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                let ra_bits = reg_to_bits(ra);

                // MLS encoding: cond(4) | 00000110 | Rd(4) | Ra(4) | Rm(4) | 1001 | Rn(4)
                // Rd = Ra - (Rn * Rm)
                0xE0600090 | (rd_bits << 16) | (ra_bits << 12) | (rm_bits << 8) | rn_bits
            }

            ArmOp::Mla { rd, rn, rm, ra } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                let ra_bits = reg_to_bits(ra);

                // MLA encoding: cond(4) | 0000001 S | Rd(4) | Ra(4) | Rm(4) | 1001 | Rn(4)
                // Rd = Ra + (Rn * Rm). Base 0xE0200090 (S=0).
                0xE0200090 | (rd_bits << 16) | (ra_bits << 12) | (rm_bits << 8) | rn_bits
            }

            ArmOp::And { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // AND encoding: opcode=0000
                0xE0000000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Orr { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // ORR encoding: opcode=1100
                0xE1800000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Eor { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // EOR encoding: opcode=0001
                0xE0200000 | (i_flag << 25) | (rn_bits << 16) | (rd_bits << 12) | op2_bits
            }

            // Shift instructions
            ArmOp::Lsl { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let shift_bits = *shift & 0x1F;

                // LSL encoding: MOV with shift
                0xE1A00000 | (rd_bits << 12) | (shift_bits << 7) | rn_bits
            }

            ArmOp::Lsr { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let shift_bits = *shift & 0x1F;

                // LSR encoding
                0xE1A00020 | (rd_bits << 12) | (shift_bits << 7) | rn_bits
            }

            ArmOp::Asr { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let shift_bits = *shift & 0x1F;

                // ASR encoding
                0xE1A00040 | (rd_bits << 12) | (shift_bits << 7) | rn_bits
            }

            ArmOp::Ror { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let shift_bits = *shift & 0x1F;

                // ROR encoding: MOV with ROR shift
                0xE1A00060 | (rd_bits << 12) | (shift_bits << 7) | rn_bits
            }

            // Register-based shifts (ARM32)
            // LSL Rd, Rn, Rm: cond 0001101S 0000 Rd Rs 0001 Rn
            ArmOp::LslReg { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                0xE1A00010 | (rd_bits << 12) | (rm_bits << 8) | rn_bits
            }
            ArmOp::LsrReg { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                0xE1A00030 | (rd_bits << 12) | (rm_bits << 8) | rn_bits
            }
            ArmOp::AsrReg { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                0xE1A00050 | (rd_bits << 12) | (rm_bits << 8) | rn_bits
            }
            ArmOp::RorReg { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                0xE1A00070 | (rd_bits << 12) | (rm_bits << 8) | rn_bits
            }

            // RSB (Reverse Subtract): Rd = imm - Rn
            ArmOp::Rsb { rd, rn, imm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                // RSB encoding: cond(4) | 00 1 0011 S | Rn(4) | Rd(4) | imm12
                // Opcode for RSB = 0011, I=1 (immediate), S=0
                //
                // #681 class audit: the A32 imm12 is a rotate(4):imm8 modified
                // immediate; `*imm & 0xFF` silently encoded a WRONG constant
                // for imm > 0xFF (#378 masking class). All current emitters use
                // imm 32, so erroring here is byte-identical for real codegen.
                if *imm > 0xFF {
                    return Err(synth_core::Error::synthesis(
                        "A32 RSB immediate > 0xFF requires a rotated-immediate encoding \
                         (not supported) — materialize into a register",
                    ));
                }
                0xE2600000 | (rn_bits << 16) | (rd_bits << 12) | (*imm & 0xFF)
            }

            // Bit manipulation instructions
            ArmOp::Clz { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);

                // CLZ encoding: cond(4) | 00010110 | 1111 | Rd(4) | 1111 | 0001 | Rm(4)
                // ARMv5T and above
                0xE16F0F10 | (rd_bits << 12) | rm_bits
            }

            ArmOp::Rbit { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);

                // RBIT encoding: cond(4) | 01101111 | 1111 | Rd(4) | 1111 | 0011 | Rm(4)
                // ARMv6T2 and above
                0xE6FF0F30 | (rd_bits << 12) | rm_bits
            }

            ArmOp::Sxtb { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);

                // SXTB encoding: cond(4) | 01101010 | 1111 | Rd(4) | rotate(2) | 00 | 0111 | Rm(4)
                // ARMv6 and above. rotate=00 for no rotation
                0xE6AF0070 | (rd_bits << 12) | rm_bits
            }

            ArmOp::Sxth { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);

                // SXTH encoding: cond(4) | 01101011 | 1111 | Rd(4) | rotate(2) | 00 | 0111 | Rm(4)
                // ARMv6 and above. rotate=00 for no rotation
                0xE6BF0070 | (rd_bits << 12) | rm_bits
            }

            ArmOp::Uxtb { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);
                // UXTB encoding: cond | 01101110 1111 Rd rotate 00 0111 Rm (rotate=00)
                0xE6EF0070 | (rd_bits << 12) | rm_bits
            }

            ArmOp::Uxth { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);
                // UXTH encoding: cond | 01101111 1111 Rd rotate 00 0111 Rm (rotate=00)
                0xE6FF0070 | (rd_bits << 12) | rm_bits
            }

            // Move instructions
            ArmOp::Mov { rd, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // MOV encoding: opcode=1101
                0xE1A00000 | (i_flag << 25) | (rd_bits << 12) | op2_bits
            }

            ArmOp::Mvn { rd, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // MVN encoding: opcode=1111
                0xE1E00000 | (i_flag << 25) | (rd_bits << 12) | op2_bits
            }

            // RQ-91-M0FLAGS (#1301): MULS, encoded directly in llvm-mc's
            // operand order (`muls rd, rn, rm`: Rn in [3:0], Rm in [11:8]);
            // PC is UNPREDICTABLE in every operand.
            ArmOp::Muls { rd, rn, rm } => {
                if [rd, rn, rm].iter().any(|r| **r == Reg::PC) {
                    return Err(synth_core::Error::synthesis(format!(
                        "{op:?}: PC is UNPREDICTABLE in A32 MULS (RQ-91-M0FLAGS, #1301)"
                    )));
                }
                0xE0100090 | (reg_to_bits(rd) << 16) | (reg_to_bits(rm) << 8) | reg_to_bits(rn)
            }

            // RQ-91-M0FLAGS (#1301): the other flag-setting forms. Each is its
            // flag-preserving twin's A32 word with the S bit (bit 20) set —
            // the same bit in every data-processing encoding. The twin is
            // encoded by THIS encoder, so the operand handling (rotated
            // immediates, shift fields) is not duplicated here.
            ArmOp::Movs { .. }
            | ArmOp::Mvns { .. }
            | ArmOp::Ands { .. }
            | ArmOp::Orrs { .. }
            | ArmOp::Eors { .. }
            | ArmOp::Lsls { .. }
            | ArmOp::Lsrs { .. }
            | ArmOp::Asrs { .. } => {
                let twin = flag_preserving_twin(op)?;
                let word = self.encode_arm(&twin)?;
                let word: [u8; 4] = word.as_slice().try_into().map_err(|_| {
                    synth_core::Error::synthesis(format!(
                        "{op:?}: the A32 twin {twin:?} is not a single word — no S-bit form"
                    ))
                })?;
                u32::from_le_bytes(word) | (1 << 20)
            }

            // MOVW - Move Wide (ARM32)
            // Encoding: cond(4) | 0011 0000 | imm4(4) | Rd(4) | imm12(12)
            ArmOp::Movw { rd, imm16 } => {
                let rd_bits = reg_to_bits(rd);
                let imm4 = ((*imm16 as u32) >> 12) & 0xF;
                let imm12 = (*imm16 as u32) & 0xFFF;
                0xE3000000 | (imm4 << 16) | (rd_bits << 12) | imm12
            }

            // MOVT - Move Top (ARM32)
            // Encoding: cond(4) | 0011 0100 | imm4(4) | Rd(4) | imm12(12)
            ArmOp::Movt { rd, imm16 } => {
                let rd_bits = reg_to_bits(rd);
                let imm4 = ((*imm16 as u32) >> 12) & 0xF;
                let imm12 = (*imm16 as u32) & 0xFFF;
                0xE3400000 | (imm4 << 16) | (rd_bits << 12) | imm12
            }

            // #237: symbol-relative MOVW/MOVT (ARM mode) — addend in place, the
            // backend records the MOVW_ABS/MOVT_ABS relocation against `symbol`.
            ArmOp::MovwSym { rd, addend, .. } => {
                let rd_bits = reg_to_bits(rd);
                let v = (*addend as u32) & 0xffff;
                0xE3000000 | (((v >> 12) & 0xF) << 16) | (rd_bits << 12) | (v & 0xFFF)
            }
            ArmOp::MovtSym { rd, addend, .. } => {
                let rd_bits = reg_to_bits(rd);
                let v = ((*addend as u32) >> 16) & 0xffff;
                0xE3400000 | (((v >> 12) & 0xF) << 16) | (rd_bits << 12) | (v & 0xFFF)
            }

            // #345: LdrSym is the Thumb-2 literal-pool address load. A32 mode is
            // not used for relocatable native-pointer objects; fail loudly rather
            // than miscompile if it is ever reached here.
            ArmOp::LdrSym { .. } => {
                return Err(synth_core::Error::synthesis(
                    "LdrSym (literal-pool address load) is Thumb-2-only",
                ));
            }

            // Compare
            ArmOp::Cmp { rn, op2 } => {
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // CMP encoding: opcode=1010, S=1
                0xE1500000 | (i_flag << 25) | (rn_bits << 16) | op2_bits
            }

            // Compare Negative (CMN) - computes Rn + op2 and sets flags
            ArmOp::Cmn { rn, op2 } => {
                let rn_bits = reg_to_bits(rn);
                let (op2_bits, i_flag) = encode_operand2(op2)?;

                // CMN encoding: opcode=1011, S=1
                0xE1700000 | (i_flag << 25) | (rn_bits << 16) | op2_bits
            }

            // Load/Store
            ArmOp::Ldr { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_bits) = encode_mem_addr(addr)?;

                // LDR encoding: cond(4) | 01 | I(1) | P(1) | U(1) | B(1) | W(1) | L(1) | Rn(4) | Rd(4) | offset(12)
                // P=1 (pre-indexed), U=1 (add offset), L=1 (load)
                0xE5900000 | (base_bits << 16) | (rd_bits << 12) | offset_bits
            }

            ArmOp::Str { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_bits) = encode_mem_addr(addr)?;

                // STR encoding: L=0 (store)
                0xE5800000 | (base_bits << 16) | (rd_bits << 12) | offset_bits
            }

            // Sub-word loads (ARM32 encoding)
            ArmOp::Ldrb { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_bits) = encode_mem_addr(addr)?;
                // LDRB: LDR with B=1 (byte): cond|01|I|P|U|1|W|L|Rn|Rd|offset
                0xE5D00000 | (base_bits << 16) | (rd_bits << 12) | offset_bits
            }

            ArmOp::Ldrsb { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_val) = encode_mem_addr_imm8(addr)?;
                // LDRSB (misc load): cond|000|P|U|1|W|1|Rn|Rd|imm4H|1101|imm4L
                let imm4h = (offset_val >> 4) & 0xF;
                let imm4l = offset_val & 0xF;
                0xE1D000D0 | (base_bits << 16) | (rd_bits << 12) | (imm4h << 8) | imm4l
            }

            ArmOp::Ldrh { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_val) = encode_mem_addr_imm8(addr)?;
                // LDRH (misc load): cond|000|P|U|1|W|1|Rn|Rd|imm4H|1011|imm4L
                let imm4h = (offset_val >> 4) & 0xF;
                let imm4l = offset_val & 0xF;
                0xE1D000B0 | (base_bits << 16) | (rd_bits << 12) | (imm4h << 8) | imm4l
            }

            ArmOp::Ldrsh { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_val) = encode_mem_addr_imm8(addr)?;
                // LDRSH (misc load): cond|000|P|U|1|W|1|Rn|Rd|imm4H|1111|imm4L
                let imm4h = (offset_val >> 4) & 0xF;
                let imm4l = offset_val & 0xF;
                0xE1D000F0 | (base_bits << 16) | (rd_bits << 12) | (imm4h << 8) | imm4l
            }

            // Sub-word stores (ARM32 encoding)
            ArmOp::Strb { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_bits) = encode_mem_addr(addr)?;
                // STRB: STR with B=1 (byte): cond|01|I|P|U|1|W|0|Rn|Rd|offset
                0xE5C00000 | (base_bits << 16) | (rd_bits << 12) | offset_bits
            }

            ArmOp::Strh { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let (base_bits, offset_val) = encode_mem_addr_imm8(addr)?;
                // STRH (misc store): cond|000|P|U|1|W|0|Rn|Rd|imm4H|1011|imm4L
                let imm4h = (offset_val >> 4) & 0xF;
                let imm4l = offset_val & 0xF;
                0xE1C000B0 | (base_bits << 16) | (rd_bits << 12) | (imm4h << 8) | imm4l
            }

            // Memory management (ARM32 encoding)
            ArmOp::MemorySize { rd, page_log2 } => {
                let rd_bits = reg_to_bits(rd);
                let r10_bits = reg_to_bits(&Reg::R10);
                // R10 holds the size in BYTES; `memory.size` answers in DECLARED
                // pages, so shift right by log2(page size) (#1441).
                //
                // SHIFT 0 IS NOT AN LSR, and this is the trap the fix had to
                // avoid: in `cond|000|1101|S|0000|Rd|shift5|type|0|Rm` an
                // `shift5` of 0 with `type=01` (LSR) means SHIFT BY 32, not by
                // zero. `(pagesize 1)` therefore encodes as LSL #0 — the
                // canonical `MOV rd, R10` — and a naive "shift by page_log2"
                // would have emitted a shift of 32 and returned 0. The #180/#185
                // encoder rule applies: Ok-or-Err, never a silent wrong word.
                if *page_log2 == 0 {
                    // LSL #0 == MOV rd, R10
                    0xE1A00000 | (rd_bits << 12) | r10_bits
                } else if *page_log2 < 32 {
                    // LSR #page_log2: shift5=page_log2, type=01
                    0xE1A00000 | (rd_bits << 12) | (page_log2 << 7) | (0b01 << 5) | r10_bits
                } else {
                    return Err(synth_core::Error::synthesis(format!(
                        "#1441 internal: memory.size page_log2 = {page_log2} is \
                         not encodable as an ARM32 shift (0..=31) — refusing \
                         rather than emitting a shift of 32"
                    )));
                }
            }

            ArmOp::MemoryGrow { rd, .. } => {
                let rd_bits = reg_to_bits(rd);
                // On embedded, always fail: MOV rd, #-1
                0xE3E00000 | (rd_bits << 12) // MVN rd, #0 = MOV rd, #-1
            }

            // Label pseudo-instruction: emits no machine code
            ArmOp::Label { .. } => {
                return Ok(Vec::new());
            }

            // Branch instructions
            ArmOp::B { label: _ } => {
                // B encoding: cond(4) | 1010 | offset(24)
                // SIZE PROBE ONLY (#1639): imm24 = 0 is `b pc+8`, wrong code.
                // `arm_backend::resolve_a32_branches` rewrites every label
                // branch to `BOffset` in A32 word units before the emit loop,
                // and `validate_a32_branch_targets` refuses any survivor —
                // nothing (no resolver, no relocation) patches this word later.
                0xEA000000
            }

            // Conditional branch to label (generic)
            ArmOp::Bcc { cond, label: _ } => {
                use synth_synthesis::Condition;
                let cond_bits: u32 = match cond {
                    Condition::EQ => 0x0,
                    Condition::NE => 0x1,
                    Condition::HS => 0x2,
                    Condition::LO => 0x3,
                    Condition::HI => 0x8,
                    Condition::LS => 0x9,
                    Condition::GE => 0xA,
                    Condition::LT => 0xB,
                    Condition::GT => 0xC,
                    Condition::LE => 0xD,
                };
                // B<cond> imm24 = 0: SIZE PROBE ONLY, see `B { label }` (#1639).
                (cond_bits << 28) | 0x0A000000
            }

            // BHS (Branch if Higher or Same) - used for bounds checking
            ArmOp::Bhs { label: _ } => {
                // BHS encoding: cond(2=HS) | 1010 | offset(24)
                0x2A000000 // imm24 = 0: SIZE PROBE ONLY, see `B { label }` (#1639)
            }

            // BLO (Branch if Lower) - complementary to BHS
            ArmOp::Blo { label: _ } => {
                // BLO encoding: cond(3=LO) | 1010 | offset(24)
                0x3A000000 // imm24 = 0: SIZE PROBE ONLY, see `B { label }` (#1639)
            }

            // Branch with numeric offset.
            // UNITS (#1639): on A32 the `offset` field is the signed distance
            // from THIS branch to its target in A32 WORDS,
            // `offset = (target - branch) / 4`. The encoder subtracts the 2-word
            // PC+8 pipeline bias itself: imm24 = offset - 2, so
            // target = branch + 8 + 4 * imm24 = branch + 4 * offset.
            // A forward skip over N instructions is offset = N + 1, a backward
            // branch to N instructions before this one is offset = -N, and a
            // branch to itself is offset = 0. This is NOT the Thumb unit
            // (`(target - branch - 4) / 2` halfwords) the selectors write;
            // `arm_backend::resolve_a32_branches` converts before encoding.
            ArmOp::BOffset { offset } => {
                // B encoding: cond(4) | 1010 | offset(24)
                // wrapping_sub keeps the encoder total under fuzzing (#186): an
                // extreme i32::MIN offset would otherwise overflow-panic; for any
                // real branch offset this is identical to `- 2`.
                let adjusted_offset = offset.wrapping_sub(2); // Account for PC+8
                let offset_bits = (adjusted_offset as u32) & 0x00FFFFFF;
                0xEA000000 | offset_bits
            }

            // Conditional branch with numeric offset
            ArmOp::BCondOffset { cond, offset } => {
                use synth_synthesis::Condition;
                let cond_bits: u32 = match cond {
                    Condition::EQ => 0x0,
                    Condition::NE => 0x1,
                    Condition::HS => 0x2,
                    Condition::LO => 0x3,
                    Condition::HI => 0x8,
                    Condition::LS => 0x9,
                    Condition::GE => 0xA,
                    Condition::LT => 0xB,
                    Condition::GT => 0xC,
                    Condition::LE => 0xD,
                };
                // B<cond> encoding: cond(4) | 1010 | offset(24)
                // Same A32 word units as `BOffset` above (#1639).
                // wrapping_sub: total under fuzzing (#186), identical for real offsets.
                let adjusted_offset = offset.wrapping_sub(2); // Account for PC+8
                let offset_bits = (adjusted_offset as u32) & 0x00FFFFFF;
                (cond_bits << 28) | 0x0A000000 | offset_bits
            }

            ArmOp::Bl { label: _ } => {
                // BL encoding: cond(4) | 1011 | offset(24). Relocatable
                // placeholder; an R_ARM_CALL relocation patches the target.
                //
                // #1040: the placeholder must carry an embedded addend of -8,
                // not 0. A32 `BL` computes `target = P + 8 + (imm24 << 2)`, so
                // under REL semantics a 0 addend (`eb000000`) resolves two
                // instructions PAST the callee entry — the A32 twin of the
                // Thumb #174 bug. The correct word is what `gas` emits for
                // `bl <extern>` in ARM mode:
                //   ebfffffe  ->  `bl <self>`  (imm24 = -2, offset = -8),
                // which nets to exactly S. Verified against
                // `arm-none-eabi-as -march=armv7-r`, which emits `ebfffffe`
                // with an R_ARM_CALL relocation.
                0xEBFFFFFE
            }

            ArmOp::Bx { rm } => {
                let rm_bits = reg_to_bits(rm);

                // BX encoding: cond(4) | 000100101111111111110001 | Rm(4)
                0xE12FFF10 | rm_bits
            }

            ArmOp::Blx { rm } => {
                let rm_bits = reg_to_bits(rm);

                // BLX (register) encoding: cond(4) | 000100101111111111110011 | Rm(4)
                0xE12FFF30 | rm_bits
            }

            ArmOp::Push { regs } => {
                // STMDB SP!, {regs} encoding: cond(4) | 100100 | 10 | 1101 | register_list(16)
                let mut reg_list: u32 = 0;
                for r in regs {
                    reg_list |= 1 << reg_to_bits(r);
                }
                0xE92D0000 | reg_list
            }

            ArmOp::Pop { regs } => {
                // LDMIA SP!, {regs} encoding: cond(4) | 100010 | 11 | 1101 | register_list(16)
                let mut reg_list: u32 = 0;
                for r in regs {
                    reg_list |= 1 << reg_to_bits(r);
                }
                0xE8BD0000 | reg_list
            }

            ArmOp::Nop => {
                // NOP encoding: MOV R0, R0
                0xE1A00000
            }

            ArmOp::Udf { imm } => {
                // UDF (Undefined) encoding in ARM: 0xE7F000F0 | (imm12_hi << 8) | imm4_lo
                // We only use imm8, so split into imm4_hi and imm4_lo
                let imm8 = *imm as u32;
                0xE7F000F0 | ((imm8 & 0xF0) << 4) | (imm8 & 0x0F)
            }

            // #615: handled by the `encode_arm_expanded` early return at the
            // top of this function — a real MOV{cond}/MOV pair now, never a
            // silent NOP again.
            ArmOp::Popcnt { .. } | ArmOp::SetCond { .. } | ArmOp::SelectMove { .. } => {
                unreachable!("handled by encode_arm_expanded (#615)")
            }

            // Verification-only pseudo-ops: `synth-verify`'s ArmSemantics
            // models these, but NO codegen path constructs them (the selector
            // lowers select/locals/globals/br_table/call to real instruction
            // sequences before the encoder). Encoding one as a NOP silently
            // dropped the operation (#615 class); a typed Err keeps the
            // encoder total (Ok-or-Err, the `encoder_no_panic` contract)
            // while making any future reachability LOUD.
            ArmOp::Select { .. }
            | ArmOp::LocalGet { .. }
            | ArmOp::LocalSet { .. }
            | ArmOp::LocalTee { .. }
            | ArmOp::GlobalGet { .. }
            | ArmOp::GlobalSet { .. }
            | ArmOp::BrTable { .. }
            | ArmOp::Call { .. } => {
                return Err(synth_core::Error::synthesis(format!(
                    "verification-only pseudo-op {op:?} reached the A32 encoder — \
                     codegen lowers it before encoding; refusing to emit a silent NOP (#615)"
                )));
            }

            // #594: CallIndirect is expanded to a real multi-instruction
            // sequence by the early return at the top of this function —
            // it must NEVER fall through to a silent NOP again.
            ArmOp::CallIndirect { .. } => {
                unreachable!("CallIndirect handled by encode_arm_call_indirect (#594)")
            }

            // #615: every i64 op (and I32WrapI64) is expanded to a real A32
            // multi-instruction sequence by `encode_arm_expanded` — the
            // "encode as NOP for now" era ended with the value silently
            // vanishing on `--target cortex-r5`.
            ArmOp::I64Add { .. }
            | ArmOp::I64Sub { .. }
            | ArmOp::I64DivS { .. }
            | ArmOp::I64DivU { .. }
            | ArmOp::I64RemS { .. }
            | ArmOp::I64RemU { .. }
            | ArmOp::I64Clz { .. }
            | ArmOp::I64Ctz { .. }
            | ArmOp::I64Popcnt { .. }
            | ArmOp::I64And { .. }
            | ArmOp::I64Or { .. }
            | ArmOp::I64Xor { .. }
            | ArmOp::I64Eqz { .. }
            | ArmOp::I64Eq { .. }
            | ArmOp::I64Ne { .. }
            | ArmOp::I64LtS { .. }
            | ArmOp::I64LtU { .. }
            | ArmOp::I64LeS { .. }
            | ArmOp::I64LeU { .. }
            | ArmOp::I64GtS { .. }
            | ArmOp::I64GtU { .. }
            | ArmOp::I64GeS { .. }
            | ArmOp::I64GeU { .. }
            | ArmOp::I64Const { .. }
            | ArmOp::I64Ldr { .. }
            | ArmOp::I64Str { .. }
            | ArmOp::I64ExtendI32S { .. }
            | ArmOp::I64ExtendI32U { .. }
            | ArmOp::I64Extend8S { .. }
            | ArmOp::I64Extend16S { .. }
            | ArmOp::I64Extend32S { .. }
            | ArmOp::I32WrapI64 { .. } => {
                unreachable!("handled by encode_arm_expanded (#615)")
            }

            // f32 VFP single-precision instructions
            ArmOp::F32Add { sd, sn, sm } => encode_vfp_3reg(0xEE300A00, sd, sn, sm)?,
            ArmOp::F32Sub { sd, sn, sm } => encode_vfp_3reg(0xEE300A40, sd, sn, sm)?,
            ArmOp::F32Mul { sd, sn, sm } => encode_vfp_3reg(0xEE200A00, sd, sn, sm)?,
            ArmOp::F32Div { sd, sn, sm } => encode_vfp_3reg(0xEE800A00, sd, sn, sm)?,
            ArmOp::F32Abs { sd, sm } => encode_vfp_2reg(0xEEB00AC0, sd, sm)?,
            ArmOp::F32Neg { sd, sm } => encode_vfp_2reg(0xEEB10A40, sd, sm)?,
            ArmOp::F32Sqrt { sd, sm } => encode_vfp_2reg(0xEEB10AC0, sd, sm)?,

            // f32 pseudo-ops — multi-instruction sequences
            // FPSCR RMode: 00=nearest, 01=+inf(ceil), 10=-inf(floor), 11=zero(trunc)
            ArmOp::F32Ceil { sd, sm } => {
                return self.encode_arm_f32_rounding(sd, sm, 0b01); // Round toward +Inf
            }
            ArmOp::F32Floor { sd, sm } => {
                return self.encode_arm_f32_rounding(sd, sm, 0b10); // Round toward -Inf
            }
            ArmOp::F32Trunc { sd, sm } => {
                return self.encode_arm_f32_rounding(sd, sm, 0b11); // VCVT toward zero
            }
            ArmOp::F32Nearest { sd, sm } => {
                return self.encode_arm_f32_rounding(sd, sm, 0b00); // VCVT to nearest
            }
            ArmOp::F32Min { sd, sn, sm } => {
                return self.encode_arm_f32_minmax(sd, sn, sm, true);
            }
            ArmOp::F32Max { sd, sn, sm } => {
                return self.encode_arm_f32_minmax(sd, sn, sm, false);
            }
            ArmOp::F32Copysign { sd, sn, sm } => {
                return self.encode_arm_f32_copysign(sd, sn, sm);
            }

            // f32 comparisons — multi-instruction: VCMP + VMRS + conditional MOV
            ArmOp::F32Eq { rd, sn, sm } => {
                return self.encode_arm_f32_compare(rd, sn, sm, 0x0); // EQ
            }
            ArmOp::F32Ne { rd, sn, sm } => {
                return self.encode_arm_f32_compare(rd, sn, sm, 0x1); // NE
            }
            ArmOp::F32Lt { rd, sn, sm } => {
                return self.encode_arm_f32_compare(rd, sn, sm, 0x4); // MI (less than)
            }
            ArmOp::F32Le { rd, sn, sm } => {
                return self.encode_arm_f32_compare(rd, sn, sm, 0x9); // LS (less or same)
            }
            ArmOp::F32Gt { rd, sn, sm } => {
                return self.encode_arm_f32_compare(rd, sn, sm, 0xC); // GT
            }
            ArmOp::F32Ge { rd, sn, sm } => {
                return self.encode_arm_f32_compare(rd, sn, sm, 0xA); // GE
            }

            // f32 const — multi-instruction: MOVW + MOVT + VMOV
            ArmOp::F32Const { sd, value } => {
                return self.encode_arm_f32_const(sd, *value);
            }

            ArmOp::F32Load { sd, addr } => encode_vfp_ldst(0xED900A00, sd, addr)?,
            ArmOp::F32Store { sd, addr } => encode_vfp_ldst(0xED800A00, sd, addr)?,

            // f32 conversions — multi-instruction sequences
            ArmOp::F32ConvertI32S { sd, rm } => {
                return self.encode_arm_f32_convert_i32(sd, rm, true);
            }
            ArmOp::F32ConvertI32U { sd, rm } => {
                return self.encode_arm_f32_convert_i32(sd, rm, false);
            }
            ArmOp::F32ConvertI64S { .. } | ArmOp::F32ConvertI64U { .. } => {
                return Err(synth_core::Error::synthesis(
                    "F32 i64 conversion not supported (requires register pairs on 32-bit ARM)",
                ));
            }
            // RQ-67-VFPREACH (#1267): the callee-saved VFP save/restore is
            // emitted only by the Cortex-M (Thumb-2) VFP-pressure rung. The A32
            // path has no such rung, so reaching here means a caller built the
            // op for the wrong profile — refuse LOUDLY rather than encode
            // something plausible (#615: expand-or-loud-reject, never a silent
            // NOP).
            ArmOp::VPushCalleeSavedVfp | ArmOp::VPopCalleeSavedVfp => {
                return Err(synth_core::Error::synthesis(
                    "VPUSH/VPOP {d8-d15} is Thumb-2 only in this backend (RQ-67-VFPREACH, #1267)",
                ));
            }
            ArmOp::F32ReinterpretI32 { sd, rm } => encode_vmov_core_sreg(true, sd, rm)?,
            ArmOp::I32ReinterpretF32 { rd, sm } => encode_vmov_core_sreg(false, sm, rd)?,
            ArmOp::I32TruncF32S { rd, sm } => {
                return self.encode_arm_i32_trunc_f32(rd, sm, true);
            }
            ArmOp::I32TruncF32U { rd, sm } => {
                return self.encode_arm_i32_trunc_f32(rd, sm, false);
            }

            // f64 VFP double-precision instructions (ARM32)
            // F64 arithmetic: same as F32 but with sz=1 (bit 8 = 1, cp11 = 0xB)
            ArmOp::F64Add { dd, dn, dm } => encode_vfp_3reg_f64(0xEE300B00, dd, dn, dm)?,
            ArmOp::F64Sub { dd, dn, dm } => encode_vfp_3reg_f64(0xEE300B40, dd, dn, dm)?,
            ArmOp::F64Mul { dd, dn, dm } => encode_vfp_3reg_f64(0xEE200B00, dd, dn, dm)?,
            ArmOp::F64Div { dd, dn, dm } => encode_vfp_3reg_f64(0xEE800B00, dd, dn, dm)?,
            ArmOp::F64Abs { dd, dm } => encode_vfp_2reg_f64(0xEEB00BC0, dd, dm)?,
            ArmOp::F64Neg { dd, dm } => encode_vfp_2reg_f64(0xEEB10B40, dd, dm)?,
            ArmOp::F64Sqrt { dd, dm } => encode_vfp_2reg_f64(0xEEB10BC0, dd, dm)?,

            // f64 pseudo-ops
            // FPSCR RMode: 00=nearest, 01=+inf(ceil), 10=-inf(floor), 11=zero(trunc)
            ArmOp::F64Ceil { dd, dm } => {
                return self.encode_arm_f64_rounding(dd, dm, 0b01);
            }
            ArmOp::F64Floor { dd, dm } => {
                return self.encode_arm_f64_rounding(dd, dm, 0b10);
            }
            ArmOp::F64Trunc { dd, dm } => {
                return self.encode_arm_f64_rounding(dd, dm, 0b11);
            }
            ArmOp::F64Nearest { dd, dm } => {
                return self.encode_arm_f64_rounding(dd, dm, 0b00);
            }
            ArmOp::F64Min { dd, dn, dm } => {
                return self.encode_arm_f64_minmax(dd, dn, dm, true);
            }
            ArmOp::F64Max { dd, dn, dm } => {
                return self.encode_arm_f64_minmax(dd, dn, dm, false);
            }
            ArmOp::F64Copysign { dd, dn, dm } => {
                return self.encode_arm_f64_copysign(dd, dn, dm);
            }

            // f64 comparisons
            ArmOp::F64Eq { rd, dn, dm } => {
                return self.encode_arm_f64_compare(rd, dn, dm, 0x0);
            }
            ArmOp::F64Ne { rd, dn, dm } => {
                return self.encode_arm_f64_compare(rd, dn, dm, 0x1);
            }
            ArmOp::F64Lt { rd, dn, dm } => {
                return self.encode_arm_f64_compare(rd, dn, dm, 0x4);
            }
            ArmOp::F64Le { rd, dn, dm } => {
                return self.encode_arm_f64_compare(rd, dn, dm, 0x9);
            }
            ArmOp::F64Gt { rd, dn, dm } => {
                return self.encode_arm_f64_compare(rd, dn, dm, 0xC);
            }
            ArmOp::F64Ge { rd, dn, dm } => {
                return self.encode_arm_f64_compare(rd, dn, dm, 0xA);
            }

            ArmOp::F64Const { dd, value } => {
                return self.encode_arm_f64_const(dd, *value);
            }

            ArmOp::F64Load { dd, addr } => encode_vfp_ldst_f64(0xED900B00, dd, addr)?,
            ArmOp::F64Store { dd, addr } => encode_vfp_ldst_f64(0xED800B00, dd, addr)?,

            ArmOp::F64ConvertI32S { dd, rm } => {
                return self.encode_arm_f64_convert_i32(dd, rm, true);
            }
            ArmOp::F64ConvertI32U { dd, rm } => {
                return self.encode_arm_f64_convert_i32(dd, rm, false);
            }
            ArmOp::F64ConvertI64S { .. } | ArmOp::F64ConvertI64U { .. } => {
                return Err(synth_core::Error::synthesis(
                    "F64 i64 conversion not supported (requires register pairs on 32-bit ARM)",
                ));
            }
            ArmOp::F64PromoteF32 { dd, sm } => {
                return self.encode_arm_f64_promote_f32(dd, sm);
            }
            // GI-FPU-002 (#369): no synth A32 target carries an FPU (cortex-r5
            // has none — the selector declines every float op there), so the
            // A32 encoder refuses loudly instead of shipping an untested
            // encoding (#615: never a silent wrong byte).
            ArmOp::F32DemoteF64 { .. } => {
                return Err(synth_core::Error::synthesis(
                    "F32DemoteF64 has no A32 encoding (no A32 target has an FPU)",
                ));
            }
            ArmOp::F64ReinterpretI64 { dd, rmlo, rmhi } => {
                encode_vmov_core_dreg(true, dd, rmlo, rmhi)?
            }
            ArmOp::I64ReinterpretF64 { rdlo, rdhi, dm } => {
                encode_vmov_core_dreg(false, dm, rdlo, rdhi)?
            }
            ArmOp::I64TruncF64S { .. } | ArmOp::I64TruncF64U { .. } => {
                return Err(synth_core::Error::synthesis(
                    "i64 truncation from F64 not supported (requires i64 register pairs on 32-bit ARM)",
                ));
            }
            ArmOp::I32TruncF64S { rd, dm } => {
                return self.encode_arm_i32_trunc_f64(rd, dm, true);
            }
            ArmOp::I32TruncF64U { rd, dm } => {
                return self.encode_arm_i32_trunc_f64(rd, dm, false);
            }
            // #615: multi-instruction i64 sequences — expanded to real A32 by
            // `encode_arm_expanded`, no longer "Thumb-2 only" NOPs.
            ArmOp::I64SetCond { .. }
            | ArmOp::I64SetCondZ { .. }
            | ArmOp::I64Mul { .. }
            | ArmOp::I64Shl { .. }
            | ArmOp::I64ShrS { .. }
            | ArmOp::I64ShrU { .. }
            | ArmOp::I64Rotl { .. }
            | ArmOp::I64Rotr { .. } => {
                unreachable!("handled by encode_arm_expanded (#615)")
            }

            // MVE instructions — Thumb-2 only (Cortex-M55 is always Thumb-2)
            ArmOp::MveLoad { .. }
            | ArmOp::MveStore { .. }
            | ArmOp::MveConst { .. }
            | ArmOp::MveAnd { .. }
            | ArmOp::MveOrr { .. }
            | ArmOp::MveEor { .. }
            | ArmOp::MveMvn { .. }
            | ArmOp::MveBic { .. }
            | ArmOp::MveAddI { .. }
            | ArmOp::MveSubI { .. }
            | ArmOp::MveMulI { .. }
            | ArmOp::MveNegI { .. }
            | ArmOp::MveCmpEqI { .. }
            | ArmOp::MveCmpNeI { .. }
            | ArmOp::MveCmpLtS { .. }
            | ArmOp::MveCmpLtU { .. }
            | ArmOp::MveCmpGtS { .. }
            | ArmOp::MveCmpGtU { .. }
            | ArmOp::MveCmpLeS { .. }
            | ArmOp::MveCmpLeU { .. }
            | ArmOp::MveCmpGeS { .. }
            | ArmOp::MveCmpGeU { .. }
            | ArmOp::MveDup { .. }
            | ArmOp::MveExtractLane { .. }
            | ArmOp::MveInsertLane { .. }
            | ArmOp::MveAddF32 { .. }
            | ArmOp::MveSubF32 { .. }
            | ArmOp::MveMulF32 { .. }
            | ArmOp::MveNegF32 { .. }
            | ArmOp::MveAbsF32 { .. }
            | ArmOp::MveCmpEqF32 { .. }
            | ArmOp::MveCmpNeF32 { .. }
            | ArmOp::MveCmpLtF32 { .. }
            | ArmOp::MveCmpLeF32 { .. }
            | ArmOp::MveCmpGtF32 { .. }
            | ArmOp::MveCmpGeF32 { .. }
            | ArmOp::MveDupF32 { .. }
            | ArmOp::MveExtractLaneF32 { .. }
            | ArmOp::MveReplaceLaneF32 { .. }
            | ArmOp::MveDivF32 { .. }
            | ArmOp::MveSqrtF32 { .. } => {
                // MVE (Helium) is a Thumb-2-only extension (Cortex-M55); there
                // is no A32 encoding. The selector only emits MVE ops for
                // Thumb targets — a NOP here silently dropped the vector op
                // if that invariant ever broke (#615 class). Err keeps the
                // encoder total and the failure loud.
                return Err(synth_core::Error::synthesis(format!(
                    "MVE op {op:?} has no A32 (ARM-mode) encoding — MVE is Thumb-2 only (#615)"
                )));
            }
        };

        // ARM32 instructions are little-endian
        Ok(instr.to_le_bytes().to_vec())
    }

    // === ARM32 VFP multi-instruction helpers ===

    /// Encode F32 comparison as ARM32: VCMP.F32 + VMRS + MOV rd,#0 + MOVcond rd,#1
    fn encode_arm_f32_compare(
        &self,
        rd: &Reg,
        sn: &VfpReg,
        sm: &VfpReg,
        cond_code: u32,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VCMP.F32 Sn, Sm: 0xEEB40A40 with Sn in Vd position, Sm in Vm position
        let sn_num = vfp_sreg_to_num(sn)?;
        let sm_num = vfp_sreg_to_num(sm)?;
        let (vd, d) = encode_sreg(sn_num);
        let (vm, m) = encode_sreg(sm_num);
        let vcmp = 0xEEB40A40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vcmp.to_le_bytes());

        // VMRS APSR_nzcv, FPSCR: 0xEEF1FA10
        bytes.extend_from_slice(&0xEEF1FA10u32.to_le_bytes());

        // MOV rd, #0: 0xE3A0_0000 | (rd << 12)
        let rd_bits = reg_to_bits(rd);
        let mov_zero = 0xE3A00000 | (rd_bits << 12);
        bytes.extend_from_slice(&mov_zero.to_le_bytes());

        // MOVcond rd, #1: cond(4) | 0011 1010 0000 rd(4) 0000 0000 0001
        let mov_one = (cond_code << 28) | 0x03A00001 | (rd_bits << 12);
        bytes.extend_from_slice(&mov_one.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F32 constant load as ARM32: MOVW Rt,#lo16 + MOVT Rt,#hi16 + VMOV Sd,Rt
    fn encode_arm_f32_const(&self, sd: &VfpReg, value: f32) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let bits = value.to_bits();

        // Use R12 as temp register for constant loading
        let rt: u32 = 12; // R12/IP

        // MOVW R12, #lo16: 0xE300_C000 | (imm4 << 16) | imm12
        let lo16 = bits & 0xFFFF;
        let movw = 0xE3000000 | (rt << 12) | ((lo16 >> 12) << 16) | (lo16 & 0xFFF);
        bytes.extend_from_slice(&movw.to_le_bytes());

        // MOVT R12, #hi16: 0xE340_C000 | (imm4 << 16) | imm12
        let hi16 = (bits >> 16) & 0xFFFF;
        let movt = 0xE3400000 | (rt << 12) | ((hi16 >> 12) << 16) | (hi16 & 0xFFF);
        bytes.extend_from_slice(&movt.to_le_bytes());

        // VMOV Sd, R12
        let vmov = encode_vmov_core_sreg(true, sd, &Reg::R12)?;
        bytes.extend_from_slice(&vmov.to_le_bytes());

        Ok(bytes)
    }

    /// Encode VMOV + VCVT.F32.S32/U32 as ARM32
    fn encode_arm_f32_convert_i32(&self, sd: &VfpReg, rm: &Reg, signed: bool) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VMOV Sd, Rm — move integer to VFP register
        let vmov = encode_vmov_core_sreg(true, sd, rm)?;
        bytes.extend_from_slice(&vmov.to_le_bytes());

        // VCVT.F32.S32 Sd, Sd (signed) or VCVT.F32.U32 Sd, Sd (unsigned).
        // The "op" bit (bit 7) selects signedness: 1 = signed (S32), 0 =
        // unsigned (U32). So signed = 0xEEB80AC0, unsigned = 0xEEB80A40 —
        // objdump confirms 0xEEB80A40 decodes to `vcvt.f32.u32` (GI-FPU-002:
        // the two were previously swapped, silently making `convert_i32_s`
        // an unsigned conversion).
        let sd_num = vfp_sreg_to_num(sd)?;
        let (vd, d) = encode_sreg(sd_num);
        let (vm, m) = encode_sreg(sd_num); // same register as source
        let base = if signed { 0xEEB80AC0 } else { 0xEEB80A40 };
        let vcvt = base | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vcvt.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F32 rounding pseudo-op as ARM32 via VCVT to integer and back.
    /// mode: 0b00=nearest, 0b01=floor(-Inf), 0b10=ceil(+Inf), 0b11=trunc(zero)
    /// Strategy: VCVT.S32.F32 Sd, Sm (toward zero), then VCVT.F32.S32 Sd, Sd
    /// For ceil/floor/nearest, we use VCVTR (round toward mode) + convert back.
    /// Simplified: convert to int (toward zero for trunc) then back to float.
    /// Encode F32 rounding as ARM32.
    /// `mode`: FPSCR RMode — 0b00=nearest, 0b01=+inf(ceil), 0b10=-inf(floor), 0b11=zero(trunc)
    ///
    /// For trunc (mode=0b11): uses VCVTR.S32.F32 (always rounds toward zero).
    /// For ceil/floor/nearest: sets FPSCR rounding mode, uses VCVT.S32.F32 (non-R variant
    /// which honours FPSCR rmode), then restores FPSCR.
    fn encode_arm_f32_rounding(&self, sd: &VfpReg, sm: &VfpReg, mode: u8) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let sm_num = vfp_sreg_to_num(sm)?;
        let sd_num = vfp_sreg_to_num(sd)?;
        let (vd_s, d_s) = encode_sreg(sd_num);
        let (vm_s, m_s) = encode_sreg(sm_num);

        if mode == 0b11 {
            // Trunc (toward zero): VCVTR.S32.F32 — the "R" variant always truncates.
            // 0xEEBD0AC0: bit[7]=1 => round toward zero regardless of FPSCR
            let vcvt_to_int = 0xEEBD0AC0 | (d_s << 22) | (vd_s << 12) | (m_s << 5) | vm_s;
            bytes.extend_from_slice(&vcvt_to_int.to_le_bytes());
        } else {
            // ceil/floor/nearest: manipulate FPSCR rounding mode
            let rt: u32 = 12; // R12/IP as temp

            // VMRS R12, FPSCR
            let vmrs = 0xEEF10A10 | (rt << 12);
            bytes.extend_from_slice(&vmrs.to_le_bytes());

            // BIC R12, R12, #(3 << 22) — clear RMode bits [23:22]
            // 3<<22 = 0x00C00000. ARM rotated imm: 0x03 ror 10 (rotation=5, imm8=0x03)
            let bic = 0xE3CC0000 | (rt << 12) | (0x05 << 8) | 0x03;
            bytes.extend_from_slice(&bic.to_le_bytes());

            // ORR R12, R12, #(mode << 22) — set desired rounding mode
            if mode != 0 {
                // mode<<22: rotation=5, imm8=mode
                let orr = 0xE38C0000 | (rt << 12) | (0x05 << 8) | (mode as u32);
                bytes.extend_from_slice(&orr.to_le_bytes());
            }

            // VMSR FPSCR, R12
            let vmsr = 0xEEE10A10 | (rt << 12);
            bytes.extend_from_slice(&vmsr.to_le_bytes());

            // VCVT.S32.F32 Sd, Sm — non-R variant (bit[7]=0), uses FPSCR rounding mode
            let vcvt_to_int = 0xEEBD0A40 | (d_s << 22) | (vd_s << 12) | (m_s << 5) | vm_s;
            bytes.extend_from_slice(&vcvt_to_int.to_le_bytes());

            // Restore FPSCR: clear rmode bits back to nearest (default)
            bytes.extend_from_slice(&vmrs.to_le_bytes());
            bytes.extend_from_slice(&bic.to_le_bytes());
            bytes.extend_from_slice(&vmsr.to_le_bytes());
        }

        // VCVT.F32.S32 Sd, Sd (convert integer result back to float)
        let (vd2, d2) = encode_sreg(sd_num);
        let vcvt_to_float = 0xEEB80A40 | (d2 << 22) | (vd2 << 12) | (d_s << 5) | vd_s;
        bytes.extend_from_slice(&vcvt_to_float.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F32 min/max as ARM32: VCMP + VMRS + conditional VMOV
    fn encode_arm_f32_minmax(
        &self,
        sd: &VfpReg,
        sn: &VfpReg,
        sm: &VfpReg,
        is_min: bool,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let sn_num = vfp_sreg_to_num(sn)?;
        let sm_num = vfp_sreg_to_num(sm)?;
        let sd_num = vfp_sreg_to_num(sd)?;

        // VMOV Sd, Sn (start with first operand)
        let (vd, d) = encode_sreg(sd_num);
        let (vn, n) = encode_sreg(sn_num);
        let vmov_sn = 0xEEB00A40 | (d << 22) | (vd << 12) | (n << 5) | vn;
        bytes.extend_from_slice(&vmov_sn.to_le_bytes());

        // VCMP.F32 Sn, Sm
        let (vm, m) = encode_sreg(sm_num);
        let vcmp = 0xEEB40A40 | (n << 22) | (vn << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vcmp.to_le_bytes());

        // VMRS APSR_nzcv, FPSCR
        bytes.extend_from_slice(&0xEEF1FA10u32.to_le_bytes());

        // For min: if Sn > Sm (GT), use Sm. Condition = GT (0xC)
        // For max: if Sn < Sm (MI/LT), use Sm. Condition = MI (0x4)
        let cond = if is_min { 0xCu32 } else { 0x4u32 };

        // VMOV{cond} Sd, Sm — conditional VMOV
        let vmov_cond = (cond << 28) | 0x0EB00A40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vmov_cond.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F32 copysign as ARM32: extract sign from Sm, magnitude from Sn
    fn encode_arm_f32_copysign(&self, sd: &VfpReg, sn: &VfpReg, sm: &VfpReg) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VMOV R12, Sm (get sign source bits)
        let vmov_sm = encode_vmov_core_sreg(false, sm, &Reg::R12)?;
        bytes.extend_from_slice(&vmov_sm.to_le_bytes());

        // VMOV R0, Sn (get magnitude source bits) — use R0 as temp
        let vmov_sn = encode_vmov_core_sreg(false, sn, &Reg::R0)?;
        bytes.extend_from_slice(&vmov_sn.to_le_bytes());

        // AND R12, R12, #0x80000000 (keep only sign bit)
        // Thumb-2 constant 0x80000000 needs special encoding; in ARM32 use rotated imm
        // 0x80000000 = 0x02 rotated right by 2 (rotation=1, imm8=0x02)
        let and_sign = 0xE2000000u32 | (12 << 16) | (12 << 12) | (1 << 8) | 0x02;
        bytes.extend_from_slice(&and_sign.to_le_bytes());

        // BIC R0, R0, #0x80000000 (clear sign bit from magnitude)
        // R0 = register 0, so Rn and Rd fields are 0
        let bic_sign = 0xE3C00000u32 | (1 << 8) | 0x02;
        bytes.extend_from_slice(&bic_sign.to_le_bytes());

        // ORR R0, R0, R12 (combine sign + magnitude)
        // R0 = register 0, so Rn and Rd fields are 0
        let orr = 0xE1800000u32 | 12;
        bytes.extend_from_slice(&orr.to_le_bytes());

        // VMOV Sd, R0
        let vmov_result = encode_vmov_core_sreg(true, sd, &Reg::R0)?;
        bytes.extend_from_slice(&vmov_result.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F64 comparison as ARM32: VCMP.F64 + VMRS + MOV rd,#0 + MOVcond rd,#1
    fn encode_arm_f64_compare(
        &self,
        rd: &Reg,
        dn: &VfpReg,
        dm: &VfpReg,
        cond_code: u32,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VCMP.F64 Dn, Dm: 0xEEB40B40 with Dn in Vd position, Dm in Vm position
        let dn_num = vfp_dreg_to_num(dn)?;
        let dm_num = vfp_dreg_to_num(dm)?;
        let (vd, d) = encode_dreg(dn_num);
        let (vm, m) = encode_dreg(dm_num);
        let vcmp = 0xEEB40B40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vcmp.to_le_bytes());

        // VMRS APSR_nzcv, FPSCR
        bytes.extend_from_slice(&0xEEF1FA10u32.to_le_bytes());

        // MOV rd, #0
        let rd_bits = reg_to_bits(rd);
        let mov_zero = 0xE3A00000 | (rd_bits << 12);
        bytes.extend_from_slice(&mov_zero.to_le_bytes());

        // MOVcond rd, #1
        let mov_one = (cond_code << 28) | 0x03A00001 | (rd_bits << 12);
        bytes.extend_from_slice(&mov_one.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F64 constant load as ARM32: MOVW + MOVT + MOVW + MOVT + VMOV
    fn encode_arm_f64_const(&self, dd: &VfpReg, value: f64) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let bits = value.to_bits();
        let lo32 = bits as u32;
        let hi32 = (bits >> 32) as u32;

        // Load low 32 bits into R0 (Rd field = 0 for R0)
        let lo16 = lo32 & 0xFFFF;
        let movw_r0 = 0xE3000000 | ((lo16 >> 12) << 16) | (lo16 & 0xFFF);
        bytes.extend_from_slice(&movw_r0.to_le_bytes());
        let hi16 = (lo32 >> 16) & 0xFFFF;
        let movt_r0 = 0xE3400000 | ((hi16 >> 12) << 16) | (hi16 & 0xFFF);
        bytes.extend_from_slice(&movt_r0.to_le_bytes());

        // Load high 32 bits into R12
        let lo16 = hi32 & 0xFFFF;
        let movw_r12 = 0xE3000000 | ((lo16 >> 12) << 16) | (12 << 12) | (lo16 & 0xFFF);
        bytes.extend_from_slice(&movw_r12.to_le_bytes());
        let hi16 = (hi32 >> 16) & 0xFFFF;
        let movt_r12 = 0xE3400000 | ((hi16 >> 12) << 16) | (12 << 12) | (hi16 & 0xFFF);
        bytes.extend_from_slice(&movt_r12.to_le_bytes());

        // VMOV Dd, R0, R12
        let vmov = encode_vmov_core_dreg(true, dd, &Reg::R0, &Reg::R12)?;
        bytes.extend_from_slice(&vmov.to_le_bytes());

        Ok(bytes)
    }

    /// Encode VMOV Sd, Rm + VCVT.F64.S32/U32 Dd, Sd as ARM32
    fn encode_arm_f64_convert_i32(&self, dd: &VfpReg, rm: &Reg, signed: bool) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // Use S0 as intermediate: VMOV S0, Rm
        let vmov = encode_vmov_core_sreg(true, &VfpReg::S0, rm)?;
        bytes.extend_from_slice(&vmov.to_le_bytes());

        // VCVT.F64.S32 Dd, S0 (signed) or VCVT.F64.U32 Dd, S0 (unsigned)
        // Base: 0xEEB80B40 (signed) or 0xEEB80BC0 (unsigned)
        let dd_num = vfp_dreg_to_num(dd)?;
        let (vd, d) = encode_dreg(dd_num);
        let base = if signed { 0xEEB80B40 } else { 0xEEB80BC0 };
        // S0 is register 0: Vm=0, M=0
        let vcvt = base | (d << 22) | (vd << 12);
        bytes.extend_from_slice(&vcvt.to_le_bytes());

        Ok(bytes)
    }

    /// Encode VCVT.F64.F32 Dd, Sm as ARM32 (f32 to f64 promotion)
    fn encode_arm_f64_promote_f32(&self, dd: &VfpReg, sm: &VfpReg) -> Result<Vec<u8>> {
        let dd_num = vfp_dreg_to_num(dd)?;
        let sm_num = vfp_sreg_to_num(sm)?;
        let (vd, d) = encode_dreg(dd_num);
        let (vm, m) = encode_sreg(sm_num);

        // VCVT.F64.F32 Dd, Sm: 0xEEB70AC0
        let vcvt = 0xEEB70AC0 | (d << 22) | (vd << 12) | (m << 5) | vm;
        Ok(vcvt.to_le_bytes().to_vec())
    }

    /// Encode VCVT.S32/U32.F64 Sd, Dm + VMOV Rd, Sd as ARM32
    fn encode_arm_i32_trunc_f64(&self, rd: &Reg, dm: &VfpReg, signed: bool) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let dm_num = vfp_dreg_to_num(dm)?;
        let (vm, m) = encode_dreg(dm_num);

        // VCVT.S32.F64 S0, Dm (toward zero) or VCVT.U32.F64 S0, Dm
        // S0: Vd=0, D=0
        let base = if signed { 0xEEBD0BC0 } else { 0xEEBC0BC0 };
        let vcvt = base | (m << 5) | vm;
        bytes.extend_from_slice(&vcvt.to_le_bytes());

        // VMOV Rd, S0
        let vmov = encode_vmov_core_sreg(false, &VfpReg::S0, rd)?;
        bytes.extend_from_slice(&vmov.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F64 rounding pseudo-op as ARM32 via VCVT to integer and back.
    /// Encode F64 rounding as ARM32.
    /// `mode`: FPSCR RMode — 0b00=nearest, 0b01=+inf(ceil), 0b10=-inf(floor), 0b11=zero(trunc)
    ///
    /// For trunc: uses VCVTR.S32.F64 (always truncates).
    /// For ceil/floor/nearest: sets FPSCR rounding mode, uses VCVT.S32.F64 (non-R variant),
    /// then restores FPSCR.
    fn encode_arm_f64_rounding(&self, dd: &VfpReg, dm: &VfpReg, mode: u8) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let dm_num = vfp_dreg_to_num(dm)?;
        let dd_num = vfp_dreg_to_num(dd)?;
        let (vm, m) = encode_dreg(dm_num);
        let (vd, d) = encode_dreg(dd_num);

        if mode == 0b11 {
            // Trunc (toward zero): VCVTR.S32.F64 — bit[7]=1, always truncates
            let vcvt_to_int = 0xEEBD0BC0 | (m << 5) | vm;
            bytes.extend_from_slice(&vcvt_to_int.to_le_bytes());
        } else {
            // ceil/floor/nearest: manipulate FPSCR rounding mode
            let rt: u32 = 12;

            // VMRS R12, FPSCR
            let vmrs = 0xEEF10A10 | (rt << 12);
            bytes.extend_from_slice(&vmrs.to_le_bytes());

            // BIC R12, R12, #(3 << 22)
            let bic = 0xE3CC0000 | (rt << 12) | (0x05 << 8) | 0x03;
            bytes.extend_from_slice(&bic.to_le_bytes());

            // ORR R12, R12, #(mode << 22)
            if mode != 0 {
                let orr = 0xE38C0000 | (rt << 12) | (0x05 << 8) | (mode as u32);
                bytes.extend_from_slice(&orr.to_le_bytes());
            }

            // VMSR FPSCR, R12
            let vmsr = 0xEEE10A10 | (rt << 12);
            bytes.extend_from_slice(&vmsr.to_le_bytes());

            // VCVT.S32.F64 S0, Dm — non-R variant (bit[7]=0), uses FPSCR rmode
            let vcvt_to_int = 0xEEBD0B40 | (m << 5) | vm;
            bytes.extend_from_slice(&vcvt_to_int.to_le_bytes());

            // Restore FPSCR
            bytes.extend_from_slice(&vmrs.to_le_bytes());
            bytes.extend_from_slice(&bic.to_le_bytes());
            bytes.extend_from_slice(&vmsr.to_le_bytes());
        }

        // VCVT.F64.S32 Dd, S0 (convert back to double)
        let vcvt_to_float = 0xEEB80B40 | (d << 22) | (vd << 12);
        bytes.extend_from_slice(&vcvt_to_float.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F64 min/max as ARM32: VMOV + VCMP + VMRS + conditional VMOV
    fn encode_arm_f64_minmax(
        &self,
        dd: &VfpReg,
        dn: &VfpReg,
        dm: &VfpReg,
        is_min: bool,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let dn_num = vfp_dreg_to_num(dn)?;
        let dm_num = vfp_dreg_to_num(dm)?;
        let dd_num = vfp_dreg_to_num(dd)?;

        // VMOV.F64 Dd, Dn (start with first operand)
        let (vd, d) = encode_dreg(dd_num);
        let (vn, n) = encode_dreg(dn_num);
        let vmov_dn = 0xEEB00B40 | (d << 22) | (vd << 12) | (n << 5) | vn;
        bytes.extend_from_slice(&vmov_dn.to_le_bytes());

        // VCMP.F64 Dn, Dm
        let (vm, m) = encode_dreg(dm_num);
        let vcmp = 0xEEB40B40 | (n << 22) | (vn << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vcmp.to_le_bytes());

        // VMRS APSR_nzcv, FPSCR
        bytes.extend_from_slice(&0xEEF1FA10u32.to_le_bytes());

        let cond = if is_min { 0xCu32 } else { 0x4u32 };
        let vmov_cond = (cond << 28) | 0x0EB00B40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vmov_cond.to_le_bytes());

        Ok(bytes)
    }

    /// Encode F64 copysign as ARM32
    fn encode_arm_f64_copysign(&self, dd: &VfpReg, dn: &VfpReg, dm: &VfpReg) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VMOV R0, R12, Dm (get sign source bits)
        let vmov_dm = encode_vmov_core_dreg(false, dm, &Reg::R0, &Reg::R12)?;
        bytes.extend_from_slice(&vmov_dm.to_le_bytes());

        // VMOV R1, R2, Dn (get magnitude source bits)
        // We use R1 (lo) and R2 (hi) for the magnitude
        let vmov_dn = encode_vmov_core_dreg(false, dn, &Reg::R1, &Reg::R2)?;
        bytes.extend_from_slice(&vmov_dn.to_le_bytes());

        // AND R12, R12, #0x80000000 (keep only sign bit from hi word)
        let and_sign = 0xE2000000u32 | (12 << 16) | (12 << 12) | (1 << 8) | 0x02;
        bytes.extend_from_slice(&and_sign.to_le_bytes());

        // BIC R2, R2, #0x80000000 (clear sign bit from magnitude hi word)
        let bic_sign = 0xE3C00000u32 | (2 << 16) | (2 << 12) | (1 << 8) | 0x02;
        bytes.extend_from_slice(&bic_sign.to_le_bytes());

        // ORR R2, R2, R12 (combine sign + magnitude)
        let orr = 0xE1800000u32 | (2 << 16) | (2 << 12) | 12;
        bytes.extend_from_slice(&orr.to_le_bytes());

        // VMOV Dd, R1, R2
        let vmov_result = encode_vmov_core_dreg(true, dd, &Reg::R1, &Reg::R2)?;
        bytes.extend_from_slice(&vmov_result.to_le_bytes());

        Ok(bytes)
    }

    /// Encode VCVT.S32/U32.F32 + VMOV as ARM32
    fn encode_arm_i32_trunc_f32(&self, rd: &Reg, sm: &VfpReg, signed: bool) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VCVT.S32.F32 Sd, Sm (toward zero) or VCVT.U32.F32 Sd, Sm
        // We use Sm as both source and destination for the intermediate result
        let sm_num = vfp_sreg_to_num(sm)?;
        let (vd, d) = encode_sreg(sm_num);
        let (vm, m) = encode_sreg(sm_num);
        let base = if signed { 0xEEBD0AC0 } else { 0xEEBC0AC0 };
        let vcvt = base | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vcvt.to_le_bytes());

        // VMOV Rd, Sm — move result back to core register
        let vmov = encode_vmov_core_sreg(false, sm, rd)?;
        bytes.extend_from_slice(&vmov.to_le_bytes());

        Ok(bytes)
    }

    /// Encode an ARM instruction in Thumb-2 mode (16-bit or 32-bit instructions)
    fn encode_thumb(&self, op: &ArmOp) -> Result<Vec<u8>> {
        // Thumb-2 supports both 16-bit and 32-bit instructions
        // 32-bit instructions are encoded as two 16-bit halfwords (big-endian order)
        match op {
            // === 16-bit Thumb encodings ===
            ArmOp::Add { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;

                if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // 16-bit ADDS only has 3-bit register fields (R0-R7). For
                    // high registers (e.g. R12, the MemLoad/MemStore base
                    // scratch) the bits overflow into adjacent fields, silently
                    // corrupting the operands — issue #178/#180: `add ip,ip,r0`
                    // was emitted as `adds r4,r5,r1`. Guard on all three regs
                    // being low and fall back to 32-bit ADD.W otherwise, exactly
                    // as the Sub handler below does.
                    if rd_bits < 8 && rn_bits < 8 && rm_bits < 8 {
                        // ADDS Rd, Rn, Rm (16-bit): 0001 100 Rm Rn Rd
                        let instr: u16 = 0x1800 | (rm_bits << 6) | (rn_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        // ADD.W Rd, Rn, Rm (32-bit) for high registers
                        self.encode_thumb32_add_reg_raw(
                            rd_bits as u32,
                            rn_bits as u32,
                            rm_bits as u32,
                        )
                    }
                } else if let Operand2::Imm(imm) = op2 {
                    if *imm <= 7 && rd_bits < 8 && rn_bits < 8 {
                        // ADDS Rd, Rn, #imm3 (16-bit): 0001 110 imm3 Rn Rd
                        let instr: u16 = 0x1C00 | ((*imm as u16) << 6) | (rn_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        // Use 32-bit ADD for larger immediates
                        self.encode_thumb32_add(rd, rn, *imm as u32)
                    }
                } else {
                    // Fallback to 32-bit encoding
                    self.encode_thumb32_add(rd, rn, 0)
                }
            }

            ArmOp::Sub { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;

                if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // 16-bit SUBS can only use low registers (R0-R7)
                    if rd_bits < 8 && rn_bits < 8 && rm_bits < 8 {
                        // SUBS Rd, Rn, Rm (16-bit): 0001 101 Rm Rn Rd
                        let instr: u16 = 0x1A00 | (rm_bits << 6) | (rn_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        // Use 32-bit SUB.W for high registers
                        self.encode_thumb32_sub_reg_raw(
                            rd_bits as u32,
                            rn_bits as u32,
                            rm_bits as u32,
                        )
                    }
                } else if let Operand2::Imm(imm) = op2 {
                    if *imm <= 7 && rd_bits < 8 && rn_bits < 8 {
                        // SUBS Rd, Rn, #imm3 (16-bit): 0001 111 imm3 Rn Rd
                        let instr: u16 = 0x1E00 | ((*imm as u16) << 6) | (rn_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        self.encode_thumb32_sub(rd, rn, *imm as u32)
                    }
                } else {
                    self.encode_thumb32_sub(rd, rn, 0)
                }
            }

            ArmOp::Mov { rd, op2 } => {
                let rd_bits = reg_to_bits(rd) as u16;

                if let Operand2::Imm(imm) = op2 {
                    // #498: the old test here was the SIGNED `*imm <= 255`,
                    // so a negative immediate (e.g. -1) fell into the 16-bit
                    // MOVS arm and encoded the wrong VALUE (#(imm & 0xFF) =
                    // #0xFF). A positive imm above 0xFFFF was equally wrong:
                    // MOVW truncates to 16 bits. Split on the UNSIGNED value:
                    // imm8 → MOVS, imm16 → MOVW, anything wider (negative or
                    // >0xFFFF) → the full-value MOVW+MOVT pair. No emitter
                    // produces the wide shape today (both selectors
                    // materialize wide constants as explicit Movw/Movt or
                    // Movw+Mvn), so this is byte-identical on shipped paths —
                    // it retires the latent wrong-value encodings the
                    // `estimator_encoder_agreement` oracle had pinned.
                    let uimm = *imm as u32;
                    if uimm <= 255 && rd_bits < 8 {
                        // MOVS Rd, #imm8 (16-bit): 0010 0 Rd imm8
                        let imm_bits = (*imm as u16) & 0xFF;
                        let instr: u16 = 0x2000 | (rd_bits << 8) | imm_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else if uimm <= 0xFFFF {
                        // Use 32-bit MOVW for 16-bit immediates
                        self.encode_thumb32_movw(rd, uimm)
                    } else {
                        // Full 32-bit value: MOVW low16 + MOVT high16
                        let mut bytes = self.encode_thumb32_movw(rd, uimm & 0xFFFF)?;
                        bytes.extend(self.encode_thumb32_movt_raw(reg_to_bits(rd), uimm >> 16)?);
                        Ok(bytes)
                    }
                } else if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // MOV Rd, Rm (16-bit): 0100 0110 D Rm Rd[2:0]
                    // D = Rd[3], Rd[2:0] in lower bits
                    let d_bit = (rd_bits >> 3) & 1;
                    let instr: u16 = 0x4600 | (d_bit << 7) | (rm_bits << 3) | (rd_bits & 0x7);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // #1272: this `else` used to return `0xBF00` (NOP) as `Ok` for an
                    // operand form the arm does not encode (Imm and Reg only) -- #615's
                    // silent-miscompile class, on the DEFAULT target. Refuse instead.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 MOV with operand {op2:?} has no Thumb-2 encoding here (Imm and Reg \
                         are encoded) — refusing to emit a silent NOP (#1272, the #615 class)"
                    )))
                }
            }

            ArmOp::Push { regs } => {
                // Thumb-2 PUSH encoding:
                // If all regs in R0-R7 + LR, use 16-bit: 1011 010 M rrrrrrrr
                // Otherwise use 32-bit: STMDB SP!, {regs} = 1110 1001 0010 1101 | 0M0 reglist(13)
                let mut reg_list: u16 = 0;
                let mut need_32bit = false;
                for r in regs {
                    let bit = reg_to_bits(r);
                    if bit >= 8 && *r != Reg::LR {
                        need_32bit = true;
                    }
                    reg_list |= 1 << bit;
                }
                if !need_32bit {
                    // 16-bit PUSH: 1011 010 M rrrrrrrr
                    let m_bit = if reg_list & (1 << 14) != 0 {
                        1u16
                    } else {
                        0u16
                    };
                    let low_regs = reg_list & 0xFF;
                    let instr: u16 = 0xB400 | (m_bit << 8) | low_regs;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // 32-bit STMDB SP!, {regs}: E92D | reglist(16)
                    let hw1: u16 = 0xE92D;
                    let hw2: u16 = reg_list;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            ArmOp::Pop { regs } => {
                // Thumb-2 POP encoding:
                // If all regs in R0-R7 + PC, use 16-bit: 1011 110 P rrrrrrrr
                // Otherwise use 32-bit: LDMIA SP!, {regs} = 1110 1000 1011 1101 | PM0 reglist(13)
                let mut reg_list: u16 = 0;
                let mut need_32bit = false;
                for r in regs {
                    let bit = reg_to_bits(r);
                    if bit >= 8 && *r != Reg::PC {
                        need_32bit = true;
                    }
                    reg_list |= 1 << bit;
                }
                if !need_32bit {
                    // 16-bit POP: 1011 110 P rrrrrrrr
                    let p_bit = if reg_list & (1 << 15) != 0 {
                        1u16
                    } else {
                        0u16
                    };
                    let low_regs = reg_list & 0xFF;
                    let instr: u16 = 0xBC00 | (p_bit << 8) | low_regs;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // 32-bit LDMIA SP!, {regs}: E8BD | reglist(16)
                    let hw1: u16 = 0xE8BD;
                    let hw2: u16 = reg_list;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            ArmOp::Nop => {
                let instr: u16 = 0xBF00; // NOP in Thumb-2
                Ok(instr.to_le_bytes().to_vec())
            }

            ArmOp::Udf { imm } => {
                // UDF (Undefined) in Thumb-2: 16-bit encoding is 0xDE00 | imm8
                // This triggers UsageFault/HardFault, used for WASM traps
                let instr: u16 = 0xDE00 | (*imm as u16);
                let bytes = instr.to_le_bytes().to_vec();
                encoding_contracts::verify_thumb16(&bytes);
                Ok(bytes)
            }

            // i64 support: ADDS, ADC, SUBS, SBC for register pair arithmetic
            // ADDS sets flags (carry), ADC uses carry from previous ADDS
            ArmOp::Adds { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;

                if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // 16-bit ADDS is R0-R7 only; i64 pair allocation can place
                    // operands in R8-R11, which would overflow the 3-bit fields
                    // and corrupt the operands (#178/#180 class). Guard and fall
                    // back to 32-bit ADDS.W for high registers.
                    if rd_bits < 8 && rn_bits < 8 && rm_bits < 8 {
                        // ADDS Rd, Rn, Rm (16-bit): 0001 100 Rm Rn Rd
                        let instr: u16 = 0x1800 | (rm_bits << 6) | (rn_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        self.encode_thumb32_adds_reg_raw(
                            rd_bits as u32,
                            rn_bits as u32,
                            rm_bits as u32,
                        )
                    }
                } else {
                    // 32-bit Thumb-2 ADDS with immediate. #1828: the immediate
                    // was dropped here (`#0` whatever the operand said).
                    self.encode_thumb32_adds(rd, rn, flag_setting_imm(op2)?)
                }
            }

            // ADC: Add with Carry (Thumb-2 32-bit)
            // ADC.W Rd, Rn, Rm: EB40 Rn | 00 Rd 00 Rm
            ArmOp::Adc { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);

                if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm);
                    // ADC.W Rd, Rn, Rm (T2): 1110 1011 0100 Rn | 0 000 Rd 00 00 Rm
                    let hw1: u16 = (0xEB40 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | rm_bits) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else {
                    // ADC with immediate - use 32-bit encoding
                    let hw1: u16 = (0xF140 | rn_bits) as u16;
                    let hw2: u16 = (rd_bits << 8) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // SUBS sets flags (borrow), SBC uses borrow from previous SUBS
            ArmOp::Subs { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;

                if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // 16-bit SUBS is R0-R7 only; high-register i64 pair operands
                    // would overflow the 3-bit fields (#178/#180 class). Guard
                    // and fall back to 32-bit SUBS.W for high registers.
                    if rd_bits < 8 && rn_bits < 8 && rm_bits < 8 {
                        // SUBS Rd, Rn, Rm (16-bit): 0001 101 Rm Rn Rd
                        let instr: u16 = 0x1A00 | (rm_bits << 6) | (rn_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        self.encode_thumb32_subs_reg_raw(
                            rd_bits as u32,
                            rn_bits as u32,
                            rm_bits as u32,
                        )
                    }
                } else {
                    // 32-bit Thumb-2 SUBS with immediate (#1828, as ADDS above).
                    self.encode_thumb32_subs(rd, rn, flag_setting_imm(op2)?)
                }
            }

            // SBC: Subtract with Carry (Thumb-2 32-bit)
            // SBC.W Rd, Rn, Rm: EB60 Rn | 00 Rd 00 Rm
            ArmOp::Sbc { rd, rn, op2 } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);

                if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm);
                    // SBC.W Rd, Rn, Rm (T2): 1110 1011 0110 Rn | 0 000 Rd 00 00 Rm
                    let hw1: u16 = (0xEB60 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | rm_bits) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else {
                    // SBC with immediate - use 32-bit encoding
                    let hw1: u16 = (0xF160 | rn_bits) as u16;
                    let hw2: u16 = (rd_bits << 8) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // === 32-bit Thumb-2 encodings ===

            // SDIV: 11111011 1001 Rn 1111 Rd 1111 Rm
            ArmOp::Sdiv { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                reg_bits_checked(rd_bits)?;
                reg_bits_checked(rn_bits)?;
                reg_bits_checked(rm_bits)?;

                // Thumb-2 SDIV: FB90 F0F0 | Rn<<16 | Rd<<8 | Rm
                // First halfword: 1111 1011 1001 Rn = 0xFB90 | Rn
                // Second halfword: 1111 Rd 1111 Rm = 0xF0F0 | Rd<<8 | Rm
                let hw1: u16 = (0xFB90 | rn_bits) as u16;
                let hw2: u16 = (0xF0F0 | (rd_bits << 8) | rm_bits) as u16;

                // Thumb-2 32-bit instructions: first halfword, then second halfword (little-endian each)
                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                encoding_contracts::verify_thumb32(&bytes);
                Ok(bytes)
            }

            // UDIV: 11111011 1011 Rn 1111 Rd 1111 Rm
            ArmOp::Udiv { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                reg_bits_checked(rd_bits)?;
                reg_bits_checked(rn_bits)?;
                reg_bits_checked(rm_bits)?;

                // Thumb-2 UDIV: FBB0 F0F0 | Rn<<16 | Rd<<8 | Rm
                let hw1: u16 = (0xFBB0 | rn_bits) as u16;
                let hw2: u16 = (0xF0F0 | (rd_bits << 8) | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                encoding_contracts::verify_thumb32(&bytes);
                Ok(bytes)
            }

            ArmOp::Umull { rdlo, rdhi, rn, rm } => {
                let rdlo_bits = reg_to_bits(rdlo);
                let rdhi_bits = reg_to_bits(rdhi);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                reg_bits_checked(rdlo_bits)?;
                reg_bits_checked(rdhi_bits)?;
                reg_bits_checked(rn_bits)?;
                reg_bits_checked(rm_bits)?;

                // Thumb-2 UMULL: 1111 1011 1010 Rn | RdLo RdHi 0000 Rm
                let hw1: u16 = (0xFBA0 | rn_bits) as u16;
                let hw2: u16 = ((rdlo_bits << 12) | (rdhi_bits << 8) | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                encoding_contracts::verify_thumb32(&bytes);
                Ok(bytes)
            }

            // MUL (Thumb-2 32-bit): MUL Rd, Rn, Rm
            ArmOp::Mul { rd, rn, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);

                // Thumb-2 MUL: FB00 F000 | Rn | Rd<<8 | Rm
                // 11111011 0000 Rn | 1111 Rd 0000 Rm
                let hw1: u16 = (0xFB00 | rn_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_bits << 8) | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // MLS: Rd = Ra - Rn * Rm
            ArmOp::Mls { rd, rn, rm, ra } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                let ra_bits = reg_to_bits(ra);

                // Thumb-2 MLS: FB00 Rn | Ra Rd 0001 Rm
                // 11111011 0000 Rn | Ra Rd 0001 Rm
                let hw1: u16 = (0xFB00 | rn_bits) as u16;
                let hw2: u16 = ((ra_bits << 12) | (rd_bits << 8) | 0x10 | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            ArmOp::Mla { rd, rn, rm, ra } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);
                let rm_bits = reg_to_bits(rm);
                let ra_bits = reg_to_bits(ra);

                // Thumb-2 MLA: FB00 Rn | Ra Rd 0000 Rm — same as MLS without the
                // bit-4 (0x10) op flag. rd = ra + rn*rm.
                let hw1: u16 = (0xFB00 | rn_bits) as u16;
                let hw2: u16 = ((ra_bits << 12) | (rd_bits << 8) | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // AND (Thumb-2 32-bit)
            ArmOp::And { rd, rn, op2 } => {
                if let Operand2::Reg(rm) = op2 {
                    let rd_bits = reg_to_bits(rd);
                    let rn_bits = reg_to_bits(rn);
                    let rm_bits = reg_to_bits(rm);

                    // Thumb-2 AND register: EA00 Rn | 0 Rd 00 00 Rm
                    let hw1: u16 = (0xEA00 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | rm_bits) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else if let Operand2::Imm(imm) = op2 {
                    let rd_bits = reg_to_bits(rd);
                    let rn_bits = reg_to_bits(rn);

                    // Thumb-2 AND.W immediate T1: 11110 i 0 0000 S Rn | 0 imm3 Rd imm8.
                    // The i:imm3:imm8 field is a ThumbExpandImm modified immediate —
                    // encode it correctly (or error on an un-encodable value)
                    // rather than packing raw bits, closing the silent-miscompile
                    // class for AND alongside ORR/EOR (#251) / ADD/SUB (#253) /
                    // CMP (#255).
                    let field = try_thumb_expand_imm(*imm as u32).ok_or_else(|| {
                        synth_core::Error::synthesis(
                            "AND immediate is not a valid ThumbExpandImm — materialize into a register",
                        )
                    })?;
                    let i_bit = (field >> 11) & 1;
                    let imm3 = (field >> 8) & 0x7;
                    let imm8 = field & 0xFF;

                    let hw1: u16 = (0xF000 | (i_bit << 10) | rn_bits) as u16;
                    let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else {
                    // #1272: this `else` used to return `0xBF00` (NOP) as `Ok` for an
                    // operand form the arm does not encode (Reg and Imm only) -- #615's
                    // silent-miscompile class, on the DEFAULT target. Refuse instead.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 AND with operand {op2:?} has no Thumb-2 encoding here (Reg and Imm \
                         are encoded) — refusing to emit a silent NOP (#1272, the #615 class)"
                    )))
                }
            }

            // ORR (Thumb-2 32-bit)
            ArmOp::Orr { rd, rn, op2 } => {
                if let Operand2::Reg(rm) = op2 {
                    let rd_bits = reg_to_bits(rd);
                    let rn_bits = reg_to_bits(rn);
                    let rm_bits = reg_to_bits(rm);

                    // Thumb-2 ORR: EA40 Rn | 0 Rd 00 00 Rm
                    let hw1: u16 = (0xEA40 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | rm_bits) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else if let Operand2::Imm(imm) = op2 {
                    // ORR.W immediate T1: 11110 i 0 0010 S Rn | 0 imm3 Rd imm8.
                    // Only the zero-extended byte form (imm <= 0xFF) is encoded;
                    // larger modified immediates need ThumbExpandImm — return an
                    // error rather than silently emit a NOP (Ok-or-Err, #180/#185).
                    let imm_val = *imm as u32;
                    if imm_val > 0xFF {
                        return Err(synth_core::Error::synthesis(
                            "ORR immediate > 0xFF requires ThumbExpandImm (not yet implemented)",
                        ));
                    }
                    let rd_bits = reg_to_bits(rd);
                    let rn_bits = reg_to_bits(rn);
                    let hw1: u16 = (0xF040 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | (imm_val & 0xFF)) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else {
                    // #1272: this `else` used to return `0xBF00` (NOP) as `Ok` for an
                    // operand form the arm does not encode (Reg and Imm only) -- #615's
                    // silent-miscompile class, on the DEFAULT target. Refuse instead.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 ORR with operand {op2:?} has no Thumb-2 encoding here (Reg and Imm \
                         are encoded) — refusing to emit a silent NOP (#1272, the #615 class)"
                    )))
                }
            }

            // EOR (Thumb-2 32-bit)
            ArmOp::Eor { rd, rn, op2 } => {
                if let Operand2::Reg(rm) = op2 {
                    let rd_bits = reg_to_bits(rd);
                    let rn_bits = reg_to_bits(rn);
                    let rm_bits = reg_to_bits(rm);

                    // Thumb-2 EOR: EA80 Rn | 0 Rd 00 00 Rm
                    let hw1: u16 = (0xEA80 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | rm_bits) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else if let Operand2::Imm(imm) = op2 {
                    // EOR.W immediate T1: 11110 i 0 0100 S Rn | 0 imm3 Rd imm8.
                    // Byte form only (imm <= 0xFF); larger needs ThumbExpandImm —
                    // error, not a silent NOP (Ok-or-Err, #180/#185).
                    let imm_val = *imm as u32;
                    if imm_val > 0xFF {
                        return Err(synth_core::Error::synthesis(
                            "EOR immediate > 0xFF requires ThumbExpandImm (not yet implemented)",
                        ));
                    }
                    let rd_bits = reg_to_bits(rd);
                    let rn_bits = reg_to_bits(rn);
                    let hw1: u16 = (0xF080 | rn_bits) as u16;
                    let hw2: u16 = ((rd_bits << 8) | (imm_val & 0xFF)) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else {
                    // #1272: this `else` used to return `0xBF00` (NOP) as `Ok` for an
                    // operand form the arm does not encode (Reg and Imm only) -- #615's
                    // silent-miscompile class, on the DEFAULT target. Refuse instead.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 EOR with operand {op2:?} has no Thumb-2 encoding here (Reg and Imm \
                         are encoded) — refusing to emit a silent NOP (#1272, the #615 class)"
                    )))
                }
            }

            // Shift operations (16-bit for low registers)
            ArmOp::Lsl { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;
                let shift_bits = (*shift as u16) & 0x1F;

                if rd_bits < 8 && rn_bits < 8 {
                    // LSLS Rd, Rm, #imm5 (16-bit): 0000 0 imm5 Rm Rd
                    let instr: u16 = (shift_bits << 6) | (rn_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // Use 32-bit encoding for high registers
                    self.encode_thumb32_shift(rd, rn, *shift, 0b00) // LSL type
                }
            }

            ArmOp::Lsr { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;
                let shift_bits = (*shift as u16) & 0x1F;

                if rd_bits < 8 && rn_bits < 8 && shift_bits > 0 {
                    // LSRS Rd, Rm, #imm5 (16-bit): 0000 1 imm5 Rm Rd
                    let instr: u16 = 0x0800 | (shift_bits << 6) | (rn_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_shift(rd, rn, *shift, 0b01) // LSR type
                }
            }

            ArmOp::Asr { rd, rn, shift } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rn_bits = reg_to_bits(rn) as u16;
                let shift_bits = (*shift as u16) & 0x1F;

                if rd_bits < 8 && rn_bits < 8 && shift_bits > 0 {
                    // ASRS Rd, Rm, #imm5 (16-bit): 0001 0 imm5 Rm Rd
                    let instr: u16 = 0x1000 | (shift_bits << 6) | (rn_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_shift(rd, rn, *shift, 0b10) // ASR type
                }
            }

            ArmOp::Ror { rd, rn, shift } => {
                // ROR doesn't have a 16-bit immediate form, use 32-bit
                self.encode_thumb32_shift(rd, rn, *shift, 0b11) // ROR type
            }

            // Register-based shifts (Thumb-2 32-bit)
            // Encoding: 11111010 0xxS Rn 1111 Rd 0000 Rm
            // xx = shift type: 00=LSL, 01=LSR, 10=ASR, 11=ROR
            ArmOp::LslReg { rd, rn, rm } => self.encode_thumb32_shift_reg(rd, rn, rm, 0b00),
            ArmOp::LsrReg { rd, rn, rm } => self.encode_thumb32_shift_reg(rd, rn, rm, 0b01),
            ArmOp::AsrReg { rd, rn, rm } => self.encode_thumb32_shift_reg(rd, rn, rm, 0b10),
            ArmOp::RorReg { rd, rn, rm } => self.encode_thumb32_shift_reg(rd, rn, rm, 0b11),

            // RSB (Reverse Subtract): Rd = imm - Rn
            // Thumb-2 T2 encoding: 11110 i 0 1110 S Rn | 0 imm3 Rd imm8
            ArmOp::Rsb { rd, rn, imm } => {
                let rd_bits = reg_to_bits(rd);
                let rn_bits = reg_to_bits(rn);

                // #681 class audit: the T2 `i:imm3:imm8` field is a
                // ThumbExpandImm modified immediate and RSB has NO plain-imm12
                // (T4-style) form — packing a raw value > 0xFF silently encodes
                // a different constant (#253/#255 class). All current emitters
                // use imm 32 (shift complement), which expands to itself, so
                // this gate is byte-identical for existing codegen.
                let field = try_thumb_expand_imm(*imm).ok_or_else(|| {
                    synth_core::Error::synthesis(
                        "RSB immediate is not a valid ThumbExpandImm — materialize into a register",
                    )
                })?;
                let i_bit = (field >> 11) & 1;
                let imm3 = (field >> 8) & 0x7;
                let imm8 = field & 0xFF;

                // hw1: 11110 i 01110 0 Rn  (S=0)
                let hw1: u16 = (0xF1C0 | (i_bit << 10) | rn_bits) as u16;
                // hw2: 0 imm3 Rd imm8
                let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // CLZ (Thumb-2 32-bit)
            ArmOp::Clz { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);

                // Thumb-2 CLZ: FAB0 Rm | F8 Rd Rm
                // 11111010 1011 Rm | 1111 1000 Rd Rm
                let hw1: u16 = (0xFAB0 | rm_bits) as u16;
                let hw2: u16 = (0xF080 | (rd_bits << 8) | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // RBIT (Thumb-2 32-bit)
            ArmOp::Rbit { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                let rm_bits = reg_to_bits(rm);

                // Thumb-2 RBIT: FA90 Rm | F0 Rd A0 Rm
                // 11111010 1001 Rm | 1111 Rd 1010 Rm
                let hw1: u16 = (0xFA90 | rm_bits) as u16;
                let hw2: u16 = (0xF0A0 | (rd_bits << 8) | rm_bits) as u16;

                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // SXTB (16-bit for low registers)
            ArmOp::Sxtb { rd, rm } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rm_bits = reg_to_bits(rm) as u16;

                if rd_bits < 8 && rm_bits < 8 {
                    // SXTB Rd, Rm (16-bit): 1011 0010 01 Rm Rd
                    let instr: u16 = 0xB240 | (rm_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // Thumb-2 SXTB.W: FA4F F(rd)80 (rm)
                    // 11111010 0100 1111 | 1111 Rd 10 rotate Rm
                    let rd_bits32 = rd_bits as u32;
                    let rm_bits32 = rm_bits as u32;
                    let hw1: u16 = 0xFA4F;
                    let hw2: u16 = (0xF080 | (rd_bits32 << 8) | rm_bits32) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // SXTH (16-bit for low registers)
            ArmOp::Sxth { rd, rm } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rm_bits = reg_to_bits(rm) as u16;

                if rd_bits < 8 && rm_bits < 8 {
                    // SXTH Rd, Rm (16-bit): 1011 0010 00 Rm Rd
                    let instr: u16 = 0xB200 | (rm_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // Thumb-2 SXTH.W: FA0F F(rd)80 (rm)
                    // 11111010 0000 1111 | 1111 Rd 10 rotate Rm
                    let rd_bits32 = rd_bits as u32;
                    let rm_bits32 = rm_bits as u32;
                    let hw1: u16 = 0xFA0F;
                    let hw2: u16 = (0xF080 | (rd_bits32 << 8) | rm_bits32) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // UXTB Rd,Rm — zero-extend byte (rd = rm & 0xff)
            ArmOp::Uxtb { rd, rm } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rm_bits = reg_to_bits(rm) as u16;
                if rd_bits < 8 && rm_bits < 8 {
                    // UXTB Rd, Rm (16-bit): 1011 0010 11 Rm Rd
                    let instr: u16 = 0xB2C0 | (rm_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // Thumb-2 UXTB.W: FA5F F(rd)80 (rm)
                    let hw1: u16 = 0xFA5F;
                    let hw2: u16 = (0xF080 | ((rd_bits as u32) << 8) | rm_bits as u32) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // UXTH Rd,Rm — zero-extend halfword (rd = rm & 0xffff)
            ArmOp::Uxth { rd, rm } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rm_bits = reg_to_bits(rm) as u16;
                if rd_bits < 8 && rm_bits < 8 {
                    // UXTH Rd, Rm (16-bit): 1011 0010 10 Rm Rd
                    let instr: u16 = 0xB280 | (rm_bits << 3) | rd_bits;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // Thumb-2 UXTH.W: FA1F F(rd)80 (rm)
                    let hw1: u16 = 0xFA1F;
                    let hw2: u16 = (0xF080 | ((rd_bits as u32) << 8) | rm_bits as u32) as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // CMP (can be 16-bit for low registers)
            ArmOp::Cmp { rn, op2 } => {
                let rn_bits = reg_to_bits(rn) as u16;

                if let Operand2::Imm(imm) = op2 {
                    // Only use 16-bit encoding for non-negative immediates 0-255
                    // Negative immediates must use 32-bit encoding
                    if *imm >= 0 && *imm <= 255 && rn_bits < 8 {
                        // CMP Rn, #imm8 (16-bit): 0010 1 Rn imm8
                        let instr: u16 = 0x2800 | (rn_bits << 8) | (*imm as u16 & 0xFF);
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        self.encode_thumb32_cmp_imm(rn, *imm as u32)
                    }
                } else if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    if rn_bits < 8 && rm_bits < 8 {
                        // CMP Rn, Rm (16-bit low): 0100 0010 10 Rm Rn
                        let instr: u16 = 0x4280 | (rm_bits << 3) | rn_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        // CMP Rn, Rm (16-bit high): 0100 0101 N Rm Rn[2:0]
                        let n_bit = (rn_bits >> 3) & 1;
                        let instr: u16 = 0x4500 | (n_bit << 7) | (rm_bits << 3) | (rn_bits & 0x7);
                        Ok(instr.to_le_bytes().to_vec())
                    }
                } else {
                    // #1272: this `else` used to return `0xBF00` (NOP) as `Ok` for an
                    // operand form the arm does not encode (Imm and Reg only) -- #615's
                    // silent-miscompile class, on the DEFAULT target. Refuse instead.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 CMP with operand {op2:?} has no Thumb-2 encoding here (Imm and Reg \
                         are encoded) — refusing to emit a silent NOP (#1272, the #615 class)"
                    )))
                }
            }

            // CMN (Compare Negative) - computes Rn + op2 and sets flags
            // CMN Rn, #1 sets Z flag if Rn == -1 (since -1 + 1 = 0)
            ArmOp::Cmn { rn, op2 } => {
                let rn_bits = reg_to_bits(rn) as u16;

                if let Operand2::Imm(imm) = op2 {
                    // CMN.W Rn, #imm (32-bit): i:imm3:imm8 is a ThumbExpandImm
                    // modified immediate (the field sits in imm3=hw2[14:12],
                    // imm8=hw2[7:0], i=hw1[10]). Encode it correctly, or error on
                    // an un-encodable value — replacing the old silent `0xBF00`
                    // NOP (the last of the silent-miscompile data-proc encoders).
                    let field = try_thumb_expand_imm(*imm as u32).ok_or_else(|| {
                        synth_core::Error::synthesis(
                            "CMN immediate is not a valid ThumbExpandImm — materialize into a register",
                        )
                    })?;
                    let i_bit = (field >> 11) & 1;
                    let imm3 = (field >> 8) & 0x7;
                    let imm8 = field & 0xFF;
                    let hw1: u16 = (0xF110 | (i_bit << 10) as u16) | rn_bits;
                    let hw2: u16 = (imm3 << 12) as u16 | 0x0F00 | imm8 as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                } else if let Operand2::Reg(rm) = op2 {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // 16-bit CMN (T1) only encodes R0-R7; high registers overflow
                    // the 3-bit fields and corrupt the operands (#184, the #180
                    // class). CMN has no high-register 16-bit form, so fall back
                    // to 32-bit CMN.W (T2): EB10 Rn | 0F00 Rm (ADD.W with S=1 and
                    // Rd discarded as PC/1111).
                    if rn_bits < 8 && rm_bits < 8 {
                        // CMN Rn, Rm (16-bit): 0100 0010 11 Rm Rn
                        let instr: u16 = 0x42C0 | (rm_bits << 3) | rn_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        let hw1: u16 = 0xEB10 | rn_bits;
                        let hw2: u16 = 0x0F00 | rm_bits;
                        let mut bytes = hw1.to_le_bytes().to_vec();
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                        Ok(bytes)
                    }
                } else {
                    // #1206 audit: this `else` returned a 16-bit NOP as `Ok` for a
                    // shifted-register operand — the #1272/#615 silent-NOP class,
                    // which the exhaustive estimator↔encoder sweep found as the one
                    // length it could not agree with. No emitter builds this
                    // shape; refuse it like CMP/MOV do.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 CMN with operand {op2:?} has no Thumb-2 encoding here (Imm and Reg \
                         are encoded) — refusing to emit a silent NOP (#1206, the #1272 class)"
                    )))
                }
            }

            // LDR (can be 16-bit for simple cases)
            ArmOp::Ldr { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                // Handle register offset mode [base, Roff] or [base, Roff, #imm]
                if let Some(offset_reg) = &addr.offset_reg {
                    let rm_bits = reg_to_bits(offset_reg);

                    // If there's also an immediate offset, we need to ADD it first
                    if addr.offset != 0 {
                        // Use R12 (IP) as scratch to avoid clobbering the address register
                        // ADD R12, Rm, #offset; LDR Rd, [base, R12]
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_ldr_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }

                    // Simple register offset: LDR Rd, [Rn, Rm]
                    // 16-bit: only if Rd, Rn, Rm < R8
                    if rd_bits < 8 && base_bits < 8 && rm_bits < 8 {
                        // LDR Rd, [Rn, Rm] (16-bit): 0101 100 Rm Rn Rd
                        let instr: u16 = 0x5800
                            | ((rm_bits as u16) << 6)
                            | ((base_bits as u16) << 3)
                            | (rd_bits as u16);
                        return Ok(instr.to_le_bytes().to_vec());
                    }

                    // 32-bit register offset
                    return self.encode_thumb32_ldr_reg(rd, &addr.base, offset_reg);
                }

                // Immediate offset mode [base, #imm]
                let offset = addr.offset as u32;

                if rd_bits < 8 && base_bits < 8 && (offset & 0x3) == 0 && offset <= 124 {
                    // LDR Rd, [Rn, #imm5*4] (16-bit): 0110 1 imm5 Rn Rd
                    let imm5 = (offset >> 2) as u16;
                    let instr: u16 =
                        0x6800 | (imm5 << 6) | ((base_bits as u16) << 3) | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_ldr(rd, &addr.base, offset)
                }
            }

            // STR (can be 16-bit for simple cases)
            ArmOp::Str { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                // Handle register offset mode [base, Roff] or [base, Roff, #imm]
                if let Some(offset_reg) = &addr.offset_reg {
                    let rm_bits = reg_to_bits(offset_reg);

                    // If there's also an immediate offset, we need to ADD it first
                    if addr.offset != 0 {
                        // Use R12 (IP) as scratch to avoid clobbering the address register
                        // ADD R12, Rm, #offset; STR Rd, [base, R12]
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_str_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }

                    // Simple register offset: STR Rd, [Rn, Rm]
                    // 16-bit: only if Rd, Rn, Rm < R8
                    if rd_bits < 8 && base_bits < 8 && rm_bits < 8 {
                        // STR Rd, [Rn, Rm] (16-bit): 0101 000 Rm Rn Rd
                        let instr: u16 = 0x5000
                            | ((rm_bits as u16) << 6)
                            | ((base_bits as u16) << 3)
                            | (rd_bits as u16);
                        return Ok(instr.to_le_bytes().to_vec());
                    }

                    // 32-bit register offset
                    return self.encode_thumb32_str_reg(rd, &addr.base, offset_reg);
                }

                // Immediate offset mode [base, #imm]
                let offset = addr.offset as u32;

                if rd_bits < 8 && base_bits < 8 && (offset & 0x3) == 0 && offset <= 124 {
                    // STR Rd, [Rn, #imm5*4] (16-bit): 0110 0 imm5 Rn Rd
                    let imm5 = (offset >> 2) as u16;
                    let instr: u16 =
                        0x6000 | (imm5 << 6) | ((base_bits as u16) << 3) | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_str(rd, &addr.base, offset)
                }
            }

            // LDRB (Thumb-2)
            ArmOp::Ldrb { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                if let Some(offset_reg) = &addr.offset_reg {
                    if addr.offset != 0 {
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_ldrb_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }
                    return self.encode_thumb32_ldrb_reg(rd, &addr.base, offset_reg);
                }

                let offset = addr.offset as u32;
                if rd_bits < 8 && base_bits < 8 && offset <= 31 {
                    // LDRB Rd, [Rn, #imm5] (16-bit): 0111 1 imm5 Rn Rd
                    let instr: u16 = 0x7800
                        | ((offset as u16) << 6)
                        | ((base_bits as u16) << 3)
                        | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_ldrb_imm(rd, &addr.base, offset)
                }
            }

            // LDRSB (Thumb-2)
            ArmOp::Ldrsb { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                if let Some(offset_reg) = &addr.offset_reg {
                    if addr.offset != 0 {
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_ldrsb_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }
                    return self.encode_thumb32_ldrsb_reg(rd, &addr.base, offset_reg);
                }

                let offset = addr.offset as u32;
                // LDRSB has no 16-bit immediate form (only register)
                // For 16-bit reg form: only if Rd, Rn, Rm < R8
                if rd_bits < 8 && base_bits < 8 && offset == 0 {
                    // No immediate 16-bit encoding for LDRSB; use 32-bit
                    self.encode_thumb32_ldrsb_imm(rd, &addr.base, offset)
                } else {
                    self.encode_thumb32_ldrsb_imm(rd, &addr.base, offset)
                }
            }

            // LDRH (Thumb-2)
            ArmOp::Ldrh { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                if let Some(offset_reg) = &addr.offset_reg {
                    if addr.offset != 0 {
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_ldrh_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }
                    return self.encode_thumb32_ldrh_reg(rd, &addr.base, offset_reg);
                }

                let offset = addr.offset as u32;
                if rd_bits < 8 && base_bits < 8 && (offset & 0x1) == 0 && offset <= 62 {
                    // LDRH Rd, [Rn, #imm5*2] (16-bit): 1000 1 imm5 Rn Rd
                    let imm5 = (offset >> 1) as u16;
                    let instr: u16 =
                        0x8800 | (imm5 << 6) | ((base_bits as u16) << 3) | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_ldrh_imm(rd, &addr.base, offset)
                }
            }

            // LDRSH (Thumb-2)
            ArmOp::Ldrsh { rd, addr } => {
                if let Some(offset_reg) = &addr.offset_reg {
                    if addr.offset != 0 {
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_ldrsh_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }
                    return self.encode_thumb32_ldrsh_reg(rd, &addr.base, offset_reg);
                }

                let offset = addr.offset as u32;
                self.encode_thumb32_ldrsh_imm(rd, &addr.base, offset)
            }

            // STRB (Thumb-2)
            ArmOp::Strb { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                if let Some(offset_reg) = &addr.offset_reg {
                    if addr.offset != 0 {
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_strb_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }
                    return self.encode_thumb32_strb_reg(rd, &addr.base, offset_reg);
                }

                let offset = addr.offset as u32;
                if rd_bits < 8 && base_bits < 8 && offset <= 31 {
                    // STRB Rd, [Rn, #imm5] (16-bit): 0111 0 imm5 Rn Rd
                    let instr: u16 = 0x7000
                        | ((offset as u16) << 6)
                        | ((base_bits as u16) << 3)
                        | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_strb_imm(rd, &addr.base, offset)
                }
            }

            // STRH (Thumb-2)
            ArmOp::Strh { rd, addr } => {
                let rd_bits = reg_to_bits(rd);
                let base_bits = reg_to_bits(&addr.base);

                if let Some(offset_reg) = &addr.offset_reg {
                    if addr.offset != 0 {
                        let scratch = Reg::R12;
                        let mut bytes =
                            self.encode_thumb32_add_imm(&scratch, offset_reg, addr.offset as u32)?;
                        bytes.extend(self.encode_thumb32_strh_reg(rd, &addr.base, &scratch)?);
                        return Ok(bytes);
                    }
                    return self.encode_thumb32_strh_reg(rd, &addr.base, offset_reg);
                }

                let offset = addr.offset as u32;
                if rd_bits < 8 && base_bits < 8 && (offset & 0x1) == 0 && offset <= 62 {
                    // STRH Rd, [Rn, #imm5*2] (16-bit): 1000 0 imm5 Rn Rd
                    let imm5 = (offset >> 1) as u16;
                    let instr: u16 =
                        0x8000 | (imm5 << 6) | ((base_bits as u16) << 3) | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    self.encode_thumb32_strh_imm(rd, &addr.base, offset)
                }
            }

            // MemorySize (Thumb-2)
            ArmOp::MemorySize { rd, page_log2 } => {
                // R10 holds the size in BYTES; `memory.size` answers in DECLARED
                // pages, so shift right by log2(page size) (#1441). 16 for the
                // default 64 KiB page, 0 for `(pagesize 1)`.
                let rd_bits = reg_to_bits(rd);
                let r10_bits = reg_to_bits(&Reg::R10);
                if *page_log2 >= 32 {
                    return Err(synth_core::Error::synthesis(format!(
                        "#1441 internal: memory.size page_log2 = {page_log2} is \
                         not encodable as a Thumb-2 shift (0..=31) — refusing \
                         rather than emitting a shift of 32"
                    )));
                }
                // SHIFT 0 IS NOT AN LSR. In the 16-bit form `0000 1 imm5 Rm Rd`
                // an `imm5` of 0 is not "LSR #0" at all, and in the 32-bit form
                // `type=01` with a zero immediate means SHIFT BY 32. So
                // `(pagesize 1)` must encode as a MOV. Emitting the shift
                // unconditionally would have returned 0 for every
                // `memory.size` on a byte-paged memory — a silent wrong answer
                // produced by the fix itself.
                if rd_bits < 8 && r10_bits < 8 && *page_log2 != 0 {
                    // 16-bit LSRS Rd, Rm, #imm5 (unreachable for R10, which is
                    // a high register — kept because the guard, not the
                    // register allocation, is what makes it safe).
                    let instr: u16 = 0x0800
                        | ((*page_log2 as u16) << 6)
                        | ((r10_bits as u16) << 3)
                        | (rd_bits as u16);
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // Thumb-2 32-bit: 1110 1010 010 0 1111 | 0 imm3 Rd imm2 tt Rm
                    // `tt` = 01 for LSR, 00 for LSL. LSL #0 is the canonical
                    // MOV.W Rd, Rm.
                    let imm5: u32 = *page_log2;
                    let imm3 = (imm5 >> 2) & 0x7;
                    let imm2 = imm5 & 0x3;
                    let shift_type: u32 = if imm5 == 0 { 0x00 } else { 0x10 };
                    let hw1: u16 = 0xEA4F;
                    let hw2: u16 =
                        ((imm3 << 12) | (rd_bits << 8) | (imm2 << 6) | shift_type | r10_bits)
                            as u16;
                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // MemoryGrow (Thumb-2)
            ArmOp::MemoryGrow { rd, .. } => {
                // On embedded with fixed memory, always return -1 (failure)
                // MVN rd, #0 → MOV rd, #-1
                // Thumb-2 32-bit: MVN: 1111 0 i 0 0 0 1 1 0 1111 | 0 imm3 Rd imm8
                let rd_bits = reg_to_bits(rd);
                let hw1: u16 = 0xF06F; // MVN with i=0
                let hw2: u16 = (rd_bits << 8) as u16; // imm8=0 → ~0 = 0xFFFFFFFF = -1
                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // BX (16-bit)
            ArmOp::Bx { rm } => {
                let rm_bits = reg_to_bits(rm) as u16;
                // BX Rm (16-bit): 0100 0111 0 Rm 000
                let instr: u16 = 0x4700 | (rm_bits << 3);
                Ok(instr.to_le_bytes().to_vec())
            }

            // BLX (16-bit) - Branch with Link and Exchange
            // BLX Rm: 0100 0111 1 Rm 000
            ArmOp::Blx { rm } => {
                let rm_bits = reg_to_bits(rm) as u16;
                let instr: u16 = 0x4780 | (rm_bits << 3);
                Ok(instr.to_le_bytes().to_vec())
            }

            // CallIndirect - indirect function call via table lookup
            // table_index_reg contains the table index
            // Generates (#642): MOVW ip,#size [; MOVT]; CMP idx,ip; BLO +1;
            //                   UDF #0; LSL R12,idx,#2; LDR R12,[R11,R12]; BLX R12
            // #650, table_byte_offset != 0 (a non-zero table in the contiguous
            // R11 region): the pointer load becomes
            //                   ADD R12,R11,R12; LDR R12,[R12,#offset]
            // #664, null_check (the table has null slots, linked as ZERO
            // words): the loaded pointer is null-checked before the BLX —
            //                   CMP.W R12,#0; BNE +1; UDF #0
            // #676, type_check (heterogeneous table — runtime §4.4.8 type
            // check against the type-id sidecar at R11+off): after the
            // bounds guard —
            //                   LSL R12,idx,#2; ADD R12,R11,R12;
            //                   LDR R12,[R12,#type_off]; CMP.W R12,#id;
            //                   BEQ +1; UDF #0
            // (the dispatch tail then recomputes idx*4 — idx stays live).
            ArmOp::CallIndirect {
                rd: _,
                type_idx: _,
                table_index_reg,
                table_size,
                table_byte_offset,
                null_check,
                type_check,
            } => {
                let idx_reg = reg_to_bits(table_index_reg);
                let mut bytes = Vec::new();

                // The expansion:
                // 1. Bounds guard (#642): trap (UDF #0, WASM Core §4.4.8) when
                //    index >= table size. Without it an out-of-bounds index
                //    reads past the table and BLXes whatever word lies there —
                //    an uncontrolled indirect branch instead of a trap.
                // 2. Multiplies index by 4 (function pointer size)
                // 3. Loads function pointer from table (table base in R11)
                // 4. Calls the function via BLX
                //
                // Table base setup must be done by caller/runtime. The type
                // check §4.4.8 also requires is discharged at COMPILE time:
                // the selector only emits this op after verifying the closed-
                // world property that every table entry's signature equals the
                // expected type (the raw code-pointer table carries no runtime
                // type ids to compare) — see the #642 selector guard.

                // MOVW R12, #(size & 0xFFFF) — Thumb-2 T3:
                // 11110 i 100100 imm4 | 0 imm3 Rd imm8 (Rd=R12).
                let size_lo = *table_size & 0xFFFF;
                let hw1: u16 =
                    (0xF240 | (((size_lo >> 11) & 1) << 10) | ((size_lo >> 12) & 0xF)) as u16;
                let hw2: u16 =
                    ((((size_lo >> 8) & 0x7) << 12) | (12 << 8) | (size_lo & 0xFF)) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());
                // MOVT R12, #(size >> 16) — only when the table size exceeds
                // 16 bits (never in practice, but the guard must not compare
                // against a truncated size).
                let size_hi = *table_size >> 16;
                if size_hi != 0 {
                    let hw1: u16 =
                        (0xF2C0 | (((size_hi >> 11) & 1) << 10) | ((size_hi >> 12) & 0xF)) as u16;
                    let hw2: u16 =
                        ((((size_hi >> 8) & 0x7) << 12) | (12 << 8) | (size_hi & 0xFF)) as u16;
                    bytes.extend_from_slice(&hw1.to_le_bytes());
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                }
                // CMP idx, R12 — 16-bit T2 (high-register capable):
                // 010001 01 N Rm(4) Rn(3), Rn full = N:Rn3.
                let cmp: u16 = (0x4500 | ((idx_reg & 8) << 4) | (12 << 3) | (idx_reg & 7)) as u16;
                bytes.extend_from_slice(&cmp.to_le_bytes());
                // BLO +1 insn (skip the UDF when index < size) — B<cond>.N
                // imm8=0: target = branch + 4. LO = unsigned lower.
                bytes.extend_from_slice(&0xD300u16.to_le_bytes());
                // UDF #0 — call_indirect out-of-bounds trap (same trap idiom as
                // the div-by-zero guards).
                bytes.extend_from_slice(&0xDE00u16.to_le_bytes());

                // #676: runtime type check — ONLY for a heterogeneous table
                // (mixed signatures, closed-world verdict impossible). Load
                // the indexed slot's structural class id from the type-id
                // sidecar (`R11 + type_off + idx*4`; `type_off` = sidecar
                // base + this table's base offset, a compile-time constant)
                // and compare it against the expected type's class id — a
                // mismatch is the WASM Core §4.4.8 type trap. Null slots
                // carry the reserved id 0, so this compare subsumes the
                // #664 null trap (the selector passes `null_check: false`).
                // `None` emits NOTHING: every homogeneous table keeps the
                // pre-#676 bytes identical BY CONSTRUCTION. R12 stays the
                // only scratch (#212); the dispatch tail below recomputes
                // idx*4 — the index register is never clobbered here.
                if let Some((expected_id, type_off)) = type_check {
                    // RQ-61-IMMRANGE (#1072): compiled out in release, where
                    // the masks below silently TRUNCATE (id 256 compares as
                    // 0 — a NULL slot would pass the §4.4.8 check). The
                    // enforcement claim is DEMONSTRATED: the sole `Some`
                    // producer, `resolve_runtime_type_check`, loud-declines
                    // id > 255 / offset > 4095, tripped by
                    // `test_676_call_indirect_runtime_check_range_declines`
                    // (mutation-checked — see the A32 twin above).
                    debug_assert!(*expected_id <= 255, "selector enforces the CMP imm8 range");
                    debug_assert!(*type_off <= 4095, "selector enforces the LDR imm12 range");
                    // MOV.W R12, idx, LSL #2 (same encoding as the dispatch
                    // tail's index scale below).
                    bytes.extend_from_slice(&0xEA4Fu16.to_le_bytes());
                    bytes.extend_from_slice(
                        &(((0x0C00 | (0b10 << 6)) | idx_reg) as u16).to_le_bytes(),
                    );
                    // ADD.W R12, R11, R12 (the #650 base-add form).
                    bytes.extend_from_slice(&0xEB0Bu16.to_le_bytes());
                    bytes.extend_from_slice(&0x0C0Cu16.to_le_bytes());
                    // LDR.W R12, [R12, #type_off] — T3 LDR (immediate):
                    // 1111 1000 1101 Rn=1100 | Rt=1100 imm12.
                    bytes.extend_from_slice(&0xF8DCu16.to_le_bytes());
                    bytes.extend_from_slice(
                        &(0xC000u16 | (*type_off as u16 & 0x0FFF)).to_le_bytes(),
                    );
                    // CMP.W R12, #expected_id — T2 CMP (immediate), imm8
                    // (same form as the #664 null check's CMP.W R12, #0).
                    bytes.extend_from_slice(&0xF1BCu16.to_le_bytes());
                    bytes.extend_from_slice(
                        &(0x0F00u16 | (*expected_id as u16 & 0xFF)).to_le_bytes(),
                    );
                    // BEQ +1 insn (skip the UDF when the class id matches) —
                    // B<cond>.N imm8=0: target = branch + 4. EQ.
                    bytes.extend_from_slice(&0xD000u16.to_le_bytes());
                    // UDF #0 — the §4.4.8 type-mismatch trap (same idiom as
                    // the bounds guard above).
                    bytes.extend_from_slice(&0xDE00u16.to_le_bytes());
                }

                // LSL R12, idx_reg, #2 (multiply index by 4)
                // Thumb-2 MOV with shift: 11101010 010 S 1111 | 0 imm3 Rd imm2 type Rm
                // LSL: type=00 (bits 5:4), imm5=2 -> imm3=000, imm2=10 (bits 7:6)
                // #597: the shift amount was previously shifted into bits 5:4 —
                // the TYPE field — encoding `mov.w ip, rm, ASR #32`, which
                // destroyed the index and dispatched table entry 0 for every
                // call. imm2 lives at bits 7:6.
                let hw1: u16 = 0xEA4F_u16; // MOV.W R12, Rm, LSL #2
                let hw2: u16 = ((0x0C00 | (0b10 << 6)) | idx_reg) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                if *table_byte_offset == 0 {
                    // Table 0 (base = R11 itself): the pre-#650 single-load
                    // form — a single-table module's bytes stay identical BY
                    // CONSTRUCTION.
                    // LDR R12, [R11, R12] - load function pointer
                    // Thumb-2 LDR (register): 1111 1000 0101 Rn | Rt 0000 00 imm2 Rm
                    // Rn=R11, Rt=R12, Rm=R12, imm2=00 (no shift)
                    let ldr_hw1: u16 = 0xF85B; // LDR.W Rt, [R11, Rm]
                    let ldr_hw2: u16 = 0xC00C; // Rt=R12, imm2=00, Rm=R12
                    bytes.extend_from_slice(&ldr_hw1.to_le_bytes());
                    bytes.extend_from_slice(&ldr_hw2.to_le_bytes());
                } else {
                    // #650: table N of the contiguous R11 region — fold the
                    // compile-time base offset into the pointer load via the
                    // LDR imm12 form (R12 stays the only scratch, per the
                    // #212 convention).
                    assert!(
                        *table_byte_offset <= 4095,
                        "call_indirect table base offset {table_byte_offset} exceeds \
                         LDR imm12 — the selector must have declined this (#650)"
                    );
                    // ADD.W R12, R11, R12 — T3 ADD (register):
                    // 11101011000 S=0 Rn=1011 | 0 imm3=000 Rd=1100 imm2=00 type=00 Rm=1100
                    bytes.extend_from_slice(&0xEB0Bu16.to_le_bytes());
                    bytes.extend_from_slice(&0x0C0Cu16.to_le_bytes());
                    // LDR.W R12, [R12, #offset] — T3 LDR (immediate):
                    // 1111 1000 1101 Rn=1100 | Rt=1100 imm12
                    bytes.extend_from_slice(&0xF8DCu16.to_le_bytes());
                    bytes.extend_from_slice(
                        &((0xC000u16) | (*table_byte_offset as u16 & 0x0FFF)).to_le_bytes(),
                    );
                }

                // #664: null-slot trap — ONLY when the table image carries
                // null (uninitialized) slots, which the layout contract
                // requires to be linked as ZERO words. A fully-initialized
                // table skips this branch entirely, keeping the pre-#664
                // expansion byte-identical BY CONSTRUCTION (the #650
                // offset-0 trick).
                if *null_check {
                    // CMP.W R12, #0 — T2 CMP (immediate): 11110 i 0 1101 1
                    // Rn(4) | 0 imm3 1111 imm8, Rn=R12, imm=0.
                    bytes.extend_from_slice(&0xF1BCu16.to_le_bytes());
                    bytes.extend_from_slice(&0x0F00u16.to_le_bytes());
                    // BNE +1 insn (skip the UDF when the pointer is non-null)
                    // — B<cond>.N imm8=0: target = branch + 4. NE.
                    bytes.extend_from_slice(&0xD100u16.to_le_bytes());
                    // UDF #0 — call_indirect null-funcref trap (WASM Core
                    // §4.4.8: calling an uninitialized element traps; same
                    // trap idiom as the bounds guard above).
                    bytes.extend_from_slice(&0xDE00u16.to_le_bytes());
                }

                // BLX R12 (call function indirectly)
                // BLX Rm (16-bit): 0100 0111 1 Rm 000
                let blx: u16 = 0x47E0; // BLX R12
                bytes.extend_from_slice(&blx.to_le_bytes());

                Ok(bytes)
            }

            // Label pseudo-instruction: emits no machine code
            ArmOp::Label { .. } => Ok(Vec::new()),

            // Conditional branch to label (generic) - offset 0, will be patched
            ArmOp::Bcc { cond, label: _ } => {
                use synth_synthesis::Condition;
                let cond_bits: u16 = match cond {
                    Condition::EQ => 0x0,
                    Condition::NE => 0x1,
                    Condition::HS => 0x2,
                    Condition::LO => 0x3,
                    Condition::HI => 0x8,
                    Condition::LS => 0x9,
                    Condition::GE => 0xA,
                    Condition::LT => 0xB,
                    Condition::GT => 0xC,
                    Condition::LE => 0xD,
                };
                // 16-bit B<cond> with offset 0: 1101 cond imm8
                let instr: u16 = 0xD000 | (cond_bits << 8);
                Ok(instr.to_le_bytes().to_vec())
            }

            // Branch instructions
            ArmOp::B { label: _ } => {
                // Simplified: B.N with offset 0
                // For real usage, would need label resolution
                let instr: u16 = 0xE000; // B.N #0
                Ok(instr.to_le_bytes().to_vec())
            }

            // BHS (Branch if Higher or Same) - used for bounds checking
            // Condition code: 0x2 (C set)
            ArmOp::Bhs { label: _ } => {
                // 16-bit B<cond> with offset 0: 1101 cond imm8
                // cond = 0x2 (HS)
                let instr: u16 = 0xD200; // BHS.N #0
                Ok(instr.to_le_bytes().to_vec())
            }

            // BLO (Branch if Lower) - complementary to BHS
            // Condition code: 0x3 (C clear)
            ArmOp::Blo { label: _ } => {
                // 16-bit B<cond> with offset 0: 1101 cond imm8
                // cond = 0x3 (LO)
                let instr: u16 = 0xD300; // BLO.N #0
                Ok(instr.to_le_bytes().to_vec())
            }

            // Branch with numeric offset (Thumb-2)
            // Thumb-2 B.W instruction: 32-bit with +-16MB range
            ArmOp::BOffset { offset } => {
                // offset is already the halfword displacement: (target - branch - 4) / 2
                // This is the raw encoded value, accounting for variable-length instructions
                let halfword_offset = *offset;

                // 16-bit B.N encoding: 1110 0 imm11 (11-bit signed halfword offset)
                // Range: -1024 to +1022 halfwords
                if (-1024..=1022).contains(&halfword_offset) {
                    // 16-bit B.N encoding: 1110 0 imm11
                    let imm11 = (halfword_offset as u16) & 0x7FF;
                    let instr: u16 = 0xE000 | imm11;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // 32-bit B.W encoding for larger offsets
                    // First halfword: 1111 0 S imm10
                    // Second halfword: 10 J1 0 J2 imm11
                    // Total offset = SignExtend(S:I1:I2:imm10:imm11:0)
                    // where I1 = NOT(J1 XOR S), I2 = NOT(J2 XOR S)

                    // The B.W (T4) encoding packs the signed offset as:
                    //   S:I1:I2:imm10:imm11:0  (25-bit signed, halfword-aligned)
                    // where J1 = NOT(I1 XOR S), J2 = NOT(I2 XOR S)
                    // Input halfword_offset already equals (target - PC - 4) / 2,
                    // so the full byte offset = halfword_offset << 1.
                    // The encoding fields split that 25-bit signed value (including the
                    // implicit trailing zero) as: S | imm10 | imm11
                    // with I1 = bit 23 and I2 = bit 22 of the signed offset.
                    let signed_offset = halfword_offset << 1; // byte offset
                    let s = if signed_offset < 0 { 1u32 } else { 0u32 };
                    let uoffset = signed_offset as u32;
                    let imm10 = (uoffset >> 12) & 0x3FF; // bits [21:12]
                    let imm11 = (uoffset >> 1) & 0x7FF; // bits [11:1]
                    let i1 = (uoffset >> 23) & 1; // bit 23
                    let i2 = (uoffset >> 22) & 1; // bit 22
                    let j1 = (!(i1 ^ s)) & 1; // J1 = NOT(I1 XOR S)
                    let j2 = (!(i2 ^ s)) & 1; // J2 = NOT(I2 XOR S)

                    let hw1: u16 = (0xF000 | (s << 10) | imm10) as u16;
                    let hw2: u16 = (0x9000 | (j1 << 13) | (j2 << 11) | imm11) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            // Conditional branch with numeric offset (Thumb-2)
            ArmOp::BCondOffset { cond, offset } => {
                use synth_synthesis::Condition;
                let cond_bits: u16 = match cond {
                    Condition::EQ => 0x0,
                    Condition::NE => 0x1,
                    Condition::HS => 0x2,
                    Condition::LO => 0x3,
                    Condition::HI => 0x8,
                    Condition::LS => 0x9,
                    Condition::GE => 0xA,
                    Condition::LT => 0xB,
                    Condition::GT => 0xC,
                    Condition::LE => 0xD,
                };

                // offset is already the halfword displacement: (target - branch - 4) / 2
                // This is the raw imm8 value for 16-bit B<cond> encoding
                let halfword_offset = *offset;

                // 16-bit B<cond> encoding: 1101 cond imm8
                // Range: -256 to +254 halfwords (imm8 is sign-extended and shifted left 1)
                if (-128..=127).contains(&halfword_offset) {
                    let imm8 = (halfword_offset as u16) & 0xFF;
                    let instr: u16 = 0xD000 | (cond_bits << 8) | imm8;
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // 32-bit B<cond>.W (encoding T3) for larger offsets
                    // First halfword: 1111 0 S cond(4) imm6
                    // Second halfword: 10 J1 0 J2 imm11
                    //
                    // Per ARMv7-M, the branch BYTE offset is
                    // SignExtend(S:J2:J1:imm6:imm11:'0'), i.e. the field value
                    // S:J2:J1:imm6:imm11 IS the signed 20-bit HALFWORD offset —
                    // imm11/imm6/J1/J2/S take `halfword_offset` bits [10:0],
                    // [16:11], 17, 18 and 19 directly (mirroring the T4
                    // unconditional arm above).
                    //
                    // #740: this arm previously packed `halfword_offset >> 1`
                    // into imm6:imm11 — HALVING the displacement — so every
                    // wide conditional branch (span > 254 bytes) landed at half
                    // its intended offset: gust_poll's loop-head `br_if` to an
                    // outer block end jumped mid-shape. Narrow (16-bit) B<cond>
                    // encodings were unaffected, which is why short-range CF
                    // fixtures never caught it.
                    if !(-(1 << 19)..(1 << 19)).contains(&halfword_offset) {
                        return Err(synth_core::Error::synthesis(format!(
                            "B<cond>.W (T3) halfword offset {halfword_offset} exceeds \
                             the signed 20-bit encoding range (±1 MB) — refusing to \
                             emit a truncated branch"
                        )));
                    }
                    let u = halfword_offset as u32;
                    let imm11 = u & 0x7FF; // halfword offset bits [10:0]
                    let imm6 = (u >> 11) & 0x3F; // bits [16:11]
                    let j1 = (u >> 17) & 1; // bit 17
                    let j2 = (u >> 18) & 1; // bit 18
                    let s = (u >> 19) & 1; // sign (range-checked above)

                    let hw1: u16 = (0xF000 | (s << 10) | ((cond_bits as u32) << 6) | imm6) as u16;
                    let hw2: u16 = (0x8000 | (j1 << 13) | (j2 << 11) | imm11) as u16;

                    let mut bytes = hw1.to_le_bytes().to_vec();
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok(bytes)
                }
            }

            ArmOp::Bl { label: _ } => {
                // BL is always 32-bit in Thumb-2, encoded here as a relocatable
                // placeholder; an R_ARM_THM_CALL relocation patches the target
                // (see arm_backend.rs). The placeholder must carry an embedded
                // addend of -4 so the relocation nets to exactly the symbol S.
                //
                // Thumb BL computes `target = (P + 4) + signed_offset`. Under
                // R_ARM_THM_CALL the linker resolves using the in-place addend;
                // a 0xF800 placeholder (addend 0) lands at S+4 — every call one
                // instruction past the callee entry (#174). The correct
                // placeholder is what `gas` emits for `bl <extern>`:
                //   f7ff fffe  ->  `bl <self>`  (S=1, J1=J2=1, imm = -4 addend),
                // i.e. hw1=0xF7FF, hw2=0xFFFE. This nets to S, not S+4.
                // (The earlier 0xD000 was worse still — a ~+0x600000 addend,
                // the garbage `bl c0000c` and "truncated to fit" of #167.)
                let hw1: u16 = 0xF7FF;
                let hw2: u16 = 0xFFFE;
                let mut bytes = hw1.to_le_bytes().to_vec();
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // MVN
            ArmOp::Mvn { rd, op2 } => {
                if let Operand2::Reg(rm) = op2 {
                    let rd_bits = reg_to_bits(rd) as u16;
                    let rm_bits = reg_to_bits(rm) as u16;

                    if rd_bits < 8 && rm_bits < 8 {
                        // MVNS Rd, Rm (16-bit): 0100 0011 11 Rm Rd
                        let instr: u16 = 0x43C0 | (rm_bits << 3) | rd_bits;
                        Ok(instr.to_le_bytes().to_vec())
                    } else {
                        // 32-bit MVN
                        let hw1: u16 = 0xEA6F_u16;
                        let hw2: u16 = ((reg_to_bits(rd) << 8) | reg_to_bits(rm)) as u16;
                        let mut bytes = hw1.to_le_bytes().to_vec();
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                        Ok(bytes)
                    }
                } else {
                    // #1272: this `else` used to return `0xBF00` (NOP) as `Ok` for an
                    // operand form the arm does not encode (Reg only) -- #615's
                    // silent-miscompile class, on the DEFAULT target. Refuse instead.
                    Err(synth_core::Error::synthesis(format!(
                        "Thumb-2 MVN with operand {op2:?} has no Thumb-2 encoding here (Reg \
                         are encoded) — refusing to emit a silent NOP (#1272, the #615 class)"
                    )))
                }
            }

            // MOVW - Move Wide (Thumb-2 32-bit)
            ArmOp::Movw { rd, imm16 } => {
                self.encode_thumb32_movw_raw(reg_to_bits(rd), *imm16 as u32)
            }

            // MOVT - Move Top (Thumb-2 32-bit)
            ArmOp::Movt { rd, imm16 } => {
                self.encode_thumb32_movt_raw(reg_to_bits(rd), *imm16 as u32)
            }

            // #237: symbol-relative MOVW/MOVT. Encode the addend's low/high 16
            // bits in place; the backend records an R_ARM_MOVW_ABS_NC /
            // R_ARM_MOVT_ABS relocation against `symbol`, so the linker adds the
            // symbol's final address to the in-place addend (REL semantics).
            ArmOp::MovwSym { rd, addend, .. } => {
                self.encode_thumb32_movw_raw(reg_to_bits(rd), (*addend as u32) & 0xffff)
            }
            ArmOp::MovtSym { rd, addend, .. } => {
                self.encode_thumb32_movt_raw(reg_to_bits(rd), ((*addend as u32) >> 16) & 0xffff)
            }

            // #345: literal-pool address load — emit a PLACEHOLDER `LDR.W rd,
            // [pc, #0]` (U=1, imm12=0). The backend (arm_backend.rs) places the
            // 4-byte pool word at the end of the function, records the R_ARM_ABS32
            // relocation against `symbol+addend`, and patches the imm12 with the
            // real PC-relative distance once the pool offset is known.
            // Encoding T2: 1111 1000 1101 1111 | Rt(4) imm12(12), with the literal
            // base = Align(PC,4) and PC = address of this instruction + 4.
            ArmOp::LdrSym { rd, .. } => {
                let rt = reg_to_bits(rd) as u16;
                let hw1: u16 = 0xF8DF; // LDR.W (literal), U=1
                let hw2: u16 = rt << 12; // imm12 = 0 placeholder
                let mut bytes = Vec::with_capacity(4);
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());
                Ok(bytes)
            }

            // SetCond: Materialize condition flag into register (0 or 1)
            // Strategy: ITE <cond>; MOV Rd, #1; MOV Rd, #0
            // IMPORTANT: Must use ITE (If-Then-Else) because 16-bit Thumb MOV
            // always sets flags (MOVS). We need to evaluate the condition BEFORE
            // any MOV instruction clobbers the flags from CMP.
            ArmOp::SetCond { rd, cond } => {
                let rd_bits = reg_to_bits(rd) as u16;

                // Condition code encoding for IT block
                use synth_synthesis::Condition;
                let cond_bits: u16 = match cond {
                    Condition::EQ => 0x0,
                    Condition::NE => 0x1,
                    Condition::LT => 0xB,
                    Condition::LE => 0xD,
                    Condition::GT => 0xC,
                    Condition::GE => 0xA,
                    Condition::LO => 0x3, // CC/LO (unsigned <)
                    Condition::LS => 0x9, // LS (unsigned <=)
                    Condition::HI => 0x8, // HI (unsigned >)
                    Condition::HS => 0x2, // CS/HS (unsigned >=)
                };

                // ITE <cond>: encodes If-Then-Else block
                // The mask field depends on firstcond[0]:
                // - If firstcond[0] = 0: mask = 0xC for TE pattern (ITE EQ = BF0C)
                // - If firstcond[0] = 1: mask = 0x4 for TE pattern (ITE NE = BF14)
                let mask = if (cond_bits & 1) == 0 { 0xC } else { 0x4 };
                let ite_instr: u16 = 0xBF00 | (cond_bits << 4) | mask;

                // Materialize 0/1 into Rd. The 16-bit MOVS (T1) encodes Rd in a
                // 3-bit field (bits[10:8]) — only R0–R7. For a high register
                // (R8–R12) `rd_bits << 8` overflows into bit 11 and silently
                // turns MOVS into CMP (00100 → 00101), corrupting the result
                // (this mis-materialized gale's `has_waiter`, so its `local.set`
                // stored a stale register → the binary-sem WAKE dispatch read
                // garbage). Use the 32-bit MOV.W (T2) for high registers, which
                // has a 4-bit Rd field. MOV.W with S=0 doesn't set flags, which
                // is fine inside the ITE (the materialized value is the result;
                // the flags are not consumed afterwards).
                let mut bytes = ite_instr.to_le_bytes().to_vec();
                let push_mov = |bytes: &mut Vec<u8>, imm: u16| {
                    if rd_bits <= 7 {
                        let m: u16 = 0x2000 | (rd_bits << 8) | imm; // 16-bit MOVS Rd,#imm
                        bytes.extend_from_slice(&m.to_le_bytes());
                    } else {
                        // 32-bit MOV.W Rd, #imm (T2): F04F | (Rd<<8) | imm8
                        let hw1: u16 = 0xF04F;
                        let hw2: u16 = (rd_bits << 8) | imm;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                    }
                };
                push_mov(&mut bytes, 1); // Then branch (condition true)  → 1
                push_mov(&mut bytes, 0); // Else branch (condition false) → 0
                Ok(bytes)
            }

            // I64SetCond: Compare two i64 register pairs, result 0/1 in rd
            // EQ/NE: CMP lo,lo; IT EQ; CMPEQ hi,hi; ITE <cond>; MOV 1; MOV 0
            // LT: CMP lo,lo; SBCS rd,hi,hi; ITE LT; MOV 1; MOV 0
            // GT: CMP lo,lo (swapped); SBCS rd,hi,hi (swapped); ITE LT; MOV 1; MOV 0
            ArmOp::I64SetCond {
                rd,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi,
                cond,
            } => {
                use synth_synthesis::Condition;
                let rd_bits = reg_to_bits(rd) as u16;
                let mut bytes = Vec::new();

                // Helper: encode CMP Rn, Rm (16-bit)
                let encode_cmp_reg = |rn: &synth_synthesis::Reg,
                                      rm: &synth_synthesis::Reg|
                 -> Vec<u8> {
                    let rn_bits = reg_to_bits(rn) as u16;
                    let rm_bits = reg_to_bits(rm) as u16;
                    if rn_bits < 8 && rm_bits < 8 {
                        let instr: u16 = 0x4280 | (rm_bits << 3) | rn_bits;
                        instr.to_le_bytes().to_vec()
                    } else {
                        let n_bit = (rn_bits >> 3) & 1;
                        let instr: u16 = 0x4500 | (n_bit << 7) | (rm_bits << 3) | (rn_bits & 0x7);
                        instr.to_le_bytes().to_vec()
                    }
                };

                // Helper: encode ITE <cond> (2 bytes)
                let encode_ite = |cond_bits: u16| -> Vec<u8> {
                    let mask = if (cond_bits & 1) == 0 { 0xC } else { 0x4 };
                    let ite_instr: u16 = 0xBF00 | (cond_bits << 4) | mask;
                    ite_instr.to_le_bytes().to_vec()
                };

                // Helper: encode SetCond (ITE + MOV #1 + MOV #0) for given condition
                let encode_setcond = |cond_bits: u16, rd_bits: u16| -> Vec<u8> {
                    let mut b = encode_ite(cond_bits);
                    if rd_bits < 8 {
                        let mov_one: u16 = 0x2001 | (rd_bits << 8);
                        let mov_zero: u16 = 0x2000 | (rd_bits << 8);
                        b.extend_from_slice(&mov_one.to_le_bytes());
                        b.extend_from_slice(&mov_zero.to_le_bytes());
                    } else {
                        // #311: rd >= R8 — the 16-bit MOV imm8 form has a 3-bit
                        // rd field; rd_bits<<8 overflows into bit 11 and
                        // TRANSMUTES the MOV into CMP (0x2001|0x0800 = 0x2801 =
                        // CMP r0,#1): the boolean dies in the flags and the
                        // consumer reads a stale register. Use the 32-bit
                        // MOV.W (T2: F04F 0000|rd<<8|imm8) — IT-legal,
                        // flag-preserving. Same class as H-CODE-9 / #180.
                        for imm in [1u16, 0u16] {
                            let hw1: u16 = 0xF04F;
                            let hw2: u16 = (rd_bits << 8) | imm;
                            b.extend_from_slice(&hw1.to_le_bytes());
                            b.extend_from_slice(&hw2.to_le_bytes());
                        }
                    }
                    b
                };

                match cond {
                    Condition::EQ | Condition::NE => {
                        // CMP rn_lo, rm_lo (compare low words)
                        bytes.extend_from_slice(&encode_cmp_reg(rn_lo, rm_lo));

                        // IT EQ (execute next instruction only if Z=1)
                        let it_eq: u16 = 0xBF08; // IT EQ: cond=0000, mask=1000
                        bytes.extend_from_slice(&it_eq.to_le_bytes());

                        // CMPEQ rn_hi, rm_hi (compare high words, only if low equal)
                        bytes.extend_from_slice(&encode_cmp_reg(rn_hi, rm_hi));

                        // ITE <cond>; MOV rd, #1; MOV rd, #0
                        let cond_bits: u16 = match cond {
                            Condition::EQ => 0x0,
                            Condition::NE => 0x1,
                            _ => unreachable!(),
                        };
                        bytes.extend_from_slice(&encode_setcond(cond_bits, rd_bits));
                    }

                    Condition::LT => {
                        // CMP rn_lo, rm_lo (sets C flag for borrow)
                        bytes.extend_from_slice(&encode_cmp_reg(rn_lo, rm_lo));

                        // SBCS rd, rn_hi, rm_hi (subtract with carry, sets N,V flags)
                        // SBCS.W Rd, Rn, Rm: EB70 Rn | 0000 Rd 0000 Rm
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let hw1: u16 = (0xEB70 | rn_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rm_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());

                        // ITE LT; MOV rd, #1; MOV rd, #0
                        bytes.extend_from_slice(&encode_setcond(0xB, rd_bits)); // LT = 0xB
                    }

                    Condition::GT => {
                        // GT(a,b) = LT(b,a): swap operands
                        // CMP rm_lo, rn_lo (swapped)
                        bytes.extend_from_slice(&encode_cmp_reg(rm_lo, rn_lo));

                        // SBCS rd, rm_hi, rn_hi (swapped)
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let hw1: u16 = (0xEB70 | rm_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rn_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());

                        // ITE LT; MOV rd, #1; MOV rd, #0
                        bytes.extend_from_slice(&encode_setcond(0xB, rd_bits)); // LT = 0xB
                    }

                    Condition::LE => {
                        // LE(a,b) = !GT(a,b): use GT logic but invert result
                        // GT(a,b) = LT(b,a): so we do CMP(b,a) and check LT, then invert
                        // CMP rm_lo, rn_lo (swapped, same as GT)
                        bytes.extend_from_slice(&encode_cmp_reg(rm_lo, rn_lo));

                        // SBCS rd, rm_hi, rn_hi (swapped)
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let hw1: u16 = (0xEB70 | rm_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rn_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());

                        // ITE GE; MOV rd, #1; MOV rd, #0 (GE is !LT, so inverting GT result)
                        bytes.extend_from_slice(&encode_setcond(0xA, rd_bits)); // GE = 0xA
                    }

                    Condition::GE => {
                        // GE(a,b) = !LT(a,b): use LT logic but invert result
                        // CMP rn_lo, rm_lo (same as LT)
                        bytes.extend_from_slice(&encode_cmp_reg(rn_lo, rm_lo));

                        // SBCS rd, rn_hi, rm_hi (same as LT)
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let hw1: u16 = (0xEB70 | rn_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rm_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());

                        // ITE GE; MOV rd, #1; MOV rd, #0 (GE is !LT)
                        bytes.extend_from_slice(&encode_setcond(0xA, rd_bits)); // GE = 0xA
                    }

                    // Unsigned comparisons - same instruction sequence, different conditions
                    Condition::LO => {
                        // LO (unsigned LT): CMP lo, SBCS hi, check C=0
                        bytes.extend_from_slice(&encode_cmp_reg(rn_lo, rm_lo));
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let hw1: u16 = (0xEB70 | rn_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rm_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                        bytes.extend_from_slice(&encode_setcond(0x3, rd_bits)); // LO = 0x3 (CC)
                    }

                    Condition::HI => {
                        // HI (unsigned GT): swap operands and check LO
                        bytes.extend_from_slice(&encode_cmp_reg(rm_lo, rn_lo));
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let hw1: u16 = (0xEB70 | rm_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rn_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                        bytes.extend_from_slice(&encode_setcond(0x3, rd_bits)); // LO = 0x3 (CC)
                    }

                    Condition::LS => {
                        // LS (unsigned LE): !(a > b) = !(HI), so do HI and invert
                        bytes.extend_from_slice(&encode_cmp_reg(rm_lo, rn_lo));
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let hw1: u16 = (0xEB70 | rm_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rn_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                        bytes.extend_from_slice(&encode_setcond(0x2, rd_bits)); // HS = 0x2 (CS) = !LO
                    }

                    Condition::HS => {
                        // HS (unsigned GE): !(a < b) = !(LO)
                        bytes.extend_from_slice(&encode_cmp_reg(rn_lo, rm_lo));
                        let rn_hi_bits = reg_to_bits(rn_hi);
                        let rm_hi_bits = reg_to_bits(rm_hi);
                        let hw1: u16 = (0xEB70 | rn_hi_bits) as u16;
                        let hw2: u16 = ((rd_bits as u32) << 8 | rm_hi_bits) as u16;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                        bytes.extend_from_slice(&encode_setcond(0x2, rd_bits)); // HS = 0x2 (CS) = !LO
                    }
                }

                Ok(bytes)
            }

            // I64SetCondZ: Test if i64 register pair is zero, result 0/1 in rd
            // ORR.W rd, rn_lo, rn_hi; CMP rd, #0; ITE EQ; MOV 1; MOV 0
            ArmOp::I64SetCondZ { rd, rn_lo, rn_hi } => {
                let rd_bits = reg_to_bits(rd);
                let rn_lo_bits = reg_to_bits(rn_lo);
                let rn_hi_bits = reg_to_bits(rn_hi);
                let mut bytes = Vec::new();

                // ORR.W rd, rn_lo, rn_hi: EA40 rn_lo | 0000 rd 0000 rn_hi
                let hw1: u16 = (0xEA40 | rn_lo_bits) as u16;
                let hw2: u16 = ((rd_bits << 8) | rn_hi_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // CMP rd, #0 — 16-bit form only for r0-r7 (3-bit rd field);
                // high registers take CMP.W (T2: F1B0|rn 0F00|imm8). This was
                // H-CODE-9: rd_bits<<8 overflowing the field compared the
                // WRONG register. Same hardening as the #311 SetCond fix.
                if rd_bits < 8 {
                    let cmp_instr: u16 = 0x2800 | ((rd_bits as u16) << 8);
                    bytes.extend_from_slice(&cmp_instr.to_le_bytes());
                } else {
                    let hw1: u16 = 0xF1B0 | (rd_bits as u16);
                    let hw2: u16 = 0x0F00;
                    bytes.extend_from_slice(&hw1.to_le_bytes());
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                }

                // ITE EQ; MOV rd, #1; MOV rd, #0 (32-bit MOV.W for rd >= R8,
                // #311 — see I64SetCond)
                let mask = 0xC_u16; // ITE EQ mask: firstcond[0]=0, mask=0xC
                let ite_instr: u16 = 0xBF00 | mask;
                bytes.extend_from_slice(&ite_instr.to_le_bytes());
                if rd_bits < 8 {
                    let mov_one: u16 = 0x2001 | ((rd_bits as u16) << 8);
                    let mov_zero: u16 = 0x2000 | ((rd_bits as u16) << 8);
                    bytes.extend_from_slice(&mov_one.to_le_bytes());
                    bytes.extend_from_slice(&mov_zero.to_le_bytes());
                } else {
                    for imm in [1u16, 0u16] {
                        let hw1: u16 = 0xF04F;
                        let hw2: u16 = ((rd_bits as u16) << 8) | imm;
                        bytes.extend_from_slice(&hw1.to_le_bytes());
                        bytes.extend_from_slice(&hw2.to_le_bytes());
                    }
                }

                Ok(bytes)
            }

            // I64Mul: 64-bit multiply using UMULL + MLA cross products
            // Formula: result = (a_lo * b_lo) + ((a_lo * b_hi + a_hi * b_lo) << 32)
            // Uses R12 as scratch register
            ArmOp::I64Mul {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi,
            } => {
                let rd_lo_bits = reg_to_bits(rd_lo);
                let rd_hi_bits = reg_to_bits(rd_hi);
                let rn_lo_bits = reg_to_bits(rn_lo);
                let rn_hi_bits = reg_to_bits(rn_hi);
                let rm_lo_bits = reg_to_bits(rm_lo);
                let rm_hi_bits = reg_to_bits(rm_hi);
                let r12: u32 = 12; // IP scratch register
                let mut bytes = Vec::new();

                // 1. MUL R12, rn_lo, rm_hi  (R12 = a_lo * b_hi)
                // Thumb-2 MUL: hw1=0xFB00|Rn, hw2=0xF000|(Rd<<8)|Rm
                let hw1: u16 = (0xFB00 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF000 | (r12 << 8) | rm_hi_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // 2. MLA R12, rn_hi, rm_lo, R12  (R12 += a_hi * b_lo)
                // Thumb-2 MLA: hw1=0xFB00|Rn, hw2=(Ra<<12)|(Rd<<8)|Rm
                let hw1: u16 = (0xFB00 | rn_hi_bits) as u16;
                let hw2: u16 = ((r12 << 12) | (r12 << 8) | rm_lo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // 3. UMULL rd_lo, rd_hi, rn_lo, rm_lo  (rd_lo:rd_hi = a_lo * b_lo)
                // Thumb-2 UMULL: hw1=0xFBA0|Rn, hw2=(RdLo<<12)|(RdHi<<8)|Rm
                let hw1: u16 = (0xFBA0 | rn_lo_bits) as u16;
                let hw2: u16 = ((rd_lo_bits << 12) | (rd_hi_bits << 8) | rm_lo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // 4. ADD rd_hi, R12  (rd_hi += cross products)
                // 16-bit high reg ADD: 01000100 D Rm Rdn[2:0]
                let d_bit = (rd_hi_bits >> 3) & 1;
                let add_instr: u16 =
                    (0x4400 | (d_bit << 7) | (r12 << 3) | (rd_hi_bits & 0x7)) as u16;
                bytes.extend_from_slice(&add_instr.to_le_bytes());

                Ok(bytes)
            }

            // I64Shl: 64-bit shift left with branch for n<32 vs n>=32.
            //
            // #1048: the expansion must NEVER write its own input operands.
            // The pre-#1048 sequence masked the amount IN PLACE
            // (`AND.W rm_lo, rm_lo, #63`) and used the amount's home high
            // register `rm_hi` as scratch (`SUBS.W rm_hi, rm_lo, #32`, RSB,
            // LSR) — so re-reading the amount after the shift returned a
            // mangled value (amt=64 read back 0, amt=67 read back 3). The
            // rewrite uses R12 — encoder scratch, never allocatable (#212) —
            // as the ONLY temporary, re-deriving the masked amount from the
            // untouched rm_lo whenever a second live temp would otherwise be
            // needed. This matches the Rocq/SMT pseudo-op models
            // (I64ShlPseudo writes rd_lo/rd_hi ONLY), which were proven over
            // exactly this non-clobbering contract all along.
            ArmOp::I64Shl {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi: _,
            } => {
                let rd_lo_bits = reg_to_bits(rd_lo);
                let rd_hi_bits = reg_to_bits(rd_hi);
                let rn_lo_bits = reg_to_bits(rn_lo);
                let rn_hi_bits = reg_to_bits(rn_hi);
                let rm_lo_bits = reg_to_bits(rm_lo);
                let r12: u32 = 12; // the only scratch — never allocatable
                let mut bytes = Vec::new();

                // #1039 house style: refuse a destination that would collide
                // with an input still needed after the destination is first
                // written, loudly — never misassemble. rd_hi is written before
                // rn_lo and rm_lo are last read; the in-place form
                // rd == rn (select_default) has rd_hi == rn_hi and stays legal.
                if rd_hi_bits == rn_lo_bits || rd_hi_bits == rm_lo_bits {
                    return Err(synth_core::Error::synthesis(format!(
                        "I64Shl: rd_hi {rd_hi:?} aliases an input ({rn_lo:?}/{rm_lo:?}) still live inside the expansion (#1048)"
                    )));
                }

                // AND.W R12, rm_lo, #63  (n — the amount register is only READ)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // SUBS.W R12, R12, #32  (R12 = n-32, sets flags)
                let hw1: u16 = (0xF1B0 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // BPL .large (branch if n >= 32, offset = +14 halfwords)
                let bpl: u16 = 0xD50E;
                bytes.extend_from_slice(&bpl.to_le_bytes());

                // --- Small shift (n < 32) ---
                // AND.W R12, rm_lo, #63  (n again — R12 held n-32)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSL.W rd_hi, rn_hi, R12  (hi << n; rn_hi's last read)
                let hw1: u16 = (0xFA00 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_hi_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // RSB.W R12, R12, #32  (R12 = 32-n)
                let hw1: u16 = (0xF1C0 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W R12, rn_lo, R12  (overflow = lo >> (32-n); n=0 gives
                // a register shift by 32 which yields 0 — exact)
                let hw1: u16 = (0xFA20 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF000 | (r12 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ORR.W rd_hi, rd_hi, R12  (hi |= overflow bits from lo)
                let hw1: u16 = (0xEA40 | rd_hi_bits) as u16;
                let hw2: u16 = ((rd_hi_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // AND.W R12, rm_lo, #63  (n once more for the low half)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSL.W rd_lo, rn_lo, R12  (lo << n)
                let hw1: u16 = (0xFA00 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // B .done — `.done` is the END of the expansion, i.e. PAST the
                // large-shift arm's trailing zero-fill. #916: that zero-fill is
                // 1 halfword for a low rd_lo but 2 for R8-R12 (MOV.W), so the
                // displacement is DERIVED from its real width instead of the
                // hard-coded 0xE002 — widening the MOV without this would
                // overshoot `.done` and turn a data miscompile into a
                // control-flow one. Thumb `B` reads PC as its own address + 4
                // (= +2 halfwords), so imm11 = (large-arm halfwords) - 1.
                let large_arm_hw = 2 + thumb_zero_fill_halfwords(rd_lo_bits);
                let b_done: u16 = 0xE000 | (large_arm_hw - 1);
                bytes.extend_from_slice(&b_done.to_le_bytes());

                // --- Large shift (n >= 32) --- (R12 still holds n-32)
                // LSL.W rd_hi, rn_lo, R12  (hi = lo << (n-32))
                let hw1: u16 = (0xFA00 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_hi_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // MOV rd_lo, #0 (#916: MOV.W for rd_lo >= R8). NOTE the order
                // is load-bearing — zeroing rd_lo BEFORE the LSL.W would
                // destroy rn_lo in the in-place case rd_lo == rn_lo, so this
                // cannot be reordered to dodge the displacement change.
                emit_thumb_zero_fill(&mut bytes, rd_lo_bits);

                Ok(bytes) // 46 bytes (48 when rd_lo >= R8 takes MOV.W)
            }

            // I64ShrU: 64-bit logical shift right with branch for n<32 vs
            // n>=32. #1048: R12-only scratch, operands never written — see
            // the I64Shl comment for the full rationale.
            ArmOp::I64ShrU {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi: _,
            } => {
                let rd_lo_bits = reg_to_bits(rd_lo);
                let rd_hi_bits = reg_to_bits(rd_hi);
                let rn_lo_bits = reg_to_bits(rn_lo);
                let rn_hi_bits = reg_to_bits(rn_hi);
                let rm_lo_bits = reg_to_bits(rm_lo);
                let r12: u32 = 12; // the only scratch — never allocatable
                let mut bytes = Vec::new();

                // #1039 house style: rd_lo is written before rn_hi and rm_lo
                // are last read — refuse the collision loudly. The in-place
                // form rd == rn (select_default) has rd_lo == rn_lo and stays
                // legal.
                if rd_lo_bits == rn_hi_bits || rd_lo_bits == rm_lo_bits {
                    return Err(synth_core::Error::synthesis(format!(
                        "I64ShrU: rd_lo {rd_lo:?} aliases an input ({rn_hi:?}/{rm_lo:?}) still live inside the expansion (#1048)"
                    )));
                }

                // AND.W R12, rm_lo, #63  (n — the amount register is only READ)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // SUBS.W R12, R12, #32  (R12 = n-32, sets flags)
                let hw1: u16 = (0xF1B0 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // BPL .large (+14 halfwords)
                let bpl: u16 = 0xD50E;
                bytes.extend_from_slice(&bpl.to_le_bytes());

                // --- Small shift (n < 32) ---
                // AND.W R12, rm_lo, #63  (n again — R12 held n-32)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W rd_lo, rn_lo, R12  (lo >> n; rn_lo's last read)
                let hw1: u16 = (0xFA20 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // RSB.W R12, R12, #32  (R12 = 32-n)
                let hw1: u16 = (0xF1C0 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSL.W R12, rn_hi, R12  (overflow = hi << (32-n); n=0 gives
                // a register shift by 32 which yields 0 — exact)
                let hw1: u16 = (0xFA00 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (r12 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ORR.W rd_lo, rd_lo, R12  (lo |= overflow from hi)
                let hw1: u16 = (0xEA40 | rd_lo_bits) as u16;
                let hw2: u16 = ((rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // AND.W R12, rm_lo, #63  (n once more for the high half)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W rd_hi, rn_hi, R12  (hi >> n, logical)
                let hw1: u16 = (0xFA20 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_hi_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // B .done — see I64Shl: `.done` is the END of the expansion,
                // past the trailing zero-fill, so the displacement is derived
                // from that zero-fill's real width (#916).
                let large_arm_hw = 2 + thumb_zero_fill_halfwords(rd_hi_bits);
                let b_done: u16 = 0xE000 | (large_arm_hw - 1);
                bytes.extend_from_slice(&b_done.to_le_bytes());

                // --- Large shift (n >= 32) --- (R12 still holds n-32)
                // LSR.W rd_lo, rn_hi, R12  (lo = hi >> (n-32))
                let hw1: u16 = (0xFA20 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // MOV rd_hi, #0 (#916: MOV.W for rd_hi >= R8). Order is
                // load-bearing: the LSR.W above reads rn_hi, which may BE
                // rd_hi in the in-place case.
                emit_thumb_zero_fill(&mut bytes, rd_hi_bits);

                Ok(bytes) // 46 bytes (48 when rd_hi >= R8 takes MOV.W)
            }

            // I64ShrS: 64-bit arithmetic shift right with branch for n<32 vs
            // n>=32. #1048: R12-only scratch, operands never written — see
            // the I64Shl comment for the full rationale.
            ArmOp::I64ShrS {
                rd_lo,
                rd_hi,
                rn_lo,
                rn_hi,
                rm_lo,
                rm_hi: _,
            } => {
                let rd_lo_bits = reg_to_bits(rd_lo);
                let rd_hi_bits = reg_to_bits(rd_hi);
                let rn_lo_bits = reg_to_bits(rn_lo);
                let rn_hi_bits = reg_to_bits(rn_hi);
                let rm_lo_bits = reg_to_bits(rm_lo);
                let r12: u32 = 12; // the only scratch — never allocatable
                let mut bytes = Vec::new();

                // #1039 house style: rd_lo is written before rn_hi and rm_lo
                // are last read (on BOTH arms of the diamond — the large arm's
                // trailing `ASR rd_hi, rn_hi, #31` also reads rn_hi after
                // rd_lo is written). The in-place form rd == rn stays legal.
                if rd_lo_bits == rn_hi_bits || rd_lo_bits == rm_lo_bits {
                    return Err(synth_core::Error::synthesis(format!(
                        "I64ShrS: rd_lo {rd_lo:?} aliases an input ({rn_hi:?}/{rm_lo:?}) still live inside the expansion (#1048)"
                    )));
                }

                // AND.W R12, rm_lo, #63  (n — the amount register is only READ)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // SUBS.W R12, R12, #32  (R12 = n-32, sets flags)
                let hw1: u16 = (0xF1B0 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // BPL .large (+14 halfwords)
                let bpl: u16 = 0xD50E;
                bytes.extend_from_slice(&bpl.to_le_bytes());

                // --- Small shift (n < 32) ---
                // AND.W R12, rm_lo, #63  (n again — R12 held n-32)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W rd_lo, rn_lo, R12  (lo >> n, logical for lo word)
                let hw1: u16 = (0xFA20 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // RSB.W R12, R12, #32  (R12 = 32-n)
                let hw1: u16 = (0xF1C0 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSL.W R12, rn_hi, R12  (overflow = hi << (32-n); n=0 gives
                // a register shift by 32 which yields 0 — exact)
                let hw1: u16 = (0xFA00 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (r12 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ORR.W rd_lo, rd_lo, R12  (lo |= overflow from hi)
                let hw1: u16 = (0xEA40 | rd_lo_bits) as u16;
                let hw2: u16 = ((rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // AND.W R12, rm_lo, #63  (n once more for the high half)
                let hw1: u16 = (0xF000 | rm_lo_bits) as u16;
                let hw2: u16 = ((r12 << 8) | 0x3F) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ASR.W rd_hi, rn_hi, R12  (hi >> n, arithmetic/sign-extending)
                let hw1: u16 = (0xFA40 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_hi_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // B .done (+3 halfwords, large shift is 8 bytes)
                let b_done: u16 = 0xE003;
                bytes.extend_from_slice(&b_done.to_le_bytes());

                // --- Large shift (n >= 32) --- (R12 still holds n-32)
                // ASR.W rd_lo, rn_hi, R12  (lo = hi >>> (n-32))
                let hw1: u16 = (0xFA40 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF000 | (rd_lo_bits << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ASR.W rd_hi, rn_hi, #31  (hi = sign extension, all 0s or all 1s)
                // Thumb-2 ASR immediate: hw1=0xEA4F, hw2=imm3:Rd:imm2:10:Rm
                // imm5=31=11111 → imm3=111, imm2=11
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x7000 | (rd_hi_bits << 8) | 0x00E0 | rn_hi_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                Ok(bytes) // Total: 48 bytes
            }

            // I64Rotl: 64-bit rotate left (#610 rewrite).
            // For n < 32: new_hi = (hi << n) | (lo >> (32-n)), new_lo = (lo << n) | (hi >> (32-n))
            // For n >= 32: same formula with lo/hi swapped, shift by m = n-32.
            //
            // Fixed-reg core: value in R0:R1, amount in R2, scratch R3 + R12
            // (all four saved/marshaled by the #610 fixed-ABI wrapper; the
            // pre-#610 expansion wrote through the selector's registers with
            // colliding R3/R4 scratch and restored the saved R4 OVER the
            // result). Relies on ARM register-shift semantics: amounts >= 32
            // yield 0 for LSL/LSR, which makes n = 0 and n = 32 exact.
            ArmOp::I64Rotl {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                shift,
            } => {
                let mut bytes = Vec::new();
                emit_i64_fixed_abi_entry(&mut bytes, &[rnlo, rnhi, shift]);

                let core: [u16; 35] = [
                    0xF002, 0x023F, // AND.W  R2, R2, #63   (mask amount mod 64)
                    0xF1B2, 0x0320, // SUBS.W R3, R2, #32   (R3 = n-32, sets N)
                    0xD50E, //         BPL    .large        (n >= 32)
                    // --- small rotation (n < 32) ---
                    0xF1C2, 0x0320, // RSB.W  R3, R2, #32   (R3 = 32-n)
                    0xFA20, 0xFC03, // LSR.W  R12, R0, R3   (lo >> (32-n))
                    0xFA21, 0xF303, // LSR.W  R3, R1, R3    (hi >> (32-n))
                    0xFA01, 0xF102, // LSL.W  R1, R1, R2    (hi << n)
                    0xEA41, 0x010C, // ORR.W  R1, R1, R12   (new_hi)
                    0xFA00, 0xF002, // LSL.W  R0, R0, R2    (lo << n)
                    0xEA40, 0x0003, // ORR.W  R0, R0, R3    (new_lo)
                    0xE00E, //         B      .done
                    // --- large rotation (n >= 32), R3 = m = n-32 ---
                    0xF1C3, 0x0220, // RSB.W  R2, R3, #32   (R2 = 32-m = 64-n)
                    0xFA21, 0xFC02, // LSR.W  R12, R1, R2   (hi >> (64-n))
                    0xFA20, 0xF202, // LSR.W  R2, R0, R2    (lo >> (64-n))
                    0xFA00, 0xF003, // LSL.W  R0, R0, R3    (lo << m)
                    0xFA01, 0xF103, // LSL.W  R1, R1, R3    (hi << m)
                    0xEA40, 0x0C0C, // ORR.W  R12, R0, R12  (new_hi = (lo<<m)|(hi>>(64-n)))
                    0xEA41, 0x0002, // ORR.W  R0, R1, R2    (new_lo = (hi<<m)|(lo>>(64-n)))
                    0x4661, //         MOV    R1, R12       (new_hi into place)
                            // .done: result in R0:R1
                ];
                for hw in core {
                    bytes.extend_from_slice(&hw.to_le_bytes());
                }

                emit_i64_fixed_abi_exit(&mut bytes, rdlo, rdhi)?;
                Ok(bytes) // Total: 102 bytes
            }

            // I64Rotr: 64-bit rotate right (#610 rewrite).
            // For n < 32: new_lo = (lo >> n) | (hi << (32-n)), new_hi = (hi >> n) | (lo << (32-n))
            // For n >= 32: same formula with lo/hi swapped, shift by m = n-32.
            //
            // Same fixed-reg core contract as I64Rotl: value in R0:R1, amount
            // in R2, scratch R3 + R12, all covered by the fixed-ABI wrapper.
            ArmOp::I64Rotr {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                shift,
            } => {
                let mut bytes = Vec::new();
                emit_i64_fixed_abi_entry(&mut bytes, &[rnlo, rnhi, shift]);

                let core: [u16; 35] = [
                    0xF002, 0x023F, // AND.W  R2, R2, #63   (mask amount mod 64)
                    0xF1B2, 0x0320, // SUBS.W R3, R2, #32   (R3 = n-32, sets N)
                    0xD50E, //         BPL    .large        (n >= 32)
                    // --- small rotation (n < 32) ---
                    0xF1C2, 0x0320, // RSB.W  R3, R2, #32   (R3 = 32-n)
                    0xFA01, 0xFC03, // LSL.W  R12, R1, R3   (hi << (32-n))
                    0xFA00, 0xF303, // LSL.W  R3, R0, R3    (lo << (32-n))
                    0xFA20, 0xF002, // LSR.W  R0, R0, R2    (lo >> n)
                    0xEA40, 0x000C, // ORR.W  R0, R0, R12   (new_lo)
                    0xFA21, 0xF102, // LSR.W  R1, R1, R2    (hi >> n)
                    0xEA41, 0x0103, // ORR.W  R1, R1, R3    (new_hi)
                    0xE00E, //         B      .done
                    // --- large rotation (n >= 32), R3 = m = n-32 ---
                    0xF1C3, 0x0220, // RSB.W  R2, R3, #32   (R2 = 32-m = 64-n)
                    0xFA00, 0xFC02, // LSL.W  R12, R0, R2   (lo << (64-n))
                    0xFA01, 0xF202, // LSL.W  R2, R1, R2    (hi << (64-n))
                    0xFA21, 0xF103, // LSR.W  R1, R1, R3    (hi >> m)
                    0xEA41, 0x0C0C, // ORR.W  R12, R1, R12  (new_lo = (hi>>m)|(lo<<(64-n)))
                    0xFA20, 0xF103, // LSR.W  R1, R0, R3    (lo >> m)
                    0xEA41, 0x0102, // ORR.W  R1, R1, R2    (new_hi = (lo>>m)|(hi<<(64-n)))
                    0x4660, //         MOV    R0, R12       (new_lo into place)
                            // .done: result in R0:R1
                ];
                for hw in core {
                    bytes.extend_from_slice(&hw.to_le_bytes());
                }

                emit_i64_fixed_abi_exit(&mut bytes, rdlo, rdhi)?;
                Ok(bytes) // Total: 102 bytes
            }

            // I64Clz: Count leading zeros in 64-bit value
            // If hi != 0: result = CLZ(hi)
            // If hi == 0: result = 32 + CLZ(lo)
            //
            // Layout (using CMP+BNE approach for consistency):
            // 0: CMP.W rnhi, #0 (4 bytes)
            // 4: BEQ .hi_zero (2 bytes) - branch forward to offset 14
            // 6: CLZ.W rd, rnhi (4 bytes)
            // 10: B .done (2 bytes) - branch forward to offset 22
            // 12: NOP (2 bytes) - padding for alignment
            // 14: .hi_zero: CLZ.W rd, rnlo (4 bytes)
            // 18: ADD.W rd, rd, #32 (4 bytes)
            // 22: .done
            ArmOp::I64Clz { rd, rnlo, rnhi } => {
                let rd_bits = reg_to_bits(rd);
                let rn_lo_bits = reg_to_bits(rnlo);
                let rn_hi_bits = reg_to_bits(rnhi);
                let mut bytes = Vec::new();

                // CMP.W rnhi, #0 (4 bytes at offset 0)
                let hw1: u16 = (0xF1B0 | rn_hi_bits) as u16;
                let hw2: u16 = 0x0F00;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // BEQ .hi_zero (2 bytes at offset 4)
                // PC = 4 + 4 = 8, target = 14, offset = 6, imm8 = 3
                let beq: u16 = 0xD003;
                bytes.extend_from_slice(&beq.to_le_bytes());

                // CLZ.W rd, rnhi (4 bytes at offset 6)
                // CLZ T1: hw1 = 0xFAB<Rm>, hw2 = 0xF<Rd>8<Rm>
                let hw1: u16 = (0xFAB0 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF080 | (rd_bits << 8) | rn_hi_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // B .done (2 bytes at offset 10)
                // PC = 10 + 4 = 14, target = 22, offset = 8, imm11 = 4
                let b_done: u16 = 0xE004;
                bytes.extend_from_slice(&b_done.to_le_bytes());

                // NOP (2 bytes at offset 12) - padding
                bytes.extend_from_slice(&0xBF00u16.to_le_bytes());

                // .hi_zero: (offset 14)
                // CLZ.W rd, rnlo (4 bytes)
                // CLZ T1: hw1 = 0xFAB<Rm>, hw2 = 0xF<Rd>8<Rm>
                let hw1: u16 = (0xFAB0 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF080 | (rd_bits << 8) | rn_lo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ADD.W rd, rd, #32 (4 bytes at offset 18)
                let hw1: u16 = (0xF100 | rd_bits) as u16;
                let hw2: u16 = ((rd_bits << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // .done: (offset 22 — the end of the expansion)
                //
                // #1048: the former trailing hi-word clear (`MOV rnhi, #0`)
                // is GONE. It was aimed at the RESULT's high half but wrote
                // the OPERAND's home high register — a real executed
                // miscompile on the direct selector, which allocates a fresh
                // destination pair and zeroes its own dst_hi, leaving the
                // operand's hi limb destroyed for any later re-read. The
                // Rocq/SMT models of I64ClzPseudo always said "writes rd
                // ONLY"; the callers that relied on the implicit clear
                // (select_default, optimizer_bridge) now emit their own
                // explicit hi-zero op. `B .done` above targets offset 22 =
                // past-the-end, `BEQ` targets offset 14 — no displacement
                // moves.

                Ok(bytes) // 22 bytes, register-independent
            }

            // I64Ctz: Count trailing zeros in 64-bit value
            // If lo != 0: result = CTZ(lo) = CLZ(RBIT(lo))
            // If lo == 0: result = 32 + CTZ(hi) = 32 + CLZ(RBIT(hi))
            //
            // Layout:
            // 0: CMP.W rnlo, #0 (4 bytes)
            // 4: BEQ .lo_zero (2 bytes) - branch to offset 18
            // 6: RBIT.W rd, rnlo (4 bytes)
            // 10: CLZ.W rd, rd (4 bytes)
            // 14: B .done (2 bytes) - branch to offset 30
            // 16: NOP (2 bytes) - padding
            // 18: .lo_zero: RBIT.W rd, rnhi (4 bytes)
            // 22: CLZ.W rd, rd (4 bytes)
            // 26: ADD.W rd, rd, #32 (4 bytes)
            // 30: .done
            ArmOp::I64Ctz { rd, rnlo, rnhi } => {
                let rd_bits = reg_to_bits(rd);
                let rn_lo_bits = reg_to_bits(rnlo);
                let rn_hi_bits = reg_to_bits(rnhi);
                let mut bytes = Vec::new();

                // CMP.W rnlo, #0 (4 bytes at offset 0)
                let hw1: u16 = (0xF1B0 | rn_lo_bits) as u16;
                let hw2: u16 = 0x0F00;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // BEQ .lo_zero (2 bytes at offset 4)
                // PC = 4 + 4 = 8, target = 18, offset = 10, imm8 = 5
                let beq: u16 = 0xD005;
                bytes.extend_from_slice(&beq.to_le_bytes());

                // RBIT.W rd, rnlo (4 bytes at offset 6)
                // RBIT T1: hw1 = 0xFA9<Rm>, hw2 = 0xF<Rd>A<Rm>
                let hw1: u16 = (0xFA90 | rn_lo_bits) as u16;
                let hw2: u16 = (0xF0A0 | (rd_bits << 8) | rn_lo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // CLZ.W rd, rd (4 bytes at offset 10)
                // CLZ T1: hw1 = 0xFAB<Rm>, hw2 = 0xF<Rd>8<Rm>
                let hw1: u16 = (0xFAB0 | rd_bits) as u16;
                let hw2: u16 = (0xF080 | (rd_bits << 8) | rd_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // B .done (2 bytes at offset 14)
                // PC = 14 + 4 = 18, target = 30, offset = 12, imm11 = 6
                let b_done: u16 = 0xE006;
                bytes.extend_from_slice(&b_done.to_le_bytes());

                // NOP (2 bytes at offset 16) - padding
                bytes.extend_from_slice(&0xBF00u16.to_le_bytes());

                // .lo_zero: (offset 18)
                // RBIT.W rd, rnhi (4 bytes)
                // RBIT T1: hw1 = 0xFA9<Rm>, hw2 = 0xF<Rd>A<Rm>
                let hw1: u16 = (0xFA90 | rn_hi_bits) as u16;
                let hw2: u16 = (0xF0A0 | (rd_bits << 8) | rn_hi_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // CLZ.W rd, rd (4 bytes at offset 22)
                // CLZ T1: hw1 = 0xFAB<Rm>, hw2 = 0xF<Rd>8<Rm>
                let hw1: u16 = (0xFAB0 | rd_bits) as u16;
                let hw2: u16 = (0xF080 | (rd_bits << 8) | rd_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ADD.W rd, rd, #32 (4 bytes at offset 26)
                let hw1: u16 = (0xF100 | rd_bits) as u16;
                let hw2: u16 = ((rd_bits << 8) | 0x20) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // .done: (offset 30 — the end of the expansion)
                // #1048: the former trailing `MOV rnhi, #0` is GONE — it
                // wrote the OPERAND's home high register (see the I64Clz
                // comment above). `B .done` targets offset 30 = past-the-end,
                // `BEQ` targets offset 18 — no displacement moves.

                Ok(bytes) // 30 bytes, register-independent
            }

            // I64Popcnt: Population count of 64-bit value
            // result = POPCNT(lo) + POPCNT(hi)
            // Using SIMD-style parallel bit counting algorithm
            ArmOp::I64Popcnt { rd, rnlo, rnhi } => {
                let rd_bits = reg_to_bits(rd);
                let rn_lo_bits = reg_to_bits(rnlo);
                let rn_hi_bits = reg_to_bits(rnhi);
                let r12: u32 = 12; // IP scratch
                let r3: u32 = 3; // Scratch for hi popcnt result
                let mut bytes = Vec::new();

                // PUSH {R3, R4, R5} - save scratch registers
                bytes.extend_from_slice(&0xB438u16.to_le_bytes());

                // Strategy: compute popcnt(lo) -> R4, popcnt(hi) -> R5, add them -> rd
                // Using lookup table approach for each byte would be too large
                // Using shift-and-add approach instead

                // For simplicity and correctness, use the efficient parallel algorithm
                // but implement it as a series of inline operations

                // Marshal the operand pair into the fixed scratch regs, routing
                // rnlo through R12 (#632 audit): writing R4 first corrupted the
                // rnhi read for a pair living at (R3,R4) — every source is read
                // before any scratch register it could occupy is written.
                // MOV R12, rnlo
                let mov: u16 = (0x4600 | (1 << 7) | (rn_lo_bits << 3) | 4) as u16;
                bytes.extend_from_slice(&mov.to_le_bytes());
                // MOV R5, rnhi (R4 untouched so far; rnhi == R5 is a no-op)
                let mov: u16 = (0x4600 | (rn_hi_bits << 3) | 5) as u16;
                bytes.extend_from_slice(&mov.to_le_bytes());
                // MOV R4, R12
                bytes.extend_from_slice(&0x4664u16.to_le_bytes());

                // --- POPCNT for R4 (lo word) ---
                // Step 1: x = x - ((x >> 1) & 0x55555555)
                // LSR.W R12, R4, #1
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = ((r12 << 8) | 0x50 | 4) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Load 0x55555555 into R3 using MOVW/MOVT
                // MOVW R3, #0x5555
                bytes.extend_from_slice(&0xF245u16.to_le_bytes());
                bytes.extend_from_slice(&0x5355u16.to_le_bytes());
                // MOVT R3, #0x5555
                bytes.extend_from_slice(&0xF2C5u16.to_le_bytes());
                bytes.extend_from_slice(&0x5355u16.to_le_bytes());

                // AND.W R12, R12, R3
                let hw1: u16 = (0xEA00 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // SUB.W R4, R4, R12
                let hw1: u16 = (0xEBA0 | 4) as u16;
                let hw2: u16 = ((4 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Step 2: x = (x & 0x33333333) + ((x >> 2) & 0x33333333)
                // Load 0x33333333 into R3
                // MOVW R3, #0x3333
                bytes.extend_from_slice(&0xF243u16.to_le_bytes());
                bytes.extend_from_slice(&0x3333u16.to_le_bytes());
                // MOVT R3, #0x3333
                bytes.extend_from_slice(&0xF2C3u16.to_le_bytes());
                bytes.extend_from_slice(&0x3333u16.to_le_bytes());

                // AND.W R12, R4, R3
                let hw1: u16 = (0xEA00 | 4) as u16;
                let hw2: u16 = ((r12 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W R4, R4, #2
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = ((4 << 8) | 0x90 | 4) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // AND.W R4, R4, R3
                let hw1: u16 = (0xEA00 | 4) as u16;
                let hw2: u16 = ((4 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ADD.W R4, R4, R12
                let hw1: u16 = (0xEB00 | 4) as u16;
                let hw2: u16 = ((4 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Step 3: x = (x + (x >> 4)) & 0x0F0F0F0F
                // LSR.W R12, R4, #4
                // hw2 = (imm3 << 12) | (Rd << 8) | (imm2 << 6) | (type << 4) | Rm
                // imm5=4=00100 → imm3=1, imm2=0, type=01(LSR)
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x1000 | (r12 << 8) | 0x10 | 4) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ADD.W R4, R4, R12
                let hw1: u16 = (0xEB00 | 4) as u16;
                let hw2: u16 = ((4 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Load 0x0F0F0F0F into R3
                // MOVW R3, #0x0F0F (imm4=0, i=1, imm3=7, imm8=0x0F)
                // hw1 = 11110 1 10 0100 0000 = 0xF640
                // hw2 = 0 111 0011 00001111 = 0x730F
                bytes.extend_from_slice(&0xF640u16.to_le_bytes());
                bytes.extend_from_slice(&0x730Fu16.to_le_bytes());
                // MOVT R3, #0x0F0F
                bytes.extend_from_slice(&0xF6C0u16.to_le_bytes());
                bytes.extend_from_slice(&0x730Fu16.to_le_bytes());

                // AND.W R4, R4, R3
                let hw1: u16 = (0xEA00 | 4) as u16;
                let hw2: u16 = ((4 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Step 4: x = x * 0x01010101 >> 24
                // Load 0x01010101 into R3
                // MOVW R3, #0x0101
                bytes.extend_from_slice(&0xF240u16.to_le_bytes());
                bytes.extend_from_slice(&0x1301u16.to_le_bytes());
                // MOVT R3, #0x0101
                bytes.extend_from_slice(&0xF2C0u16.to_le_bytes());
                bytes.extend_from_slice(&0x1301u16.to_le_bytes());

                // MUL R4, R4, R3
                // MUL T2: hw1 = 0xFB00|Rn, hw2 = 0xF000|(Rd<<8)|Rm
                let hw1: u16 = (0xFB00 | 4) as u16;
                let hw2: u16 = (0xF000 | (4 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W R4, R4, #24
                // imm5=24=11000 → imm3=6, imm2=0, type=01(LSR)
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x6000 | (4 << 8) | 0x10 | 4) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // --- POPCNT for R5 (hi word) - same algorithm ---
                // Step 1
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = ((r12 << 8) | 0x50 | 5) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Load 0x55555555 into R3
                bytes.extend_from_slice(&0xF245u16.to_le_bytes());
                bytes.extend_from_slice(&0x5355u16.to_le_bytes());
                bytes.extend_from_slice(&0xF2C5u16.to_le_bytes());
                bytes.extend_from_slice(&0x5355u16.to_le_bytes());

                let hw1: u16 = (0xEA00 | r12) as u16;
                let hw2: u16 = ((r12 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                let hw1: u16 = (0xEBA0 | 5) as u16;
                let hw2: u16 = ((5 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Step 2
                bytes.extend_from_slice(&0xF243u16.to_le_bytes());
                bytes.extend_from_slice(&0x3333u16.to_le_bytes());
                bytes.extend_from_slice(&0xF2C3u16.to_le_bytes());
                bytes.extend_from_slice(&0x3333u16.to_le_bytes());

                let hw1: u16 = (0xEA00 | 5) as u16;
                let hw2: u16 = ((r12 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                let hw1: u16 = 0xEA4F;
                let hw2: u16 = ((5 << 8) | 0x90 | 5) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                let hw1: u16 = (0xEA00 | 5) as u16;
                let hw2: u16 = ((5 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                let hw1: u16 = (0xEB00 | 5) as u16;
                let hw2: u16 = ((5 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Step 3: LSR.W R12, R5, #4
                // imm5=4=00100 → imm3=1, imm2=0, type=01(LSR)
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x1000 | (r12 << 8) | 0x10 | 5) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                let hw1: u16 = (0xEB00 | 5) as u16;
                let hw2: u16 = ((5 << 8) | r12) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Load 0x0F0F0F0F into R3 (for hi-word)
                bytes.extend_from_slice(&0xF640u16.to_le_bytes());
                bytes.extend_from_slice(&0x730Fu16.to_le_bytes());
                bytes.extend_from_slice(&0xF6C0u16.to_le_bytes());
                bytes.extend_from_slice(&0x730Fu16.to_le_bytes());

                let hw1: u16 = (0xEA00 | 5) as u16;
                let hw2: u16 = ((5 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // Step 4
                bytes.extend_from_slice(&0xF240u16.to_le_bytes());
                bytes.extend_from_slice(&0x1301u16.to_le_bytes());
                bytes.extend_from_slice(&0xF2C0u16.to_le_bytes());
                bytes.extend_from_slice(&0x1301u16.to_le_bytes());

                // MUL R5, R5, R3
                // MUL T2: hw1 = 0xFB00|Rn, hw2 = 0xF000|(Rd<<8)|Rm
                let hw1: u16 = (0xFB00 | 5) as u16;
                let hw2: u16 = (0xF000 | (5 << 8) | r3) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // LSR.W R5, R5, #24
                // imm5=24=11000 → imm3=6, imm2=0, type=01(LSR)
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x6000 | (5 << 8) | 0x10 | 5) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // #632: the count must be carried ACROSS the scratch restore
                // in a register the POP cannot touch. rd is allocator-assigned
                // (any of R0-R8) and can land inside the {R3,R4,R5} restore set
                // — the old `ADDS rd, R4, R5; POP {R3,R4,R5}` destroyed the
                // result one instruction after computing it (0 for every input
                // under qemu). R12 is encoder scratch: never allocatable (#212)
                // and never in a restore set, so no choice of rd can collide.
                // ADD.W R12, R4, R5
                bytes.extend_from_slice(&0xEB04u16.to_le_bytes());
                bytes.extend_from_slice(&0x0C05u16.to_le_bytes());

                // POP {R3, R4, R5}
                bytes.extend_from_slice(&0xBC38u16.to_le_bytes());

                // MOV rd, R12 — after the restore. The 4-bit Rd (D:rd) form is
                // also total over rd = R8, where the old ADDS T1 3-bit field
                // silently corrupted the encoding (#178/#180 class).
                let mov: u16 =
                    (0x4600 | (((rd_bits >> 3) & 1) << 7) | (12 << 3) | (rd_bits & 7)) as u16;
                bytes.extend_from_slice(&mov.to_le_bytes());

                // #1048: the former trailing `MOV.W rnhi, #0` hi-word clear
                // is GONE — it wrote the OPERAND's home high register (see
                // the I64Clz comment). Callers that relied on the implicit
                // clear emit their own explicit hi-zero op.

                Ok(bytes)
            }

            // I64Extend8S: Sign-extend low 8 bits to 64 bits
            // Result: rdlo = sign_extend_8(rnlo), rdhi = rdlo >> 31
            ArmOp::I64Extend8S { rdlo, rdhi, rnlo } => {
                let rdlo_bits = reg_to_bits(rdlo);
                let rdhi_bits = reg_to_bits(rdhi);
                let rnlo_bits = reg_to_bits(rnlo);
                let mut bytes = Vec::new();

                // SXTB.W rdlo, rnlo (sign-extend byte to 32-bit)
                // SXTB T2: hw1 = 0xFA4F, hw2 = 0xF0<Rd><Rm>
                let hw1: u16 = 0xFA4F_u16;
                let hw2: u16 = (0xF080 | (rdlo_bits << 8) | rnlo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ASR.W rdhi, rdlo, #31 (sign-extend to high word)
                // ASR (immediate): hw1 = 0xEA4F, hw2 = imm3:Rd:imm2:type:Rm
                // For imm5=31: imm3=111, imm2=11, type=10 (ASR)
                // hw2 = (7 << 12) | (rdhi << 8) | (3 << 6) | (2 << 4) | rdlo
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x70E0 | (rdhi_bits << 8) | rdlo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                Ok(bytes)
            }

            // I64Extend16S: Sign-extend low 16 bits to 64 bits
            // Result: rdlo = sign_extend_16(rnlo), rdhi = rdlo >> 31
            ArmOp::I64Extend16S { rdlo, rdhi, rnlo } => {
                let rdlo_bits = reg_to_bits(rdlo);
                let rdhi_bits = reg_to_bits(rdhi);
                let rnlo_bits = reg_to_bits(rnlo);
                let mut bytes = Vec::new();

                // SXTH.W rdlo, rnlo (sign-extend halfword to 32-bit)
                // SXTH T2: hw1 = 0xFA0F, hw2 = 0xF0<Rd><Rm>
                let hw1: u16 = 0xFA0F_u16;
                let hw2: u16 = (0xF080 | (rdlo_bits << 8) | rnlo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                // ASR.W rdhi, rdlo, #31 (sign-extend to high word)
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x70E0 | (rdhi_bits << 8) | rdlo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                Ok(bytes)
            }

            // I64Extend32S: Sign-extend low 32 bits to 64 bits
            // Result: rdlo = rnlo, rdhi = rnlo >> 31
            ArmOp::I64Extend32S { rdlo, rdhi, rnlo } => {
                let rdlo_bits = reg_to_bits(rdlo);
                let rdhi_bits = reg_to_bits(rdhi);
                let rnlo_bits = reg_to_bits(rnlo);
                let mut bytes = Vec::new();

                // MOV rdlo, rnlo (if different)
                if rdlo_bits != rnlo_bits {
                    // MOV Rd, Rm (16-bit): 0100 0110 D Rm Rd[2:0]
                    let d_bit = ((rdlo_bits >> 3) & 1) as u16;
                    let mov: u16 = 0x4600
                        | (d_bit << 7)
                        | ((rnlo_bits as u16) << 3)
                        | ((rdlo_bits & 0x7) as u16);
                    bytes.extend_from_slice(&mov.to_le_bytes());
                }

                // ASR.W rdhi, rnlo, #31 (sign-extend to high word)
                let hw1: u16 = 0xEA4F;
                let hw2: u16 = (0x70E0 | (rdhi_bits << 8) | rnlo_bits) as u16;
                bytes.extend_from_slice(&hw1.to_le_bytes());
                bytes.extend_from_slice(&hw2.to_le_bytes());

                Ok(bytes)
            }

            // SelectMove: IT <cond>; MOV{cond} rd, rm
            // Conditional move: only execute MOV if condition is true
            ArmOp::SelectMove { rd, rm, cond } => {
                let rd_bits = reg_to_bits(rd) as u16;
                let rm_bits = reg_to_bits(rm) as u16;

                // Condition code encoding for IT block
                use synth_synthesis::Condition;
                let cond_bits: u16 = match cond {
                    Condition::EQ => 0x0, // Equal
                    Condition::NE => 0x1, // Not equal
                    Condition::HS => 0x2, // Higher or same (unsigned >=)
                    Condition::LO => 0x3, // Lower (unsigned <)
                    Condition::HI => 0x8, // Higher (unsigned >)
                    Condition::LS => 0x9, // Lower or same (unsigned <=)
                    Condition::GE => 0xA, // Greater or equal (signed)
                    Condition::LT => 0xB, // Less than (signed)
                    Condition::GT => 0xC, // Greater than (signed)
                    Condition::LE => 0xD, // Less or equal (signed)
                };

                // IT <cond>: single Then block (mask = 0x8 for T only)
                // IT instruction: 1011 1111 firstcond mask
                let it_instr: u16 = 0xBF00 | (cond_bits << 4) | 0x8;

                // MOV Rd, Rm (16-bit): 0100 0110 D Rm Rd[2:0]
                // This MOV will only execute if condition is true due to IT block
                let d_bit = (rd_bits >> 3) & 1;
                let mov_instr: u16 = 0x4600 | (d_bit << 7) | (rm_bits << 3) | (rd_bits & 0x7);

                // Emit: IT <cond>, MOV rd, rm
                let mut bytes = it_instr.to_le_bytes().to_vec();
                bytes.extend_from_slice(&mov_instr.to_le_bytes());
                Ok(bytes)
            }

            // Popcnt: Population count (count set bits)
            // ARM Cortex-M has no native POPCNT, so we implement the bit manipulation algorithm:
            // x = x - ((x >> 1) & 0x55555555);
            // x = (x & 0x33333333) + ((x >> 2) & 0x33333333);
            // x = (x + (x >> 4)) & 0x0F0F0F0F;
            // x = x + (x >> 8);
            // x = x + (x >> 16);
            // return x & 0x3F;
            //
            // #1021: R12 (IP, never allocatable) is the ONLY scratch. The
            // previous expansion borrowed R11 as a second temp — but R11 is
            // the WASM linear-memory base, materialized at entry and read by
            // every later LDR/STR, and it is NOT in the pushed set, so the
            // clobber leaked to the CALLER too (a live memory-safety
            // miscompile: loads through `base = x >> 16`). The second temp is
            // eliminated the way the healthy i64.popcnt discipline implies —
            // never touch an unsaved register — but without its PUSH/POP
            // wrapper: the SWAR masks 0x55555555 / 0x33333333 / 0x0F0F0F0F
            // are all `0xXYXYXYXY` ThumbExpandImm modified immediates, so
            // each AND takes its mask from the instruction itself and R12
            // alone carries every intermediate. Straight-line, no branches,
            // no stack traffic — nothing to skip on a trap edge.
            ArmOp::Popcnt { rd, rm } => {
                let rd_bits = reg_to_bits(rd);
                // Defensive (#1021): rd = R11/R12/SP/PC would silently
                // corrupt the linear-memory base, the expansion's own
                // scratch, or the stack. The selector never assigns them
                // (pool R0-R8); refuse loudly if that ever changes.
                if rd_bits >= 11 {
                    return Err(synth_core::Error::synthesis(
                        "Popcnt destination must be R0-R10: R11 is the linear-memory \
                         base and R12 is the expansion's scratch (#1021)",
                    ));
                }
                let mut bytes = Vec::new();

                // First, move rm to rd if they're different
                if rd != rm {
                    let rm_bits = reg_to_bits(rm) as u16;
                    // MOV Rd, Rm (16-bit): 0100 0110 D Rm Rd[2:0]
                    let d_bit = ((rd_bits as u16) >> 3) & 1;
                    let mov_instr: u16 =
                        0x4600 | (d_bit << 7) | (rm_bits << 3) | ((rd_bits as u16) & 0x7);
                    bytes.extend_from_slice(&mov_instr.to_le_bytes());
                }

                // Step 1: x = x - ((x >> 1) & 0x55555555)
                // R12 = rd >> 1
                bytes.extend_from_slice(&self.encode_thumb32_lsr_raw(12, rd_bits, 1)?);
                // R12 = R12 & 0x55555555 (modified immediate, no constant reg)
                bytes.extend_from_slice(&self.encode_thumb32_and_imm_raw(12, 12, 0x5555_5555)?);
                // rd = rd - R12
                bytes.extend_from_slice(&self.encode_thumb32_sub_reg_raw(rd_bits, rd_bits, 12)?);

                // Step 2: x = (x & 0x33333333) + ((x >> 2) & 0x33333333)
                // R12 = rd & 0x33333333
                bytes.extend_from_slice(&self.encode_thumb32_and_imm_raw(
                    12,
                    rd_bits,
                    0x3333_3333,
                )?);
                // rd = rd >> 2
                bytes.extend_from_slice(&self.encode_thumb32_lsr_raw(rd_bits, rd_bits, 2)?);
                // rd = rd & 0x33333333
                bytes.extend_from_slice(&self.encode_thumb32_and_imm_raw(
                    rd_bits,
                    rd_bits,
                    0x3333_3333,
                )?);
                // rd = rd + R12
                bytes.extend_from_slice(&self.encode_thumb32_add_reg_raw(rd_bits, rd_bits, 12)?);

                // Step 3: x = (x + (x >> 4)) & 0x0F0F0F0F
                // R12 = rd >> 4
                bytes.extend_from_slice(&self.encode_thumb32_lsr_raw(12, rd_bits, 4)?);
                // rd = rd + R12
                bytes.extend_from_slice(&self.encode_thumb32_add_reg_raw(rd_bits, rd_bits, 12)?);
                // rd = rd & 0x0F0F0F0F
                bytes.extend_from_slice(&self.encode_thumb32_and_imm_raw(
                    rd_bits,
                    rd_bits,
                    0x0F0F_0F0F,
                )?);

                // Step 4: x = x + (x >> 8)
                bytes.extend_from_slice(&self.encode_thumb32_lsr_raw(12, rd_bits, 8)?);
                bytes.extend_from_slice(&self.encode_thumb32_add_reg_raw(rd_bits, rd_bits, 12)?);

                // Step 5: x = x + (x >> 16)
                bytes.extend_from_slice(&self.encode_thumb32_lsr_raw(12, rd_bits, 16)?);
                bytes.extend_from_slice(&self.encode_thumb32_add_reg_raw(rd_bits, rd_bits, 12)?);

                // Step 6: return x & 0x3F
                bytes.extend_from_slice(&self.encode_thumb32_and_imm_raw(rd_bits, rd_bits, 0x3F)?);

                Ok(bytes)
            }

            // I64DivU: 64-bit unsigned division using binary long division
            // Core: R0:R1 = dividend, R2:R3 = divisor -> R0:R1 = quotient
            // Uses: R4-R7, R12 as loop counter (avoid R8 for Renode compatibility)
            //
            // #610: the fixed-ABI wrapper marshals the selector-assigned
            // operand registers into the core's fixed regs and lands the
            // result in rd — pre-#610 this arm IGNORED its register fields,
            // so the selector read its rd pair (e.g. R4:R5) after the core's
            // own POP restored the stale caller values over it: 0 for every
            // input. A zero divisor now traps (UDF #0), per WASM semantics.
            ArmOp::I64DivU {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
            } => {
                let mut bytes = Vec::new();
                emit_i64_fixed_abi_entry(&mut bytes, &[rnlo, rnhi, rmlo, rmhi]);
                // #494 phase 2b: elided only under a certificate-discharged
                // UNSAT(P ∧ divisor == 0) obligation (fact-spec pass).
                if !elide_zero_guard {
                    emit_i64_divisor_zero_trap(&mut bytes);
                }
                // Both high words zero -> one UDIV (see the helper).
                let fast_skip = emit_i64_udiv_fast_path(&mut bytes, false);

                // PUSH {R4-R7} - save scratch registers (NO LR — this is inline code)
                // 16-bit PUSH: 1011 010 M rrrrrrrr where M=0 (no LR), r=R4-R7 = 0xF0
                // Encoding: 1011 0100 1111 0000 = 0xB4F0
                bytes.extend_from_slice(&0xB4F0u16.to_le_bytes());

                // Initialize quotient (R4:R5) = 0
                bytes.extend_from_slice(&0x2400u16.to_le_bytes()); // MOV R4, #0
                bytes.extend_from_slice(&0x2500u16.to_le_bytes()); // MOV R5, #0

                // Initialize remainder (R6:R7) = 0
                bytes.extend_from_slice(&0x2600u16.to_le_bytes()); // MOV R6, #0
                bytes.extend_from_slice(&0x2700u16.to_le_bytes()); // MOV R7, #0

                // Initialize loop counter R12 = 64 (use R12 scratch instead of R8)
                // MOV.W R12, #64: F04F 0C40
                bytes.extend_from_slice(&0xF04Fu16.to_le_bytes());
                bytes.extend_from_slice(&0x0C40u16.to_le_bytes());

                // Loop start
                let loop_start = bytes.len();

                // === Loop body: process one bit ===

                // 1. Shift quotient R4:R5 left by 1
                // LSLS R5, R5, #1 (16-bit: 0000 0010 1010 1101 = 0x006D -> actually 0x002D for LSL R5,R5,#1)
                // LSL Rd, Rm, #imm5: 000 00 imm5 Rm Rd = 000 00 00001 101 101 = 0x006D
                bytes.extend_from_slice(&0x006Du16.to_le_bytes()); // LSLS R5, R5, #1
                // Get carry from R4 into R5: ORR R5, R5, R4 LSR #31
                // Thumb-2 ORR with shifted register: EA45 75D4 = ORR.W R5, R5, R4, LSR #31
                // 11101010 010 S Rn | 0 imm3 Rd imm2 type Rm
                // type=01 (LSR), imm5=31 (imm3=111, imm2=11)
                bytes.extend_from_slice(&0xEA45u16.to_le_bytes());
                bytes.extend_from_slice(&0x75D4u16.to_le_bytes()); // ORR.W R5, R5, R4, LSR #31
                // LSLS R4, R4, #1: 000 00 00001 100 100 = 0x0064
                bytes.extend_from_slice(&0x0064u16.to_le_bytes()); // LSLS R4, R4, #1

                // 2. Shift remainder R6:R7 left by 1, OR in MSB of dividend R1
                // LSLS R7, R7, #1
                bytes.extend_from_slice(&0x007Fu16.to_le_bytes()); // LSLS R7, R7, #1
                // ORR.W R7, R7, R6, LSR #31
                bytes.extend_from_slice(&0xEA47u16.to_le_bytes());
                bytes.extend_from_slice(&0x77D6u16.to_le_bytes());
                // LSLS R6, R6, #1
                bytes.extend_from_slice(&0x0076u16.to_le_bytes()); // LSLS R6, R6, #1
                // ORR.W R6, R6, R1, LSR #31 (bring in MSB of dividend high)
                bytes.extend_from_slice(&0xEA46u16.to_le_bytes());
                bytes.extend_from_slice(&0x76D1u16.to_le_bytes());

                // 3. Shift dividend R0:R1 left by 1
                // LSLS R1, R1, #1
                bytes.extend_from_slice(&0x0049u16.to_le_bytes()); // LSLS R1, R1, #1
                // ORR.W R1, R1, R0, LSR #31
                bytes.extend_from_slice(&0xEA41u16.to_le_bytes());
                bytes.extend_from_slice(&0x71D0u16.to_le_bytes());
                // LSLS R0, R0, #1
                bytes.extend_from_slice(&0x0040u16.to_le_bytes()); // LSLS R0, R0, #1

                // 4. Compare remainder >= divisor (64-bit unsigned comparison)
                // Compare high words first: CMP R7, R3
                // CMP Rn, Rm encoding: 0x4280 | (Rm << 3) | Rn
                bytes.extend_from_slice(&0x429Fu16.to_le_bytes()); // CMP R7, R3 (16-bit)
                // BHI means R7 > R3 (unsigned) - definitely subtract
                // BLO means R7 < R3 - definitely don't subtract
                // BEQ means need to check low words

                // If high > divisor high: branch to subtract (forward +offset)
                // BHI.N +6 (skip CMP, skip BLO, do subtract)
                // BHI: 1101 1000 offset8 where cond=1000 (HI)
                bytes.extend_from_slice(&0xD802u16.to_le_bytes()); // BHI +4 (to subtract block)

                // If high < divisor high: branch past subtract
                // BLO.N +10 (skip to decrement)
                bytes.extend_from_slice(&0xD306u16.to_le_bytes()); // BLO/BCC +12 (past subtract)

                // High words equal, compare low: CMP R6, R2
                bytes.extend_from_slice(&0x4296u16.to_le_bytes()); // CMP R6, R2 (16-bit)
                // BLO/BCC past subtract (skip SUBS+SBC.W+ORR.W = 10 bytes = 4 halfwords from PC+4)
                bytes.extend_from_slice(&0xD304u16.to_le_bytes()); // BCC +4 halfwords (past subtract)

                // === Subtract block: remainder -= divisor, quotient |= 1 ===
                // SUBS R6, R6, R2
                bytes.extend_from_slice(&0x1AB6u16.to_le_bytes()); // SUBS R6, R6, R2 (16-bit)
                // SBC R7, R7, R3 (with borrow)
                // Thumb-2 SBC.W: EB67 0703 = SBC.W R7, R7, R3
                bytes.extend_from_slice(&0xEB67u16.to_le_bytes());
                bytes.extend_from_slice(&0x0703u16.to_le_bytes());
                // ORR R4, R4, #1 (set bit 0 of quotient low)
                bytes.extend_from_slice(&0xF044u16.to_le_bytes()); // ORR.W R4, R4, #1
                bytes.extend_from_slice(&0x0401u16.to_le_bytes());

                // === Decrement counter and loop ===
                // SUBS.W R12, R12, #1 (decrement loop counter)
                // SUBS.W R12, R12, #1: F1BC 0C01
                bytes.extend_from_slice(&0xF1BCu16.to_le_bytes());
                bytes.extend_from_slice(&0x0C01u16.to_le_bytes());

                // BNE back to loop_start
                let branch_offset_bytes = bytes.len() - loop_start + 4; // +4 for pipeline
                let offset_halfwords = -((branch_offset_bytes / 2) as i16);
                let bne_encoding = 0xD100u16 | ((offset_halfwords as u16) & 0xFF);
                bytes.extend_from_slice(&bne_encoding.to_le_bytes());

                // === Loop done, move quotient to R0:R1 ===
                bytes.extend_from_slice(&0x4620u16.to_le_bytes()); // MOV R0, R4
                bytes.extend_from_slice(&0x4629u16.to_le_bytes()); // MOV R1, R5

                // POP {R4-R7} - restore scratch registers (NO PC — inline code continues)
                // 16-bit POP: 1011 110 P rrrrrrrr where P=0 (no PC), r=R4-R7 = 0xF0
                // Encoding: 1011 1100 1111 0000 = 0xBCF0
                bytes.extend_from_slice(&0xBCF0u16.to_le_bytes());

                patch_i64_udiv_fast_skip(&mut bytes, fast_skip)?;
                emit_i64_fixed_abi_exit(&mut bytes, rdlo, rdhi)?;
                Ok(bytes)
            }

            // I64DivS: 64-bit signed division
            // Converts to unsigned, divides, then applies sign
            // Core: R0:R1 = dividend (signed), R2:R3 = divisor (signed)
            //   ->  R0:R1 = quotient (signed)
            // #610: fixed-ABI wrapper + zero-divisor trap (see I64DivU).
            ArmOp::I64DivS {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
                elide_overflow_guard,
            } => {
                let mut bytes = Vec::new();
                emit_i64_fixed_abi_entry(&mut bytes, &[rnlo, rnhi, rmlo, rmhi]);
                // #494 phase 2b: two INDEPENDENT guards, two INDEPENDENT
                // obligations. The zero guard falls to UNSAT(P ∧ divisor == 0);
                // the #633 overflow guard falls ONLY to
                // UNSAT(P ∧ dividend == INT64_MIN ∧ divisor == -1) — a
                // divisor-nonzero fact alone must keep it.
                if !elide_zero_guard {
                    emit_i64_divisor_zero_trap(&mut bytes);
                }
                if !elide_overflow_guard {
                    // #633: INT64_MIN / -1 overflows — trap like the i32 path
                    // (rem_s stays guard-free: rem_s(INT64_MIN, -1) == 0).
                    emit_i64_divs_overflow_trap(&mut bytes);
                }

                // PUSH {R4-R11} - save scratch registers (NO LR — inline code)
                bytes.extend_from_slice(&0xE92Du16.to_le_bytes());
                bytes.extend_from_slice(&0x0FF0u16.to_le_bytes());

                // Save result sign in R9: R9 = R1 XOR R3 (sign bit = MSB)
                // EOR.W R9, R1, R3
                bytes.extend_from_slice(&0xEA81u16.to_le_bytes());
                bytes.extend_from_slice(&0x0903u16.to_le_bytes());

                // If dividend negative (R1 MSB set), negate it
                // TST R1, R1 (check sign)
                bytes.extend_from_slice(&0x4209u16.to_le_bytes()); // TST R1, R1
                // BPL skip_neg_dividend (+10 bytes = 5 halfwords)
                bytes.extend_from_slice(&0xD504u16.to_le_bytes()); // BPL +8

                // Negate R0:R1 (64-bit): RSBS R0, R0, #0; SBC R1, R1, R1 LSL #1
                // Actually: MVN R0, R0; MVN R1, R1; ADDS R0, R0, #1; ADC R1, R1, #0
                bytes.extend_from_slice(&0x43C0u16.to_le_bytes()); // MVNS R0, R0
                bytes.extend_from_slice(&0x43C9u16.to_le_bytes()); // MVNS R1, R1
                bytes.extend_from_slice(&0x1C40u16.to_le_bytes()); // ADDS R0, R0, #1
                bytes.extend_from_slice(&0xF141u16.to_le_bytes()); // ADC.W R1, R1, #0
                bytes.extend_from_slice(&0x0100u16.to_le_bytes());

                // If divisor negative (R3 MSB set), negate it
                bytes.extend_from_slice(&0x421Bu16.to_le_bytes()); // TST R3, R3
                bytes.extend_from_slice(&0xD504u16.to_le_bytes()); // BPL +8

                // Negate R2:R3
                bytes.extend_from_slice(&0x43D2u16.to_le_bytes()); // MVNS R2, R2
                bytes.extend_from_slice(&0x43DBu16.to_le_bytes()); // MVNS R3, R3
                bytes.extend_from_slice(&0x1C52u16.to_le_bytes()); // ADDS R2, R2, #1
                bytes.extend_from_slice(&0xF143u16.to_le_bytes()); // ADC.W R3, R3, #0
                bytes.extend_from_slice(&0x0300u16.to_le_bytes());

                // === Now do unsigned division (same as I64DivU) ===
                // Initialize quotient (R4:R5) = 0
                bytes.extend_from_slice(&0x2400u16.to_le_bytes());
                bytes.extend_from_slice(&0x2500u16.to_le_bytes());
                // Initialize remainder (R6:R7) = 0
                bytes.extend_from_slice(&0x2600u16.to_le_bytes());
                bytes.extend_from_slice(&0x2700u16.to_le_bytes());
                // Initialize loop counter R8 = 64
                bytes.extend_from_slice(&0xF04Fu16.to_le_bytes());
                bytes.extend_from_slice(&0x0840u16.to_le_bytes());

                let loop_start = bytes.len();

                // Shift quotient left
                bytes.extend_from_slice(&0x006Du16.to_le_bytes()); // LSLS R5, R5, #1
                bytes.extend_from_slice(&0xEA45u16.to_le_bytes()); // ORR.W R5, R5, R4, LSR #31
                bytes.extend_from_slice(&0x75D4u16.to_le_bytes());
                bytes.extend_from_slice(&0x0064u16.to_le_bytes()); // LSLS R4, R4, #1

                // Shift remainder left, OR in MSB of dividend
                bytes.extend_from_slice(&0x007Fu16.to_le_bytes()); // LSLS R7, R7, #1
                bytes.extend_from_slice(&0xEA47u16.to_le_bytes()); // ORR.W R7, R7, R6, LSR #31
                bytes.extend_from_slice(&0x77D6u16.to_le_bytes());
                bytes.extend_from_slice(&0x0076u16.to_le_bytes()); // LSLS R6, R6, #1
                bytes.extend_from_slice(&0xEA46u16.to_le_bytes()); // ORR.W R6, R6, R1, LSR #31
                bytes.extend_from_slice(&0x76D1u16.to_le_bytes());

                // Shift dividend left
                bytes.extend_from_slice(&0x0049u16.to_le_bytes()); // LSLS R1, R1, #1
                bytes.extend_from_slice(&0xEA41u16.to_le_bytes()); // ORR.W R1, R1, R0, LSR #31
                bytes.extend_from_slice(&0x71D0u16.to_le_bytes());
                bytes.extend_from_slice(&0x0040u16.to_le_bytes()); // LSLS R0, R0, #1

                // Compare and conditionally subtract
                bytes.extend_from_slice(&0x429Fu16.to_le_bytes()); // CMP R7, R3
                bytes.extend_from_slice(&0xD802u16.to_le_bytes()); // BHI +4
                bytes.extend_from_slice(&0xD306u16.to_le_bytes()); // BCC +12
                bytes.extend_from_slice(&0x4296u16.to_le_bytes()); // CMP R6, R2
                bytes.extend_from_slice(&0xD304u16.to_le_bytes()); // BCC +4 halfwords

                // Subtract and set quotient bit
                bytes.extend_from_slice(&0x1AB6u16.to_le_bytes()); // SUBS R6, R6, R2
                bytes.extend_from_slice(&0xEB67u16.to_le_bytes()); // SBC.W R7, R7, R3
                bytes.extend_from_slice(&0x0703u16.to_le_bytes());
                bytes.extend_from_slice(&0xF044u16.to_le_bytes()); // ORR.W R4, R4, #1
                bytes.extend_from_slice(&0x0401u16.to_le_bytes());

                // Decrement and loop
                bytes.extend_from_slice(&0xF1B8u16.to_le_bytes()); // SUB.W R8, R8, #1
                bytes.extend_from_slice(&0x0801u16.to_le_bytes());

                let branch_offset_bytes = bytes.len() - loop_start + 4;
                let offset_halfwords = -((branch_offset_bytes / 2) as i16);
                let bne_encoding = 0xD100u16 | ((offset_halfwords as u16) & 0xFF);
                bytes.extend_from_slice(&bne_encoding.to_le_bytes());

                // Move quotient to R0:R1
                bytes.extend_from_slice(&0x4620u16.to_le_bytes()); // MOV R0, R4
                bytes.extend_from_slice(&0x4629u16.to_le_bytes()); // MOV R1, R5

                // If result should be negative (R9 MSB set), negate R0:R1
                bytes.extend_from_slice(&0xF1B9u16.to_le_bytes()); // TST.W R9, R9 (check MSB)
                bytes.extend_from_slice(&0x0F00u16.to_le_bytes());
                bytes.extend_from_slice(&0xD504u16.to_le_bytes()); // BPL +8 (skip negation)

                // Negate result R0:R1
                bytes.extend_from_slice(&0x43C0u16.to_le_bytes()); // MVNS R0, R0
                bytes.extend_from_slice(&0x43C9u16.to_le_bytes()); // MVNS R1, R1
                bytes.extend_from_slice(&0x1C40u16.to_le_bytes()); // ADDS R0, R0, #1
                bytes.extend_from_slice(&0xF141u16.to_le_bytes()); // ADC.W R1, R1, #0
                bytes.extend_from_slice(&0x0100u16.to_le_bytes());

                // POP {R4-R11} - restore scratch registers (NO PC — inline code continues)
                bytes.extend_from_slice(&0xE8BDu16.to_le_bytes());
                bytes.extend_from_slice(&0x0FF0u16.to_le_bytes());

                emit_i64_fixed_abi_exit(&mut bytes, rdlo, rdhi)?;
                Ok(bytes)
            }

            // I64RemU: 64-bit unsigned remainder using binary long division
            // Same algorithm as I64DivU but returns remainder instead of quotient
            // Core: R0:R1 = dividend, R2:R3 = divisor -> R0:R1 = remainder
            // #610: fixed-ABI wrapper + zero-divisor trap (see I64DivU).
            ArmOp::I64RemU {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
            } => {
                let mut bytes = Vec::new();
                emit_i64_fixed_abi_entry(&mut bytes, &[rnlo, rnhi, rmlo, rmhi]);
                if !elide_zero_guard {
                    emit_i64_divisor_zero_trap(&mut bytes);
                }
                // Both high words zero -> UDIV + MLS (see the helper).
                let fast_skip = emit_i64_udiv_fast_path(&mut bytes, true);

                // PUSH {R4-R8} - save scratch registers (NO LR — inline code)
                bytes.extend_from_slice(&0xE92Du16.to_le_bytes());
                bytes.extend_from_slice(&0x01F0u16.to_le_bytes());

                // Initialize quotient (R4:R5) = 0 (computed but not returned)
                bytes.extend_from_slice(&0x2400u16.to_le_bytes());
                bytes.extend_from_slice(&0x2500u16.to_le_bytes());
                // Initialize remainder (R6:R7) = 0
                bytes.extend_from_slice(&0x2600u16.to_le_bytes());
                bytes.extend_from_slice(&0x2700u16.to_le_bytes());
                // Initialize loop counter R8 = 64
                bytes.extend_from_slice(&0xF04Fu16.to_le_bytes());
                bytes.extend_from_slice(&0x0840u16.to_le_bytes());

                let loop_start = bytes.len();

                // Shift quotient left (not needed for result, but keeps algorithm same)
                bytes.extend_from_slice(&0x006Du16.to_le_bytes()); // LSLS R5, R5, #1
                bytes.extend_from_slice(&0xEA45u16.to_le_bytes()); // ORR.W R5, R5, R4, LSR #31
                bytes.extend_from_slice(&0x75D4u16.to_le_bytes());
                bytes.extend_from_slice(&0x0064u16.to_le_bytes()); // LSLS R4, R4, #1

                // Shift remainder left, OR in MSB of dividend
                bytes.extend_from_slice(&0x007Fu16.to_le_bytes()); // LSLS R7, R7, #1
                bytes.extend_from_slice(&0xEA47u16.to_le_bytes()); // ORR.W R7, R7, R6, LSR #31
                bytes.extend_from_slice(&0x77D6u16.to_le_bytes());
                bytes.extend_from_slice(&0x0076u16.to_le_bytes()); // LSLS R6, R6, #1
                bytes.extend_from_slice(&0xEA46u16.to_le_bytes()); // ORR.W R6, R6, R1, LSR #31
                bytes.extend_from_slice(&0x76D1u16.to_le_bytes());

                // Shift dividend left
                bytes.extend_from_slice(&0x0049u16.to_le_bytes()); // LSLS R1, R1, #1
                bytes.extend_from_slice(&0xEA41u16.to_le_bytes()); // ORR.W R1, R1, R0, LSR #31
                bytes.extend_from_slice(&0x71D0u16.to_le_bytes());
                bytes.extend_from_slice(&0x0040u16.to_le_bytes()); // LSLS R0, R0, #1

                // Compare and conditionally subtract
                bytes.extend_from_slice(&0x429Fu16.to_le_bytes()); // CMP R7, R3
                bytes.extend_from_slice(&0xD802u16.to_le_bytes()); // BHI +4
                bytes.extend_from_slice(&0xD306u16.to_le_bytes()); // BCC +12
                bytes.extend_from_slice(&0x4296u16.to_le_bytes()); // CMP R6, R2
                bytes.extend_from_slice(&0xD304u16.to_le_bytes()); // BCC +4 halfwords

                // Subtract and set quotient bit
                bytes.extend_from_slice(&0x1AB6u16.to_le_bytes()); // SUBS R6, R6, R2
                bytes.extend_from_slice(&0xEB67u16.to_le_bytes()); // SBC.W R7, R7, R3
                bytes.extend_from_slice(&0x0703u16.to_le_bytes());
                bytes.extend_from_slice(&0xF044u16.to_le_bytes()); // ORR.W R4, R4, #1
                bytes.extend_from_slice(&0x0401u16.to_le_bytes());

                // Decrement and loop
                bytes.extend_from_slice(&0xF1B8u16.to_le_bytes()); // SUB.W R8, R8, #1
                bytes.extend_from_slice(&0x0801u16.to_le_bytes());

                let branch_offset_bytes = bytes.len() - loop_start + 4;
                let offset_halfwords = -((branch_offset_bytes / 2) as i16);
                let bne_encoding = 0xD100u16 | ((offset_halfwords as u16) & 0xFF);
                bytes.extend_from_slice(&bne_encoding.to_le_bytes());

                // Move REMAINDER to R0:R1 (difference from I64DivU)
                bytes.extend_from_slice(&0x4630u16.to_le_bytes()); // MOV R0, R6
                bytes.extend_from_slice(&0x4639u16.to_le_bytes()); // MOV R1, R7

                // POP {R4-R8} - restore scratch registers (NO PC — inline code continues)
                bytes.extend_from_slice(&0xE8BDu16.to_le_bytes());
                bytes.extend_from_slice(&0x01F0u16.to_le_bytes());

                patch_i64_udiv_fast_skip(&mut bytes, fast_skip)?;
                emit_i64_fixed_abi_exit(&mut bytes, rdlo, rdhi)?;
                Ok(bytes)
            }

            // I64RemS: 64-bit signed remainder
            // Remainder sign follows dividend sign (not quotient rule)
            // Core: R0:R1 = dividend (signed), R2:R3 = divisor (signed)
            //   ->  R0:R1 = remainder (signed, same sign as dividend)
            // #610: fixed-ABI wrapper + zero-divisor trap (see I64DivU).
            ArmOp::I64RemS {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
                elide_zero_guard,
            } => {
                let mut bytes = Vec::new();
                emit_i64_fixed_abi_entry(&mut bytes, &[rnlo, rnhi, rmlo, rmhi]);
                if !elide_zero_guard {
                    emit_i64_divisor_zero_trap(&mut bytes);
                }

                // PUSH {R4-R11} - save scratch registers (NO LR — inline code)
                bytes.extend_from_slice(&0xE92Du16.to_le_bytes());
                bytes.extend_from_slice(&0x0FF0u16.to_le_bytes());

                // Save dividend sign in R9 (remainder sign = dividend sign)
                // MOV R9, R1 (just need the sign bit)
                bytes.extend_from_slice(&0x4689u16.to_le_bytes()); // MOV R9, R1

                // If dividend negative (R1 MSB set), negate it
                bytes.extend_from_slice(&0x4209u16.to_le_bytes()); // TST R1, R1
                bytes.extend_from_slice(&0xD504u16.to_le_bytes()); // BPL +8

                // Negate R0:R1
                bytes.extend_from_slice(&0x43C0u16.to_le_bytes()); // MVNS R0, R0
                bytes.extend_from_slice(&0x43C9u16.to_le_bytes()); // MVNS R1, R1
                bytes.extend_from_slice(&0x1C40u16.to_le_bytes()); // ADDS R0, R0, #1
                bytes.extend_from_slice(&0xF141u16.to_le_bytes()); // ADC.W R1, R1, #0
                bytes.extend_from_slice(&0x0100u16.to_le_bytes());

                // If divisor negative (R3 MSB set), negate it
                bytes.extend_from_slice(&0x421Bu16.to_le_bytes()); // TST R3, R3
                bytes.extend_from_slice(&0xD504u16.to_le_bytes()); // BPL +8

                // Negate R2:R3
                bytes.extend_from_slice(&0x43D2u16.to_le_bytes()); // MVNS R2, R2
                bytes.extend_from_slice(&0x43DBu16.to_le_bytes()); // MVNS R3, R3
                bytes.extend_from_slice(&0x1C52u16.to_le_bytes()); // ADDS R2, R2, #1
                bytes.extend_from_slice(&0xF143u16.to_le_bytes()); // ADC.W R3, R3, #0
                bytes.extend_from_slice(&0x0300u16.to_le_bytes());

                // === Unsigned division algorithm ===
                // Initialize quotient (R4:R5) = 0
                bytes.extend_from_slice(&0x2400u16.to_le_bytes());
                bytes.extend_from_slice(&0x2500u16.to_le_bytes());
                // Initialize remainder (R6:R7) = 0
                bytes.extend_from_slice(&0x2600u16.to_le_bytes());
                bytes.extend_from_slice(&0x2700u16.to_le_bytes());
                // Initialize loop counter R8 = 64
                bytes.extend_from_slice(&0xF04Fu16.to_le_bytes());
                bytes.extend_from_slice(&0x0840u16.to_le_bytes());

                let loop_start = bytes.len();

                // Shift quotient left
                bytes.extend_from_slice(&0x006Du16.to_le_bytes()); // LSLS R5, R5, #1
                bytes.extend_from_slice(&0xEA45u16.to_le_bytes()); // ORR.W R5, R5, R4, LSR #31
                bytes.extend_from_slice(&0x75D4u16.to_le_bytes());
                bytes.extend_from_slice(&0x0064u16.to_le_bytes()); // LSLS R4, R4, #1

                // Shift remainder left, OR in MSB of dividend
                bytes.extend_from_slice(&0x007Fu16.to_le_bytes()); // LSLS R7, R7, #1
                bytes.extend_from_slice(&0xEA47u16.to_le_bytes()); // ORR.W R7, R7, R6, LSR #31
                bytes.extend_from_slice(&0x77D6u16.to_le_bytes());
                bytes.extend_from_slice(&0x0076u16.to_le_bytes()); // LSLS R6, R6, #1
                bytes.extend_from_slice(&0xEA46u16.to_le_bytes()); // ORR.W R6, R6, R1, LSR #31
                bytes.extend_from_slice(&0x76D1u16.to_le_bytes());

                // Shift dividend left
                bytes.extend_from_slice(&0x0049u16.to_le_bytes()); // LSLS R1, R1, #1
                bytes.extend_from_slice(&0xEA41u16.to_le_bytes()); // ORR.W R1, R1, R0, LSR #31
                bytes.extend_from_slice(&0x71D0u16.to_le_bytes());
                bytes.extend_from_slice(&0x0040u16.to_le_bytes()); // LSLS R0, R0, #1

                // Compare and conditionally subtract
                bytes.extend_from_slice(&0x429Fu16.to_le_bytes()); // CMP R7, R3
                bytes.extend_from_slice(&0xD802u16.to_le_bytes()); // BHI +4
                bytes.extend_from_slice(&0xD306u16.to_le_bytes()); // BCC +12
                bytes.extend_from_slice(&0x4296u16.to_le_bytes()); // CMP R6, R2
                bytes.extend_from_slice(&0xD304u16.to_le_bytes()); // BCC +4 halfwords

                // Subtract and set quotient bit
                bytes.extend_from_slice(&0x1AB6u16.to_le_bytes()); // SUBS R6, R6, R2
                bytes.extend_from_slice(&0xEB67u16.to_le_bytes()); // SBC.W R7, R7, R3
                bytes.extend_from_slice(&0x0703u16.to_le_bytes());
                bytes.extend_from_slice(&0xF044u16.to_le_bytes()); // ORR.W R4, R4, #1
                bytes.extend_from_slice(&0x0401u16.to_le_bytes());

                // Decrement and loop
                bytes.extend_from_slice(&0xF1B8u16.to_le_bytes()); // SUB.W R8, R8, #1
                bytes.extend_from_slice(&0x0801u16.to_le_bytes());

                let branch_offset_bytes = bytes.len() - loop_start + 4;
                let offset_halfwords = -((branch_offset_bytes / 2) as i16);
                let bne_encoding = 0xD100u16 | ((offset_halfwords as u16) & 0xFF);
                bytes.extend_from_slice(&bne_encoding.to_le_bytes());

                // Move remainder to R0:R1
                bytes.extend_from_slice(&0x4630u16.to_le_bytes()); // MOV R0, R6
                bytes.extend_from_slice(&0x4639u16.to_le_bytes()); // MOV R1, R7

                // If original dividend was negative (R9 MSB set), negate remainder
                bytes.extend_from_slice(&0xF1B9u16.to_le_bytes()); // TST.W R9, R9
                bytes.extend_from_slice(&0x0F00u16.to_le_bytes());
                bytes.extend_from_slice(&0xD504u16.to_le_bytes()); // BPL +8

                // Negate result R0:R1
                bytes.extend_from_slice(&0x43C0u16.to_le_bytes()); // MVNS R0, R0
                bytes.extend_from_slice(&0x43C9u16.to_le_bytes()); // MVNS R1, R1
                bytes.extend_from_slice(&0x1C40u16.to_le_bytes()); // ADDS R0, R0, #1
                bytes.extend_from_slice(&0xF141u16.to_le_bytes()); // ADC.W R1, R1, #0
                bytes.extend_from_slice(&0x0100u16.to_le_bytes());

                // POP {R4-R11} - restore scratch registers (NO PC — inline code continues)
                bytes.extend_from_slice(&0xE8BDu16.to_le_bytes());
                bytes.extend_from_slice(&0x0FF0u16.to_le_bytes());

                emit_i64_fixed_abi_exit(&mut bytes, rdlo, rdhi)?;
                Ok(bytes)
            }

            // === F32 VFP single-precision Thumb-2 encodings ===
            // VFP instruction words are identical to ARM32; emit as two LE halfwords.
            ArmOp::F32Add { sd, sn, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_3reg(0xEE300A00, sd, sn, sm)?))
            }
            ArmOp::F32Sub { sd, sn, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_3reg(0xEE300A40, sd, sn, sm)?))
            }
            ArmOp::F32Mul { sd, sn, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_3reg(0xEE200A00, sd, sn, sm)?))
            }
            ArmOp::F32Div { sd, sn, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_3reg(0xEE800A00, sd, sn, sm)?))
            }
            ArmOp::F32Abs { sd, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_2reg(0xEEB00AC0, sd, sm)?))
            }
            ArmOp::F32Neg { sd, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_2reg(0xEEB10A40, sd, sm)?))
            }
            ArmOp::F32Sqrt { sd, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_2reg(0xEEB10AC0, sd, sm)?))
            }

            // f32 pseudo-ops — multi-instruction sequences
            // FPSCR RMode: 00=nearest, 01=+inf(ceil), 10=-inf(floor), 11=zero(trunc)
            ArmOp::F32Ceil { sd, sm } => self.encode_thumb_f32_rounding(sd, sm, 0b01),
            ArmOp::F32Floor { sd, sm } => self.encode_thumb_f32_rounding(sd, sm, 0b10),
            ArmOp::F32Trunc { sd, sm } => self.encode_thumb_f32_rounding(sd, sm, 0b11),
            ArmOp::F32Nearest { sd, sm } => self.encode_thumb_f32_rounding(sd, sm, 0b00),
            ArmOp::F32Min { sd, sn, sm } => self.encode_thumb_f32_minmax(sd, sn, sm, true),
            ArmOp::F32Max { sd, sn, sm } => self.encode_thumb_f32_minmax(sd, sn, sm, false),
            ArmOp::F32Copysign { sd, sn, sm } => self.encode_thumb_f32_copysign(sd, sn, sm),

            // f32 comparisons — VCMP + VMRS + MOV #0 + IT + MOV #1
            ArmOp::F32Eq { rd, sn, sm } => self.encode_thumb_f32_compare(rd, sn, sm, 0x0),
            ArmOp::F32Ne { rd, sn, sm } => self.encode_thumb_f32_compare(rd, sn, sm, 0x1),
            ArmOp::F32Lt { rd, sn, sm } => self.encode_thumb_f32_compare(rd, sn, sm, 0x4),
            ArmOp::F32Le { rd, sn, sm } => self.encode_thumb_f32_compare(rd, sn, sm, 0x9),
            ArmOp::F32Gt { rd, sn, sm } => self.encode_thumb_f32_compare(rd, sn, sm, 0xC),
            ArmOp::F32Ge { rd, sn, sm } => self.encode_thumb_f32_compare(rd, sn, sm, 0xA),

            ArmOp::F32Const { sd, value } => self.encode_thumb_f32_const(sd, *value),

            ArmOp::F32Load { sd, addr } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_ldst(0xED900A00, sd, addr)?))
            }
            ArmOp::F32Store { sd, addr } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_ldst(0xED800A00, sd, addr)?))
            }

            ArmOp::F32ConvertI32S { sd, rm } => self.encode_thumb_f32_convert_i32(sd, rm, true),
            ArmOp::F32ConvertI32U { sd, rm } => self.encode_thumb_f32_convert_i32(sd, rm, false),
            ArmOp::F32ConvertI64S { .. } | ArmOp::F32ConvertI64U { .. } => {
                Err(synth_core::Error::synthesis(
                    "F32 i64 conversion not supported (requires register pairs on 32-bit ARM)",
                ))
            }
            ArmOp::F32ReinterpretI32 { sd, rm } => {
                Ok(vfp_to_thumb_bytes(encode_vmov_core_sreg(true, sd, rm)?))
            }
            ArmOp::I32ReinterpretF32 { rd, sm } => {
                Ok(vfp_to_thumb_bytes(encode_vmov_core_sreg(false, sm, rd)?))
            }
            ArmOp::I32TruncF32S { rd, sm } => self.encode_thumb_i32_trunc_f32(rd, sm, true),
            ArmOp::I32TruncF32U { rd, sm } => self.encode_thumb_i32_trunc_f32(rd, sm, false),

            // === F64 VFP double-precision Thumb-2 encodings ===
            // VFP instruction words are identical to ARM32; emit as two LE halfwords.
            ArmOp::F64Add { dd, dn, dm } => Ok(vfp_to_thumb_bytes(encode_vfp_3reg_f64(
                0xEE300B00, dd, dn, dm,
            )?)),
            ArmOp::F64Sub { dd, dn, dm } => Ok(vfp_to_thumb_bytes(encode_vfp_3reg_f64(
                0xEE300B40, dd, dn, dm,
            )?)),
            ArmOp::F64Mul { dd, dn, dm } => Ok(vfp_to_thumb_bytes(encode_vfp_3reg_f64(
                0xEE200B00, dd, dn, dm,
            )?)),
            ArmOp::F64Div { dd, dn, dm } => Ok(vfp_to_thumb_bytes(encode_vfp_3reg_f64(
                0xEE800B00, dd, dn, dm,
            )?)),
            ArmOp::F64Abs { dd, dm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_2reg_f64(0xEEB00BC0, dd, dm)?))
            }
            ArmOp::F64Neg { dd, dm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_2reg_f64(0xEEB10B40, dd, dm)?))
            }
            ArmOp::F64Sqrt { dd, dm } => {
                Ok(vfp_to_thumb_bytes(encode_vfp_2reg_f64(0xEEB10BC0, dd, dm)?))
            }

            // f64 pseudo-ops
            // FPSCR RMode: 00=nearest, 01=+inf(ceil), 10=-inf(floor), 11=zero(trunc)
            ArmOp::F64Ceil { dd, dm } => self.encode_thumb_f64_rounding(dd, dm, 0b01),
            ArmOp::F64Floor { dd, dm } => self.encode_thumb_f64_rounding(dd, dm, 0b10),
            ArmOp::F64Trunc { dd, dm } => self.encode_thumb_f64_rounding(dd, dm, 0b11),
            ArmOp::F64Nearest { dd, dm } => self.encode_thumb_f64_rounding(dd, dm, 0b00),
            ArmOp::F64Min { dd, dn, dm } => self.encode_thumb_f64_minmax(dd, dn, dm, true),
            ArmOp::F64Max { dd, dn, dm } => self.encode_thumb_f64_minmax(dd, dn, dm, false),
            ArmOp::F64Copysign { dd, dn, dm } => self.encode_thumb_f64_copysign(dd, dn, dm),

            // f64 comparisons
            ArmOp::F64Eq { rd, dn, dm } => self.encode_thumb_f64_compare(rd, dn, dm, 0x0),
            ArmOp::F64Ne { rd, dn, dm } => self.encode_thumb_f64_compare(rd, dn, dm, 0x1),
            ArmOp::F64Lt { rd, dn, dm } => self.encode_thumb_f64_compare(rd, dn, dm, 0x4),
            ArmOp::F64Le { rd, dn, dm } => self.encode_thumb_f64_compare(rd, dn, dm, 0x9),
            ArmOp::F64Gt { rd, dn, dm } => self.encode_thumb_f64_compare(rd, dn, dm, 0xC),
            ArmOp::F64Ge { rd, dn, dm } => self.encode_thumb_f64_compare(rd, dn, dm, 0xA),

            ArmOp::F64Const { dd, value } => self.encode_thumb_f64_const(dd, *value),

            ArmOp::F64Load { dd, addr } => Ok(vfp_to_thumb_bytes(encode_vfp_ldst_f64(
                0xED900B00, dd, addr,
            )?)),
            ArmOp::F64Store { dd, addr } => Ok(vfp_to_thumb_bytes(encode_vfp_ldst_f64(
                0xED800B00, dd, addr,
            )?)),

            ArmOp::F64ConvertI32S { dd, rm } => self.encode_thumb_f64_convert_i32(dd, rm, true),
            ArmOp::F64ConvertI32U { dd, rm } => self.encode_thumb_f64_convert_i32(dd, rm, false),
            ArmOp::F64ConvertI64S { .. } | ArmOp::F64ConvertI64U { .. } => {
                Err(synth_core::Error::synthesis(
                    "F64 i64 conversion not supported (requires register pairs on 32-bit ARM)",
                ))
            }
            ArmOp::F64PromoteF32 { dd, sm } => self.encode_thumb_f64_promote_f32(dd, sm),
            ArmOp::F32DemoteF64 { sd, dm } => self.encode_thumb_f32_demote_f64(sd, dm),
            ArmOp::F64ReinterpretI64 { dd, rmlo, rmhi } => Ok(vfp_to_thumb_bytes(
                encode_vmov_core_dreg(true, dd, rmlo, rmhi)?,
            )),
            ArmOp::I64ReinterpretF64 { rdlo, rdhi, dm } => Ok(vfp_to_thumb_bytes(
                encode_vmov_core_dreg(false, dm, rdlo, rdhi)?,
            )),
            ArmOp::I64TruncF64S { .. } | ArmOp::I64TruncF64U { .. } => {
                Err(synth_core::Error::synthesis(
                    "i64 truncation from F64 not supported (requires i64 register pairs on 32-bit ARM)",
                ))
            }
            ArmOp::I32TruncF64S { rd, dm } => self.encode_thumb_i32_trunc_f64(rd, dm, true),
            ArmOp::I32TruncF64U { rd, dm } => self.encode_thumb_i32_trunc_f64(rd, dm, false),

            // ===== i64 operations: encode as multi-instruction Thumb-2 sequences =====

            // I64Add: ADDS rdlo, rnlo, rmlo; ADC.W rdhi, rnhi, rmhi
            ArmOp::I64Add {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let mut bytes = Vec::new();
                // ADDS rdlo, rnlo, rmlo (16-bit)
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Adds {
                    rd: *rdlo,
                    rn: *rnlo,
                    op2: Operand2::Reg(*rmlo),
                })?);
                // ADC.W rdhi, rnhi, rmhi (32-bit)
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Adc {
                    rd: *rdhi,
                    rn: *rnhi,
                    op2: Operand2::Reg(*rmhi),
                })?);
                Ok(bytes)
            }

            // I64Sub: SUBS rdlo, rnlo, rmlo; SBC.W rdhi, rnhi, rmhi
            ArmOp::I64Sub {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let mut bytes = Vec::new();
                // SUBS rdlo, rnlo, rmlo (16-bit)
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Subs {
                    rd: *rdlo,
                    rn: *rnlo,
                    op2: Operand2::Reg(*rmlo),
                })?);
                // SBC.W rdhi, rnhi, rmhi (32-bit)
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Sbc {
                    rd: *rdhi,
                    rn: *rnhi,
                    op2: Operand2::Reg(*rmhi),
                })?);
                Ok(bytes)
            }

            // I64And: AND rdlo, rnlo, rmlo; AND rdhi, rnhi, rmhi
            ArmOp::I64And {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let mut bytes = Vec::new();
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::And {
                    rd: *rdlo,
                    rn: *rnlo,
                    op2: Operand2::Reg(*rmlo),
                })?);
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::And {
                    rd: *rdhi,
                    rn: *rnhi,
                    op2: Operand2::Reg(*rmhi),
                })?);
                Ok(bytes)
            }

            // I64Or: ORR rdlo, rnlo, rmlo; ORR rdhi, rnhi, rmhi
            ArmOp::I64Or {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let mut bytes = Vec::new();
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Orr {
                    rd: *rdlo,
                    rn: *rnlo,
                    op2: Operand2::Reg(*rmlo),
                })?);
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Orr {
                    rd: *rdhi,
                    rn: *rnhi,
                    op2: Operand2::Reg(*rmhi),
                })?);
                Ok(bytes)
            }

            // I64Xor: EOR rdlo, rnlo, rmlo; EOR rdhi, rnhi, rmhi
            ArmOp::I64Xor {
                rdlo,
                rdhi,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => {
                let mut bytes = Vec::new();
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Eor {
                    rd: *rdlo,
                    rn: *rnlo,
                    op2: Operand2::Reg(*rmlo),
                })?);
                bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Eor {
                    rd: *rdhi,
                    rn: *rnhi,
                    op2: Operand2::Reg(*rmhi),
                })?);
                Ok(bytes)
            }

            // I64Eqz: ORR scratch, lo, hi; ITE EQ; MOV rd, #1; MOV rd, #0
            ArmOp::I64Eqz { rd, rnlo, rnhi } => self.encode_thumb(&ArmOp::I64SetCondZ {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
            }),

            // I64 comparisons: delegate to I64SetCond
            ArmOp::I64Eq {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::EQ,
            }),

            ArmOp::I64Ne {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::NE,
            }),

            ArmOp::I64LtS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::LT,
            }),

            ArmOp::I64LtU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::LO,
            }),

            ArmOp::I64LeS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::LE,
            }),

            ArmOp::I64LeU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::LS,
            }),

            ArmOp::I64GtS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::GT,
            }),

            ArmOp::I64GtU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::HI,
            }),

            ArmOp::I64GeS {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::GE,
            }),

            ArmOp::I64GeU {
                rd,
                rnlo,
                rnhi,
                rmlo,
                rmhi,
            } => self.encode_thumb(&ArmOp::I64SetCond {
                rd: *rd,
                rn_lo: *rnlo,
                rn_hi: *rnhi,
                rm_lo: *rmlo,
                rm_hi: *rmhi,
                cond: synth_synthesis::Condition::HS,
            }),

            // I64Const: MOVW rdlo, lo16; MOVT rdlo, hi16; MOVW rdhi, lo16_hi; MOVT rdhi, hi16_hi
            ArmOp::I64Const { rdlo, rdhi, value } => {
                let lo32 = *value as u32;
                let hi32 = (*value >> 32) as u32;
                let mut bytes = Vec::new();
                // Load low 32 bits into rdlo
                bytes.extend_from_slice(
                    &self.encode_thumb32_movw_raw(reg_to_bits(rdlo), lo32 & 0xFFFF)?,
                );
                if lo32 > 0xFFFF {
                    bytes.extend_from_slice(
                        &self.encode_thumb32_movt_raw(reg_to_bits(rdlo), lo32 >> 16)?,
                    );
                }
                // Load high 32 bits into rdhi
                bytes.extend_from_slice(
                    &self.encode_thumb32_movw_raw(reg_to_bits(rdhi), hi32 & 0xFFFF)?,
                );
                if hi32 > 0xFFFF {
                    bytes.extend_from_slice(
                        &self.encode_thumb32_movt_raw(reg_to_bits(rdhi), hi32 >> 16)?,
                    );
                }
                Ok(bytes)
            }

            // I64Ldr: LDR rdlo, [base, offset]; LDR rdhi, [base, offset+4]
            ArmOp::I64Ldr { rdlo, rdhi, addr } => {
                let mut bytes = Vec::new();
                // #372/#382: a memory `i64.load` carries an index register
                // (`reg_imm(R11, addr_reg, offset)` = R11 + addr + offset). The
                // immediate `encode_thumb32_ldr` below uses only base+offset and
                // would SILENTLY DROP `offset_reg` — the #206 defect, here for
                // i64. `i64_effective_base` materializes the effective base into
                // `ip` (and, when `offset+4 > 0xFFF`, folds the offset in too so
                // the function is NOT skipped — #382), returning the residual
                // imm12 for the two halves. Frame i64 loads (no `offset_reg`, e.g.
                // a spilled local at `[SP, #off]`) keep the plain `[base,#off]`
                // form unchanged — so existing output is byte-identical.
                let (base, offset) = self.i64_effective_base(&mut bytes, addr)?;
                bytes.extend_from_slice(&self.encode_thumb32_ldr(rdlo, &base, offset)?);
                bytes.extend_from_slice(&self.encode_thumb32_ldr(
                    rdhi,
                    &base,
                    offset.wrapping_add(4),
                )?);
                Ok(bytes)
            }

            // I64Str: STR rdlo, [base, offset]; STR rdhi, [base, offset+4]
            ArmOp::I64Str { rdlo, rdhi, addr } => {
                let mut bytes = Vec::new();
                // #372/#382: same index-materialization + large-offset fold as
                // I64Ldr (see above).
                let (base, offset) = self.i64_effective_base(&mut bytes, addr)?;
                bytes.extend_from_slice(&self.encode_thumb32_str(rdlo, &base, offset)?);
                bytes.extend_from_slice(&self.encode_thumb32_str(
                    rdhi,
                    &base,
                    offset.wrapping_add(4),
                )?);
                Ok(bytes)
            }

            // I64ExtendI32S: MOV rdlo, rn; ASR rdhi, rdlo, #31 (sign-extend)
            ArmOp::I64ExtendI32S { rdlo, rdhi, rn } => {
                let mut bytes = Vec::new();
                if rdlo != rn {
                    // MOV rdlo, rn (16-bit)
                    bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Mov {
                        rd: *rdlo,
                        op2: Operand2::Reg(*rn),
                    })?);
                }
                // ASR rdhi, rdlo, #31 (sign-extend: fill high word with sign bit)
                bytes.extend_from_slice(
                    &self.encode_thumb32_shift(rdhi, rdlo, 31, 0b10)?, // ASR type
                );
                Ok(bytes)
            }

            // I64ExtendI32U: MOV rdlo, rn; MOV rdhi, #0
            ArmOp::I64ExtendI32U { rdlo, rdhi, rn } => {
                let mut bytes = Vec::new();
                if rdlo != rn {
                    // MOV rdlo, rn
                    bytes.extend_from_slice(&self.encode_thumb(&ArmOp::Mov {
                        rd: *rdlo,
                        op2: Operand2::Reg(*rn),
                    })?);
                }
                // MOV rdhi, #0 (#916: MOV.W for rdhi >= R8). Unconditional
                // site with no branches in the expansion — before the fix this
                // emitted the literal two-instruction stream [4608, 2800], half
                // of which was `CMP r0,#0` rather than the high-word clear, so
                // every i64.extend_i32_u into a high pair leaked stale bits.
                emit_thumb_zero_fill(&mut bytes, reg_to_bits(rdhi));
                Ok(bytes)
            }

            // I32WrapI64: MOV rd, rnlo (just take low 32 bits)
            ArmOp::I32WrapI64 { rd, rnlo } => {
                if rd == rnlo {
                    // No-op: already in the right register
                    let instr: u16 = 0xBF00; // NOP
                    Ok(instr.to_le_bytes().to_vec())
                } else {
                    // MOV rd, rnlo
                    self.encode_thumb(&ArmOp::Mov {
                        rd: *rd,
                        op2: Operand2::Reg(*rnlo),
                    })
                }
            }

            // ===== Helium MVE operations (Thumb-2 encoding) =====
            ArmOp::MveLoad { qd, addr } => Ok(vfp_to_thumb_bytes(encode_mve_vldrw(qd, addr))),
            ArmOp::MveStore { qd, addr } => Ok(vfp_to_thumb_bytes(encode_mve_vstrw(qd, addr))),
            ArmOp::MveConst { qd, bytes } => self.encode_thumb_mve_const(qd, bytes),
            ArmOp::MveAnd { qd, qn, qm } => Ok(vfp_to_thumb_bytes(encode_mve_3reg_bitwise(
                0xEF000150, qd, qn, qm,
            ))),
            ArmOp::MveOrr { qd, qn, qm } => Ok(vfp_to_thumb_bytes(encode_mve_3reg_bitwise(
                0xEF200150, qd, qn, qm,
            ))),
            ArmOp::MveEor { qd, qn, qm } => Ok(vfp_to_thumb_bytes(encode_mve_3reg_bitwise(
                0xFF000150, qd, qn, qm,
            ))),
            ArmOp::MveMvn { qd, qm } => {
                // VMVN Qd, Qm: 0xFFB005C0 | Qd<<12 | Qm
                let qd_enc = qreg_to_num(qd);
                let qm_enc = qreg_to_num(qm);
                let instr: u32 = 0xFFB005C0 | ((qd_enc * 2) << 12) | (qm_enc * 2);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveBic { qd, qn, qm } => Ok(vfp_to_thumb_bytes(encode_mve_3reg_bitwise(
                0xEF100150, qd, qn, qm,
            ))),
            ArmOp::MveAddI { qd, qn, qm, size } => {
                let sz = mve_size_bits(size);
                let base: u32 = 0xEF000840 | (sz << 20);
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(base, qd, qn, qm)))
            }
            ArmOp::MveSubI { qd, qn, qm, size } => {
                let sz = mve_size_bits(size);
                let base: u32 = 0xFF000840 | (sz << 20);
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(base, qd, qn, qm)))
            }
            ArmOp::MveMulI { qd, qn, qm, size } => {
                let sz = mve_size_bits(size);
                let base: u32 = 0xEF000950 | (sz << 20);
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(base, qd, qn, qm)))
            }
            ArmOp::MveNegI { qd, qm, size } => {
                let sz = mve_size_bits(size);
                // VNEG.Sx Qd, Qm
                let qd_enc = qreg_to_num(qd);
                let qm_enc = qreg_to_num(qm);
                let base: u32 = 0xFFB103C0 | (sz << 18);
                let instr = base | ((qd_enc * 2) << 12) | (qm_enc * 2);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveDup { qd, rn, size } => {
                let sz = mve_size_bits(size);
                let qd_enc = qreg_to_num(qd);
                let rn_bits = reg_to_bits(rn);
                // VDUP.sz Qd, Rn: EEA0 0B10 variant
                // size encoding: 00=32, 01=16, 10=8
                let be = match sz {
                    0 => 0b00u32, // 8-bit
                    1 => 0b01,    // 16-bit
                    _ => 0b00,    // 32-bit (default)
                };
                let instr: u32 = 0xEEA00B10 | ((qd_enc * 2) << 16) | (rn_bits << 12) | (be << 5);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveExtractLane { rd, qn, lane, size } => {
                let qn_enc = qreg_to_num(qn);
                let rd_bits = reg_to_bits(rd);
                // VMOV.sz Rd, Dn[x] — extract from Q-register lane
                // For 32-bit: VMOV Rd, Dn — where Dn is the appropriate D-register
                let d_reg = qn_enc * 2 + ((*lane as u32) >> 1);
                let lane_in_d = (*lane as u32) & 1;
                let _sz = mve_size_bits(size);
                // VMOV Rd, Dn[x]: EE10 0B10 for 32-bit
                let instr: u32 = 0xEE100B10 | (d_reg << 16) | (rd_bits << 12) | (lane_in_d << 21);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveInsertLane { qd, rn, lane, size } => {
                let qd_enc = qreg_to_num(qd);
                let rn_bits = reg_to_bits(rn);
                let d_reg = qd_enc * 2 + ((*lane as u32) >> 1);
                let lane_in_d = (*lane as u32) & 1;
                let _sz = mve_size_bits(size);
                // VMOV Dn[x], Rn: EE00 0B10 for 32-bit
                let instr: u32 = 0xEE000B10 | (d_reg << 16) | (rn_bits << 12) | (lane_in_d << 21);
                Ok(vfp_to_thumb_bytes(instr))
            }

            // MVE float comparisons — emit VCMP + VPSEL sequence (simplified: just VCMP)
            ArmOp::MveCmpEqI { qd, qn, qm, size }
            | ArmOp::MveCmpNeI { qd, qn, qm, size }
            | ArmOp::MveCmpLtS { qd, qn, qm, size }
            | ArmOp::MveCmpLtU { qd, qn, qm, size }
            | ArmOp::MveCmpGtS { qd, qn, qm, size }
            | ArmOp::MveCmpGtU { qd, qn, qm, size }
            | ArmOp::MveCmpLeS { qd, qn, qm, size }
            | ArmOp::MveCmpLeU { qd, qn, qm, size }
            | ArmOp::MveCmpGeS { qd, qn, qm, size }
            | ArmOp::MveCmpGeU { qd, qn, qm, size } => {
                // Encode as VADD (placeholder encoding — real implementation
                // would use VCMP + VPSEL pair)
                let sz = mve_size_bits(size);
                let base: u32 = 0xEF000840 | (sz << 20);
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(base, qd, qn, qm)))
            }

            // f32x4 MVE arithmetic
            ArmOp::MveAddF32 { qd, qn, qm } => {
                // VADD.F32 Qd, Qn, Qm (MVE): 0xEF000D40
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(0xEF000D40, qd, qn, qm)))
            }
            ArmOp::MveSubF32 { qd, qn, qm } => {
                // VSUB.F32 Qd, Qn, Qm (MVE): 0xEF200D40
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(0xEF200D40, qd, qn, qm)))
            }
            ArmOp::MveMulF32 { qd, qn, qm } => {
                // VMUL.F32 Qd, Qn, Qm (MVE): 0xFF000D50
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(0xFF000D50, qd, qn, qm)))
            }
            ArmOp::MveNegF32 { qd, qm } => {
                let qd_enc = qreg_to_num(qd);
                let qm_enc = qreg_to_num(qm);
                // VNEG.F32 Qd, Qm: FFB907C0
                let instr: u32 = 0xFFB907C0 | ((qd_enc * 2) << 12) | (qm_enc * 2);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveAbsF32 { qd, qm } => {
                let qd_enc = qreg_to_num(qd);
                let qm_enc = qreg_to_num(qm);
                // VABS.F32 Qd, Qm: FFB90740
                let instr: u32 = 0xFFB90740 | ((qd_enc * 2) << 12) | (qm_enc * 2);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveCmpEqF32 { qd, qn, qm }
            | ArmOp::MveCmpNeF32 { qd, qn, qm }
            | ArmOp::MveCmpLtF32 { qd, qn, qm }
            | ArmOp::MveCmpLeF32 { qd, qn, qm }
            | ArmOp::MveCmpGtF32 { qd, qn, qm }
            | ArmOp::MveCmpGeF32 { qd, qn, qm } => {
                // Placeholder: encode as VADD.F32 (real impl needs VCMP.F32 + VPSEL)
                Ok(vfp_to_thumb_bytes(encode_mve_3reg(0xEF000D40, qd, qn, qm)))
            }
            ArmOp::MveDupF32 { qd, rn } => {
                let qd_enc = qreg_to_num(qd);
                let rn_bits = reg_to_bits(rn);
                // VDUP.32 Qd, Rn (same encoding as integer VDUP.32)
                let instr: u32 = 0xEEA00B10 | ((qd_enc * 2) << 16) | (rn_bits << 12);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveExtractLaneF32 { rd, qn, lane } => {
                let qn_enc = qreg_to_num(qn);
                let rd_bits = reg_to_bits(rd);
                // VMOV Rd, Sn where Sn = Q*4 + lane
                let s_num = qn_enc * 4 + (*lane as u32);
                let (vn, n) = encode_sreg(s_num);
                let instr: u32 = 0xEE100A10 | (vn << 16) | (rd_bits << 12) | (n << 7);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveReplaceLaneF32 { qd, rn, lane } => {
                let qd_enc = qreg_to_num(qd);
                let rn_bits = reg_to_bits(rn);
                // VMOV Sn, Rn where Sn = Q*4 + lane
                let s_num = qd_enc * 4 + (*lane as u32);
                let (vn, n) = encode_sreg(s_num);
                let instr: u32 = 0xEE000A10 | (vn << 16) | (rn_bits << 12) | (n << 7);
                Ok(vfp_to_thumb_bytes(instr))
            }
            ArmOp::MveDivF32 { qd, qn, qm } => {
                // Lane-wise: extract 4 S-regs, VDIV, insert back
                self.encode_thumb_mve_lane_wise_f32_binop(qd, qn, qm, 0xEE800A00)
            }
            ArmOp::MveSqrtF32 { qd, qm } => {
                // Lane-wise: extract 4 S-regs, VSQRT, insert back
                self.encode_thumb_mve_lane_wise_f32_sqrt(qd, qm)
            }

            // RQ-67-VFPREACH (#1267): the AAPCS callee-saved VFP half.
            //
            // Encodings taken from llvm-mc, not derived by hand:
            //   llvm-mc -triple=thumbv7em-none-eabi -mattr=+vfp4 -show-encoding
            //     vpush {d8-d15}  ->  [0x2d,0xed,0x10,0x8b]   (ED2D 8B10)
            //     vpop  {d8-d15}  ->  [0xbd,0xec,0x10,0x8b]   (ECBD 8B10)
            //   imm8 is 2 x the double count (0x10 = 16 = 2 x 8), and the
            //   `8B` nibble selects the 64-bit form — `vpush {d8}` is 8B02,
            //   which is how that field was confirmed rather than assumed.
            //
            // NOTE FOR ANYONE ADDING AN OP BELOW THIS POINT: the catch-all that
            // follows returns a NOP, so an op that reaches it is encoded as
            // nothing at all. These two arms exist ABOVE it deliberately.
            // RQ-91-M0FLAGS (#1301): the flag-setting forms. The 16-bit
            // encodings are the ARMv6-M ones; outside an IT block they set
            // flags, which is what these variants MEAN. Wide fallbacks are the
            // Thumb-2 S=1 forms (not ARMv6-M — the v6-M byte check refuses
            // them). Never emitted inside an IT block by construction: inside
            // one the 16-bit forms would NOT set flags.
            ArmOp::Movs { .. }
            | ArmOp::Mvns { .. }
            | ArmOp::Ands { .. }
            | ArmOp::Orrs { .. }
            | ArmOp::Eors { .. }
            | ArmOp::Lsls { .. }
            | ArmOp::Lsrs { .. }
            | ArmOp::Asrs { .. }
            | ArmOp::Muls { .. } => self.encode_thumb_flag_setting(op),

            ArmOp::VPushCalleeSavedVfp => Ok(vec![0x2d, 0xed, 0x10, 0x8b]),
            ArmOp::VPopCalleeSavedVfp => Ok(vec![0xbd, 0xec, 0x10, 0x8b]),

            // Catch-all for any remaining ops
            //
            // #615 FIXED THIS CLASS ON THE A32 PATH AND NOT HERE. Thumb-2 is
            // the DEFAULT target, and this arm silently encodes any unhandled
            // op as `NOP`. RQ-67-VFPREACH hit it directly: the two VFP
            // save/restore ops above compiled clean and would have emitted a
            // save that does nothing. Filed rather than widened in this lane —
            // turning it into a typed Err is a behaviour change across every
            // op that currently lands here, which needs its own byte-identity
            // evidence.
            other => Err(synth_core::Error::synthesis(format!(
                "{other:?} reached the Thumb-2 encoder with no Thumb-2 encoding — \
                 refusing to emit a silent NOP (#1272; #615 closed this class on A32 \
                 only, and Thumb-2 is the default target)"
            ))),
        }
    }

    /// RQ-91-M0FLAGS (#1301): encode one of the explicit flag-setting
    /// variants. 16-bit (ARMv6-M) form when the registers and immediate fit,
    /// else the Thumb-2 wide S=1 form, else a typed refusal. Every form here
    /// SETS the flags its variant names; none is a flag-preserving encoding.
    fn encode_thumb_flag_setting(&self, op: &ArmOp) -> Result<Vec<u8>> {
        let hw = |h: u16| Ok(h.to_le_bytes().to_vec());
        let wide = |h1: u32, h2: u32| {
            let mut b = (h1 as u16).to_le_bytes().to_vec();
            b.extend_from_slice(&(h2 as u16).to_le_bytes());
            Ok(b)
        };
        let refuse = |why: &str| {
            Err(synth_core::Error::synthesis(format!(
                "{op:?} has no Thumb encoding: {why} (RQ-91-M0FLAGS, #1301)"
            )))
        };
        let low = |r: &Reg| reg_to_bits(r) < 8;
        // SP is UNPREDICTABLE in every Thumb-2 S=1 wide form, and no 16-bit
        // form reaches it: refuse it up front, typed (llvm-mc refuses too).
        let mut regs: Vec<&Reg> = Vec::new();
        match op {
            ArmOp::Movs { rd, op2 } | ArmOp::Mvns { rd, op2 } => {
                regs.push(rd);
                if let Operand2::Reg(rm) = op2 {
                    regs.push(rm);
                }
            }
            ArmOp::Ands { rd, rn, op2 }
            | ArmOp::Orrs { rd, rn, op2 }
            | ArmOp::Eors { rd, rn, op2 } => {
                regs.extend([rd, rn]);
                if let Operand2::Reg(rm) = op2 {
                    regs.push(rm);
                }
            }
            ArmOp::Lsls { rd, rn, .. }
            | ArmOp::Lsrs { rd, rn, .. }
            | ArmOp::Asrs { rd, rn, .. } => regs.extend([rd, rn]),
            ArmOp::Muls { rd, rn, rm } => regs.extend([rd, rn, rm]),
            _ => {}
        }
        if regs.iter().any(|r| **r == Reg::SP) {
            return refuse("SP is UNPREDICTABLE in the flag-setting Thumb forms");
        }
        match op {
            ArmOp::Movs { rd, op2 } | ArmOp::Mvns { rd, op2 } => {
                let mvn = matches!(op, ArmOp::Mvns { .. });
                let d = reg_to_bits(rd);
                reg_bits_checked(d)?;
                match op2 {
                    Operand2::Reg(rm) => {
                        let m = reg_to_bits(rm);
                        reg_bits_checked(m)?;
                        if low(rd) && low(rm) {
                            // MOVS rd, rm = LSLS rd, rm, #0 (0000 0 00000 Rm Rd);
                            // MVNS rd, rm (0100 0011 11 Rm Rd).
                            let base: u16 = if mvn { 0x43C0 } else { 0x0000 };
                            hw(base | ((m as u16) << 3) | d as u16)
                        } else {
                            // MOVS.W / MVNS.W rd, rm: EA5F / EA7F | 0 000 Rd 00 00 Rm
                            wide(if mvn { 0xEA7F } else { 0xEA5F }, (d << 8) | m)
                        }
                    }
                    Operand2::Imm(imm) => {
                        let v = *imm as u32;
                        if !mvn && v <= 0xFF && low(rd) {
                            // MOVS rd, #imm8: 0010 0 Rd imm8
                            return hw(0x2000 | ((d as u16) << 8) | v as u16);
                        }
                        let Some(f) = try_thumb_expand_imm(v) else {
                            return refuse("immediate is not a Thumb-2 modified immediate");
                        };
                        // MOVS.W / MVNS.W (T2 S=1): 11110 i 0 0010/0011 1 1111 | 0 imm3 Rd imm8
                        let h1 = if mvn { 0xF07F } else { 0xF05F } | (((f >> 11) & 1) << 10);
                        wide(h1, (((f >> 8) & 7) << 12) | (d << 8) | (f & 0xFF))
                    }
                    _ => refuse("operand form not encoded (Reg and Imm are)"),
                }
            }
            ArmOp::Ands { rd, rn, op2 }
            | ArmOp::Orrs { rd, rn, op2 }
            | ArmOp::Eors { rd, rn, op2 } => {
                // (16-bit opc, wide shifted-register hw1 base, wide imm hw1 base)
                let (opc16, wreg, wimm): (u16, u32, u32) = match op {
                    ArmOp::Ands { .. } => (0x0, 0xEA10, 0xF010),
                    ArmOp::Orrs { .. } => (0xC, 0xEA50, 0xF050),
                    _ => (0x1, 0xEA90, 0xF090),
                };
                let (d, n) = (reg_to_bits(rd), reg_to_bits(rn));
                reg_bits_checked(d)?;
                reg_bits_checked(n)?;
                match op2 {
                    Operand2::Reg(rm) => {
                        let m = reg_to_bits(rm);
                        reg_bits_checked(m)?;
                        // 16-bit `<op>S rdn, rm` (0100 00 opc Rm Rdn): rd must be
                        // one of the sources; all three ops are commutative.
                        let other = if rd == rn {
                            Some(m)
                        } else if rd == rm {
                            Some(n)
                        } else {
                            None
                        };
                        match other {
                            Some(o) if d < 8 && o < 8 => {
                                hw(0x4000 | (opc16 << 6) | ((o as u16) << 3) | d as u16)
                            }
                            _ => wide(wreg | n, (d << 8) | m),
                        }
                    }
                    Operand2::Imm(imm) => {
                        let Some(f) = try_thumb_expand_imm(*imm as u32) else {
                            return refuse("immediate is not a Thumb-2 modified immediate");
                        };
                        wide(
                            wimm | (((f >> 11) & 1) << 10) | n,
                            (((f >> 8) & 7) << 12) | (d << 8) | (f & 0xFF),
                        )
                    }
                    _ => refuse("operand form not encoded (Reg and Imm are)"),
                }
            }
            ArmOp::Lsls { rd, rn, shift }
            | ArmOp::Lsrs { rd, rn, shift }
            | ArmOp::Asrs { rd, rn, shift } => {
                let (ty, ok): (u32, bool) = match op {
                    ArmOp::Lsls { .. } => (0, *shift <= 31),
                    ArmOp::Lsrs { .. } => (1, (1..=32).contains(shift)),
                    _ => (2, (1..=32).contains(shift)),
                };
                if !ok {
                    return refuse("shift amount out of range (LSLS 0..=31, LSRS/ASRS 1..=32)");
                }
                let (d, m) = (reg_to_bits(rd), reg_to_bits(rn));
                reg_bits_checked(d)?;
                reg_bits_checked(m)?;
                let imm5 = *shift & 0x1F; // 32 encodes as 0 for LSR/ASR
                if d < 8 && m < 8 {
                    // 000 op imm5 Rm Rd
                    hw(((ty << 11) | (imm5 << 6) | (m << 3) | d) as u16)
                } else {
                    // MOVS.W rd, rm, <shift> #imm: EA5F | 0 imm3 Rd imm2 type Rm
                    wide(
                        0xEA5F,
                        ((imm5 >> 2) << 12) | (d << 8) | ((imm5 & 3) << 6) | (ty << 4) | m,
                    )
                }
            }
            ArmOp::Muls { rd, rn, rm } => {
                // Only `MULS rdm, rn, rdm` (0100 0011 01 Rn Rdm) exists in Thumb;
                // Thumb-2's MUL.W never sets flags.
                let other = if rd == rm {
                    rn
                } else if rd == rn {
                    rm
                } else {
                    return refuse("MULS needs rd == rn or rd == rm");
                };
                if !(low(rd) && low(other)) {
                    return refuse("MULS is 16-bit only, low registers");
                }
                hw(0x4340 | ((reg_to_bits(other) as u16) << 3) | reg_to_bits(rd) as u16)
            }
            _ => refuse("not a flag-setting variant"),
        }
    }

    // === Thumb-2 VFP multi-instruction helpers ===

    /// Encode F32 comparison as Thumb-2: VCMP.F32 + VMRS + MOVS rd,#0 + IT + MOV rd,#1
    fn encode_thumb_f32_compare(
        &self,
        rd: &Reg,
        sn: &VfpReg,
        sm: &VfpReg,
        cond_code: u32,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let rd_bits = reg_to_bits(rd);

        // #709 (bug found under #708/#709): the `MOVS Rd,#0` below is a
        // FLAG-SETTING 16-bit move. Emitting it AFTER `VMRS APSR_nzcv, FPSCR`
        // (as the original code did) clobbered the N/Z/C/V flags the VMRS just
        // transferred from the VFP compare, so the following `IT<cond>` read
        // stale flags and every f32 comparison silently returned 0 (verified:
        // `flt(1.0,2.0)` → 0 on Cortex-M4F). The 619 harness never caught it
        // because it deliberately skipped compare EXECUTION on a false premise
        // (unicorn DOES model VMRS→APSR). Fix: materialize the `#0` FIRST, then
        // VCMP+VMRS set the flags the `IT` consumes. Instruction sizes are
        // unchanged (pure reorder), so the estimator↔encoder oracle (#511) is
        // untouched — only the byte ORDER differs.

        // MOVS Rd, #0 (16-bit): 0010 0 Rd(3) 0000 0000 — its flag side effect
        // is immediately overwritten by the VMRS below.
        if rd_bits < 8 {
            let movs_zero: u16 = 0x2000 | ((rd_bits as u16) << 8);
            bytes.extend_from_slice(&movs_zero.to_le_bytes());
        } else {
            // MOV.W Rd, #0 (32-bit Thumb-2)
            let hw1: u16 = 0xF04F;
            let hw2: u16 = (rd_bits as u16) << 8;
            bytes.extend_from_slice(&hw1.to_le_bytes());
            bytes.extend_from_slice(&hw2.to_le_bytes());
        }

        // VCMP.F32 Sn, Sm
        let sn_num = vfp_sreg_to_num(sn)?;
        let sm_num = vfp_sreg_to_num(sm)?;
        let (vd, d) = encode_sreg(sn_num);
        let (vm, m) = encode_sreg(sm_num);
        let vcmp = 0xEEB40A40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcmp));

        // VMRS APSR_nzcv, FPSCR: 0xEEF1FA10 (sets the flags IT consumes)
        bytes.extend_from_slice(&vfp_to_thumb_bytes(0xEEF1FA10));

        // IT<cond> — If-Then for conditional MOV
        // IT encoding: 1011 1111 cond(4) mask(4)
        // mask = 0x8 for single "then" (IT)
        let it: u16 = 0xBF00 | ((cond_code as u16) << 4) | 0x8;
        bytes.extend_from_slice(&it.to_le_bytes());

        // MOV Rd, #1 (16-bit, conditional due to IT): 0010 0 Rd(3) 0000 0001
        if rd_bits < 8 {
            let mov_one: u16 = 0x2001 | ((rd_bits as u16) << 8);
            bytes.extend_from_slice(&mov_one.to_le_bytes());
        } else {
            // MOV.W Rd, #1 (32-bit)
            let hw1: u16 = 0xF04F;
            let hw2: u16 = ((rd_bits as u16) << 8) | 0x01;
            bytes.extend_from_slice(&hw1.to_le_bytes());
            bytes.extend_from_slice(&hw2.to_le_bytes());
        }

        Ok(bytes)
    }

    /// Encode F32 constant load as Thumb-2: MOVW + MOVT + VMOV
    fn encode_thumb_f32_const(&self, sd: &VfpReg, value: f32) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let bits = value.to_bits();
        let rt: u32 = 12; // R12/IP as temp

        // MOVW R12, #lo16
        // Thumb-2 MOVW: 11110 i 10 0100 imm4 | 0 imm3 Rd imm8
        let lo16 = bits & 0xFFFF;
        let imm4 = (lo16 >> 12) & 0xF;
        let i_bit = (lo16 >> 11) & 1;
        let imm3 = (lo16 >> 8) & 0x7;
        let imm8 = lo16 & 0xFF;
        let hw1: u16 = (0xF240 | (i_bit << 10) | imm4) as u16;
        let hw2: u16 = ((imm3 << 12) | (rt << 8) | imm8) as u16;
        bytes.extend_from_slice(&hw1.to_le_bytes());
        bytes.extend_from_slice(&hw2.to_le_bytes());

        // MOVT R12, #hi16
        let hi16 = (bits >> 16) & 0xFFFF;
        let imm4 = (hi16 >> 12) & 0xF;
        let i_bit = (hi16 >> 11) & 1;
        let imm3 = (hi16 >> 8) & 0x7;
        let imm8 = hi16 & 0xFF;
        let hw1: u16 = (0xF2C0 | (i_bit << 10) | imm4) as u16;
        let hw2: u16 = ((imm3 << 12) | (rt << 8) | imm8) as u16;
        bytes.extend_from_slice(&hw1.to_le_bytes());
        bytes.extend_from_slice(&hw2.to_le_bytes());

        // VMOV Sd, R12
        let vmov = encode_vmov_core_sreg(true, sd, &Reg::R12)?;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));

        Ok(bytes)
    }

    /// Encode VMOV + VCVT.F32.xS32 as Thumb-2
    fn encode_thumb_f32_convert_i32(&self, sd: &VfpReg, rm: &Reg, signed: bool) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VMOV Sd, Rm
        let vmov = encode_vmov_core_sreg(true, sd, rm)?;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));

        // VCVT.F32.S32/U32 Sd, Sd. Bit 7 (op) = 1 for signed (S32), 0 for
        // unsigned (U32): signed = 0xEEB80AC0, unsigned = 0xEEB80A40
        // (GI-FPU-002: previously swapped — see the ARM32 twin).
        let sd_num = vfp_sreg_to_num(sd)?;
        let (vd, d) = encode_sreg(sd_num);
        let (vm, m) = encode_sreg(sd_num);
        let base = if signed { 0xEEB80AC0 } else { 0xEEB80A40 };
        let vcvt = base | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt));

        Ok(bytes)
    }

    /// Encode F32 rounding pseudo-op as Thumb-2 via VCVT to integer and back
    /// Encode F32 rounding as Thumb-2.
    /// `mode`: FPSCR RMode — 0b00=nearest, 0b01=+inf(ceil), 0b10=-inf(floor), 0b11=zero(trunc)
    ///
    /// For trunc: uses VCVTR.S32.F32 (always truncates).
    /// For ceil/floor/nearest: sets FPSCR rounding mode, uses VCVT.S32.F32 (non-R variant),
    /// then restores FPSCR.
    fn encode_thumb_f32_rounding(&self, sd: &VfpReg, sm: &VfpReg, mode: u8) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let sm_num = vfp_sreg_to_num(sm)?;
        let sd_num = vfp_sreg_to_num(sd)?;
        let (vd_s, d_s) = encode_sreg(sd_num);
        let (vm_s, m_s) = encode_sreg(sm_num);

        if mode == 0b11 {
            // Trunc (toward zero): VCVTR.S32.F32 — bit[7]=1, always truncates
            let vcvt_to_int = 0xEEBD0AC0 | (d_s << 22) | (vd_s << 12) | (m_s << 5) | vm_s;
            bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt_to_int));
        } else {
            // ceil/floor/nearest: manipulate FPSCR rounding mode
            let rt: u32 = 12; // R12/IP as temp

            // VMRS R12, FPSCR
            let vmrs = 0xEEF10A10 | (rt << 12);
            bytes.extend_from_slice(&vfp_to_thumb_bytes(vmrs));

            // BIC.W R12, R12, #(3 << 22) — clear RMode bits [23:22]
            // Thumb-2 modified immediate for 3<<22 = 0x00C00000:
            // BIC.W encoding: 11110 i 0 0001 S Rn | 0 imm3 Rd imm8
            // 0x00C00000 = 0x03 shifted left by 22 => Thumb mod-imm: i=0, imm3=0b101, imm8=0x03
            let bic_hw1: u16 = 0xF020 | ((rt as u16) & 0xF); // BIC, Rn=R12
            let bic_hw2: u16 = (0x05 << 12) | ((rt as u16) << 8) | 0x03;
            bytes.extend_from_slice(&bic_hw1.to_le_bytes());
            bytes.extend_from_slice(&bic_hw2.to_le_bytes());

            // ORR.W R12, R12, #(mode << 22)
            if mode != 0 {
                let orr_hw1: u16 = 0xF040 | ((rt as u16) & 0xF); // ORR, Rn=R12
                let orr_hw2: u16 = (0x05 << 12) | ((rt as u16) << 8) | (mode as u16);
                bytes.extend_from_slice(&orr_hw1.to_le_bytes());
                bytes.extend_from_slice(&orr_hw2.to_le_bytes());
            }

            // VMSR FPSCR, R12
            let vmsr = 0xEEE10A10 | (rt << 12);
            bytes.extend_from_slice(&vfp_to_thumb_bytes(vmsr));

            // VCVT.S32.F32 Sd, Sm — non-R variant (bit[7]=0), uses FPSCR rmode
            let vcvt_to_int = 0xEEBD0A40 | (d_s << 22) | (vd_s << 12) | (m_s << 5) | vm_s;
            bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt_to_int));

            // Restore FPSCR: clear rmode bits back to nearest (default)
            bytes.extend_from_slice(&vfp_to_thumb_bytes(vmrs));
            bytes.extend_from_slice(&bic_hw1.to_le_bytes());
            bytes.extend_from_slice(&bic_hw2.to_le_bytes());
            bytes.extend_from_slice(&vfp_to_thumb_bytes(vmsr));
        }

        // VCVT.F32.S32 Sd, Sd (convert integer result back to float)
        let (vd2, d2) = encode_sreg(sd_num);
        let vcvt_to_float = 0xEEB80A40 | (d2 << 22) | (vd2 << 12) | (d_s << 5) | vd_s;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt_to_float));

        Ok(bytes)
    }

    /// Encode F32 min/max as Thumb-2: VMOV + VCMP + VMRS + IT + VMOV
    fn encode_thumb_f32_minmax(
        &self,
        sd: &VfpReg,
        sn: &VfpReg,
        sm: &VfpReg,
        is_min: bool,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let sn_num = vfp_sreg_to_num(sn)?;
        let sm_num = vfp_sreg_to_num(sm)?;
        let sd_num = vfp_sreg_to_num(sd)?;

        // VMOV.F32 Sd, Sn
        let (vd, d) = encode_sreg(sd_num);
        let (vn, n) = encode_sreg(sn_num);
        let vmov_sn = 0xEEB00A40 | (d << 22) | (vd << 12) | (n << 5) | vn;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov_sn));

        // VCMP.F32 Sn, Sm
        let (vm, m) = encode_sreg(sm_num);
        let vcmp = 0xEEB40A40 | (n << 22) | (vn << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcmp));

        // VMRS APSR_nzcv, FPSCR
        bytes.extend_from_slice(&vfp_to_thumb_bytes(0xEEF1FA10));

        // IT GT (for min) or IT MI (for max)
        let cond: u16 = if is_min { 0xC } else { 0x4 };
        let it: u16 = 0xBF00 | (cond << 4) | 0x8;
        bytes.extend_from_slice(&it.to_le_bytes());

        // VMOV{cond}.F32 Sd, Sm — conditional VMOV in IT block
        let vmov_sm = 0xEEB00A40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov_sm));

        Ok(bytes)
    }

    /// Encode F32 copysign as Thumb-2
    /// Encode F32 copysign as Thumb-2, clobbering ONLY R12 (the reserved
    /// encoder scratch, #212), the flags, and Sd:
    ///
    ///   VMOV R12, Sm ; CMP R12, #0    (N flag = the sign bit)
    ///   VABS.F32 Sd, Sn               (magnitude, sign cleared)
    ///   IT MI ; VNEG.F32(MI) Sd, Sd
    ///
    /// Bit-exact on ±0.0/NaN-sign/±inf (VABS/VNEG are sign-bit-only edits).
    /// The R12 capture happens BEFORE Sd is written, so Sd aliasing Sn or Sm
    /// is safe. (The previous sequence staged the magnitude through R0 —
    /// clobbering a live allocator-owned value, the #615 class; caught while
    /// composing the F64 twin for #369.)
    fn encode_thumb_f32_copysign(&self, sd: &VfpReg, sn: &VfpReg, sm: &VfpReg) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        // VMOV R12, Sm (sign source bits)
        bytes.extend_from_slice(&vfp_to_thumb_bytes(encode_vmov_core_sreg(
            false,
            sm,
            &Reg::R12,
        )?));
        // CMP.W R12, #0 — N = bit31 (the sign, incl. -0.0 / -NaN).
        bytes.extend_from_slice(&0xF1BC_u16.to_le_bytes());
        bytes.extend_from_slice(&0x0F00_u16.to_le_bytes());
        // VABS.F32 Sd, Sn
        let sd_num = vfp_sreg_to_num(sd)?;
        let sn_num = vfp_sreg_to_num(sn)?;
        let (vd, d) = encode_sreg(sd_num);
        let (vn, n) = encode_sreg(sn_num);
        let vabs = 0xEEB00AC0 | (d << 22) | (vd << 12) | (n << 5) | vn;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vabs));
        // IT MI ; VNEG.F32(MI) Sd, Sd
        bytes.extend_from_slice(&0xBF48_u16.to_le_bytes());
        let vneg = 0xEEB10A40 | (d << 22) | (vd << 12) | (d << 5) | vd;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vneg));

        Ok(bytes)
    }

    /// Encode F64 comparison as Thumb-2: VCMP.F64 + VMRS + MOV #0 + IT + MOV #1
    fn encode_thumb_f64_compare(
        &self,
        rd: &Reg,
        dn: &VfpReg,
        dm: &VfpReg,
        cond_code: u32,
    ) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let rd_bits = reg_to_bits(rd);

        // #712-class fix (found at f64-phase-2 wiring, #369): the 16-bit
        // `MOVS Rd,#0` is FLAG-SETTING. The original order emitted it AFTER
        // `VMRS APSR_nzcv, FPSCR`, clobbering the N/Z/C/V flags the VMRS just
        // transferred, so the following `IT<cond>` read stale flags and every
        // f64 comparison silently returned 0 — the exact bug the f32 compare
        // encoder shipped with and #712 fixed. Same fix: materialize the `#0`
        // FIRST (its flag side effect is overwritten by the VMRS), then
        // VCMP+VMRS set the flags the IT consumes. Pure reorder — sizes
        // unchanged.

        // MOVS Rd, #0
        if rd_bits < 8 {
            let movs_zero: u16 = 0x2000 | ((rd_bits as u16) << 8);
            bytes.extend_from_slice(&movs_zero.to_le_bytes());
        } else {
            let hw1: u16 = 0xF04F;
            let hw2: u16 = (rd_bits as u16) << 8;
            bytes.extend_from_slice(&hw1.to_le_bytes());
            bytes.extend_from_slice(&hw2.to_le_bytes());
        }

        // VCMP.F64 Dn, Dm
        let dn_num = vfp_dreg_to_num(dn)?;
        let dm_num = vfp_dreg_to_num(dm)?;
        let (vd, d) = encode_dreg(dn_num);
        let (vm, m) = encode_dreg(dm_num);
        let vcmp = 0xEEB40B40 | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcmp));

        // VMRS APSR_nzcv, FPSCR (sets the flags the IT consumes)
        bytes.extend_from_slice(&vfp_to_thumb_bytes(0xEEF1FA10));

        // IT<cond>
        let it: u16 = 0xBF00 | ((cond_code as u16) << 4) | 0x8;
        bytes.extend_from_slice(&it.to_le_bytes());

        // MOV Rd, #1
        if rd_bits < 8 {
            let mov_one: u16 = 0x2001 | ((rd_bits as u16) << 8);
            bytes.extend_from_slice(&mov_one.to_le_bytes());
        } else {
            let hw1: u16 = 0xF04F;
            let hw2: u16 = ((rd_bits as u16) << 8) | 0x01;
            bytes.extend_from_slice(&hw1.to_le_bytes());
            bytes.extend_from_slice(&hw2.to_le_bytes());
        }

        Ok(bytes)
    }

    /// Encode F64 constant load as Thumb-2: MOVW+MOVT (lo32 into R0) + MOVW+MOVT (hi32 into R12) + VMOV Dd, R0, R12
    fn encode_thumb_f64_const(&self, dd: &VfpReg, value: f64) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let bits = value.to_bits();
        let lo32 = bits as u32;
        let hi32 = (bits >> 32) as u32;

        // MOVW R0, #lo16(lo32)
        let lo16 = lo32 & 0xFFFF;
        bytes.extend_from_slice(&self.encode_thumb32_movw_raw(0, lo16)?);

        // MOVT R0, #hi16(lo32)
        let hi16 = (lo32 >> 16) & 0xFFFF;
        bytes.extend_from_slice(&self.encode_thumb32_movt_raw(0, hi16)?);

        // MOVW R12, #lo16(hi32)
        let lo16 = hi32 & 0xFFFF;
        bytes.extend_from_slice(&self.encode_thumb32_movw_raw(12, lo16)?);

        // MOVT R12, #hi16(hi32)
        let hi16 = (hi32 >> 16) & 0xFFFF;
        bytes.extend_from_slice(&self.encode_thumb32_movt_raw(12, hi16)?);

        // VMOV Dd, R0, R12
        let vmov = encode_vmov_core_dreg(true, dd, &Reg::R0, &Reg::R12)?;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));

        Ok(bytes)
    }

    /// Encode VMOV Sd, Rm + VCVT.F64.S32/U32 Dd, Sd as Thumb-2
    /// Encode i32 → f64 conversion as Thumb-2. The integer stages through the
    /// DESTINATION's own low S-alias (`S(2d)`) — allocator-owned by
    /// definition — never S0 (which may hold a live value; the previous
    /// pseudo-op's S0 staging was the #615 class). Also fixes the SWAPPED
    /// signed/unsigned VCVT bases (bit7 = 1 is SIGNED — the same swap the f32
    /// twin had; latent here because f64.convert_i32_* was decode-dropped
    /// until #369): clang-verified vcvt.f64.s32 d1,s2 = eeb8 1bc1,
    /// vcvt.f64.u32 d1,s2 = eeb8 1b41.
    fn encode_thumb_f64_convert_i32(&self, dd: &VfpReg, rm: &Reg, signed: bool) -> Result<Vec<u8>> {
        let dd_num = vfp_dreg_to_num(dd)?;
        if dd_num > 7 {
            return Err(synth_core::Error::synthesis(format!(
                "F64ConvertI32: destination {dd:?} has no S-register alias \
                 (D8..D15) — the selector allocates only D0..D7"
            )));
        }
        let mut bytes = Vec::new();

        // VMOV S(2d), Rm — stage the integer in the destination's low word.
        let (vn_s, n_s) = encode_sreg(2 * dd_num);
        let rt = reg_to_bits(rm);
        let vmov = 0xEE000A10 | (vn_s << 16) | (rt << 12) | (n_s << 7);
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));

        // VCVT.F64.S32/U32 Dd, S(2d)
        let (vd, d) = encode_dreg(dd_num);
        let (vm, m) = encode_sreg(2 * dd_num);
        let base = if signed { 0xEEB80BC0 } else { 0xEEB80B40 };
        let vcvt = base | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt));

        Ok(bytes)
    }

    /// Encode VCVT.F64.F32 Dd, Sm as Thumb-2
    fn encode_thumb_f64_promote_f32(&self, dd: &VfpReg, sm: &VfpReg) -> Result<Vec<u8>> {
        let dd_num = vfp_dreg_to_num(dd)?;
        let sm_num = vfp_sreg_to_num(sm)?;
        let (vd, d) = encode_dreg(dd_num);
        let (vm, m) = encode_sreg(sm_num);

        let vcvt = 0xEEB70AC0 | (d << 22) | (vd << 12) | (m << 5) | vm;
        Ok(vfp_to_thumb_bytes(vcvt))
    }

    /// Encode VCVT.F32.F64 Sd, Dm (f32.demote_f64) as Thumb-2 — single
    /// instruction, round-to-nearest-even per FPSCR default, exactly WASM
    /// §4.3.3 demote (clang-verified: vcvt.f32.f64 s1,d2 = eef7 0bc2).
    fn encode_thumb_f32_demote_f64(&self, sd: &VfpReg, dm: &VfpReg) -> Result<Vec<u8>> {
        let sd_num = vfp_sreg_to_num(sd)?;
        let dm_num = vfp_dreg_to_num(dm)?;
        let (vd, d) = encode_sreg(sd_num);
        let (vm, m) = encode_dreg(dm_num);

        let vcvt = 0xEEB70BC0 | (d << 22) | (vd << 12) | (m << 5) | vm;
        Ok(vfp_to_thumb_bytes(vcvt))
    }

    /// Encode f64 → i32 truncation as Thumb-2 (round-toward-zero VCVT).
    ///
    /// The 32-bit result stages through the SOURCE's own low S-alias, `S(2m)`,
    /// clobbering half of an operand the selector has already popped. The
    /// overlapping write is well-defined: VCVT reads its source operand before
    /// writing (compilers emit `vcvt.f32.f64 s0, d0` routinely).
    ///
    /// # The one precondition, and who actually provides it
    ///
    /// `dm` must be a DEAD TEMP — never a pinned param/local home. That is the
    /// whole safety argument, and it is worth naming the guarantor precisely
    /// (#946): **`select_with_stack`** provides it, by copying a home into a
    /// fresh D-temp first. Visible in the shipped output for
    /// `(func (param f64) (result i32) (i32.trunc_f64_s (local.get 0)))`:
    ///
    /// ```text
    ///   vmov r1, r2, d0     ; read the param out of its AAPCS-VFP home D0
    ///   vmov d1, r1, r2     ; ...into a fresh D-temp
    ///   vcvt.s32.f64 s2, d1 ; convert from the TEMP, staging into its own S2
    /// ```
    ///
    /// `InstructionSelector::select` / `select_default` do NOT provide it —
    /// `alloc_vfp_dreg` is a bare round-robin `(n + 1) % 16` with no liveness
    /// or home test. That path is not reachable from `synth compile`
    /// (`arm_backend.rs` calls `select_with_stack` exclusively; the only
    /// non-test caller of `select` is `examples/compile_add.rs`), so this is
    /// not a live miscompile — but a caller reaching that `pub` API directly
    /// gets no such guarantee.
    ///
    /// # What this deliberately does NOT claim
    ///
    /// An earlier version of this comment said the staging register is "never
    /// S0, which may hold an unrelated live value (the #615 class)". **That is
    /// false**, and measurably so: for
    /// `(func (result i32) (i32.trunc_f64_s (f64.const 3.7)))` the shipped
    /// compiler emits `vcvt.s32.f64 s0, d0`.
    ///
    /// It is also unnecessary. S0 is only dangerous as an *unrelated* scratch;
    /// here it is always the low half of `dm` itself, which the precondition
    /// above already makes dead. Naming a guard the code does not have — and
    /// does not need — invites a future reader to lean on it. The dead-temp
    /// precondition is the only thing holding this up.
    fn encode_thumb_i32_trunc_f64(&self, rd: &Reg, dm: &VfpReg, signed: bool) -> Result<Vec<u8>> {
        let dm_num = vfp_dreg_to_num(dm)?;
        if dm_num > 7 {
            return Err(synth_core::Error::synthesis(format!(
                "I32TruncF64: source {dm:?} has no S-register alias \
                 (D8..D15) — the selector allocates only D0..D7"
            )));
        }
        let mut bytes = Vec::new();

        // VCVT.S32/U32.F64 S(2m), Dm (clang-verified:
        // vcvt.s32.f64 s1,d2 = eefd 0bc2 ; vcvt.u32.f64 s1,d2 = eefc 0bc2)
        let (vm, m) = encode_dreg(dm_num);
        let (vd_s, d_s) = encode_sreg(2 * dm_num);
        let base = if signed { 0xEEBD0BC0 } else { 0xEEBC0BC0 };
        let vcvt = base | (d_s << 22) | (vd_s << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt));

        // VMOV Rd, S(2m)
        let rt = reg_to_bits(rd);
        let vmov = 0xEE100A10 | (vd_s << 16) | (rt << 12) | (d_s << 7);
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));

        Ok(bytes)
    }

    /// Encode F64 rounding as a SINGLE Thumb-2 VRINT (FPv5 / cortex-m7dp).
    /// `mode` keeps the legacy FPSCR-RMode numbering of the callers —
    /// 0b00=nearest(ties-to-even)→VRINTN, 0b01=+inf(ceil)→VRINTP,
    /// 0b10=-inf(floor)→VRINTM, 0b11=zero(trunc)→VRINTZ — but the rounding
    /// mode is now ENCODED in the instruction, not smuggled through FPSCR.
    /// (The previous pseudo-op round-tripped through a 32-bit integer in S0:
    /// wrong for |x| >= 2^31, NaN/±inf collapsed to 0, -0.0 lost, and it
    /// CLOBBERED S0/R12 behind the allocator's back — the #615 class.)
    /// VRINT quietens an sNaN and preserves the sign of ±0.0/NaN per IEEE 754
    /// roundToIntegral, which is exactly WASM Core §4.3.3 f64.ceil/floor/
    /// trunc/nearest. VRINTN/P/M live in the FE "always-execute" space (never
    /// IT-conditional; none of these sequences emits them inside an IT block).
    fn encode_thumb_f64_rounding(&self, dd: &VfpReg, dm: &VfpReg, mode: u8) -> Result<Vec<u8>> {
        let dd_num = vfp_dreg_to_num(dd)?;
        let dm_num = vfp_dreg_to_num(dm)?;
        let (vd, d) = encode_dreg(dd_num);
        let (vm, m) = encode_dreg(dm_num);
        // clang-verified bases (thumbv7em, fpv5-d16):
        //   vrintn.f64 d1,d2 = feb9 1b42 ; vrintp = feba 1b42
        //   vrintm.f64 d1,d2 = febb 1b42 ; vrintz = eeb6 1bc2
        let base: u32 = match mode {
            0b00 => 0xFEB90B40, // VRINTN.F64 (round to nearest, ties to even)
            0b01 => 0xFEBA0B40, // VRINTP.F64 (round toward +inf)
            0b10 => 0xFEBB0B40, // VRINTM.F64 (round toward -inf)
            _ => 0xEEB60BC0,    // VRINTZ.F64 (round toward zero)
        };
        Ok(vfp_to_thumb_bytes(
            base | (d << 22) | (vd << 12) | (m << 5) | vm,
        ))
    }

    /// Encode F64 min/max as Thumb-2 with WASM Core §4.3.3 semantics:
    ///
    ///   VCMP.F64 Dn, Dm ; VMRS APSR_nzcv, FPSCR
    ///   VMINNM.F64/VMAXNM.F64 Dd, Dn, Dm      (FPv5; -0.0 < +0.0 ordered)
    ///   IT VS ; VADD.F64(VS) Dd, Dn, Dm       (unordered ⇒ NaN-propagating)
    ///
    /// VMINNM/VMAXNM alone are IEEE minNum/maxNum, which return the NUMBER
    /// when exactly one operand is NaN — WASM requires NaN. The VS-guarded
    /// VADD overwrites the result with a quiet NaN whenever the compare was
    /// unordered (either operand NaN); on the ordered path VMINNM/VMAXNM
    /// order -0.0 below +0.0, matching WASM's min(+0,-0) = -0 / max = +0.
    /// Clobbers ONLY Dd and the flags (the previous pseudo-op's ordered IT
    /// GT/MI select returned the WRONG operand for NaN and ±0 mixes).
    ///
    /// Ok-or-Err: `dd` must not alias `dn`/`dm` — the VS fix-up reads them
    /// AFTER VMINNM wrote `dd` (the selector always allocates a fresh
    /// destination while both sources are still marked live).
    fn encode_thumb_f64_minmax(
        &self,
        dd: &VfpReg,
        dn: &VfpReg,
        dm: &VfpReg,
        is_min: bool,
    ) -> Result<Vec<u8>> {
        if dd == dn || dd == dm {
            return Err(synth_core::Error::synthesis(format!(
                "F64{}: destination {dd:?} aliases a source ({dn:?},{dm:?}) — \
                 the unordered NaN fix-up would read a clobbered operand \
                 (compiler bug: the selector must allocate a fresh D-temp)",
                if is_min { "Min" } else { "Max" },
            )));
        }
        let mut bytes = Vec::new();
        let dd_num = vfp_dreg_to_num(dd)?;
        let dn_num = vfp_dreg_to_num(dn)?;
        let dm_num = vfp_dreg_to_num(dm)?;
        let (vd, d) = encode_dreg(dd_num);
        let (vn, n) = encode_dreg(dn_num);
        let (vm, m) = encode_dreg(dm_num);

        // VCMP.F64 Dn, Dm (clang-verified: vcmp.f64 d2,d3 = eeb4 2b43)
        let vcmp = 0xEEB40B40 | (n << 22) | (vn << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcmp));
        // VMRS APSR_nzcv, FPSCR
        bytes.extend_from_slice(&vfp_to_thumb_bytes(0xEEF1FA10));
        // VMINNM.F64 / VMAXNM.F64 Dd, Dn, Dm (clang-verified:
        // vminnm.f64 d1,d2,d3 = fe82 1b43 ; vmaxnm = fe82 1b03)
        let base: u32 = if is_min { 0xFE800B40 } else { 0xFE800B00 };
        let vnm = base | (d << 22) | (vn << 16) | (vd << 12) | (n << 7) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vnm));
        // IT VS (unordered ⇒ at least one NaN operand)
        bytes.extend_from_slice(&0xBF68_u16.to_le_bytes());
        // VADD.F64(VS) Dd, Dn, Dm — NaN + x propagates a quiet NaN
        let vadd = 0xEE300B00 | (d << 22) | (vn << 16) | (vd << 12) | (n << 7) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vadd));

        Ok(bytes)
    }

    /// Encode F64 copysign as Thumb-2, clobbering ONLY R12 (the reserved
    /// encoder scratch, #212), the flags, and Dd:
    ///
    ///   VMOV R12, S(2m+1)   (high word of the SIGN source Dm)
    ///   CMP  R12, #0        (N flag = the sign bit)
    ///   VABS.F64 Dd, Dn     (magnitude, sign cleared)
    ///   IT MI ; VNEG.F64(MI) Dd, Dd
    ///
    /// Bit-exact on ±0.0/NaN-sign/±inf (VABS/VNEG are sign-bit-only edits).
    /// The R12 capture happens BEFORE Dd is written, so Dd aliasing Dn or Dm
    /// is safe. (The previous pseudo-op clobbered R0/R1/R2 behind the
    /// allocator's back — the #615 class.)
    fn encode_thumb_f64_copysign(&self, dd: &VfpReg, dn: &VfpReg, dm: &VfpReg) -> Result<Vec<u8>> {
        let dm_num = vfp_dreg_to_num(dm)?;
        if dm_num > 7 {
            return Err(synth_core::Error::synthesis(format!(
                "F64Copysign: sign source {dm:?} has no S-register alias \
                 (D8..D15) — the selector allocates only D0..D7"
            )));
        }
        let mut bytes = Vec::new();
        // VMOV R12, S(2m+1) — the sign source's high word.
        let (vn_s, n_s) = encode_sreg(2 * dm_num + 1);
        let vmov = 0xEE100A10 | (vn_s << 16) | (12 << 12) | (n_s << 7);
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));
        // CMP R12, #0 (T2: CMP.W R12, #0) — N = bit31 of the sign word.
        bytes.extend_from_slice(&0xF1BC_u16.to_le_bytes());
        bytes.extend_from_slice(&0x0F00_u16.to_le_bytes());
        // VABS.F64 Dd, Dn
        let dd_num = vfp_dreg_to_num(dd)?;
        let dn_num = vfp_dreg_to_num(dn)?;
        let (vd, d) = encode_dreg(dd_num);
        let (vn, n) = encode_dreg(dn_num);
        let vabs = 0xEEB00BC0 | (d << 22) | (vd << 12) | (n << 5) | vn;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vabs));
        // IT MI ; VNEG.F64(MI) Dd, Dd
        bytes.extend_from_slice(&0xBF48_u16.to_le_bytes());
        let vneg = 0xEEB10B40 | (d << 22) | (vd << 12) | (d << 5) | vd;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vneg));

        Ok(bytes)
    }

    /// Encode VCVT.S32/U32.F32 + VMOV as Thumb-2
    fn encode_thumb_i32_trunc_f32(&self, rd: &Reg, sm: &VfpReg, signed: bool) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();

        let sm_num = vfp_sreg_to_num(sm)?;
        let (vd, d) = encode_sreg(sm_num);
        let (vm, m) = encode_sreg(sm_num);
        let base = if signed { 0xEEBD0AC0 } else { 0xEEBC0AC0 };
        let vcvt = base | (d << 22) | (vd << 12) | (m << 5) | vm;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vcvt));

        // VMOV Rd, Sm
        let vmov = encode_vmov_core_sreg(false, sm, rd)?;
        bytes.extend_from_slice(&vfp_to_thumb_bytes(vmov));

        Ok(bytes)
    }

    // === Thumb-2 32-bit encoding helpers ===

    /// Encode Thumb-2 32-bit ADD with immediate
    fn encode_thumb32_add(&self, rd: &Reg, rn: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rn_bits = reg_to_bits(rn);

        // The `i:imm3:imm8` field is split the same way for both forms.
        let i_bit = (imm >> 11) & 1;
        let imm3 = (imm >> 8) & 0x7;
        let imm8 = imm & 0xFF;

        let hw1_base = if imm <= 0xFF {
            // ADD.W (T3): the field is a ThumbExpandImm modified immediate. For
            // imm <= 0xFF (i:imm3 = 0000) it is the zero-extended byte, which is
            // correct — keep this form so existing encodings stay bit-identical.
            0xF100
        } else if imm <= 0xFFF {
            // ADDW (T4): a PLAIN 12-bit immediate (0..4095) — no ThumbExpandImm.
            // This is what makes `add sp, sp, #frame` correct for frame sizes
            // >= 256, which ADD.W (T3) would silently mis-encode (e.g. #256 -> #0).
            0xF200
        } else {
            return Err(synth_core::Error::synthesis(
                "ADD immediate > 0xFFF (4095) requires a multi-instruction sequence (not supported)",
            ));
        };

        let hw1: u16 = (hw1_base | (i_bit << 10) | rn_bits) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit SUB with immediate
    fn encode_thumb32_sub(&self, rd: &Reg, rn: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rn_bits = reg_to_bits(rn);

        let i_bit = (imm >> 11) & 1;
        let imm3 = (imm >> 8) & 0x7;
        let imm8 = imm & 0xFF;

        let hw1_base = if imm <= 0xFF {
            // SUB.W (T3) modified immediate — correct for the zero-extended byte
            // (imm <= 0xFF). Kept bit-identical for existing encodings.
            0xF1A0
        } else if imm <= 0xFFF {
            // SUBW (T4): plain 12-bit immediate (0..4095). Makes
            // `sub sp, sp, #frame` correct for frame sizes >= 256.
            0xF2A0
        } else {
            return Err(synth_core::Error::synthesis(
                "SUB immediate > 0xFFF (4095) requires a multi-instruction sequence (not supported)",
            ));
        };

        let hw1: u16 = (hw1_base | (i_bit << 10) | rn_bits) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit ADDS with immediate (sets flags)
    fn encode_thumb32_adds(&self, rd: &Reg, rn: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rn_bits = reg_to_bits(rn);

        // ADDS.W (flag-setting) has only the modified-immediate form — error on
        // an un-encodable value rather than silently add the wrong constant.
        let field = try_thumb_expand_imm(imm).ok_or_else(|| {
            synth_core::Error::synthesis(
                "ADDS immediate is not a valid ThumbExpandImm — materialize into a register",
            )
        })?;
        let i_bit = (field >> 11) & 1;
        let imm3 = (field >> 8) & 0x7;
        let imm8 = field & 0xFF;

        // ADDS.W Rd, Rn, #imm (with S=1)
        // First halfword: 1111 0 i 0 1000 1 Rn = F110 | i<<10 | Rn
        let hw1: u16 = (0xF110 | (i_bit << 10) | rn_bits) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit SUBS with immediate (sets flags)
    fn encode_thumb32_subs(&self, rd: &Reg, rn: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rn_bits = reg_to_bits(rn);

        // SUBS.W (flag-setting) has only the modified-immediate form — error on
        // an un-encodable value rather than silently subtract the wrong constant.
        let field = try_thumb_expand_imm(imm).ok_or_else(|| {
            synth_core::Error::synthesis(
                "SUBS immediate is not a valid ThumbExpandImm — materialize into a register",
            )
        })?;
        let i_bit = (field >> 11) & 1;
        let imm3 = (field >> 8) & 0x7;
        let imm8 = field & 0xFF;

        // SUBS.W Rd, Rn, #imm (with S=1)
        // First halfword: 1111 0 i 0 1101 1 Rn = F1B0 | i<<10 | Rn
        let hw1: u16 = (0xF1B0 | (i_bit << 10) | rn_bits) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit MOVW (16-bit immediate)
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires rd <= R14
    /// ensures result.len() == 4
    /// ensures (imm & 0xFFFF) can be reconstructed from the encoding
    /// ```
    fn encode_thumb32_movw(&self, rd: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        reg_bits_checked(rd_bits)?;
        let imm16 = imm & 0xFFFF;

        // MOVW Rd, #imm16
        // 1111 0 i 10 0 1 0 0 imm4 | 0 imm3 Rd imm8
        let imm4 = (imm16 >> 12) & 0xF;
        let i_bit = (imm16 >> 11) & 1;
        let imm3 = (imm16 >> 8) & 0x7;
        let imm8 = imm16 & 0xFF;

        let hw1: u16 = (0xF240 | (i_bit << 10) | imm4) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd_bits << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        encoding_contracts::verify_thumb32(&bytes);
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit shift with immediate
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires rd <= R14, rm <= R14
    /// ensures result.len() == 4
    /// ```
    fn encode_thumb32_shift(
        &self,
        rd: &Reg,
        rm: &Reg,
        shift: u32,
        shift_type: u8,
    ) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rm_bits = reg_to_bits(rm);
        reg_bits_checked(rd_bits)?;
        reg_bits_checked(rm_bits)?;
        let imm5 = shift & 0x1F;
        let imm2 = imm5 & 0x3;
        let imm3 = (imm5 >> 2) & 0x7;

        // MOV.W Rd, Rm, <shift> #imm
        // EA4F 0 imm3 Rd imm2 type Rm
        let hw1: u16 = 0xEA4F;
        let hw2: u16 =
            ((imm3 << 12) | (rd_bits << 8) | (imm2 << 6) | ((shift_type as u32) << 4) | rm_bits)
                as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit shift by register
    /// Encoding: 11111010 0xx0 Rn | 1111 Rd 0000 Rm
    /// shift_type: 00=LSL, 01=LSR, 10=ASR, 11=ROR
    fn encode_thumb32_shift_reg(
        &self,
        rd: &Reg,
        rn: &Reg,
        rm: &Reg,
        shift_type: u8,
    ) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rn_bits = reg_to_bits(rn);
        let rm_bits = reg_to_bits(rm);

        // hw1: 1111 1010 0xx0 Rn
        let hw1: u16 = (0xFA00 | ((shift_type as u32) << 5) | rn_bits) as u16;
        // hw2: 1111 Rd 0000 Rm
        let hw2: u16 = (0xF000 | (rd_bits << 8) | rm_bits) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit CMP with immediate
    fn encode_thumb32_cmp_imm(&self, rn: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rn_bits = reg_to_bits(rn);

        // CMP.W has only the modified-immediate form (no plain-imm12 like ADDW),
        // so an un-encodable immediate MUST be materialized into a register by
        // the selector. Error rather than silently compare the wrong constant.
        let field = try_thumb_expand_imm(imm).ok_or_else(|| {
            synth_core::Error::synthesis(
                "CMP immediate is not a valid ThumbExpandImm — materialize into a register",
            )
        })?;
        let i_bit = (field >> 11) & 1;
        let imm3 = (field >> 8) & 0x7;
        let imm8 = field & 0xFF;

        // CMP.W Rn, #imm
        let hw1: u16 = (0xF1B0 | (i_bit << 10) | rn_bits) as u16;
        let hw2: u16 = ((imm3 << 12) | 0x0F00 | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// #372/#382: resolve the base register AND residual immediate offset for an
    /// `I64Ldr`/`I64Str` whose address may carry an index register. Returns
    /// `(base, low_offset)`; the caller accesses the halves at `[base,
    /// #low_offset]` and `[base, #low_offset + 4]`.
    ///
    /// - Frame access (no `offset_reg`, e.g. a spilled local at `[SP, #off]`):
    ///   returns `(addr.base, off)` and emits NOTHING — byte-identical.
    /// - Memory access (`reg_imm(R11, addr, offset)` = `R11 + addr + offset`)
    ///   with `offset + 4 <= 0xFFF`: emits `ADD.W ip, base, index` and returns
    ///   `(ip, offset)`, folding `offset`/`offset+4` into the halves' imm12.
    ///   Byte-identical to the pre-#382 (#372) behavior.
    /// - Memory access with `offset + 4 > 0xFFF`: the imm12 form cannot hold the
    ///   high half's offset, so `encode_thumb32_ldr`'s `check_ldst_imm12` (#259)
    ///   rightly refused it and the WHOLE function was skipped (#382). Instead
    ///   MATERIALIZE the offset into the base: `ADD ip, index, #offset` (against
    ///   the read-only INDEX register, so `encode_thumb32_add_imm` never trips its
    ///   `rd==rn==R12` alias trap), then `ADD.W ip, ip, base` (+ R11), and return
    ///   `(ip, 0)` so the halves use `[ip, #0]` / `[ip, #4]`.
    ///
    /// The effective address is fully materialized into `ip` BEFORE the halves
    /// are accessed, so an `rdlo` aliasing the index register is safe.
    ///
    /// RQ-63-ARMI64OFF (#1165): the wasm memarg is unsigned and reaches the
    /// encoder through the selector's `as i32` cast, so a memarg `>= 2^31`
    /// arrives NEGATIVE. It is read back as `u32` (lossless) and the
    /// materialization carries the full 32 bits — `base + index + offset (mod
    /// 2^32)`, the arithmetic the Thumb-2 word path (`encode_thumb32_add_imm`)
    /// and the software bounds guard already use for the same memarg. This
    /// used to CLAMP a negative offset to 0, so `i64.load offset=0xfffffff8`
    /// silently read `[R11 + addr]` — a wrong address, and a divergence from
    /// the i32 form of the same memarg. A FRAME access (no index) with an
    /// out-of-range or negative offset is refused by `check_ldst_imm12` in the
    /// halves — loud, never clamped.
    fn i64_effective_base(&self, bytes: &mut Vec<u8>, addr: &MemAddr) -> Result<(Reg, u32)> {
        let offset = addr.offset as u32;
        match addr.offset_reg {
            Some(idx) => {
                let ip = Reg::R12;
                // The high half sits at +4, which must itself fit imm12.
                if offset > 0xFFB {
                    // Large static offset (#382): fold it (and R11) into ip so the
                    // imm12 halves stay in range instead of skipping the function.
                    // ADD ip, index, #offset  (index != ip → no add_imm alias trap)
                    bytes.extend_from_slice(&self.encode_thumb32_add_imm(&ip, &idx, offset)?);
                    // ADD.W ip, ip, base  (+ R11)
                    bytes.extend_from_slice(&self.encode_thumb32_add_reg_raw(
                        reg_to_bits(&ip),
                        reg_to_bits(&ip),
                        reg_to_bits(&addr.base),
                    )?);
                    Ok((ip, 0))
                } else {
                    // ADD.W ip, addr.base, idx  (Thumb-2, byte-verified vs as)
                    let hw1: u16 = 0xEB00 | reg_to_bits(&addr.base) as u16;
                    let hw2: u16 = 0x0C00 | reg_to_bits(&idx) as u16;
                    bytes.extend_from_slice(&hw1.to_le_bytes());
                    bytes.extend_from_slice(&hw2.to_le_bytes());
                    Ok((ip, offset))
                }
            }
            None => Ok((addr.base, offset)),
        }
    }

    /// Encode Thumb-2 32-bit LDR
    fn encode_thumb32_ldr(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);

        // LDR.W Rd, [Rn, #imm12]
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF8D0 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit STR
    fn encode_thumb32_str(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);

        // STR.W Rd, [Rn, #imm12]
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF8C0 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDR with register offset: LDR.W Rd, [Rn, Rm]
    fn encode_thumb32_ldr_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);

        // LDR.W Rd, [Rn, Rm, LSL #0]
        // Encoding: 1111 1000 0101 Rn | Rt 0000 00 imm2 Rm
        // imm2 = 00 for no shift (LSL #0)
        let hw1: u16 = (0xF850 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit STR with register offset: STR.W Rd, [Rn, Rm]
    fn encode_thumb32_str_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);

        // STR.W Rd, [Rn, Rm, LSL #0]
        // Encoding: 1111 1000 0100 Rn | Rt 0000 00 imm2 Rm
        // imm2 = 00 for no shift (LSL #0)
        let hw1: u16 = (0xF840 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    // === Sub-word load/store Thumb-2 encoding helpers ===

    /// Encode Thumb-2 32-bit LDRB with immediate: LDRB.W Rd, [Rn, #imm12]
    fn encode_thumb32_ldrb_imm(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        // LDRB.W Rd, [Rn, #imm12]: 1111 1000 1001 Rn | Rt imm12
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF890 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRB with register: LDRB.W Rd, [Rn, Rm]
    fn encode_thumb32_ldrb_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);
        // LDRB.W Rd, [Rn, Rm, LSL #0]: 1111 1000 0001 Rn | Rt 0000 00 imm2 Rm
        let hw1: u16 = (0xF810 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRSB with immediate: LDRSB.W Rd, [Rn, #imm12]
    fn encode_thumb32_ldrsb_imm(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        // LDRSB.W Rd, [Rn, #imm12]: 1111 1001 1001 Rn | Rt imm12
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF990 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRSB with register: LDRSB.W Rd, [Rn, Rm]
    fn encode_thumb32_ldrsb_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);
        // LDRSB.W Rd, [Rn, Rm, LSL #0]: 1111 1001 0001 Rn | Rt 0000 00 imm2 Rm
        let hw1: u16 = (0xF910 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRH with immediate: LDRH.W Rd, [Rn, #imm12]
    fn encode_thumb32_ldrh_imm(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        // LDRH.W Rd, [Rn, #imm12]: 1111 1000 1011 Rn | Rt imm12
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF8B0 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRH with register: LDRH.W Rd, [Rn, Rm]
    fn encode_thumb32_ldrh_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);
        // LDRH.W Rd, [Rn, Rm, LSL #0]: 1111 1000 0011 Rn | Rt 0000 00 imm2 Rm
        let hw1: u16 = (0xF830 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRSH with immediate: LDRSH.W Rd, [Rn, #imm12]
    fn encode_thumb32_ldrsh_imm(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        // LDRSH.W Rd, [Rn, #imm12]: 1111 1001 1011 Rn | Rt imm12
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF9B0 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LDRSH with register: LDRSH.W Rd, [Rn, Rm]
    fn encode_thumb32_ldrsh_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);
        // LDRSH.W Rd, [Rn, Rm, LSL #0]: 1111 1001 0011 Rn | Rt 0000 00 imm2 Rm
        let hw1: u16 = (0xF930 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit STRB with immediate: STRB.W Rd, [Rn, #imm12]
    fn encode_thumb32_strb_imm(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        // STRB.W Rd, [Rn, #imm12]: 1111 1000 1000 Rn | Rt imm12
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF880 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit STRB with register: STRB.W Rd, [Rn, Rm]
    fn encode_thumb32_strb_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);
        // STRB.W Rd, [Rn, Rm, LSL #0]: 1111 1000 0000 Rn | Rt 0000 00 imm2 Rm
        let hw1: u16 = (0xF800 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit STRH with immediate: STRH.W Rd, [Rn, #imm12]
    fn encode_thumb32_strh_imm(&self, rd: &Reg, base: &Reg, offset: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        // STRH.W Rd, [Rn, #imm12]: 1111 1000 1010 Rn | Rt imm12
        check_ldst_imm12(offset)?;
        let hw1: u16 = (0xF8A0 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | (offset & 0xFFF)) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit STRH with register: STRH.W Rd, [Rn, Rm]
    fn encode_thumb32_strh_reg(&self, rd: &Reg, base: &Reg, offset_reg: &Reg) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let base_bits = reg_to_bits(base);
        let rm_bits = reg_to_bits(offset_reg);
        // STRH.W Rd, [Rn, Rm, LSL #0]: 1111 1000 0010 Rn | Rt 0000 00 imm2 Rm
        let hw1: u16 = (0xF820 | base_bits) as u16;
        let hw2: u16 = ((rd_bits << 12) | rm_bits) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit ADD with immediate: ADD.W Rd, Rn, #imm
    fn encode_thumb32_add_imm(&self, rd: &Reg, rn: &Reg, imm: u32) -> Result<Vec<u8>> {
        let rd_bits = reg_to_bits(rd);
        let rn_bits = reg_to_bits(rn);

        // In-range immediates (<= 0xFFF) delegate to `encode_thumb32_add`,
        // which picks the correct form per value:
        //   - imm <= 0xFF  -> ADD.W (T3). Its `i:imm3:imm8` field is a
        //     ThumbExpandImm MODIFIED immediate — raw == expanded only here.
        //   - 0x100..=0xFFF -> ADDW (T4, 0xF200): a PLAIN 12-bit immediate.
        //
        // #681: this function used to pack the raw value into the T3 field for
        // ALL imm <= 0xFFF. ThumbExpandImm(0x200) = 0 and ThumbExpandImm(0x400)
        // = 0x8000_0000, so every dynamic-address load/store with a static
        // offset in 0x100..=0xFFF silently computed a WRONG address — and in
        // --safety-bounds software the guard checked the intended address while
        // the access used the mis-encoded one (bounds bypass). Same
        // ThumbExpandImm raw-packing class as #253/#255, reached via #382.
        if imm <= 0xFFF {
            self.encode_thumb32_add(rd, rn, imm)
        } else {
            // Out-of-range immediate (> 0xFFF): materialize it into a scratch
            // register, then ADD.W Rd, Rn, scratch. This is the #180/#185
            // "encoder must produce a legal sequence, not assert" class — see #350.
            //
            // Scratch choice (must NEVER equal Rn, or Rn would be clobbered before
            // the ADD reads it):
            //   - rd != rn  => use rd itself (rn is untouched, since rd != rn).
            //   - rd == rn  => use R12/IP (the reserved encoder scratch). rd/rn are
            //                  never R12 (R12 is non-allocatable), so it can't alias.
            //
            // The materialized value is the same whether or not MOVT is emitted, so
            // the byte length depends only on `imm` (and rd==rn) — the size probe and
            // the final emit therefore agree (mandatory: the function is encoded twice).
            let scratch: u32 = if rd_bits == rn_bits {
                12 // R12/IP — in-place add, can't use rd because rd == rn
            } else {
                rd_bits // rn is preserved because rd != rn
            };
            // Invariant: the scratch must never alias Rn (would clobber it before
            // the ADD reads it). Unreachable in real codegen (rd/rn are never R12,
            // which is reserved encoder scratch), but the encoder is also driven by
            // the `encoder_no_panic` fuzz harness with ARBITRARY registers — incl.
            // rd==rn==R12, which makes scratch (R12) alias Rn. The encoder contract
            // (#180/#185) is Ok-or-Err, never a panic, so return a typed error
            // instead of asserting. #350 follow-up.
            if scratch == rn_bits {
                return Err(synth_core::Error::synthesis(format!(
                    "ADD #imm: cannot lower #{imm:#x} for Rd==Rn==R12 — no free scratch \
                     register (R12 is the reserved encoder scratch and aliases Rn here)"
                )));
            }

            let lo16 = imm & 0xFFFF;
            let hi16 = (imm >> 16) & 0xFFFF;

            let mut bytes = self.encode_thumb32_movw_raw(scratch, lo16)?;
            if hi16 != 0 {
                bytes.extend_from_slice(&self.encode_thumb32_movt_raw(scratch, hi16)?);
            }
            bytes.extend_from_slice(&self.encode_thumb32_add_reg_raw(rd_bits, rn_bits, scratch)?);
            Ok(bytes)
        }
    }

    // === Raw encoding helpers for POPCNT (take register numbers directly) ===

    /// Encode Thumb-2 32-bit MOVW (16-bit immediate) - raw version
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires rd <= 14, imm16 <= 0xFFFF
    /// ensures result.len() == 4
    /// ```
    fn encode_thumb32_movw_raw(&self, rd: u32, imm16: u32) -> Result<Vec<u8>> {
        reg_bits_checked(rd)?;
        encoding_contracts::verify_imm16(imm16);
        // MOVW Rd, #imm16
        // 1111 0 i 10 0 1 0 0 imm4 | 0 imm3 Rd imm8
        let imm16 = imm16 & 0xFFFF;
        let imm4 = (imm16 >> 12) & 0xF;
        let i_bit = (imm16 >> 11) & 1;
        let imm3 = (imm16 >> 8) & 0x7;
        let imm8 = imm16 & 0xFF;

        let hw1: u16 = (0xF240 | (i_bit << 10) | imm4) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        encoding_contracts::verify_thumb32(&bytes);
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit MOVT (move top 16 bits) - raw version
    ///
    /// # Contract (Verus-style)
    /// ```text
    /// requires rd <= 14, imm16 <= 0xFFFF
    /// ensures result.len() == 4
    /// ```
    fn encode_thumb32_movt_raw(&self, rd: u32, imm16: u32) -> Result<Vec<u8>> {
        reg_bits_checked(rd)?;
        encoding_contracts::verify_imm16(imm16);
        // MOVT Rd, #imm16
        // 1111 0 i 10 1 1 0 0 imm4 | 0 imm3 Rd imm8
        let imm16 = imm16 & 0xFFFF;
        let imm4 = (imm16 >> 12) & 0xF;
        let i_bit = (imm16 >> 11) & 1;
        let imm3 = (imm16 >> 8) & 0x7;
        let imm8 = imm16 & 0xFF;

        let hw1: u16 = (0xF2C0 | (i_bit << 10) | imm4) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        encoding_contracts::verify_thumb32(&bytes);
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit LSR (logical shift right) with immediate - raw version
    fn encode_thumb32_lsr_raw(&self, rd: u32, rm: u32, shift: u32) -> Result<Vec<u8>> {
        // MOV.W Rd, Rm, LSR #imm
        // EA4F 0 imm3 Rd imm2 01 Rm
        let imm5 = shift & 0x1F;
        let imm2 = imm5 & 0x3;
        let imm3 = (imm5 >> 2) & 0x7;

        let hw1: u16 = 0xEA4F;
        let hw2: u16 = ((imm3 << 12) | (rd << 8) | (imm2 << 6) | (0b01 << 4) | rm) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit AND with immediate - raw version
    fn encode_thumb32_and_imm_raw(&self, rd: u32, rn: u32, imm: u32) -> Result<Vec<u8>> {
        // AND.W Rd, Rn, #<modified_immediate>
        // F0 00 Rn | 0 imm3 Rd imm8
        //
        // #681 class audit: the field is a ThumbExpandImm modified immediate,
        // not a raw value. The only current caller (POPCNT final mask) passes
        // 0x3F, which expands to itself — the gate is byte-identical today and
        // closes the raw-packing landmine for any future caller.
        let field = try_thumb_expand_imm(imm).ok_or_else(|| {
            synth_core::Error::synthesis(
                "AND immediate is not a valid ThumbExpandImm — materialize into a register",
            )
        })?;
        let i_bit = (field >> 11) & 1;
        let imm3 = (field >> 8) & 0x7;
        let imm8 = field & 0xFF;

        let hw1: u16 = (0xF000 | (i_bit << 10) | rn) as u16;
        let hw2: u16 = ((imm3 << 12) | (rd << 8) | imm8) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit SUB (register) - raw version
    fn encode_thumb32_sub_reg_raw(&self, rd: u32, rn: u32, rm: u32) -> Result<Vec<u8>> {
        // SUB.W Rd, Rn, Rm
        // EBA0 Rn | 0 Rd 00 00 Rm
        let hw1: u16 = (0xEBA0 | rn) as u16;
        let hw2: u16 = ((rd << 8) | rm) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit ADD (register) - raw version
    fn encode_thumb32_add_reg_raw(&self, rd: u32, rn: u32, rm: u32) -> Result<Vec<u8>> {
        // ADD.W Rd, Rn, Rm
        // EB00 Rn | 0 Rd 00 00 Rm
        let hw1: u16 = (0xEB00 | rn) as u16;
        let hw2: u16 = ((rd << 8) | rm) as u16;

        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit ADDS (register, flag-setting) - raw version.
    /// Used as the high-register fallback for `ArmOp::Adds` (i64 low-word add)
    /// so R8-R11 pair operands don't overflow the 16-bit field — #178/#180.
    fn encode_thumb32_adds_reg_raw(&self, rd: u32, rn: u32, rm: u32) -> Result<Vec<u8>> {
        // ADDS.W Rd, Rn, Rm (T3, S=1): EB10 Rn | 0 Rd 00 00 Rm
        let hw1: u16 = (0xEB10 | rn) as u16;
        let hw2: u16 = ((rd << 8) | rm) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode Thumb-2 32-bit SUBS (register, flag-setting) - raw version.
    /// High-register fallback for `ArmOp::Subs` (i64 low-word subtract) — #178/#180.
    fn encode_thumb32_subs_reg_raw(&self, rd: u32, rn: u32, rm: u32) -> Result<Vec<u8>> {
        // SUBS.W Rd, Rn, Rm (T3, S=1): EBB0 Rn | 0 Rd 00 00 Rm
        let hw1: u16 = (0xEBB0 | rn) as u16;
        let hw2: u16 = ((rd << 8) | rm) as u16;
        let mut bytes = hw1.to_le_bytes().to_vec();
        bytes.extend_from_slice(&hw2.to_le_bytes());
        Ok(bytes)
    }

    /// Encode a sequence of ARM instructions
    pub fn encode_sequence(&self, ops: &[ArmOp]) -> Result<Vec<u8>> {
        let mut code = Vec::new();

        for op in ops {
            let encoded = self.encode(op)?;
            code.extend_from_slice(&encoded);
        }

        Ok(code)
    }
}

/// RQ-91-M0FLAGS (#1301): the flag-PRESERVING twin of a flag-setting
/// variant, for the A32 encoder (which sets the S bit on the twin's word).
/// Refuses the shift amounts the twin would encode as a different shift.
fn flag_preserving_twin(op: &ArmOp) -> Result<ArmOp> {
    let bad = |why: &str| {
        Err(synth_core::Error::synthesis(format!(
            "{op:?}: {why} (RQ-91-M0FLAGS, #1301)"
        )))
    };
    Ok(match op {
        ArmOp::Movs { rd, op2 } => ArmOp::Mov {
            rd: *rd,
            op2: op2.clone(),
        },
        ArmOp::Mvns { rd, op2 } => ArmOp::Mvn {
            rd: *rd,
            op2: op2.clone(),
        },
        ArmOp::Ands { rd, rn, op2 } => ArmOp::And {
            rd: *rd,
            rn: *rn,
            op2: op2.clone(),
        },
        ArmOp::Orrs { rd, rn, op2 } => ArmOp::Orr {
            rd: *rd,
            rn: *rn,
            op2: op2.clone(),
        },
        ArmOp::Eors { rd, rn, op2 } => ArmOp::Eor {
            rd: *rd,
            rn: *rn,
            op2: op2.clone(),
        },
        ArmOp::Lsls { rd, rn, shift } if *shift <= 31 => ArmOp::Lsl {
            rd: *rd,
            rn: *rn,
            shift: *shift,
        },
        ArmOp::Lsrs { rd, rn, shift } if (1..=32).contains(shift) => ArmOp::Lsr {
            rd: *rd,
            rn: *rn,
            shift: *shift,
        },
        ArmOp::Asrs { rd, rn, shift } if (1..=32).contains(shift) => ArmOp::Asr {
            rd: *rd,
            rn: *rn,
            shift: *shift,
        },
        ArmOp::Lsls { .. } | ArmOp::Lsrs { .. } | ArmOp::Asrs { .. } => {
            return bad("shift amount out of range (LSLS 0..=31, LSRS/ASRS 1..=32)");
        }
        _ => return bad("not a flag-setting variant"),
    })
}

/// Convert register to bit encoding (0-15)
/// Reverse of the ARMv7-M `ThumbExpandImm`: given a 32-bit immediate, return the
/// 12-bit `i:imm3:imm8` field if it is a representable modified immediate, else
/// `None` (the caller must materialize the value into a register). This is the
/// shared correct path for the data-processing immediate encoders — without it
/// they pack raw bits and silently mis-encode any value `> 0xFF` that isn't a
/// modified immediate (the silent-miscompile class behind #251/#253/#255).
fn try_thumb_expand_imm(value: u32) -> Option<u32> {
    // i:imm3 = 0000 → 8-bit value, zero-extended (00000000 00000000 00000000 XY).
    if value <= 0xFF {
        return Some(value);
    }
    let b0 = value & 0xFF; // byte 0
    let b1 = (value >> 8) & 0xFF; // byte 1
    // 0x00XY00XY (i:imm3 = 0001) — XY in bytes 0 and 2
    if value == (b0 << 16) | b0 {
        return Some(0x100 | b0);
    }
    // 0xXY00XY00 (i:imm3 = 0010) — XY in bytes 1 and 3
    if value == (b1 << 24) | (b1 << 8) {
        return Some(0x200 | b1);
    }
    // 0xXYXYXYXY (i:imm3 = 0011) — XY in all four bytes
    if value == (b0 << 24) | (b0 << 16) | (b0 << 8) | b0 {
        return Some(0x300 | b0);
    }
    // An 8-bit value with bit 7 set, rotated right by 8..=31. `rotate_left(rot)`
    // undoes the encoded right rotation; if the result is `1bbbbbbb` (0x80..=0xFF)
    // the value is representable. imm12[11:7] = rot, imm12[6:0] = low 7 bits.
    for rot in 8..=31u32 {
        let unrot = value.rotate_left(rot);
        if (0x80..=0xFF).contains(&unrot) {
            return Some((rot << 7) | (unrot & 0x7F));
        }
    }
    None
}

/// Guard a Thumb-2 `LDR/STR Rd, [Rn, #imm12]` offset. The imm12 form supports
/// `0..=4095`; a larger offset must be materialized into a register by the
/// selector (register-offset addressing). Returning `Err` rather than silently
/// masking `offset & 0xFFF` closes the wrong-address miscompile class (#259,
/// the load/store sibling of #253/#255).
fn check_ldst_imm12(offset: u32) -> Result<()> {
    if offset > 0xFFF {
        Err(synth_core::Error::synthesis(
            "load/store immediate offset > 0xFFF (4095) — materialize the offset into a register",
        ))
    } else {
        Ok(())
    }
}

/// #916 — emit `Rd = 0` in Thumb-2, correctly for EVERY destination register.
///
/// The 16-bit `MOVS Rd, #imm8` (T1) is `0010 0 Rd(3) imm8` — the Rd field is
/// **three bits**. For R8-R12 `reg_to_bits` yields 8..12, so `rd_bits << 8`
/// overflows into bit 11 and `0x2000 | 0x0800` is `0x2800` = `CMP r0, #0`:
/// not a move at all. The destination is never written (it keeps stale data)
/// and the flags are clobbered. Same class as #180 / H-CODE-9, and the same
/// defect #311 fixed for `I64SetCond`.
///
/// High registers therefore take the 32-bit `MOV.W Rd, #imm8` (T2,
/// `F04F 0000 | Rd<<8 | imm8`), whose Rd field is four bits. `MOV.W` with S=0
/// does not set flags, which is what these zero-fill sites want anyway.
///
/// **Callers with branches must consult [`thumb_zero_fill_halfwords`].** This
/// emits 1 halfword for R0-R7 and 2 for R8-R12; any branch whose target lies
/// PAST this instruction moves when it widens and its displacement has to be
/// derived rather than hard-coded. (A branch targeting this instruction's own
/// address is unaffected — an instruction cannot move itself.)
fn emit_thumb_zero_fill(bytes: &mut Vec<u8>, rd_bits: u32) {
    if rd_bits < 8 {
        let movs: u16 = 0x2000 | ((rd_bits as u16) << 8);
        bytes.extend_from_slice(&movs.to_le_bytes());
    } else {
        bytes.extend_from_slice(&0xF04Fu16.to_le_bytes());
        bytes.extend_from_slice(&((rd_bits as u16) << 8).to_le_bytes());
    }
}

/// Halfword length of the encoding [`emit_thumb_zero_fill`] picks for
/// `rd_bits`. Branch displacements spanning the zero-fill derive from this so
/// the encoder cannot drift from itself (#916; the byte-size estimator mirrors
/// it in `synth_synthesis::estimate_arm_byte_size`, pinned by the #498
/// `estimator_encoder_agreement` oracle).
fn thumb_zero_fill_halfwords(rd_bits: u32) -> u16 {
    if rd_bits < 8 { 1 } else { 2 }
}

fn reg_to_bits(reg: &Reg) -> u32 {
    match reg {
        Reg::R0 => 0,
        Reg::R1 => 1,
        Reg::R2 => 2,
        Reg::R3 => 3,
        Reg::R4 => 4,
        Reg::R5 => 5,
        Reg::R6 => 6,
        Reg::R7 => 7,
        Reg::R8 => 8,
        Reg::R9 => 9,
        Reg::R10 => 10,
        Reg::R11 => 11,
        Reg::R12 => 12,
        Reg::SP => 13,
        Reg::LR => 14,
        Reg::PC => 15,
    }
}

// ======================================================================
// #610 — i64 fixed-ABI expansion wrappers.
//
// The hand-written multi-instruction i64 cores (rotl/rotr and the div/rem
// shift-subtract loops) compute in FIXED low registers. Before #610 the
// div/rem arms ignored their operand fields outright (hardcoded R0:R1 /
// R2:R3 in, result to R0:R1) and the rot arms used R3/R4 scratch that
// collided with selector-assigned registers — then restored the saved
// scratch OVER the result (`POP {R4}` with rd_lo == R4), so the op
// returned the caller's stale register: 0 for every input under qemu.
//
// These wrappers make each core honor its register parameters:
//   1. save R0-R3,
//   2. marshal the operand registers into the core's fixed input regs via
//      the stack (permutation-safe: every source is read before any fixed
//      register is written),
//   3. run the fixed-reg core (self-preserving for R4+; R12 is encoder
//      scratch and never allocatable, #212),
//   4. MOV the result pair from R0:R1 into the selector's rd pair,
//   5. restore R0-R3, skipping any register the result now occupies.
//
// All emitted lengths are register-independent so the optimized path's
// byte-size estimator (`estimate_arm_byte_size`, pinned by the
// estimator↔encoder agreement oracle #498/#511) stays a constant per op.
// ======================================================================

/// Steps 1+2: `PUSH {R0-R3}`, then marshal `srcs` (operand registers, any of
/// R0-R12) into `R0..R<n>` via individual stack pushes. Sources are all read
/// before any destination register is written, so arbitrary source/target
/// permutations (including operands living in R0-R3) are safe.
fn emit_i64_fixed_abi_entry(bytes: &mut Vec<u8>, srcs: &[&Reg]) {
    debug_assert!(srcs.len() <= 4);
    // PUSH {R0-R3} — save the caller-visible low registers.
    bytes.extend_from_slice(&0xB40Fu16.to_le_bytes());
    // STR src, [SP, #-4]! — push in reverse so srcs[0] ends up on top.
    for src in srcs.iter().rev() {
        let rt = reg_to_bits(src) as u16;
        bytes.extend_from_slice(&0xF84Du16.to_le_bytes());
        bytes.extend_from_slice(&((rt << 12) | 0x0D04).to_le_bytes());
    }
    // POP {Ri} — Ri := srcs[i].
    for i in 0..srcs.len() as u16 {
        bytes.extend_from_slice(&(0xBC00u16 | (1u16 << i)).to_le_bytes());
    }
}

/// Steps 4+5: move the core's R0:R1 result into the selector's rd pair, then
/// restore the R0-R3 saved by [`emit_i64_fixed_abi_entry`], skipping any
/// register the result now lives in (its saved caller word is discarded).
fn emit_i64_fixed_abi_exit(bytes: &mut Vec<u8>, rdlo: &Reg, rdhi: &Reg) -> Result<()> {
    let lo = reg_to_bits(rdlo);
    let hi = reg_to_bits(rdhi);
    if lo == 1 && hi == 0 {
        // A fully swapped pair would clobber one half in either MOV order.
        // Selector pairs are consecutive (lo, lo+1), so this cannot occur.
        return Err(synth_core::Error::synthesis(
            "i64 expansion: swapped result pair (rd_lo=R1, rd_hi=R0) is unsupported (#610)",
        ));
    }
    let mov16 = |bytes: &mut Vec<u8>, rd: u32, rm: u32| {
        let d = ((rd >> 3) & 1) as u16;
        bytes.extend_from_slice(
            &(0x4600u16 | (d << 7) | ((rm as u16) << 3) | ((rd & 7) as u16)).to_le_bytes(),
        );
    };
    if hi == 0 {
        // rd_hi is R0: read R0 into rd_lo BEFORE overwriting R0 with R1.
        mov16(bytes, lo, 0);
        mov16(bytes, hi, 1);
    } else {
        // rd_lo may be R1: read R1 into rd_hi BEFORE overwriting R1 with R0.
        mov16(bytes, hi, 1);
        mov16(bytes, lo, 0);
    }
    for i in 0..4u32 {
        if i == lo || i == hi {
            // The result lives here — drop the saved caller word.
            bytes.extend_from_slice(&0xB001u16.to_le_bytes()); // ADD SP, #4
        } else {
            bytes.extend_from_slice(&(0xBC00u16 | (1u16 << i)).to_le_bytes()); // POP {Ri}
        }
    }
    Ok(())
}

/// 32-bit fast path of the UNSIGNED i64 `div_u` / `rem_u` expansions.
///
/// Emitted after marshaling (dividend in R0:R1, divisor in R2:R3) and after
/// the zero-divisor trap. When BOTH high words are zero the operation is a
/// 32-bit unsigned one: `div_u` is `UDIV R0, R0, R2` and `rem_u` is
/// `UDIV R12, R0, R2; MLS R0, R12, R2, R0`, the high result word R1 being the
/// zero it already holds. Any other operand pair falls through to the
/// unchanged 64-iteration long-division core. On this path the low divisor
/// word is nonzero: the 64-bit divisor is nonzero (trapped just above, or
/// certified by the fact-spec pass when that guard is elided) and its high
/// word is zero. R12 is the expansion's own scratch and the flags are already
/// expansion-clobbered (`nzcv.rs`).
///
/// Returns the byte index of the `B.N` placeholder that skips the slow core;
/// [`patch_i64_udiv_fast_skip`] resolves it once the core has been emitted.
/// Every core that reaches this Thumb-2 arm has hardware divide (ARMv7-M and
/// up); ARMv6-M never reaches it (`armv6m_lower` has no rule for these ops).
fn emit_i64_udiv_fast_path(bytes: &mut Vec<u8>, remainder: bool) -> usize {
    bytes.extend_from_slice(&0xEA51u16.to_le_bytes()); // ORRS.W R12, R1, R3
    bytes.extend_from_slice(&0x0C03u16.to_le_bytes());
    // BNE.N slow — over the fast block and its trailing B.N.
    let fast_len: u16 = if remainder { 8 } else { 4 };
    bytes.extend_from_slice(&(0xD100u16 | (fast_len / 2)).to_le_bytes());
    if remainder {
        bytes.extend_from_slice(&0xFBB0u16.to_le_bytes()); // UDIV R12, R0, R2
        bytes.extend_from_slice(&0xFCF2u16.to_le_bytes());
        bytes.extend_from_slice(&0xFB0Cu16.to_le_bytes()); // MLS R0, R12, R2, R0
        bytes.extend_from_slice(&0x0012u16.to_le_bytes());
    } else {
        bytes.extend_from_slice(&0xFBB0u16.to_le_bytes()); // UDIV R0, R0, R2
        bytes.extend_from_slice(&0xF0F2u16.to_le_bytes());
    }
    let skip = bytes.len();
    bytes.extend_from_slice(&0xE000u16.to_le_bytes()); // B.N done (patched)
    skip
}

/// Resolve the `B.N` emitted by [`emit_i64_udiv_fast_path`] to the current
/// end of `bytes` (the first byte after the slow core's POP).
fn patch_i64_udiv_fast_skip(bytes: &mut [u8], skip: usize) -> Result<()> {
    // B.N target = address of the branch + 4 + imm11 * 2.
    let delta = bytes.len() - skip - 4;
    if !delta.is_multiple_of(2) || delta / 2 > 0x3FF {
        return Err(synth_core::Error::synthesis(
            "i64 div/rem expansion: fast-path skip out of B.N range",
        ));
    }
    let enc = 0xE000u16 | (delta / 2) as u16;
    bytes[skip..skip + 2].copy_from_slice(&enc.to_le_bytes());
    Ok(())
}

/// WASM `i64.div_*` / `i64.rem_*` by zero must trap, matching the i32 path's
/// cmp/bne/udf guard. Emitted after marshaling, when the divisor pair is in
/// R2:R3: `ORRS R12, R2, R3` — `BNE` over a `UDF #0` when nonzero.
fn emit_i64_divisor_zero_trap(bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&0xEA52u16.to_le_bytes()); // ORRS.W R12, R2, R3
    bytes.extend_from_slice(&0x0C03u16.to_le_bytes());
    bytes.extend_from_slice(&0xD100u16.to_le_bytes()); // BNE.N +0 (skip the UDF)
    bytes.extend_from_slice(&0xDE00u16.to_le_bytes()); // UDF #0 — divide by zero
}

/// WASM `i64.div_s(INT64_MIN, -1)` must trap (Core §4.3.2 `idiv_s`: the
/// quotient +2^63 is unrepresentable), matching the i32 path's overflow
/// guard — #633: without it the core negated INT64_MIN onto itself and
/// silently returned INT64_MIN. Emitted after marshaling, when the dividend
/// pair is in R0:R1 and the divisor pair in R2:R3; R12 is encoder scratch.
///
/// div_s ONLY — `i64.rem_s(INT64_MIN, -1)` is defined as 0 and must NOT
/// trap (`irem_s`), so the I64RemS arm never calls this. 22 bytes,
/// register-independent (estimator contract, #498/#511).
fn emit_i64_divs_overflow_trap(bytes: &mut Vec<u8>) {
    // AND.W R12, R2, R3 — R12 == 0xFFFFFFFF iff divisor == -1
    bytes.extend_from_slice(&0xEA02u16.to_le_bytes());
    bytes.extend_from_slice(&0x0C03u16.to_le_bytes());
    // CMN.W R12, #1 — EQ iff both divisor words are all-ones
    bytes.extend_from_slice(&0xF11Cu16.to_le_bytes());
    bytes.extend_from_slice(&0x0F01u16.to_le_bytes());
    // BNE .no_trap
    bytes.extend_from_slice(&0xD105u16.to_le_bytes());
    // CMP R0, #0 — dividend lo word of INT64_MIN
    bytes.extend_from_slice(&0x2800u16.to_le_bytes());
    // BNE .no_trap
    bytes.extend_from_slice(&0xD103u16.to_le_bytes());
    // CMP.W R1, #0x80000000 — dividend hi word of INT64_MIN
    bytes.extend_from_slice(&0xF1B1u16.to_le_bytes());
    bytes.extend_from_slice(&0x4F00u16.to_le_bytes());
    // BNE .no_trap
    bytes.extend_from_slice(&0xD100u16.to_le_bytes());
    // UDF #0 — signed-division overflow
    bytes.extend_from_slice(&0xDE00u16.to_le_bytes());
    // .no_trap:
}

// ======================================================================
// #615 — A32 (ARM-mode) twins of the #610 i64 fixed-ABI wrappers above.
// Identical register contract, A32 encodings: the multi-instruction i64
// cores (rotl/rotr, div/rem) compute in fixed low registers (value/dividend
// R0:R1, amount R2 / divisor R2:R3, result to R0:R1); the wrappers marshal
// the selector-assigned operand registers in and the result out, saving and
// restoring the caller-visible R0-R3 around the core.
// ======================================================================

/// A32 steps 1+2: `STMDB SP!, {R0-R3}`, then marshal `srcs` into `R0..R<n>`
/// via individual stack pushes (`STR src, [SP, #-4]!` in reverse order, then
/// `LDR Ri, [SP], #4`). Every source is read before any fixed register is
/// written, so arbitrary source/target permutations are safe.
fn emit_a32_i64_fixed_abi_entry(bytes: &mut Vec<u8>, srcs: &[&Reg]) {
    debug_assert!(srcs.len() <= 4);
    let w = |bytes: &mut Vec<u8>, word: u32| bytes.extend_from_slice(&word.to_le_bytes());
    // PUSH {R0-R3} — save the caller-visible low registers.
    w(bytes, 0xE92D_000F);
    // STR src, [SP, #-4]! — push in reverse so srcs[0] ends up on top.
    for src in srcs.iter().rev() {
        w(bytes, 0xE52D_0004 | (reg_to_bits(src) << 12));
    }
    // LDR Ri, [SP], #4 — Ri := srcs[i].
    for i in 0..srcs.len() as u32 {
        w(bytes, 0xE49D_0004 | (i << 12));
    }
}

/// A32 steps 4+5: move the core's R0:R1 result into the selector's rd pair,
/// then restore the R0-R3 saved by [`emit_a32_i64_fixed_abi_entry`], skipping
/// any register the result now lives in (its saved caller word is discarded).
fn emit_a32_i64_fixed_abi_exit(bytes: &mut Vec<u8>, rdlo: &Reg, rdhi: &Reg) -> Result<()> {
    let lo = reg_to_bits(rdlo);
    let hi = reg_to_bits(rdhi);
    if lo == 1 && hi == 0 {
        // A fully swapped pair would clobber one half in either MOV order.
        // Selector pairs are consecutive (lo, lo+1), so this cannot occur.
        return Err(synth_core::Error::synthesis(
            "i64 expansion: swapped result pair (rd_lo=R1, rd_hi=R0) is unsupported (#610)",
        ));
    }
    let w = |bytes: &mut Vec<u8>, word: u32| bytes.extend_from_slice(&word.to_le_bytes());
    let mov = |bytes: &mut Vec<u8>, rd: u32, rm: u32| w(bytes, 0xE1A0_0000 | (rd << 12) | rm);
    if hi == 0 {
        // rd_hi is R0: read R0 into rd_lo BEFORE overwriting R0 with R1.
        mov(bytes, lo, 0);
        mov(bytes, hi, 1);
    } else {
        // rd_lo may be R1: read R1 into rd_hi BEFORE overwriting R1 with R0.
        mov(bytes, hi, 1);
        mov(bytes, lo, 0);
    }
    for i in 0..4u32 {
        if i == lo || i == hi {
            // The result lives here — drop the saved caller word.
            w(bytes, 0xE28D_D004); // ADD SP, SP, #4
        } else {
            w(bytes, 0xE49D_0004 | (i << 12)); // LDR Ri, [SP], #4
        }
    }
    Ok(())
}

/// A32 zero-divisor trap, emitted after marshaling when the divisor pair is
/// in R2:R3: `ORRS R12, R2, R3` sets Z iff the divisor is zero; `BNE` skips a
/// `UDF #0` (WASM div/rem-by-zero must trap, matching the Thumb-2 twin).
fn emit_a32_i64_divisor_zero_trap(bytes: &mut Vec<u8>) {
    let w = |bytes: &mut Vec<u8>, word: u32| bytes.extend_from_slice(&word.to_le_bytes());
    w(bytes, 0xE192_C003); // ORRS R12, R2, R3
    w(bytes, 0x1A00_0000); // BNE +1 insn (skip the UDF)
    w(bytes, 0xE7F0_00F0); // UDF #0 — divide by zero
}

/// A32 twin of [`emit_i64_divs_overflow_trap`] (#633): trap on
/// `i64.div_s(INT64_MIN, -1)`. Conditional execution replaces the Thumb
/// branches — the CMPEQ chain leaves EQ set only when divisor == -1 AND
/// dividend == INT64_MIN. div_s only; rem_s must keep returning 0.
fn emit_a32_i64_divs_overflow_trap(bytes: &mut Vec<u8>) {
    let w = |bytes: &mut Vec<u8>, word: u32| bytes.extend_from_slice(&word.to_le_bytes());
    w(bytes, 0xE002_C003); // AND   R12, R2, R3 (== 0xFFFFFFFF iff divisor == -1)
    w(bytes, 0xE37C_0001); // CMN   R12, #1     (EQ iff divisor == -1)
    w(bytes, 0x0350_0000); // CMPEQ R0, #0      (EQ iff also dividend lo == 0)
    w(bytes, 0x0351_0102); // CMPEQ R1, #0x80000000 (EQ iff dividend == INT64_MIN)
    w(bytes, 0x1A00_0000); // BNE +1 insn (skip the UDF)
    w(bytes, 0xE7F0_00F0); // UDF #0 — signed-division overflow
}

/// Fallible form of the `verify_reg_bits` contract. PC (R15) is not a valid
/// data operand for the Thumb-2 encodings that use this guard (SDIV/UDIV/MLS/…
/// are UNPREDICTABLE with PC). Synth's own codegen never emits PC there, but
/// the encoder must stay *total* over arbitrary `ArmOp` inputs — the fuzz
/// harness (`encoder_no_panic`) requires Ok-or-Err, never a panic. Pre-fix, the
/// `debug_assert` in `verify_reg_bits` aborted under `-Cdebug-assertions`.
/// Returns a typed Err instead. See #185.
fn reg_bits_checked(bits: u32) -> Result<()> {
    if bits > 14 {
        return Err(synth_core::Error::synthesis(format!(
            "register bits {bits} (PC/R15) is not a valid operand for this Thumb-2 encoding"
        )));
    }
    Ok(())
}

/// Try to encode a 32-bit value as an ARM rotated immediate (imm8 ROR 2*rot4).
/// Returns Some((encoded_bits, 1)) if representable, None otherwise.
fn try_encode_rotated_imm(val: u32) -> Option<(u32, u32)> {
    if val == 0 {
        return Some((0, 1));
    }
    for rot in 0..16u32 {
        let shift = rot * 2;
        // Rotate left by shift (undo the ROR) to see if result fits in 8 bits
        let unrotated = val.rotate_left(shift);
        if unrotated <= 0xFF {
            // Encoded as: rot4(4 bits) | imm8(8 bits) = rotate_imm << 8 | imm8
            return Some(((rot << 8) | unrotated, 1));
        }
    }
    None
}

/// Encode operand2 field and return (bits, immediate_flag).
/// For ARM32 mode, immediates use the rotated-immediate encoding (imm8 ROR 2*rot4).
/// Panics if an immediate value cannot be represented. Callers that need large
/// immediates should use MOVW/MOVT instead of Operand2::Imm.
/// The immediate of a Thumb-2 `ADDS`/`SUBS` whose operand is not a plain
/// register. A shifted register has no encoding in those arms: refused, not
/// encoded as `#0`.
fn flag_setting_imm(op2: &Operand2) -> Result<u32> {
    match op2 {
        Operand2::Imm(imm) => Ok(*imm as u32),
        other => Err(synth_core::Error::synthesis(format!(
            "Thumb-2 ADDS/SUBS with operand {other:?} is not encoded here (Reg and Imm are)"
        ))),
    }
}

fn encode_operand2(op2: &Operand2) -> Result<(u32, u32)> {
    match op2 {
        Operand2::Imm(val) => {
            let uval = *val as u32;
            // Attempt rotated-immediate encoding (ARM32 Operand2)
            if let Some(encoded) = try_encode_rotated_imm(uval) {
                Ok(encoded)
            } else {
                // #378-class honesty: an immediate that can't be expressed as an
                // ARM32 rotated immediate is an INTERNAL selector bug — large
                // constants must be materialized via MOVW/MOVT, not passed here.
                // FAIL HONESTLY with an Err rather than silently masking to
                // `uval & 0xFF` and emitting a WRONG immediate. The encoder is
                // Ok-or-Err, never corrupt (#180/#185); a loud Err is also why
                // this is an Err and not a panic (the `encoder_no_panic` fuzz
                // contract — malformed/oversized input must degrade, not crash).
                Err(synth_core::Error::synthesis(format!(
                    "encode_operand2: immediate {uval:#x} ({val}) is not an ARM32 \
                     rotated immediate — the selector must materialize large \
                     constants via MOVW/MOVT"
                )))
            }
        }

        Operand2::Reg(reg) => {
            let reg_bits = reg_to_bits(reg);
            Ok((reg_bits, 0)) // I=0 for register
        }

        Operand2::RegShift { rm, shift, amount } => {
            // RQ-91-M0FLAGS (#1301, review 7 F6): the shift TYPE was ignored,
            // so LSR/ASR/ROR were encoded as LSL — a silent wrong instruction.
            // Measured on main 265235dc: no selector path constructs a
            // non-LSL `RegShift` (the only shipped construction is the
            // pattern DB's LSL rule), so refusing them moves no byte.
            if *shift != ShiftType::LSL {
                return Err(synth_core::Error::synthesis(format!(
                    "encode_operand2: A32 shifted-register operand with {shift:?} is not \
                     encoded here (only LSL is) — refusing rather than encoding it as LSL"
                )));
            }
            let rm_bits = reg_to_bits(rm);
            let shift_bits = (*amount & 0x1F) << 7;
            Ok((shift_bits | rm_bits, 0))
        }
    }
}

/// Largest immediate an A32 `LDR`/`STR`/`LDRB`/`STRB` `[Rn, #imm12]` form holds.
const A32_LDST_IMM12_MAX: u32 = 0xFFF;
/// Largest immediate an A32 `LDRH`/`STRH`/`LDRSB`/`LDRSH` `[Rn, #imm8]`
/// (`imm4H:imm4L`) form holds.
const A32_LDST_IMM8_MAX: u32 = 0xFF;
/// Largest LOW-half immediate an A32 `I64Ldr`/`I64Str` pair can fold: the high
/// half sits at `+4`, which must itself fit imm12 (`0xFFB + 4 = 0xFFF`).
const A32_I64_PAIR_IMM12_MAX: u32 = 0xFFB;

/// RQ-63-ARMI64OFF (#1165): resolve the A32 base register and residual
/// immediate for a load/store whose static offset may exceed the form's
/// immediate field — the A32 counterpart of the Thumb-2 `i64_effective_base`
/// (#372/#382). Returns `(base, residual)`; the caller encodes `[base,
/// #residual]` (and `#residual + 4` for the i64 high half).
///
/// The offset is the wasm memarg round-tripped through the selector's `as i32`
/// cast (a memarg `>= 2^31` arrives negative), so it is read back as `u32` and
/// the effective address is `base + index + offset (mod 2^32)` — the same
/// arithmetic the Thumb-2 word path (`encode_thumb32_add_imm`) and the
/// `--safety-bounds software` guard (`software_bounds_guard`, which round-trips
/// the same cast) already use. A clamp or a mask here is a WRONG ADDRESS, i.e.
/// the silent memory miscompile this artifact exists to refuse: before this
/// helper the A32 immediate arms masked `& 0xFFF` (word/byte) and `& 0xFF`
/// (halfword/signed), so `i32.load offset=5000` on the `-b arm` default target
/// silently read `[ip, #904]`, and the i64 pair arm declined outright (46 of
/// the 110 core-module declines in v0.62's ARM census).
///
/// - `offset <= imm_max`, no index: emits nothing, returns `(addr.base, offset)`
///   — byte-identical to the pre-#1165 immediate form.
/// - `offset <= imm_max`, index `rm`: emits `ADD ip, base, rm`, returns
///   `(ip, offset)` — byte-identical to the #206 register-offset form.
/// - `offset > imm_max`: MATERIALIZES the whole effective base into `ip`:
///   `MOVW ip, #lo16 ; [MOVT ip, #hi16 — only when non-zero] ; ADD ip, ip, base
///   ; [ADD ip, ip, rm]`, returns `(ip, 0)`. `ip` is fully computed BEFORE the
///   access, so a destination register aliasing `base` or `rm` is safe.
///
/// `ip` (R12) is the reserved encoder scratch — never allocated (pool R0–R8;
/// R9/R10/R11 are the globals/size/base contract registers). If `base` or `rm`
/// IS R12 the materialization would clobber its own input, so that case is a
/// typed `Err` — a loud decline, never a wrong address (the alias trap
/// `encode_thumb32_add_imm` carries for `rd == rn == R12`).
///
/// Bytes verified against `arm-none-eabi-as` in the `test_1165_a32_*` tests
/// and executed by `scripts/repro/a32_ldst_offset_1165_differential.py`.
fn a32_effective_base(bytes: &mut Vec<u8>, addr: &MemAddr, imm_max: u32) -> Result<(Reg, u32)> {
    let ip = Reg::R12;
    let ip_bits = reg_to_bits(&ip);
    let offset = addr.offset as u32;
    let w = |bytes: &mut Vec<u8>, word: u32| bytes.extend_from_slice(&word.to_le_bytes());
    // ADD rd, rn, rm (cond=AL, opcode=ADD, S=0, register operand2).
    let add_reg = |rd: u32, rn: u32, rm: u32| 0xE080_0000 | (rn << 16) | (rd << 12) | rm;
    if offset <= imm_max {
        return Ok(match addr.offset_reg {
            Some(rm) => {
                w(
                    bytes,
                    add_reg(ip_bits, reg_to_bits(&addr.base), reg_to_bits(&rm)),
                );
                (ip, offset)
            }
            None => (addr.base, offset),
        });
    }
    if addr.base == ip || addr.offset_reg == Some(ip) {
        return Err(synth_core::Error::synthesis(format!(
            "A32 load/store offset {offset:#x} exceeds the immediate field (max {imm_max:#x}) \
             and the address already uses the R12 scratch — no free register to \
             materialize it (RQ-63-ARMI64OFF)"
        )));
    }
    // MOVW ip, #lo16 ; MOVT ip, #hi16 (elided when zero, mirroring I64Const).
    let lo16 = offset & 0xFFFF;
    let hi16 = offset >> 16;
    w(
        bytes,
        0xE300_0000 | ((lo16 >> 12) << 16) | (ip_bits << 12) | (lo16 & 0xFFF),
    );
    if hi16 != 0 {
        w(
            bytes,
            0xE340_0000 | ((hi16 >> 12) << 16) | (ip_bits << 12) | (hi16 & 0xFFF),
        );
    }
    w(bytes, add_reg(ip_bits, ip_bits, reg_to_bits(&addr.base)));
    if let Some(rm) = addr.offset_reg {
        w(bytes, add_reg(ip_bits, ip_bits, reg_to_bits(&rm)));
    }
    Ok((ip, 0))
}

/// Encode an A32 immediate-form memory address to `(base_reg, imm12)`.
///
/// RQ-63-ARMI64OFF (#1165): this used to mask `& 0xFFF`, silently re-targeting
/// any offset past the field (the #259 class, closed on Thumb-2 by
/// `check_ldst_imm12` but never here). The immediate arms are only reached with
/// an in-range, index-free address — `encode_arm_reg_offset_mem` materializes
/// everything else into IP first — so this is a TRIPWIRE: a typed error, never
/// a wrong address, should a future arm bypass that pre-pass.
fn encode_mem_addr(addr: &MemAddr) -> Result<(u32, u32)> {
    check_a32_imm_addr(addr, A32_LDST_IMM12_MAX)
}

/// `encode_mem_addr` for the `imm4H:imm4L` (8-bit) forms — `LDRH`/`STRH`/
/// `LDRSB`/`LDRSH`. Same tripwire contract; the former `& 0xFF` mask is gone.
fn encode_mem_addr_imm8(addr: &MemAddr) -> Result<(u32, u32)> {
    check_a32_imm_addr(addr, A32_LDST_IMM8_MAX)
}

fn check_a32_imm_addr(addr: &MemAddr, imm_max: u32) -> Result<(u32, u32)> {
    if addr.offset_reg.is_some() {
        return Err(synth_core::Error::synthesis(
            "internal: A32 immediate-form load/store reached with a register offset — \
             encode_arm_reg_offset_mem must materialize it first (#206)",
        ));
    }
    let offset = addr.offset as u32;
    if offset > imm_max {
        return Err(synth_core::Error::synthesis(format!(
            "internal: A32 load/store immediate offset {offset:#x} exceeds the {imm_max:#x} \
             field — encode_arm_reg_offset_mem must materialize it first (RQ-63-ARMI64OFF)"
        )));
    }
    Ok((reg_to_bits(&addr.base), offset))
}

/// S-register number: S0=0, S1=1, ..., S31=31
fn vfp_sreg_to_num(reg: &VfpReg) -> Result<u32> {
    match reg {
        VfpReg::S0 => Ok(0),
        VfpReg::S1 => Ok(1),
        VfpReg::S2 => Ok(2),
        VfpReg::S3 => Ok(3),
        VfpReg::S4 => Ok(4),
        VfpReg::S5 => Ok(5),
        VfpReg::S6 => Ok(6),
        VfpReg::S7 => Ok(7),
        VfpReg::S8 => Ok(8),
        VfpReg::S9 => Ok(9),
        VfpReg::S10 => Ok(10),
        VfpReg::S11 => Ok(11),
        VfpReg::S12 => Ok(12),
        VfpReg::S13 => Ok(13),
        VfpReg::S14 => Ok(14),
        VfpReg::S15 => Ok(15),
        VfpReg::S16 => Ok(16),
        VfpReg::S17 => Ok(17),
        VfpReg::S18 => Ok(18),
        VfpReg::S19 => Ok(19),
        VfpReg::S20 => Ok(20),
        VfpReg::S21 => Ok(21),
        VfpReg::S22 => Ok(22),
        VfpReg::S23 => Ok(23),
        VfpReg::S24 => Ok(24),
        VfpReg::S25 => Ok(25),
        VfpReg::S26 => Ok(26),
        VfpReg::S27 => Ok(27),
        VfpReg::S28 => Ok(28),
        VfpReg::S29 => Ok(29),
        VfpReg::S30 => Ok(30),
        VfpReg::S31 => Ok(31),
        // D-registers are not used in F32 single-precision encodings
        _ => Err(synth_core::Error::SynthesisError(
            "D-register not supported in single-precision VFP encoding".to_string(),
        )),
    }
}

/// D-register number: D0=0, D1=1, ..., D15=15
fn vfp_dreg_to_num(reg: &VfpReg) -> Result<u32> {
    match reg {
        VfpReg::D0 => Ok(0),
        VfpReg::D1 => Ok(1),
        VfpReg::D2 => Ok(2),
        VfpReg::D3 => Ok(3),
        VfpReg::D4 => Ok(4),
        VfpReg::D5 => Ok(5),
        VfpReg::D6 => Ok(6),
        VfpReg::D7 => Ok(7),
        VfpReg::D8 => Ok(8),
        VfpReg::D9 => Ok(9),
        VfpReg::D10 => Ok(10),
        VfpReg::D11 => Ok(11),
        VfpReg::D12 => Ok(12),
        VfpReg::D13 => Ok(13),
        VfpReg::D14 => Ok(14),
        VfpReg::D15 => Ok(15),
        // S-registers are not used in F64 double-precision encodings
        _ => Err(synth_core::Error::SynthesisError(
            "S-register not supported in double-precision VFP encoding".to_string(),
        )),
    }
}

/// Split S-register into (Vx[3:0], qualifier_bit) for VFP encoding.
/// For an S-register number s: Vx = s >> 1, qualifier = s & 1.
/// The qualifier bit goes to D (bit 22), N (bit 7), or M (bit 5) depending on role.
fn encode_sreg(s: u32) -> (u32, u32) {
    (s >> 1, s & 1)
}

/// Split D-register into (Vx[3:0], qualifier_bit) for VFP double-precision encoding.
/// For a D-register number d: Vx = d & 0xF, qualifier = (d >> 4) & 1.
/// For D0-D15, qualifier is always 0.
fn encode_dreg(d: u32) -> (u32, u32) {
    (d & 0xF, (d >> 4) & 1)
}

/// Encode a VFP 3-register arithmetic instruction (VADD.F32, VSUB.F32, VMUL.F32, VDIV.F32).
/// Returns the full 32-bit instruction word.
///
/// VFP encoding: [cond 1110] [D opc1 Vn] [Vd 101 sz] [N opc2 M 0 Vm]
/// For single-precision (sz=0), coprocessor = 0xA (bits[11:8]).
fn encode_vfp_3reg(base: u32, sd: &VfpReg, sn: &VfpReg, sm: &VfpReg) -> Result<u32> {
    let sd_num = vfp_sreg_to_num(sd)?;
    let sn_num = vfp_sreg_to_num(sn)?;
    let sm_num = vfp_sreg_to_num(sm)?;
    let (vd, d) = encode_sreg(sd_num);
    let (vn, n) = encode_sreg(sn_num);
    let (vm, m) = encode_sreg(sm_num);

    Ok(base | (d << 22) | (vn << 16) | (vd << 12) | (n << 7) | (m << 5) | vm)
}

/// Encode a VFP 2-register instruction (VNEG.F32, VABS.F32, VSQRT.F32).
/// Returns the full 32-bit instruction word.
fn encode_vfp_2reg(base: u32, sd: &VfpReg, sm: &VfpReg) -> Result<u32> {
    let sd_num = vfp_sreg_to_num(sd)?;
    let sm_num = vfp_sreg_to_num(sm)?;
    let (vd, d) = encode_sreg(sd_num);
    let (vm, m) = encode_sreg(sm_num);

    Ok(base | (d << 22) | (vd << 12) | (m << 5) | vm)
}

/// Encode a VFP load/store (VLDR.F32 / VSTR.F32).
/// offset is in bytes and must be word-aligned; encoded as imm8 = offset/4.
/// U bit (bit 23) controls add/subtract offset.
fn encode_vfp_ldst(base: u32, sd: &VfpReg, addr: &MemAddr) -> Result<u32> {
    let sd_num = vfp_sreg_to_num(sd)?;
    let (vd, d) = encode_sreg(sd_num);
    let rn = reg_to_bits(&addr.base);

    let offset = addr.offset;
    let u_bit = if offset >= 0 { 1u32 } else { 0u32 };
    let abs_offset = offset.unsigned_abs();
    let imm8 = (abs_offset / 4) & 0xFF;

    Ok(base | (u_bit << 23) | (d << 22) | (rn << 16) | (vd << 12) | imm8)
}

/// Encode VMOV between core register and S-register.
/// VMOV Sn, Rt: 0xEE00_0A10 | (Vn << 16) | (N << 7) | (Rt << 12)
/// VMOV Rt, Sn: 0xEE10_0A10 | (Vn << 16) | (N << 7) | (Rt << 12)
fn encode_vmov_core_sreg(to_sreg: bool, sreg: &VfpReg, core: &Reg) -> Result<u32> {
    let s_num = vfp_sreg_to_num(sreg)?;
    let (vn, n) = encode_sreg(s_num);
    let rt = reg_to_bits(core);

    let base = if to_sreg { 0xEE000A10 } else { 0xEE100A10 };
    Ok(base | (vn << 16) | (rt << 12) | (n << 7))
}

/// Encode a VFP 3-register double-precision instruction (VADD.F64, VSUB.F64, etc.).
/// For double-precision (sz=1), coprocessor = 0xB (bits[11:8]).
/// The base should have bit 8 = 1 for F64 (0xB suffix instead of 0xA).
fn encode_vfp_3reg_f64(base: u32, dd: &VfpReg, dn: &VfpReg, dm: &VfpReg) -> Result<u32> {
    let dd_num = vfp_dreg_to_num(dd)?;
    let dn_num = vfp_dreg_to_num(dn)?;
    let dm_num = vfp_dreg_to_num(dm)?;
    let (vd, d) = encode_dreg(dd_num);
    let (vn, n) = encode_dreg(dn_num);
    let (vm, m) = encode_dreg(dm_num);

    Ok(base | (d << 22) | (vn << 16) | (vd << 12) | (n << 7) | (m << 5) | vm)
}

/// Encode a VFP 2-register double-precision instruction (VNEG.F64, VABS.F64, VSQRT.F64).
fn encode_vfp_2reg_f64(base: u32, dd: &VfpReg, dm: &VfpReg) -> Result<u32> {
    let dd_num = vfp_dreg_to_num(dd)?;
    let dm_num = vfp_dreg_to_num(dm)?;
    let (vd, d) = encode_dreg(dd_num);
    let (vm, m) = encode_dreg(dm_num);

    Ok(base | (d << 22) | (vd << 12) | (m << 5) | vm)
}

/// Encode a VFP load/store for double-precision (VLDR.64 / VSTR.64).
/// offset is in bytes and must be word-aligned; encoded as imm8 = offset/4.
fn encode_vfp_ldst_f64(base: u32, dd: &VfpReg, addr: &MemAddr) -> Result<u32> {
    let dd_num = vfp_dreg_to_num(dd)?;
    let (vd, d) = encode_dreg(dd_num);
    let rn = reg_to_bits(&addr.base);

    let offset = addr.offset;
    let u_bit = if offset >= 0 { 1u32 } else { 0u32 };
    let abs_offset = offset.unsigned_abs();
    let imm8 = (abs_offset / 4) & 0xFF;

    Ok(base | (u_bit << 23) | (d << 22) | (rn << 16) | (vd << 12) | imm8)
}

/// Encode VMOV between two core registers and a D-register.
/// VMOV Dm, Rt, Rt2: 0xEC40_0B10 | (Rt2 << 16) | (Rt << 12) | (M << 5) | Vm
/// VMOV Rt, Rt2, Dm: 0xEC50_0B10 | (Rt2 << 16) | (Rt << 12) | (M << 5) | Vm
fn encode_vmov_core_dreg(
    to_dreg: bool,
    dreg: &VfpReg,
    core_lo: &Reg,
    core_hi: &Reg,
) -> Result<u32> {
    let d_num = vfp_dreg_to_num(dreg)?;
    let (vm, m) = encode_dreg(d_num);
    let rt = reg_to_bits(core_lo);
    let rt2 = reg_to_bits(core_hi);

    let base = if to_dreg { 0xEC400B10 } else { 0xEC500B10 };
    Ok(base | (rt2 << 16) | (rt << 12) | (m << 5) | vm)
}

/// Emit a VFP 32-bit instruction as Thumb-2 bytes (two LE halfwords).
fn vfp_to_thumb_bytes(instr: u32) -> Vec<u8> {
    let hw1 = ((instr >> 16) & 0xFFFF) as u16;
    let hw2 = (instr & 0xFFFF) as u16;
    let mut bytes = hw1.to_le_bytes().to_vec();
    bytes.extend_from_slice(&hw2.to_le_bytes());
    bytes
}

// ============================================================================
// Helium MVE encoding helpers
// ============================================================================

/// Q-register number: Q0=0, Q1=1, ..., Q7=7
fn qreg_to_num(reg: &QReg) -> u32 {
    match reg {
        QReg::Q0 => 0,
        QReg::Q1 => 1,
        QReg::Q2 => 2,
        QReg::Q3 => 3,
        QReg::Q4 => 4,
        QReg::Q5 => 5,
        QReg::Q6 => 6,
        QReg::Q7 => 7,
    }
}

/// MVE element size to encoding bits: S8=0b00, S16=0b01, S32=0b10
fn mve_size_bits(size: &MveSize) -> u32 {
    match size {
        MveSize::S8 => 0b00,
        MveSize::S16 => 0b01,
        MveSize::S32 => 0b10,
    }
}

/// Encode MVE 3-register instruction.
/// Q-registers are encoded as D-register pairs: Q0=D0:D1, Q1=D2:D3, etc.
/// In NEON/MVE encoding, the Q-register uses D-register number = Qn * 2.
fn encode_mve_3reg(base: u32, qd: &QReg, qn: &QReg, qm: &QReg) -> u32 {
    let d = qreg_to_num(qd) * 2;
    let n = qreg_to_num(qn) * 2;
    let m = qreg_to_num(qm) * 2;

    // Standard NEON/MVE 3-register encoding:
    // D bit (bit 22) = Vd[4], Vd[3:0] = bits [15:12]
    // N bit (bit 7)  = Vn[4], Vn[3:0] = bits [19:16]
    // M bit (bit 5)  = Vm[4], Vm[3:0] = bits [3:0]
    let vd = d & 0xF;
    let d_bit = (d >> 4) & 1;
    let vn = n & 0xF;
    let n_bit = (n >> 4) & 1;
    let vm = m & 0xF;
    let m_bit = (m >> 4) & 1;

    base | (d_bit << 22) | (vn << 16) | (vd << 12) | (n_bit << 7) | (m_bit << 5) | vm
}

/// Encode MVE 3-register bitwise instruction (VAND, VORR, VEOR, VBIC).
fn encode_mve_3reg_bitwise(base: u32, qd: &QReg, qn: &QReg, qm: &QReg) -> u32 {
    encode_mve_3reg(base, qd, qn, qm)
}

/// Encode MVE VLDRW.32 Qd, [Rn, #offset]
/// Format: EC9x xxxx - contiguous load, word-sized elements
fn encode_mve_vldrw(qd: &QReg, addr: &MemAddr) -> u32 {
    let qd_enc = qreg_to_num(qd) * 2;
    let rn = reg_to_bits(&addr.base);
    let offset = addr.offset;
    let u_bit = if offset >= 0 { 1u32 } else { 0u32 };
    let abs_offset = offset.unsigned_abs();
    let imm7 = (abs_offset / 4) & 0x7F; // 7-bit word-aligned offset

    // VLDRW.32 Qd, [Rn, #imm]: ED10 xx80 variant
    0xED100E80
        | (u_bit << 23)
        | ((qd_enc >> 4) << 22)
        | (rn << 16)
        | ((qd_enc & 0xF) << 12)
        | (imm7 & 0x7F)
}

/// Encode MVE VSTRW.32 Qd, [Rn, #offset]
fn encode_mve_vstrw(qd: &QReg, addr: &MemAddr) -> u32 {
    let qd_enc = qreg_to_num(qd) * 2;
    let rn = reg_to_bits(&addr.base);
    let offset = addr.offset;
    let u_bit = if offset >= 0 { 1u32 } else { 0u32 };
    let abs_offset = offset.unsigned_abs();
    let imm7 = (abs_offset / 4) & 0x7F;

    0xED000E80
        | (u_bit << 23)
        | ((qd_enc >> 4) << 22)
        | (rn << 16)
        | ((qd_enc & 0xF) << 12)
        | (imm7 & 0x7F)
}

impl ArmEncoder {
    /// Encode MVE constant load: MOVW+MOVT+VMOV for each 32-bit word, then assemble Q-register
    fn encode_thumb_mve_const(&self, qd: &QReg, bytes: &[u8; 16]) -> Result<Vec<u8>> {
        let mut result = Vec::new();
        let qd_num = qreg_to_num(qd);

        // Load each 32-bit word into R12 (temp) then VMOV into S-register
        for i in 0..4 {
            let word = u32::from_le_bytes([
                bytes[i * 4],
                bytes[i * 4 + 1],
                bytes[i * 4 + 2],
                bytes[i * 4 + 3],
            ]);
            let lo16 = word & 0xFFFF;
            let hi16 = (word >> 16) & 0xFFFF;

            // MOVW R12, #lo16
            result.extend_from_slice(&self.encode_thumb32_movw_raw(12, lo16)?);
            // MOVT R12, #hi16
            if hi16 != 0 {
                result.extend_from_slice(&self.encode_thumb32_movt_raw(12, hi16)?);
            }

            // VMOV Sn, R12 where Sn = Qd*4 + i
            let s_num = qd_num * 4 + i as u32;
            let (vn, n) = encode_sreg(s_num);
            let vmov: u32 = 0xEE000A10 | (vn << 16) | (12 << 12) | (n << 7);
            result.extend_from_slice(&vfp_to_thumb_bytes(vmov));
        }

        Ok(result)
    }

    /// Encode lane-wise f32 binary operation (VDIV, etc.) via S-register extraction
    fn encode_thumb_mve_lane_wise_f32_binop(
        &self,
        qd: &QReg,
        qn: &QReg,
        qm: &QReg,
        vfp_base: u32,
    ) -> Result<Vec<u8>> {
        let mut result = Vec::new();
        let qd_num = qreg_to_num(qd);
        let qn_num = qreg_to_num(qn);
        let qm_num = qreg_to_num(qm);

        // For each lane 0..3: use S-registers directly (Q aliasing)
        for i in 0..4u32 {
            let sd = qd_num * 4 + i;
            let sn = qn_num * 4 + i;
            let sm = qm_num * 4 + i;

            let (vd, d) = encode_sreg(sd);
            let (vn, n) = encode_sreg(sn);
            let (vm, m) = encode_sreg(sm);

            let instr = vfp_base | (d << 22) | (vn << 16) | (vd << 12) | (n << 7) | (m << 5) | vm;
            result.extend_from_slice(&vfp_to_thumb_bytes(instr));
        }

        Ok(result)
    }

    /// Encode lane-wise f32 VSQRT via S-register extraction
    fn encode_thumb_mve_lane_wise_f32_sqrt(&self, qd: &QReg, qm: &QReg) -> Result<Vec<u8>> {
        let mut result = Vec::new();
        let qd_num = qreg_to_num(qd);
        let qm_num = qreg_to_num(qm);

        // VSQRT.F32 base: 0xEEB10AC0
        for i in 0..4u32 {
            let sd = qd_num * 4 + i;
            let sm = qm_num * 4 + i;

            let (vd, d) = encode_sreg(sd);
            let (vm, m) = encode_sreg(sm);

            let instr: u32 = 0xEEB10AC0 | (d << 22) | (vd << 12) | (m << 5) | vm;
            result.extend_from_slice(&vfp_to_thumb_bytes(instr));
        }

        Ok(result)
    }
}

/// VCR-TIER-001 (#1021/#1048) — the SCRATCH CONTRACT of an `ArmOp`'s encoder
/// expansion: the registers, beyond the op's declared RESULT registers and the
/// globally sanctioned R12/IP encoder scratch, that the expansion may leave
/// modified when it completes. Transient-but-restored traffic (push/pop through
/// the expansion's own stack red-zone, SP restored on exit) is not "modified".
///
/// This is the SINGLE declaration site for that contract — the one place a
/// future expansion that must borrow a register says so (the repo rule: one
/// declaration site, no duplicate copy that can silently drift). It is deliberately NOT derived
/// from the expansion's observed behavior: a contract read off the bytes would
/// rubber-stamp any clobber. Intent is declared here; the canary gate
/// (`scripts/repro/expansion_canary_gate_1021.py`) executes the REAL emitted
/// bytes of every variant the shipped rule table emits, on both backends, with
/// every non-contract register holding a distinctive canary, and fails on any
/// undeclared write — and on any declared register the expansion never
/// actually writes, so an over-broad declaration cannot hollow the gate.
///
/// The default is the STRICTEST reading — result registers only — which is
/// exactly the silent claim the atomic `ArmSemantics` pseudo-op model already
/// makes (#1021: an atomic model of a multi-instruction expansion is a silent
/// claim that the expansion is scratch-free). Today the table is EMPTY: #1039
/// reworked `i32.popcnt` off R11 (the linear-memory base) and #1048 reworked
/// the i64 shifts and bit-counts off their own operand registers, so every
/// expansion of every rule-emitted variant is R12-only on both Thumb-2 and
/// A32. Backend-independent for the same reason; if a backend's expansion ever
/// diverges, this signature grows a backend parameter in the same PR.
pub fn expansion_scratch_contract(op: &ArmOp) -> &'static [Reg] {
    // No variant currently borrows any register beyond R12. A new declaration
    // is added as a `match op { .. }` arm here — nowhere else.
    let _ = op;
    &[]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_encoder_creation() {
        let encoder_arm = ArmEncoder::new_arm32();
        assert!(!encoder_arm.thumb_mode);

        let encoder_thumb = ArmEncoder::new_thumb2();
        assert!(encoder_thumb.thumb_mode);
    }

    /// #204 WAKE-path regression: `SetCond` materialized 0/1 with the 16-bit
    /// `MOVS Rd,#imm` (T1), whose Rd field is 3 bits (R0–R7). For a high Rd
    /// (R8–R12) `rd_bits << 8` overflows bit 11, flipping the opcode MOVS→CMP
    /// (`0x2c00`), so the boolean was never written — gale's `has_waiter` kept a
    /// stale value and the binary-sem WAKE dispatch read garbage. High Rd must
    /// use the 32-bit `MOV.W` (T2). Verify the bytes, not the IR.
    /// #311: the SAME high-Rd MOVS→CMP transmutation as #204, but in the
    /// i64 comparison expansions (I64SetCond / I64SetCondZ) — missed by the
    /// #204 hardening. With rd=R8 the boolean died in the flags
    /// (`ite eq; cmpeq r0,#1; cmpne r0,#0`), so gale's packed-u64 select
    /// read a stale register on silicon. High Rd must take MOV.W / CMP.W.
    #[test]
    fn test_encode_i64setcond_high_reg_uses_mov_w_311() {
        use synth_synthesis::{ArmOp, Condition, Reg};
        let enc = ArmEncoder::new_thumb2();
        let bytes = enc
            .encode(&ArmOp::I64SetCond {
                rd: Reg::R8,
                rn_lo: Reg::R2,
                rn_hi: Reg::R3,
                rm_lo: Reg::R6,
                rm_hi: Reg::R7,
                cond: Condition::EQ,
            })
            .unwrap();
        // The 32-bit MOV.W immediate (T2) first halfword is 0xF04F; the
        // 16-bit transmuted forms would contain 0x2801/0x2800 (CMP r0,#1/#0).
        let halfwords: Vec<u16> = bytes
            .chunks(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        assert!(
            halfwords.iter().filter(|&&h| h == 0xF04F).count() == 2,
            "high rd must use two MOV.W (T2) encodings, got {halfwords:04x?}"
        );
        assert!(
            !halfwords.contains(&0x2801) && !halfwords.contains(&0x2800),
            "no transmuted 16-bit CMP imm: {halfwords:04x?}"
        );

        let bytes_z = enc
            .encode(&ArmOp::I64SetCondZ {
                rd: Reg::R8,
                rn_lo: Reg::R2,
                rn_hi: Reg::R3,
            })
            .unwrap();
        let hw_z: Vec<u16> = bytes_z
            .chunks(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        assert!(
            hw_z.iter().filter(|&&h| h == 0xF04F).count() == 2,
            "SetCondZ high rd MOV.W: {hw_z:04x?}"
        );
        // CMP.W rd,#0 (T2) first halfword: 0xF1B0 | rd
        assert!(
            hw_z.contains(&(0xF1B0 | 8)),
            "SetCondZ high rd must use CMP.W: {hw_z:04x?}"
        );
    }

    #[test]
    fn test_encode_setcond_high_reg_uses_mov_w_204() {
        use synth_synthesis::{ArmOp, Condition, Reg};
        let enc = ArmEncoder::new_thumb2();
        // R12 (high): must be ITE + MOV.W #1 + MOV.W #0, never a 16-bit MOVS/CMP.
        let hi = enc
            .encode(&ArmOp::SetCond {
                rd: Reg::R12,
                cond: Condition::NE,
            })
            .unwrap();
        assert_eq!(hi.len(), 10, "ITE(2) + MOV.W(4) + MOV.W(4): {hi:02x?}");
        // both value halfwords are MOV.W (0xF04F) — NOT the corrupt CMP (0x2c..).
        assert_eq!(&hi[2..4], &[0x4F, 0xF0], "then = MOV.W: {hi:02x?}");
        assert_eq!(&hi[6..8], &[0x4F, 0xF0], "else = MOV.W: {hi:02x?}");
        assert_eq!(hi[4] & 0x0F, 0x01, "then imm = #1");
        assert_eq!(hi[8] & 0x0F, 0x00, "else imm = #0");
        // Low Rd keeps the compact 16-bit MOVS form.
        let lo = enc
            .encode(&ArmOp::SetCond {
                rd: Reg::R0,
                cond: Condition::NE,
            })
            .unwrap();
        assert_eq!(lo.len(), 6, "ITE(2) + MOVS(2) + MOVS(2): {lo:02x?}");
        assert_eq!(lo[2..4], [0x01, 0x20], "then = MOVS R0,#1");
        assert_eq!(lo[4..6], [0x00, 0x20], "else = MOVS R0,#0");
    }

    /// #209 Opt 1b: UMULL RdLo, RdHi, Rn, Rm encodes correctly on both ISAs.
    /// Thumb-2 T1: 1111 1011 1010 Rn | RdLo RdHi 0000 Rm.
    /// A32:        cond 0000 1000 RdHi RdLo Rm 1001 Rn.
    #[test]
    fn test_encode_umull_209b() {
        use synth_synthesis::{ArmOp, Reg};
        let op = ArmOp::Umull {
            rdlo: Reg::R4,
            rdhi: Reg::R5,
            rn: Reg::R0,
            rm: Reg::R3,
        };
        // Thumb-2: hw1 = 0xFBA0 | 0 = 0xFBA0; hw2 = (4<<12)|(5<<8)|3 = 0x4503.
        let t = ArmEncoder::new_thumb2().encode(&op).unwrap();
        assert_eq!(
            t,
            vec![0xA0, 0xFB, 0x03, 0x45],
            "umull r4,r5,r0,r3 (T2): {t:02x?}"
        );
        // A32: 0xE0800090 | (5<<16) | (4<<12) | (3<<8) | 0 = 0xE0854390.
        let a = ArmEncoder::new_arm32().encode(&op).unwrap();
        assert_eq!(
            a,
            0xE085_4390u32.to_le_bytes().to_vec(),
            "umull (A32): {a:02x?}"
        );
    }

    /// #206 regression: the ARM32 (A32) `Ldr`/`Str` encoders fed `addr` through
    /// `encode_mem_addr`, which returns only the 12-bit immediate — so a register
    /// offset (`[rn, rm, #off]`) was silently dropped to `[rn, #off]`, sending
    /// the access to the wrong runtime address (silent miscompile on the default
    /// `--target arm`). A register offset must materialize `ip = rn + rm` and
    /// load from `[ip, #off]`. Verify the bytes.
    #[test]
    fn test_encode_arm32_indexed_load_keeps_index_206() {
        use synth_synthesis::{ArmOp, MemAddr, Reg};
        let enc = ArmEncoder::new_arm32();
        // ldr r0, [r11, r1, #8]  must NOT collapse to a single immediate ldr.
        let bytes = enc
            .encode(&ArmOp::Ldr {
                rd: Reg::R0,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R1, 8),
            })
            .unwrap();
        assert_eq!(
            bytes.len(),
            8,
            "expected ADD ip + LDR (2 words): {bytes:02x?}"
        );
        let add = u32::from_le_bytes(bytes[0..4].try_into().unwrap());
        let ldr = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        // ADD ip, r11, r1  = 0xE08BC001
        assert_eq!(add, 0xE08B_C001, "ADD ip,r11,r1: {add:#010x}");
        // LDR r0, [ip, #8] = 0xE59C0008
        assert_eq!(ldr, 0xE59C_0008, "LDR r0,[ip,#8]: {ldr:#010x}");
        // A bare immediate ldr (the bug) would be 0xE59B0008 (base=r11) — reject.
        assert_ne!(ldr, 0xE59B_0008, "index must not be dropped");
    }

    /// #594 regression: `call_indirect` on the A32 path (`--target cortex-r5`)
    /// was encoded as a literal NOP (0xE1A00000) — the call never happened and
    /// the function silently returned the leftover table-index value. The A32
    /// encoder must emit a real dispatch expansion, since #642 guarded by an
    /// inline bounds check:
    /// `MOVW r12, #size; CMP idx, r12; BLO +1; UDF;
    ///  MOV r12, idx, LSL #2; LDR r12, [r11, r12]; BLX r12`.
    #[test]
    fn test_encode_arm32_call_indirect_is_real_call_594() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_arm32();
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R0,
                table_size: 4,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        assert_eq!(
            bytes.len(),
            28,
            "expected MOVW + CMP + BLO + UDF + MOV + LDR + BLX (7 words): {bytes:02x?}"
        );
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&w| u32::from_le_bytes(w))
            .collect();
        // #642 bounds guard: MOVW r12, #4; CMP r0, r12; BLO +1; UDF
        assert_eq!(words[0], 0xE300_C004, "MOVW r12,#4: {:#010x}", words[0]);
        assert_eq!(words[1], 0xE150_000C, "CMP r0,r12: {:#010x}", words[1]);
        assert_eq!(words[2], 0x3A00_0000, "BLO +1 insn: {:#010x}", words[2]);
        assert_eq!(words[3], 0xE7F0_00F0, "UDF: {:#010x}", words[3]);
        // MOV r12, r0, LSL #2 = 0xE1A0C100
        assert_eq!(
            words[4], 0xE1A0_C100,
            "MOV r12,r0,LSL#2: {:#010x}",
            words[4]
        );
        // LDR r12, [r11, r12] = 0xE79BC00C
        assert_eq!(
            words[5], 0xE79B_C00C,
            "LDR r12,[r11,r12]: {:#010x}",
            words[5]
        );
        // BLX r12 = 0xE12FFF3C
        assert_eq!(words[6], 0xE12F_FF3C, "BLX r12: {:#010x}", words[6]);
        // The bug: a single NOP word. Must never come back.
        assert!(
            !bytes
                .as_chunks::<4>()
                .0
                .iter()
                .any(|&w| w == 0xE1A0_0000u32.to_le_bytes()),
            "call_indirect must not contain a NOP (#594): {bytes:02x?}"
        );

        // A non-R0 index register lands in the MOV's Rm and CMP's Rn fields.
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R4,
                table_size: 4,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        let cmp = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        assert_eq!(cmp, 0xE154_000C, "CMP r4,r12: {cmp:#010x}");
        let mov = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        assert_eq!(mov, 0xE1A0_C104, "MOV r12,r4,LSL#2: {mov:#010x}");
    }

    /// #642: a table size above 16 bits must not be silently truncated by the
    /// MOVW — the A32 guard adds a MOVT for the high half.
    #[test]
    fn test_encode_arm32_call_indirect_wide_table_size_642() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_arm32();
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R0,
                table_size: 0x0002_0003,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        assert_eq!(bytes.len(), 32, "MOVT arm adds one word: {bytes:02x?}");
        let movw = u32::from_le_bytes(bytes[0..4].try_into().unwrap());
        let movt = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        assert_eq!(movw, 0xE300_C003, "MOVW r12,#3: {movw:#010x}");
        assert_eq!(movt, 0xE340_C002, "MOVT r12,#2: {movt:#010x}");
    }

    /// #597 anchor (justified correctness RE-PIN of the #594-era freeze): the
    /// Thumb-2 `CallIndirect` expansion is `mov.w ip, rm, LSL #2; ldr.w ip,
    /// [r11, ip]; blx ip`.
    ///
    /// The #594 PR froze the then-current bytes `4F EA 20 0C ...` whose first
    /// word decodes as `mov.w ip, rm, ASR #32` — the intended `LSL #2` had
    /// its shift amount in the TYPE field (bits 5:4) instead of imm2 (bits
    /// 7:6), so the index was destroyed and every call_indirect dispatched
    /// table entry 0 (shipped miscompile, masked by index-0 probes). #597
    /// corrects the encoding; new bytes `4F EA 80 0C ...` were
    /// execution-validated under unicorn against the wasmtime oracle on a
    /// multi-entry table (indexes 0, 1, 3 —
    /// scripts/repro/call_indirect_597_differential.py) before this pin was
    /// replaced. Old pin: [4F EA 20 0C, 5B F8 0C C0, E0 47] (ASR #32 — must
    /// never come back).
    #[test]
    fn test_encode_thumb_call_indirect_lsl2_597() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_thumb2();
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R0,
                table_size: 4,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        assert_eq!(
            bytes,
            vec![
                // #642 bounds guard: movw ip,#4; cmp r0,ip; blo +1; udf #0
                0x40, 0xF2, 0x04, 0x0C, // movw ip, #4
                0x60, 0x45, // cmp r0, ip
                0x00, 0xD3, // blo .+4 (skip the udf)
                0x00, 0xDE, // udf #0 — OOB index trap (WASM §4.4.8)
                // #597-pinned dispatch
                0x4F, 0xEA, 0x80, 0x0C, // mov.w ip, r0, lsl #2
                0x5B, 0xF8, 0x0C, 0xC0, // ldr.w ip, [r11, ip]
                0xE0, 0x47, // blx ip
            ],
            "Thumb-2 CallIndirect: bounds guard + mov.w/ldr.w/blx dispatch: {bytes:02x?}"
        );
        // The #597 bug bytes (ASR #32 dispatch first word) must never come back.
        assert!(
            !bytes.windows(4).any(|w| w == [0x4F, 0xEA, 0x20, 0x0C]),
            "mov.w ip, rm, ASR #32 — the #597 type-field bug"
        );

        // A non-R0 index register lands in the mov.w's Rm field (hw2 bits 3:0)
        // and the cmp's Rn field.
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R4,
                table_size: 4,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        assert_eq!(&bytes[4..6], &[0x64, 0x45], "cmp r4, ip: {bytes:02x?}");
        assert_eq!(
            &bytes[10..14],
            &[0x4F, 0xEA, 0x84, 0x0C],
            "mov.w ip, r4, LSL #2: {bytes:02x?}"
        );
    }

    /// #642: the Thumb-2 bounds guard for a high-register index (R8 — the top
    /// of the allocatable pool) uses the high-reg-capable 16-bit CMP (T2) with
    /// the N bit set; a table size above 16 bits adds a MOVT.
    #[test]
    fn test_encode_thumb_call_indirect_guard_shapes_642() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_thumb2();
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R8,
                table_size: 3,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        // cmp r8, ip — T2: 0x4500 | N(1)<<7 | Rm(12)<<3 | Rn(0) = 0x45E0
        assert_eq!(&bytes[4..6], &[0xE0, 0x45], "cmp r8, ip: {bytes:02x?}");

        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R0,
                table_size: 0x0002_0003,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        // movw ip,#3 then movt ip,#2 — the size must not be truncated.
        assert_eq!(
            &bytes[0..8],
            &[0x40, 0xF2, 0x03, 0x0C, 0xC0, 0xF2, 0x02, 0x0C],
            "movw ip,#3; movt ip,#2: {bytes:02x?}"
        );
    }

    /// #650: a non-zero table base offset (table N of the contiguous R11
    /// region) routes the Thumb-2 pointer load through
    /// `add.w ip, r11, ip; ldr.w ip, [ip, #offset]` — and offset 0 keeps the
    /// pre-#650 single-load bytes IDENTICAL (the by-construction pin).
    #[test]
    fn test_encode_thumb_call_indirect_table_offset_650() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_thumb2();
        // falcon's fused-component shape: table 0 has 7 entries, so table 1
        // sits at byte offset 28.
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R1,
                table_size: 41,
                table_byte_offset: 28,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        assert_eq!(
            bytes,
            vec![
                // #642 bounds guard against TABLE 1's OWN size (41)
                0x40, 0xF2, 0x29, 0x0C, // movw ip, #41
                0x61, 0x45, // cmp r1, ip
                0x00, 0xD3, // blo .+4 (skip the udf)
                0x00, 0xDE, // udf #0 — OOB trap (WASM §4.4.8)
                // dispatch through table 1's base (R11 + 28)
                0x4F, 0xEA, 0x81, 0x0C, // mov.w ip, r1, lsl #2
                0x0B, 0xEB, 0x0C, 0x0C, // add.w ip, r11, ip
                0xDC, 0xF8, 0x1C, 0xC0, // ldr.w ip, [ip, #28]
                0xE0, 0x47, // blx ip
            ],
            "Thumb-2 table-1 dispatch (#650): {bytes:02x?}"
        );

        // Offset 0 must stay the #597-pinned single-load form (no add.w, no
        // imm-form ldr) — single-table byte identity by construction.
        let zero = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R1,
                table_size: 41,
                table_byte_offset: 0,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        assert_eq!(
            &zero[10..],
            &[
                0x4F, 0xEA, 0x81, 0x0C, // mov.w ip, r1, lsl #2
                0x5B, 0xF8, 0x0C, 0xC0, // ldr.w ip, [r11, ip]
                0xE0, 0x47, // blx ip
            ],
            "offset 0 keeps the pre-#650 dispatch bytes: {zero:02x?}"
        );
    }

    /// #650: the A32 twin — `add r12, r11, r12; ldr r12, [r12, #offset]` for
    /// a non-zero table base offset; offset 0 keeps the #594/#642 form.
    #[test]
    fn test_encode_arm32_call_indirect_table_offset_650() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_arm32();
        let bytes = enc
            .encode(&ArmOp::CallIndirect {
                rd: Reg::R0,
                type_idx: 0,
                table_index_reg: Reg::R1,
                table_size: 41,
                table_byte_offset: 28,
                null_check: false,
                type_check: None,
            })
            .unwrap();
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&w| u32::from_le_bytes(w))
            .collect();
        assert_eq!(words[0], 0xE300_C029, "MOVW r12,#41: {:#010x}", words[0]);
        assert_eq!(words[1], 0xE151_000C, "CMP r1,r12: {:#010x}", words[1]);
        assert_eq!(words[2], 0x3A00_0000, "BLO +1 insn: {:#010x}", words[2]);
        assert_eq!(words[3], 0xE7F0_00F0, "UDF: {:#010x}", words[3]);
        assert_eq!(
            words[4], 0xE1A0_C101,
            "MOV r12,r1,LSL#2: {:#010x}",
            words[4]
        );
        assert_eq!(
            words[5], 0xE08B_C00C,
            "ADD r12,r11,r12 (#650): {:#010x}",
            words[5]
        );
        assert_eq!(
            words[6], 0xE59C_C01C,
            "LDR r12,[r12,#28] (#650): {:#010x}",
            words[6]
        );
        assert_eq!(words[7], 0xE12F_FF3C, "BLX r12: {:#010x}", words[7]);
    }

    /// #664: `null_check` inserts a null-funcref trap between the Thumb-2
    /// pointer load and the `BLX` (`cmp.w ip, #0; bne .+4; udf #0`) — a
    /// zero-linked (uninitialized) slot must TRAP (WASM §4.4.8), never
    /// branch to address 0. `null_check: false` keeps the expansion
    /// byte-identical to the pre-#664 form (by-construction pin).
    #[test]
    fn test_encode_thumb_call_indirect_null_check_664() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_thumb2();
        let op = |null_check| ArmOp::CallIndirect {
            rd: Reg::R0,
            type_idx: 0,
            table_index_reg: Reg::R1,
            table_size: 4,
            table_byte_offset: 0,
            null_check,
            type_check: None,
        };
        let with = enc.encode(&op(true)).unwrap();
        let without = enc.encode(&op(false)).unwrap();
        // The checked form = the unchecked form with EXACTLY the three-insn
        // null check spliced in before the final BLX (byte identity of the
        // shared prefix/suffix — nothing else may move).
        assert_eq!(
            with.len(),
            without.len() + 8,
            "cmp.w (4) + bne (2) + udf (2): {with:02x?}"
        );
        let blx_at = without.len() - 2;
        assert_eq!(&with[..blx_at], &without[..blx_at], "shared prefix");
        assert_eq!(
            &with[blx_at..],
            &[
                0xBC, 0xF1, 0x00, 0x0F, // cmp.w ip, #0
                0x00, 0xD1, // bne .+4 (skip the udf)
                0x00, 0xDE, // udf #0 — null-funcref trap (#664)
                0xE0, 0x47, // blx ip
            ],
            "null check precedes the BLX: {with:02x?}"
        );
        assert_eq!(&with[with.len() - 2..], &without[blx_at..], "same BLX");
    }

    /// #664: the A32 twin — `cmp r12, #0; bne .+8; udf` before the `BLX`;
    /// `null_check: false` keeps the #594/#642/#650 bytes identical.
    #[test]
    fn test_encode_arm32_call_indirect_null_check_664() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_arm32();
        let op = |null_check| ArmOp::CallIndirect {
            rd: Reg::R0,
            type_idx: 0,
            table_index_reg: Reg::R1,
            table_size: 4,
            table_byte_offset: 0,
            null_check,
            type_check: None,
        };
        let with = enc.encode(&op(true)).unwrap();
        let without = enc.encode(&op(false)).unwrap();
        assert_eq!(with.len(), without.len() + 12, "3 A32 words: {with:02x?}");
        let blx_at = without.len() - 4;
        assert_eq!(&with[..blx_at], &without[..blx_at], "shared prefix");
        let words: Vec<u32> = with[blx_at..]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&w| u32::from_le_bytes(w))
            .collect();
        assert_eq!(words[0], 0xE35C_0000, "CMP r12,#0: {:#010x}", words[0]);
        assert_eq!(words[1], 0x1A00_0000, "BNE +1 insn: {:#010x}", words[1]);
        assert_eq!(words[2], 0xE7F0_00F0, "UDF (null trap): {:#010x}", words[2]);
        assert_eq!(words[3], 0xE12F_FF3C, "BLX r12: {:#010x}", words[3]);
    }

    /// #676: `type_check` splices the runtime type check — scale the index,
    /// load the slot's structural class id from the type-id sidecar
    /// (`ldr.w ip, [ip, #type_off]`), compare against the expected class id
    /// and trap on mismatch (WASM §4.4.8) — between the bounds guard and
    /// the dispatch tail. `type_check: None` keeps the expansion
    /// byte-identical to the pre-#676 form (by-construction pin, the same
    /// trick as #650 offset-0 / #664 `null_check: false`).
    #[test]
    fn test_encode_thumb_call_indirect_type_check_676() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_thumb2();
        let op = |type_check| ArmOp::CallIndirect {
            rd: Reg::R0,
            type_idx: 1,
            table_index_reg: Reg::R1,
            table_size: 5,
            table_byte_offset: 0,
            null_check: false,
            type_check,
        };
        let with = enc.encode(&op(Some((2, 20)))).unwrap();
        let without = enc.encode(&op(None)).unwrap();
        // The checked form = the unchecked form with EXACTLY the six-insn
        // type check spliced in after the bounds guard (byte identity of
        // the shared prefix/suffix — nothing else may move).
        assert_eq!(
            with.len(),
            without.len() + 20,
            "lsl.w(4)+add.w(4)+ldr.w(4)+cmp.w(4)+beq(2)+udf(2): {with:02x?}"
        );
        // Bounds guard: movw(4) + cmp(2) + blo(2) + udf(2) = 10 bytes.
        let guard_end = 10;
        assert_eq!(&with[..guard_end], &without[..guard_end], "shared guard");
        assert_eq!(
            &with[guard_end..guard_end + 20],
            &[
                0x4F, 0xEA, 0x81, 0x0C, // mov.w ip, r1, lsl #2
                0x0B, 0xEB, 0x0C, 0x0C, // add.w ip, r11, ip
                0xDC, 0xF8, 0x14, 0xC0, // ldr.w ip, [ip, #20] — sidecar slot id
                0xBC, 0xF1, 0x02, 0x0F, // cmp.w ip, #2 — expected class id
                0x00, 0xD0, // beq .+4 (skip the udf on a match)
                0x00, 0xDE, // udf #0 — §4.4.8 type-mismatch trap (#676)
            ],
            "type check follows the bounds guard: {with:02x?}"
        );
        assert_eq!(
            &with[guard_end + 20..],
            &without[guard_end..],
            "dispatch tail unchanged (idx*4 recomputed)"
        );
    }

    /// #676: the A32 twin — `mov r12, idx, lsl #2; add r12, r11, r12;
    /// ldr r12, [r12, #type_off]; cmp r12, #id; beq .+8; udf` after the
    /// bounds guard; `type_check: None` keeps the #594/#642/#650/#664
    /// bytes identical.
    #[test]
    fn test_encode_arm32_call_indirect_type_check_676() {
        use synth_synthesis::{ArmOp, Reg};
        let enc = ArmEncoder::new_arm32();
        let op = |type_check| ArmOp::CallIndirect {
            rd: Reg::R0,
            type_idx: 1,
            table_index_reg: Reg::R1,
            table_size: 5,
            table_byte_offset: 0,
            null_check: false,
            type_check,
        };
        let with = enc.encode(&op(Some((2, 20)))).unwrap();
        let without = enc.encode(&op(None)).unwrap();
        assert_eq!(with.len(), without.len() + 24, "6 A32 words: {with:02x?}");
        // Bounds guard: movw + cmp + blo + udf = 4 words = 16 bytes.
        let guard_end = 16;
        assert_eq!(&with[..guard_end], &without[..guard_end], "shared guard");
        let words: Vec<u32> = with[guard_end..guard_end + 24]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&w| u32::from_le_bytes(w))
            .collect();
        assert_eq!(
            words[0], 0xE1A0_C101,
            "MOV r12,r1,LSL#2: {:#010x}",
            words[0]
        );
        assert_eq!(words[1], 0xE08B_C00C, "ADD r12,r11,r12: {:#010x}", words[1]);
        assert_eq!(
            words[2], 0xE59C_C014,
            "LDR r12,[r12,#20] (sidecar): {:#010x}",
            words[2]
        );
        assert_eq!(
            words[3], 0xE35C_0002,
            "CMP r12,#2 (expected class id): {:#010x}",
            words[3]
        );
        assert_eq!(words[4], 0x0A00_0000, "BEQ +1 insn: {:#010x}", words[4]);
        assert_eq!(
            words[5], 0xE7F0_00F0,
            "UDF (type-mismatch trap): {:#010x}",
            words[5]
        );
        assert_eq!(
            &with[guard_end + 24..],
            &without[guard_end..],
            "dispatch tail unchanged"
        );
    }

    /// #178/#180 regression: the Thumb `Add`/`Adds`/`Subs` reg-forms used the
    /// 16-bit encoding unconditionally. For high registers (R12 base scratch,
    /// R8-R11 i64 pairs) the 3-bit register fields overflow and corrupt the
    /// operands — `add ip,ip,r0` came out as `adds r4,r5,r1` (0x186C), silently
    /// dropping the address operand and miscompiling every optimized memory
    /// access. High registers must use the 32-bit `.W` forms.
    #[test]
    fn test_encode_thumb_add_high_reg_uses_add_w_178_180() {
        let encoder = ArmEncoder::new_thumb2();

        // add ip, ip, r0  — the exact MemLoad/MemStore base+addr op.
        let code = encoder
            .encode(&ArmOp::Add {
                rd: Reg::R12,
                rn: Reg::R12,
                op2: Operand2::Reg(Reg::R0),
            })
            .unwrap();
        // ADD.W ip, ip, r0 = EB0C 0C00 (little-endian halfwords).
        assert_eq!(
            code,
            vec![0x0C, 0xEB, 0x00, 0x0C],
            "high-reg Thumb ADD must be 32-bit ADD.W (EB0C 0C00), not corrupt 16-bit; got {code:02X?}"
        );
        // Must NOT be the buggy 16-bit 0x186C (`adds r4,r5,r1`).
        assert_ne!(code, vec![0x6C, 0x18], "regressed to corrupt 16-bit ADDS");

        // Low-register add stays 16-bit (no regression for the common case).
        let lo = encoder
            .encode(&ArmOp::Add {
                rd: Reg::R1,
                rn: Reg::R2,
                op2: Operand2::Reg(Reg::R3),
            })
            .unwrap();
        assert_eq!(
            lo.len(),
            2,
            "low-reg ADD should remain 16-bit, got {lo:02X?}"
        );
    }

    /// #178/#180 sibling: i64 low-word `Adds`/`Subs` can land in R8-R11 pairs;
    /// those must fall back to 32-bit ADDS.W/SUBS.W (flag-setting preserved).
    #[test]
    fn test_encode_thumb_adds_subs_high_reg_use_32bit_178_180() {
        let encoder = ArmEncoder::new_thumb2();

        // adds r10, r10, r8  → ADDS.W = EB1A 0A08
        let adds = encoder
            .encode(&ArmOp::Adds {
                rd: Reg::R10,
                rn: Reg::R10,
                op2: Operand2::Reg(Reg::R8),
            })
            .unwrap();
        assert_eq!(
            adds,
            vec![0x1A, 0xEB, 0x08, 0x0A],
            "high-reg ADDS must be 32-bit ADDS.W (EB1A 0A08); got {adds:02X?}"
        );

        // subs r10, r10, r8  → SUBS.W = EBBA 0A08
        let subs = encoder
            .encode(&ArmOp::Subs {
                rd: Reg::R10,
                rn: Reg::R10,
                op2: Operand2::Reg(Reg::R8),
            })
            .unwrap();
        assert_eq!(
            subs,
            vec![0xBA, 0xEB, 0x08, 0x0A],
            "high-reg SUBS must be 32-bit SUBS.W (EBBA 0A08); got {subs:02X?}"
        );
    }

    /// #184 (sibling of #180): 16-bit CMN (T1) only encodes R0-R7. High registers
    /// must use 32-bit CMN.W, not the corrupt truncated 16-bit form.
    #[test]
    fn test_encode_thumb_cmn_high_reg_uses_cmn_w_184() {
        let encoder = ArmEncoder::new_thumb2();

        // cmn r10, r8  → CMN.W = EB1A 0F08 (ADD.W S=1, Rd=PC discarded).
        let cmn = encoder
            .encode(&ArmOp::Cmn {
                rn: Reg::R10,
                op2: Operand2::Reg(Reg::R8),
            })
            .unwrap();
        assert_eq!(
            cmn,
            vec![0x1A, 0xEB, 0x08, 0x0F],
            "high-reg CMN must be 32-bit CMN.W (EB1A 0F08); got {cmn:02X?}"
        );

        // Low registers stay 16-bit: cmn r1, r2 = 0x42D1.
        let lo = encoder
            .encode(&ArmOp::Cmn {
                rn: Reg::R1,
                op2: Operand2::Reg(Reg::R2),
            })
            .unwrap();
        assert_eq!(
            lo.len(),
            2,
            "low-reg CMN should remain 16-bit, got {lo:02X?}"
        );
        assert_eq!(lo, vec![0xD1, 0x42], "low-reg CMN bytes wrong: {lo:02X?}");
    }

    /// #185 regression: feeding PC (R15) as a data operand to a Thumb-2 op that
    /// guards its registers must return Err, not panic under debug-assertions.
    /// (Synth never emits PC here; the fuzz harness requires encode() be total.)
    #[test]
    fn test_encode_pc_operand_returns_err_not_panic_185() {
        let encoder = ArmEncoder::new_thumb2();
        for op in [
            ArmOp::Sdiv {
                rd: Reg::PC,
                rn: Reg::R0,
                rm: Reg::R1,
            },
            ArmOp::Udiv {
                rd: Reg::R0,
                rn: Reg::PC,
                rm: Reg::R1,
            },
            ArmOp::Sdiv {
                rd: Reg::R0,
                rn: Reg::R1,
                rm: Reg::PC,
            },
        ] {
            let r = encoder.encode(&op);
            assert!(
                r.is_err(),
                "encode({op:?}) must return Err for a PC operand, got {r:?}"
            );
        }
        // Valid registers still encode fine (no false rejection).
        assert!(
            encoder
                .encode(&ArmOp::Sdiv {
                    rd: Reg::R0,
                    rn: Reg::R1,
                    rm: Reg::R2
                })
                .is_ok()
        );
    }

    #[test]
    fn test_encode_nop_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let code = encoder.encode(&ArmOp::Nop).unwrap();

        assert_eq!(code.len(), 4); // ARM32 instructions are 4 bytes
        assert_eq!(code, vec![0x00, 0x00, 0xA0, 0xE1]); // MOV R0, R0
    }

    #[test]
    fn test_encode_nop_thumb() {
        let encoder = ArmEncoder::new_thumb2();
        let code = encoder.encode(&ArmOp::Nop).unwrap();

        assert_eq!(code.len(), 2); // Thumb instructions are 2 bytes
        assert_eq!(code, vec![0x00, 0xBF]); // NOP
    }

    #[test]
    fn test_encode_mov_immediate_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Mov {
            rd: Reg::R0,
            op2: Operand2::Imm(42),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);

        // Verify it's a MOV instruction (bits should have immediate flag set)
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!(instr & 0x0E000000, 0x02000000); // Check I bit is set
    }

    #[test]
    fn test_encode_add_registers_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Add {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Reg(Reg::R2),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);

        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        // Verify it's an ADD instruction with correct opcode
        assert_eq!(instr & 0x0FE00000, 0x00800000);
    }

    /// #350 — `encode_thumb32_add_imm` must lower an out-of-range immediate
    /// (> 0xFFF) to a legal MOVW(/MOVT) + ADD.W-register sequence instead of
    /// erroring. The small-imm fast path (imm <= 0xFFF) stays byte-identical.
    #[test]
    fn test_encode_add_imm_large_350() {
        let enc = ArmEncoder::new_thumb2();

        // --- Fast path: imm <= 0xFFF is a single 4-byte instruction, and the
        // VALUE must be right (#681: this test used to assert only the length,
        // letting the raw-packed T3 mis-encoding of 0x123 pass CI). 0x123 is
        // not ThumbExpandImm-representable, so it must be ADDW (T4, plain
        // imm12): clang `addw r0, r1, #0x123` = f201 0023.
        let small = enc
            .encode_thumb32_add_imm(&Reg::R0, &Reg::R1, 0x123)
            .unwrap();
        assert_eq!(small, vec![0x01, 0xF2, 0x23, 0x10], "ADDW r0, r1, #0x123");

        // helper: decode a Thumb-2 MOVW/MOVT halfword pair back to its imm16
        fn movx_imm16(b: &[u8]) -> u32 {
            let hw1 = u16::from_le_bytes([b[0], b[1]]) as u32;
            let hw2 = u16::from_le_bytes([b[2], b[3]]) as u32;
            let imm4 = hw1 & 0xF;
            let i = (hw1 >> 10) & 1;
            let imm3 = (hw2 >> 12) & 0x7;
            let imm8 = hw2 & 0xFF;
            (imm4 << 12) | (i << 11) | (imm3 << 8) | imm8
        }
        fn movx_rd(b: &[u8]) -> u32 {
            (u16::from_le_bytes([b[2], b[3]]) as u32 >> 8) & 0xF
        }

        // --- rd != rn: scratch is rd. imm = 70000 = 0x11170 needs MOVW+MOVT. ---
        // 0x11170: lo16 = 0x1170, hi16 = 0x0001
        let seq = enc
            .encode_thumb32_add_imm(&Reg::R12, &Reg::R0, 70000)
            .unwrap();
        assert_eq!(seq.len(), 12, "MOVW + MOVT + ADD = 12 bytes");
        // MOVW r12, #0x1170
        assert_eq!(u16::from_le_bytes([seq[0], seq[1]]) & 0xFBF0, 0xF240);
        assert_eq!(movx_rd(&seq[0..4]), 12);
        assert_eq!(movx_imm16(&seq[0..4]), 0x1170);
        // MOVT r12, #0x0001
        assert_eq!(u16::from_le_bytes([seq[4], seq[5]]) & 0xFBF0, 0xF2C0);
        assert_eq!(movx_rd(&seq[4..8]), 12);
        assert_eq!(movx_imm16(&seq[4..8]), 0x0001);
        // ADD.W r12, r0, r12  (EB00 | rn=0 ; rd=12, rm=12)
        let add1 = u16::from_le_bytes([seq[8], seq[9]]) as u32;
        let add2 = u16::from_le_bytes([seq[10], seq[11]]) as u32;
        assert_eq!(add1 & 0xFFF0, 0xEB00);
        assert_eq!(add1 & 0xF, 0); // rn = r0
        assert_eq!((add2 >> 8) & 0xF, 12); // rd = r12
        assert_eq!(add2 & 0xF, 12); // rm = scratch = r12
        // The materialized scratch must reconstruct exactly 70000.
        assert_eq!(
            (movx_imm16(&seq[4..8]) << 16) | movx_imm16(&seq[0..4]),
            70000
        );

        // --- imm <= 0xFFFF: MOVT is skipped (MOVW + ADD = 8 bytes). ---
        let seq16 = enc
            .encode_thumb32_add_imm(&Reg::R3, &Reg::R0, 0xABCD)
            .unwrap();
        assert_eq!(seq16.len(), 8, "imm <= 0xFFFF skips MOVT");
        assert_eq!(movx_imm16(&seq16[0..4]), 0xABCD);
        assert_eq!(movx_rd(&seq16[0..4]), 3); // scratch = rd = r3

        // --- rd == rn (in-place add): scratch must be R12, not rd. ---
        // imm = 0x12345: lo16 = 0x2345, hi16 = 0x0001
        let inplace = enc
            .encode_thumb32_add_imm(&Reg::R5, &Reg::R5, 0x12345)
            .unwrap();
        assert_eq!(inplace.len(), 12);
        assert_eq!(movx_rd(&inplace[0..4]), 12, "rd==rn must use R12 scratch");
        assert_eq!(
            (movx_imm16(&inplace[4..8]) << 16) | movx_imm16(&inplace[0..4]),
            0x12345
        );
        // ADD.W r5, r5, r12 — rm must be the scratch (12), never rn.
        let ip_add2 = u16::from_le_bytes([inplace[10], inplace[11]]) as u32;
        assert_eq!(ip_add2 & 0xF, 12);
        assert_eq!((ip_add2 >> 8) & 0xF, 5);
    }

    /// #681 — `encode_thumb32_add_imm` packed a RAW immediate into the T3
    /// ADD.W `i:imm3:imm8` field, which is a ThumbExpandImm MODIFIED immediate:
    /// ThumbExpandImm(0x200) = 0, ThumbExpandImm(0x400) = 0x8000_0000. Every
    /// dynamic-address load/store with a static offset in 0x100..=0xFFF
    /// computed a wrong address (and bypassed --safety-bounds software: the
    /// guard checked the intended address, the access used the mis-encoded
    /// one). Fix: imm <= 0xFF keeps T3 (raw == expanded there, bit-identical);
    /// 0x100..=0xFFF uses ADDW (T4, plain imm12) — same lowering
    /// `encode_thumb32_add` already uses per #253.
    ///
    /// Every expected byte sequence below is pinned against clang
    /// (`-target thumbv7m-none-eabi`) output, bit-for-bit (#544 pattern).
    #[test]
    fn test_encode_add_imm_thumb_expand_681() {
        let enc = ArmEncoder::new_thumb2();
        let add = |rd: &Reg, rn: &Reg, imm: u32| enc.encode_thumb32_add_imm(rd, rn, imm).unwrap();

        // imm <= 0xFF stays T3 ADD.W (raw == ThumbExpandImm-expanded):
        // clang: add.w r12, r0, #0xff  = f100 0cff
        assert_eq!(add(&Reg::R12, &Reg::R0, 0xFF), vec![0x00, 0xF1, 0xFF, 0x0C]);

        // 0x100..=0xFFF must be ADDW (T4, plain imm12). The old T3 raw packing
        // decoded as +0 (0x100/0x200), +0x80000000 (0x400), etc.
        // clang: addw r12, r0, #0x100 = f200 1c00
        assert_eq!(
            add(&Reg::R12, &Reg::R0, 0x100),
            vec![0x00, 0xF2, 0x00, 0x1C]
        );
        // clang: addw r12, r0, #0x104 = f200 1c04
        assert_eq!(
            add(&Reg::R12, &Reg::R0, 0x104),
            vec![0x00, 0xF2, 0x04, 0x1C]
        );
        // clang: addw r12, r0, #0x200 = f200 2c00
        assert_eq!(
            add(&Reg::R12, &Reg::R0, 0x200),
            vec![0x00, 0xF2, 0x00, 0x2C]
        );
        // clang: addw r12, r0, #0x3fc = f200 3cfc
        assert_eq!(
            add(&Reg::R12, &Reg::R0, 0x3FC),
            vec![0x00, 0xF2, 0xFC, 0x3C]
        );
        // clang: addw r12, r0, #0x400 = f200 4c00
        assert_eq!(
            add(&Reg::R12, &Reg::R0, 0x400),
            vec![0x00, 0xF2, 0x00, 0x4C]
        );
        // clang: addw r12, r0, #0xfff = f600 7cff
        assert_eq!(
            add(&Reg::R12, &Reg::R0, 0xFFF),
            vec![0x00, 0xF6, 0xFF, 0x7C]
        );
        // Non-scratch rd/rn — clang: addw r1, r2, #0x104 = f202 1104
        assert_eq!(add(&Reg::R1, &Reg::R2, 0x104), vec![0x02, 0xF2, 0x04, 0x11]);
    }

    /// #681 class audit — the T2 RSB and AND.W immediate fields are also
    /// ThumbExpandImm-coded and were raw-packed. Neither has a plain-imm12
    /// (T4-style) form, so a non-representable immediate must Err loudly
    /// (#253/#255/#378 class: never silently encode a different constant).
    /// Existing emitters only use representable values (RSB #32, AND #0x3F),
    /// pinned here bit-for-bit against clang.
    #[test]
    fn test_rsb_and_imm_thumb_expand_gate_681() {
        let enc = ArmEncoder::new_thumb2();

        // clang: rsb.w r3, r2, #0x20 = f1c2 0320 — byte-identical to before.
        let rsb = enc
            .encode(&ArmOp::Rsb {
                rd: Reg::R3,
                rn: Reg::R2,
                imm: 32,
            })
            .unwrap();
        assert_eq!(rsb, vec![0xC2, 0xF1, 0x20, 0x03]);

        // 0x101 is not ThumbExpandImm-representable -> must Err, not mis-encode.
        assert!(
            enc.encode(&ArmOp::Rsb {
                rd: Reg::R3,
                rn: Reg::R2,
                imm: 0x101,
            })
            .is_err(),
            "non-ThumbExpandImm RSB immediate must Err"
        );

        // clang: and r4, r4, #0x3f = f004 043f — byte-identical to before.
        let and = enc.encode_thumb32_and_imm_raw(4, 4, 0x3F).unwrap();
        assert_eq!(and, vec![0x04, 0xF0, 0x3F, 0x04]);
        assert!(
            enc.encode_thumb32_and_imm_raw(4, 4, 0x101).is_err(),
            "non-ThumbExpandImm AND immediate must Err"
        );

        // A32 RSB: imm12 is a rotate:imm8 modified immediate; > 0xFF used to be
        // silently masked to `imm & 0xFF` (#378 masking class) -> must Err.
        let a32 = ArmEncoder::new_arm32();
        assert!(
            a32.encode(&ArmOp::Rsb {
                rd: Reg::R3,
                rn: Reg::R2,
                imm: 0x120,
            })
            .is_err(),
            "A32 RSB immediate > 0xFF must Err, not mask"
        );
        // imm 32 (the only value real codegen emits) still encodes.
        assert!(
            a32.encode(&ArmOp::Rsb {
                rd: Reg::R3,
                rn: Reg::R2,
                imm: 32,
            })
            .is_ok()
        );
    }

    /// #350 follow-up — the `encoder_no_panic` fuzz harness drives the encoder
    /// with ARBITRARY registers, including the one case the in-place lowering
    /// cannot serve: rd==rn==R12. There the scratch (R12, the reserved encoder
    /// register) would alias Rn and clobber it before the ADD reads it. The
    /// encoder contract (#180/#185) is Ok-or-Err, never a panic — so this must
    /// return Err, not assert. (Real codegen never emits rd==rn==R12 because R12
    /// is non-allocatable; this guards only the fuzz/adversarial path.)
    #[test]
    fn test_encode_add_imm_large_rd_rn_r12_errs_not_panics_350() {
        let enc = ArmEncoder::new_thumb2();
        // Out-of-range imm with rd==rn==R12: no free scratch -> Err.
        let r = enc.encode_thumb32_add_imm(&Reg::R12, &Reg::R12, 70000);
        assert!(
            r.is_err(),
            "rd==rn==R12 with out-of-range imm must Err (no free scratch), got {r:?}"
        );
        // Small imm with rd==rn==R12 still takes the single-instruction fast path
        // (no scratch needed) and must succeed — the guard is scoped to the
        // out-of-range lowering only.
        let small = enc.encode_thumb32_add_imm(&Reg::R12, &Reg::R12, 0x10);
        assert!(small.is_ok(), "small imm needs no scratch, must stay Ok");
    }

    /// #378 — `encode_operand2` (ARM32 data-processing operand) must FAIL
    /// HONESTLY on an immediate that is not a valid rotated immediate, rather
    /// than silently masking it to `imm & 0xFF` and emitting a WRONG
    /// instruction. `0x1FF` has 9 set bits, so it cannot come from rotating an
    /// 8-bit imm8 — non-encodable. Real codegen materializes large constants via
    /// MOVW/MOVT; this guards the encoder's Ok-or-Err contract (#180/#185)
    /// directly. It is an Err (not a panic) so the `encoder_no_panic` fuzz
    /// harness — which drives arbitrary operands — still passes.
    #[test]
    fn test_encode_operand2_non_rotatable_imm_errs_not_masks_378() {
        let enc = ArmEncoder::new_arm32();
        let bad = enc.encode(&ArmOp::Add {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Imm(0x1FF),
        });
        assert!(
            bad.is_err(),
            "non-rotatable ARM32 immediate 0x1FF must Err (was silently masked \
             to 0xFF), got {bad:?}"
        );
        // A representable rotated immediate still encodes fine (regression guard).
        let ok = enc.encode(&ArmOp::Add {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Imm(0xFF),
        });
        assert!(
            ok.is_ok(),
            "0xFF is a valid rotated immediate, must stay Ok"
        );
    }

    #[test]
    fn test_encode_ldr_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Ldr {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 4),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);

        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        // Verify load bit is set
        assert_eq!(instr & 0x00100000, 0x00100000);
    }

    #[test]
    fn test_encode_str_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Str {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::SP, 0),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_branch_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Bl {
            label: "main".to_string(),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);

        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        // Verify BL opcode
        assert_eq!(instr & 0x0F000000, 0x0B000000);
    }

    /// #1040: the A32 BL relocatable placeholder must carry an embedded addend
    /// of -8 so an R_ARM_CALL nets to exactly the symbol S — the A32 twin of
    /// the Thumb #167/#174 test above. A32 `BL` computes
    /// `target = P + 8 + (imm24 << 2)`, so:
    ///   - `eb000000` (imm24 = 0, addend 0) lands at S+8, two instructions
    ///     past the callee entry. This is what synth emitted before #1040, and
    ///     combined with the mislabelled R_ARM_THM_CALL a real linker
    ///     (`arm-none-eabi-ld`) corrupted the word to `eaca0000` — opcode
    ///     `eb` (BL) flipped to `ea` (B), so LR was never set at all.
    ///   - `ebfffffe` (imm24 = -2, offset -8) is `bl <self>` and nets to S.
    ///     This is exactly what `arm-none-eabi-as -march=armv7-r` emits for
    ///     `bl <extern>`, verified directly rather than derived from the ABI.
    #[test]
    fn test_encode_arm32_bl_placeholder_addend_1040() {
        let encoder = ArmEncoder::new_arm32();
        let code = encoder
            .encode(&ArmOp::Bl {
                label: "callee".to_string(),
            })
            .unwrap();
        assert_eq!(code.len(), 4, "A32 BL is one 32-bit word");
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!(
            instr, 0xEBFF_FFFE,
            "A32 BL placeholder must be `ebfffffe` (gas's `bl <extern>`), not              `eb000000` — a 0 addend resolves two instructions past the callee              entry (#1040)"
        );
        // Spell the addend out so a future edit cannot satisfy the literal by
        // accident: sign-extended imm24, word-scaled, plus the +8 pipeline
        // bias, must be exactly 0 (branch-to-self).
        let imm24 = instr & 0x00FF_FFFF;
        let signed = ((imm24 as i32) << 8) >> 8;
        assert_eq!(
            8 + (signed << 2),
            0,
            "placeholder must branch to itself so the REL addend is -8"
        );
    }

    /// Regression test for #167 + #174: the Thumb-2 BL relocatable placeholder
    /// must carry a -4 addend so an R_ARM_THM_CALL nets to exactly the symbol S.
    /// The correct encoding is what `gas` emits for `bl <extern>`: f7ff fffe
    /// (hw1=0xF7FF, hw2=0xFFFE), little-endian bytes FF F7 FE FF.
    ///   - 0xD000 (J1=J2=0) → ~+0x600000 garbage addend: `bl c0000c` / truncated
    ///     to fit (#167).
    ///   - 0xF800 (addend 0) → lands at S+4, one instruction past the callee
    ///     entry (#174).
    ///   - 0xFFFE (addend -4) → lands at S. Correct.
    #[test]
    fn test_encode_thumb_bl_placeholder_addend_167_174() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Bl {
            label: "callee".to_string(),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "Thumb-2 BL is 32-bit");

        let hw1 = u16::from_le_bytes([code[0], code[1]]);
        let hw2 = u16::from_le_bytes([code[2], code[3]]);
        assert_eq!(hw1, 0xF7FF, "BL first halfword (matches gas `bl <extern>`)");
        assert_eq!(
            hw2, 0xFFFE,
            "BL second halfword must be 0xFFFE (-4 addend → nets to S), not 0xF800 (→ S+4, #174) or 0xD000 (#167)"
        );
        assert_ne!(hw2, 0xF800, "0xF800 (addend 0) lands at S+4 (#174)");
        assert_ne!(hw2, 0xD000, "0xD000 bakes in a ~+0x600000 addend (#167)");
    }

    /// #740: the Thumb-2 32-bit B<cond>.W (encoding T3) must pack the
    /// HALFWORD offset directly into S:J2:J1:imm6:imm11 — the byte offset is
    /// SignExtend(S:J2:J1:imm6:imm11:'0'). The old arm packed
    /// `halfword_offset >> 1`, HALVING every wide conditional branch's
    /// displacement: gust_poll's loop-head `br_if` to an outer block end
    /// landed mid-shape (a spurious state write + spurious calls on the
    /// empty-budget path). Narrow (16-bit) B<cond> was unaffected — only
    /// spans > 254 bytes hit the bug. Bytes cross-checked against the llvm
    /// disassembler (`bne.w #0x224` = f040 8112).
    #[test]
    fn test_encode_thumb_bcond_wide_t3_halfword_offset_740() {
        use synth_synthesis::Condition;
        let encoder = ArmEncoder::new_thumb2();

        // gust_poll's loop-head edge: NE, +0x112 halfwords (+0x224 bytes).
        let code = encoder
            .encode(&ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: 0x112,
            })
            .unwrap();
        assert_eq!(code.len(), 4, "offset beyond ±127 halfwords must be wide");
        let hw1 = u16::from_le_bytes([code[0], code[1]]);
        let hw2 = u16::from_le_bytes([code[2], code[3]]);
        assert_eq!(hw1, 0xF040, "T3 hw1: 1111 0 S=0 cond=NE imm6=0");
        assert_eq!(
            hw2, 0x8112,
            "T3 hw2 imm11 must carry halfword offset bits [10:0] directly — \
             0x8089 (offset>>1) is the halved #740 miscompile"
        );

        // Backward wide branch: EQ, -0x100 halfwords. S=1, J2=J1=1,
        // imm6=0b111111, imm11=0x700 → f43f af00.
        let code = encoder
            .encode(&ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: -0x100,
            })
            .unwrap();
        assert_eq!(code.len(), 4);
        let hw1 = u16::from_le_bytes([code[0], code[1]]);
        let hw2 = u16::from_le_bytes([code[2], code[3]]);
        assert_eq!(hw1, 0xF43F, "T3 hw1: S=1, cond=EQ, imm6=0x3F");
        assert_eq!(hw2, 0xAF00, "T3 hw2: J1=1 J2=1 imm11=0x700");

        // Narrow encoding stays byte-identical (in-range offsets untouched).
        let code = encoder
            .encode(&ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 5,
            })
            .unwrap();
        assert_eq!(code, vec![0x05, 0xD0], "narrow B<cond> unchanged");

        // Out of the signed 20-bit T3 range: loud Err, never a truncated jump.
        assert!(
            encoder
                .encode(&ArmOp::BCondOffset {
                    cond: Condition::NE,
                    offset: 1 << 19,
                })
                .is_err(),
            "out-of-range T3 offset must be a loud decline"
        );
    }

    #[test]
    fn test_encode_sequence() {
        let encoder = ArmEncoder::new_arm32();
        let ops = vec![
            ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Imm(42),
            },
            ArmOp::Mov {
                rd: Reg::R1,
                op2: Operand2::Imm(10),
            },
            ArmOp::Add {
                rd: Reg::R2,
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            },
        ];

        let code = encoder.encode_sequence(&ops).unwrap();
        assert_eq!(code.len(), 12); // 3 instructions * 4 bytes
    }

    #[test]
    fn test_reg_to_bits() {
        assert_eq!(reg_to_bits(&Reg::R0), 0);
        assert_eq!(reg_to_bits(&Reg::R7), 7);
        assert_eq!(reg_to_bits(&Reg::SP), 13);
        assert_eq!(reg_to_bits(&Reg::LR), 14);
        assert_eq!(reg_to_bits(&Reg::PC), 15);
    }

    #[test]
    fn test_encode_bitwise_operations() {
        let encoder = ArmEncoder::new_arm32();

        let and_op = ArmOp::And {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Reg(Reg::R2),
        };
        let and_code = encoder.encode(&and_op).unwrap();
        assert_eq!(and_code.len(), 4);

        let orr_op = ArmOp::Orr {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Reg(Reg::R2),
        };
        let orr_code = encoder.encode(&orr_op).unwrap();
        assert_eq!(orr_code.len(), 4);

        let eor_op = ArmOp::Eor {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Reg(Reg::R2),
        };
        let eor_code = encoder.encode(&eor_op).unwrap();
        assert_eq!(eor_code.len(), 4);
    }

    // === Thumb-2 32-bit encoding tests ===

    #[test]
    fn test_encode_sdiv_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Sdiv {
            rd: Reg::R0,
            rn: Reg::R1,
            rm: Reg::R2,
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit Thumb-2 instruction

        // SDIV R0, R1, R2: 0xFB91 0xF0F2
        // First halfword: 0xFB90 | Rn(1) = 0xFB91
        // Second halfword: 0xF0F0 | Rd(0)<<8 | Rm(2) = 0xF0F2
        // Little-endian: [0x91, 0xFB, 0xF2, 0xF0]
        assert_eq!(code[0], 0x91);
        assert_eq!(code[1], 0xFB);
        assert_eq!(code[2], 0xF2);
        assert_eq!(code[3], 0xF0);
    }

    #[test]
    fn test_encode_udiv_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Udiv {
            rd: Reg::R0,
            rn: Reg::R1,
            rm: Reg::R2,
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit Thumb-2 instruction

        // UDIV R0, R1, R2: 0xFBB1 0xF0F2
        // Little-endian: [0xB1, 0xFB, 0xF2, 0xF0]
        assert_eq!(code[0], 0xB1);
        assert_eq!(code[1], 0xFB);
        assert_eq!(code[2], 0xF2);
        assert_eq!(code[3], 0xF0);
    }

    #[test]
    fn test_encode_mul_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Mul {
            rd: Reg::R0,
            rn: Reg::R1,
            rm: Reg::R2,
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit Thumb-2 instruction
    }

    #[test]
    fn test_encode_and_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::And {
            rd: Reg::R0,
            rn: Reg::R1,
            op2: Operand2::Reg(Reg::R2),
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit Thumb-2 instruction
    }

    #[test]
    fn test_encode_lsl_thumb2_low_regs() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Lsl {
            rd: Reg::R0,
            rn: Reg::R1,
            shift: 5,
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2); // 16-bit for low registers
    }

    #[test]
    fn test_encode_clz_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Clz {
            rd: Reg::R0,
            rm: Reg::R1,
        };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit Thumb-2 instruction
    }

    #[test]
    fn test_encode_bx_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Bx { rm: Reg::LR };

        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2); // 16-bit instruction

        // BX LR: 0x4770
        assert_eq!(code, vec![0x70, 0x47]);
    }

    // ========================================================================
    // f32 pseudo-op encoding tests
    // ========================================================================

    #[test]
    fn test_encode_f32_abs_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F32Abs {
            sd: VfpReg::S0,
            sm: VfpReg::S2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // Single VFP instruction
    }

    #[test]
    fn test_encode_f32_neg_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F32Neg {
            sd: VfpReg::S0,
            sm: VfpReg::S2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f32_sqrt_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F32Sqrt {
            sd: VfpReg::S0,
            sm: VfpReg::S2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f32_ceil_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F32Ceil {
            sd: VfpReg::S0,
            sm: VfpReg::S2,
        };
        let code = encoder.encode(&op).unwrap();
        // VMRS + BIC + ORR + VMSR + VCVT.S32.F32 + VMRS + BIC + VMSR + VCVT.F32.S32
        assert_eq!(code.len(), 36);
    }

    #[test]
    fn test_encode_f32_floor_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F32Floor {
            sd: VfpReg::S0,
            sm: VfpReg::S2,
        };
        let code = encoder.encode(&op).unwrap();
        // VMRS + BIC.W + ORR.W + VMSR + VCVT + VMRS + BIC.W + VMSR + VCVT.F32.S32
        assert_eq!(code.len(), 36);
    }

    #[test]
    fn test_encode_f32_min_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F32Min {
            sd: VfpReg::S0,
            sn: VfpReg::S2,
            sm: VfpReg::S4,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 16); // VMOV + VCMP + VMRS + conditional VMOV
    }

    #[test]
    fn test_encode_f32_max_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F32Max {
            sd: VfpReg::S0,
            sn: VfpReg::S2,
            sm: VfpReg::S4,
        };
        let code = encoder.encode(&op).unwrap();
        // VMOV(4) + VCMP(4) + VMRS(4) + IT(2) + VMOV(4) = 18
        assert_eq!(code.len(), 18);
    }

    #[test]
    fn test_encode_f32_copysign_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F32Copysign {
            sd: VfpReg::S0,
            sn: VfpReg::S2,
            sm: VfpReg::S4,
        };
        let code = encoder.encode(&op).unwrap();
        // VMOV + VMOV + AND + BIC + ORR + VMOV = 6 * 4 = 24
        assert_eq!(code.len(), 24);
    }

    // ========================================================================
    // f64 encoding tests
    // ========================================================================

    #[test]
    fn test_encode_f64_add_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Add {
            dd: VfpReg::D0,
            dn: VfpReg::D1,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
        // VADD.F64 D0, D1, D2: check coprocessor is cp11 (0xB)
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!((instr >> 8) & 0xF, 0xB); // cp11
    }

    #[test]
    fn test_encode_f64_sub_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F64Sub {
            dd: VfpReg::D0,
            dn: VfpReg::D1,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit VFP as two Thumb halfwords
    }

    #[test]
    fn test_encode_f64_mul_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Mul {
            dd: VfpReg::D0,
            dn: VfpReg::D1,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_div_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Div {
            dd: VfpReg::D0,
            dn: VfpReg::D1,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_abs_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Abs {
            dd: VfpReg::D0,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_neg_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Neg {
            dd: VfpReg::D0,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_sqrt_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Sqrt {
            dd: VfpReg::D0,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_load_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Load {
            dd: VfpReg::D0,
            addr: MemAddr::imm(Reg::R0, 8),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!((instr >> 8) & 0xF, 0xB); // cp11 for F64
        assert_eq!(instr & 0xFF, 2); // offset 8 / 4 = 2
    }

    #[test]
    fn test_encode_f64_store_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F64Store {
            dd: VfpReg::D0,
            addr: MemAddr::imm(Reg::SP, 0),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_compare_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Eq {
            rd: Reg::R0,
            dn: VfpReg::D0,
            dm: VfpReg::D1,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 16); // VCMP + VMRS + MOV #0 + MOVcond #1
    }

    #[test]
    fn test_encode_f64_compare_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F64Lt {
            rd: Reg::R0,
            dn: VfpReg::D0,
            dm: VfpReg::D1,
        };
        let code = encoder.encode(&op).unwrap();
        // VCMP(4) + VMRS(4) + MOVS(2) + IT(2) + MOV(2) = 14
        assert_eq!(code.len(), 14);
    }

    #[test]
    fn test_encode_f64_const_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Const {
            dd: VfpReg::D0,
            value: 3.125,
        };
        let code = encoder.encode(&op).unwrap();
        // MOVW(4) + MOVT(4) + MOVW(4) + MOVT(4) + VMOV(4) = 20
        assert_eq!(code.len(), 20);
    }

    #[test]
    fn test_encode_f64_const_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F64Const {
            dd: VfpReg::D0,
            value: 2.5,
        };
        let code = encoder.encode(&op).unwrap();
        // MOVW(4) + MOVT(4) + MOVW(4) + MOVT(4) + VMOV(4) = 20
        assert_eq!(code.len(), 20);
    }

    #[test]
    fn test_encode_f64_convert_i32s_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64ConvertI32S {
            dd: VfpReg::D0,
            rm: Reg::R0,
        };
        let code = encoder.encode(&op).unwrap();
        // VMOV(4) + VCVT(4) = 8
        assert_eq!(code.len(), 8);
    }

    #[test]
    fn test_encode_f64_promote_f32_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64PromoteF32 {
            dd: VfpReg::D0,
            sm: VfpReg::S0,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // Single VCVT.F64.F32 instruction
    }

    #[test]
    fn test_encode_f64_promote_f32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F64PromoteF32 {
            dd: VfpReg::D0,
            sm: VfpReg::S0,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_i32_trunc_f64s_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::I32TruncF64S {
            rd: Reg::R0,
            dm: VfpReg::D0,
        };
        let code = encoder.encode(&op).unwrap();
        // VCVT(4) + VMOV(4) = 8
        assert_eq!(code.len(), 8);
    }

    #[test]
    fn test_encode_f64_reinterpret_i64_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64ReinterpretI64 {
            dd: VfpReg::D0,
            rmlo: Reg::R0,
            rmhi: Reg::R1,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // Single VMOV instruction
    }

    #[test]
    fn test_encode_i64_reinterpret_f64_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64ReinterpretF64 {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            dm: VfpReg::D0,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);
    }

    #[test]
    fn test_encode_f64_trunc_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::F64Trunc {
            dd: VfpReg::D0,
            dm: VfpReg::D1,
        };
        let code = encoder.encode(&op).unwrap();
        // GI-FPU-002 phase 3 (#369): a single VRINTZ.F64 (clang-verified
        // vrintz.f64 d0,d1 base) — no more FPSCR dance / S0 clobber.
        assert_eq!(code.len(), 4);
        assert_eq!(code, vec![0xb6, 0xee, 0xc1, 0x0b]);
    }

    /// GI-FPU-002 phase 3 (#369): the rewritten f64 tail sequences, byte-exact
    /// against clang (`-target thumbv7em-none-eabi -mfpu=fpv5-d16`). Each
    /// clobbers ONLY its destination (+R12/flags where noted) — the previous
    /// pseudo-ops staged through live S0/R0-R2 (the #615 class) and the
    /// min/max/rounding semantics were wrong (ordered IT select returned the
    /// wrong operand on NaN/±0; rounding round-tripped through a 32-bit int).
    #[test]
    fn test_369_f64_tail_thumb2_encodings_match_clang() {
        let enc = ArmEncoder::new_thumb2();
        // vrintn/vrintp/vrintm.f64 d1, d2 (FE space, never IT'd).
        for (op, want) in [
            (
                ArmOp::F64Nearest {
                    dd: VfpReg::D1,
                    dm: VfpReg::D2,
                },
                vec![0xb9, 0xfe, 0x42, 0x1b],
            ),
            (
                ArmOp::F64Ceil {
                    dd: VfpReg::D1,
                    dm: VfpReg::D2,
                },
                vec![0xba, 0xfe, 0x42, 0x1b],
            ),
            (
                ArmOp::F64Floor {
                    dd: VfpReg::D1,
                    dm: VfpReg::D2,
                },
                vec![0xbb, 0xfe, 0x42, 0x1b],
            ),
        ] {
            assert_eq!(enc.encode(&op).unwrap(), want, "{op:?}");
        }
        // vcmp.f64 d1,d2 ; vmrs ; vminnm.f64 d0,d1,d2 ; it vs ; vaddvs.f64
        let min = enc
            .encode(&ArmOp::F64Min {
                dd: VfpReg::D0,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            })
            .unwrap();
        assert_eq!(
            min,
            vec![
                0xb4, 0xee, 0x42, 0x1b, // vcmp.f64 d1, d2
                0xf1, 0xee, 0x10, 0xfa, // vmrs APSR_nzcv, fpscr
                0x81, 0xfe, 0x42, 0x0b, // vminnm.f64 d0, d1, d2
                0x68, 0xbf, // it vs
                0x31, 0xee, 0x02, 0x0b, // vaddvs.f64 d0, d1, d2
            ]
        );
        // vmaxnm variant flips only bit6 of the VMINNM word.
        let max = enc
            .encode(&ArmOp::F64Max {
                dd: VfpReg::D0,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            })
            .unwrap();
        assert_eq!(&max[8..12], &[0x81, 0xfe, 0x02, 0x0b]);
        // Destination aliasing a source must ERR (the NaN fix-up would read
        // a clobbered operand), never encode.
        assert!(
            enc.encode(&ArmOp::F64Min {
                dd: VfpReg::D1,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            })
            .is_err()
        );
        // copysign d0,(mag)d1,(sign)d2:
        // vmov r12,s5 ; cmp.w r12,#0 ; vabs.f64 d0,d1 ; it mi ; vnegmi.f64 d0,d0
        let cs = enc
            .encode(&ArmOp::F64Copysign {
                dd: VfpReg::D0,
                dn: VfpReg::D1,
                dm: VfpReg::D2,
            })
            .unwrap();
        assert_eq!(
            cs,
            vec![
                0x12, 0xee, 0x90, 0xca, // vmov r12, s5
                0xbc, 0xf1, 0x00, 0x0f, // cmp.w r12, #0
                0xb0, 0xee, 0xc1, 0x0b, // vabs.f64 d0, d1
                0x48, 0xbf, // it mi
                0xb1, 0xee, 0x40, 0x0b, // vnegmi.f64 d0, d0
            ]
        );
        // f32 copysign s0,(mag)s1,(sign)s2 — the R0-clobber-free rewrite:
        // vmov r12,s2 ; cmp.w r12,#0 ; vabs.f32 s0,s1 ; it mi ; vnegmi.f32
        let cs32 = enc
            .encode(&ArmOp::F32Copysign {
                sd: VfpReg::S0,
                sn: VfpReg::S1,
                sm: VfpReg::S2,
            })
            .unwrap();
        assert_eq!(
            cs32,
            vec![
                0x11, 0xee, 0x10, 0xca, // vmov r12, s2
                0xbc, 0xf1, 0x00, 0x0f, // cmp.w r12, #0
                0xb0, 0xee, 0xe0, 0x0a, // vabs.f32 s0, s1
                0x48, 0xbf, // it mi
                0xb1, 0xee, 0x40, 0x0a, // vnegmi.f32 s0, s0
            ]
        );
        // i32 -> f64 stages through the DESTINATION's S-alias (never S0) and
        // uses the CORRECT signed/unsigned VCVT bases (previously swapped):
        // vmov s0,r3 ; vcvt.f64.s32 d0,s0
        let conv_s = enc
            .encode(&ArmOp::F64ConvertI32S {
                dd: VfpReg::D0,
                rm: Reg::R3,
            })
            .unwrap();
        assert_eq!(
            conv_s,
            vec![
                0x00, 0xee, 0x10, 0x3a, // vmov s0, r3
                0xb8, 0xee, 0xc0, 0x0b, // vcvt.f64.s32 d0, s0
            ]
        );
        let conv_u = enc
            .encode(&ArmOp::F64ConvertI32U {
                dd: VfpReg::D0,
                rm: Reg::R3,
            })
            .unwrap();
        assert_eq!(&conv_u[4..8], &[0xb8, 0xee, 0x40, 0x0b]); // vcvt.f64.u32
        // f64 -> i32 stages through the SOURCE's S-alias (never S0):
        // vcvt.s32.f64 s2,d1 ; vmov r3,s2
        let trunc_s = enc
            .encode(&ArmOp::I32TruncF64S {
                rd: Reg::R3,
                dm: VfpReg::D1,
            })
            .unwrap();
        assert_eq!(
            trunc_s,
            vec![
                0xbd, 0xee, 0xc1, 0x1b, // vcvt.s32.f64 s2, d1
                0x11, 0xee, 0x10, 0x3a, // vmov r3, s2
            ]
        );
        let trunc_u = enc
            .encode(&ArmOp::I32TruncF64U {
                rd: Reg::R3,
                dm: VfpReg::D1,
            })
            .unwrap();
        assert_eq!(&trunc_u[0..4], &[0xbc, 0xee, 0xc1, 0x1b]); // vcvt.u32.f64
        // f32.demote_f64: vcvt.f32.f64 s1, d2
        let demote = enc
            .encode(&ArmOp::F32DemoteF64 {
                sd: VfpReg::S1,
                dm: VfpReg::D2,
            })
            .unwrap();
        assert_eq!(demote, vec![0xf7, 0xee, 0xc2, 0x0b]);
    }

    #[test]
    fn test_encode_f64_min_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::F64Min {
            dd: VfpReg::D0,
            dn: VfpReg::D1,
            dm: VfpReg::D2,
        };
        let code = encoder.encode(&op).unwrap();
        // VMOV + VCMP + VMRS + conditional VMOV = 16
        assert_eq!(code.len(), 16);
    }

    #[test]
    fn test_f64_cp11_encoding() {
        // Verify that F64 instructions use coprocessor 11 (0xB), not 10 (0xA)
        let encoder = ArmEncoder::new_arm32();

        // F64Add
        let code = encoder
            .encode(&ArmOp::F64Add {
                dd: VfpReg::D0,
                dn: VfpReg::D0,
                dm: VfpReg::D0,
            })
            .unwrap();
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!((instr >> 8) & 0xF, 0xB, "F64 should use cp11");

        // F32Add for comparison
        let code = encoder
            .encode(&ArmOp::F32Add {
                sd: VfpReg::S0,
                sn: VfpReg::S0,
                sm: VfpReg::S0,
            })
            .unwrap();
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!((instr >> 8) & 0xF, 0xA, "F32 should use cp10");
    }

    #[test]
    fn test_dreg_encoding_higher_registers() {
        let encoder = ArmEncoder::new_arm32();

        // Test with D15 (highest register)
        let op = ArmOp::F64Add {
            dd: VfpReg::D15,
            dn: VfpReg::D14,
            dm: VfpReg::D13,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4);

        // Verify the register encoding worked (instruction is valid)
        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!((instr >> 8) & 0xF, 0xB); // cp11
    }

    // ========================================================================
    // Control flow encoding tests
    // ========================================================================

    #[test]
    fn test_encode_label_emits_no_bytes() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Label {
            name: ".Lblock_end_0".to_string(),
        };
        let code = encoder.encode(&op).unwrap();
        assert!(code.is_empty(), "Label should emit zero bytes");

        let encoder32 = ArmEncoder::new_arm32();
        let code32 = encoder32.encode(&op).unwrap();
        assert!(
            code32.is_empty(),
            "Label should emit zero bytes in ARM32 too"
        );
    }

    #[test]
    fn test_encode_bcc_eq_thumb2() {
        use synth_synthesis::Condition;
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Bcc {
            cond: Condition::EQ,
            label: "target".to_string(),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2); // 16-bit conditional branch

        // BEQ with offset 0: 0xD000 in little-endian
        assert_eq!(code, vec![0x00, 0xD0]);
    }

    #[test]
    fn test_encode_bcc_ne_thumb2() {
        use synth_synthesis::Condition;
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Bcc {
            cond: Condition::NE,
            label: "target".to_string(),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2);

        // BNE with offset 0: 0xD100 in little-endian
        assert_eq!(code, vec![0x00, 0xD1]);
    }

    #[test]
    fn test_encode_bcc_arm32() {
        use synth_synthesis::Condition;
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Bcc {
            cond: Condition::EQ,
            label: "target".to_string(),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4); // 32-bit ARM instruction

        let instr = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        // BEQ: cond=0x0, opcode=0xA, offset=0
        assert_eq!(instr & 0xF0000000, 0x00000000); // EQ condition
        assert_eq!(instr & 0x0F000000, 0x0A000000); // Branch opcode
    }

    #[test]
    fn test_encode_udf_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Udf { imm: 0 };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2); // 16-bit

        // UDF #0: 0xDE00 in little-endian
        assert_eq!(code, vec![0x00, 0xDE]);
    }

    /// #610: the i64 rot/div/rem expansions must land the result in the
    /// selector-assigned rd pair and leave R0-R3 preserved (restored from the
    /// fixed-ABI wrapper's save area) — pre-#610 the rot expansion's own
    /// `POP {R4}` restored stale scratch OVER the result (rd_lo == R4) and
    /// the div/rem expansions ignored their register fields outright.
    #[test]
    fn test_610_i64_rot_expansion_ends_with_rd_movs_and_restore() {
        let encoder = ArmEncoder::new_thumb2();
        for op in [
            ArmOp::I64Rotl {
                rdlo: Reg::R4,
                rdhi: Reg::R5,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                shift: Reg::R2,
            },
            ArmOp::I64Rotr {
                rdlo: Reg::R4,
                rdhi: Reg::R5,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                shift: Reg::R2,
            },
        ] {
            let code = encoder.encode(&op).unwrap();
            assert_eq!(code.len(), 102, "register-independent size (estimator pin)");
            // Tail: MOV r5, r1 (0x460D); MOV r4, r0 (0x4604); POP {r0..r3}
            // (rd pair r4:r5 does not overlap the save area — all 4 restored).
            let tail: Vec<u16> = code[code.len() - 12..]
                .chunks(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect();
            assert_eq!(tail, vec![0x460D, 0x4604, 0xBC01, 0xBC02, 0xBC04, 0xBC08]);
        }
    }

    /// #610: div/rem expansions honor rd and carry the divide-by-zero trap
    /// guard (`ORRS R12, R2, R3; BNE +0; UDF #0`) after operand marshaling.
    #[test]
    fn test_610_i64_div_rem_expansion_guard_and_rd() {
        let encoder = ArmEncoder::new_thumb2();
        let mk = |which: u8| {
            let (rdlo, rdhi, rnlo, rnhi, rmlo, rmhi) =
                (Reg::R4, Reg::R5, Reg::R0, Reg::R1, Reg::R2, Reg::R3);
            match which {
                0 => ArmOp::I64DivU {
                    rdlo,
                    rdhi,
                    rnlo,
                    rnhi,
                    rmlo,
                    rmhi,
                    elide_zero_guard: false,
                },
                1 => ArmOp::I64RemU {
                    rdlo,
                    rdhi,
                    rnlo,
                    rnhi,
                    rmlo,
                    rmhi,
                    elide_zero_guard: false,
                },
                2 => ArmOp::I64DivS {
                    rdlo,
                    rdhi,
                    rnlo,
                    rnhi,
                    rmlo,
                    rmhi,
                    elide_zero_guard: false,
                    elide_overflow_guard: false,
                },
                _ => ArmOp::I64RemS {
                    rdlo,
                    rdhi,
                    rnlo,
                    rnhi,
                    rmlo,
                    rmhi,
                    elide_zero_guard: false,
                },
            }
        };
        for which in 0..4u8 {
            let code = encoder.encode(&mk(which)).unwrap();
            // Zero-divisor trap guard right after the 26-byte marshal prologue.
            let guard: Vec<u16> = code[26..34]
                .chunks(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect();
            assert_eq!(
                guard,
                vec![0xEA52, 0x0C03, 0xD100, 0xDE00],
                "ORRS R12,R2,R3; BNE +0; UDF #0"
            );
            // Tail: result into rd pair (r5:r4), then restore all of R0-R3.
            let tail: Vec<u16> = code[code.len() - 12..]
                .chunks(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect();
            assert_eq!(tail, vec![0x460D, 0x4604, 0xBC01, 0xBC02, 0xBC04, 0xBC08]);
        }
    }

    /// #610: when rd overlaps R0-R3 the restore must SKIP the result
    /// registers (drop the saved caller word) instead of popping over them.
    #[test]
    fn test_610_i64_divu_rd_in_r0_r1_skips_restore() {
        let encoder = ArmEncoder::new_thumb2();
        let code = encoder
            .encode(&ArmOp::I64DivU {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
                elide_zero_guard: false,
            })
            .unwrap();
        let tail: Vec<u16> = code[code.len() - 12..]
            .chunks(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        // MOV r1,r1 / MOV r0,r0 (no-ops, size-stable), ADD SP,#4 twice
        // (discard saved r0/r1 — the result lives there), POP {r2}, POP {r3}.
        assert_eq!(tail, vec![0x4609, 0x4600, 0xB001, 0xB001, 0xBC04, 0xBC08]);
    }

    /// #610: a fully swapped rd pair (rd_lo=R1, rd_hi=R0) cannot be
    /// materialized by two MOVs in either order — must be a loud Err, never
    /// silent corruption. (Selector pairs are consecutive, so unreachable.)
    #[test]
    fn test_610_i64_swapped_rd_pair_rejected() {
        let encoder = ArmEncoder::new_thumb2();
        let result = encoder.encode(&ArmOp::I64RemU {
            rdlo: Reg::R1,
            rdhi: Reg::R0,
            rnlo: Reg::R2,
            rnhi: Reg::R3,
            rmlo: Reg::R4,
            rmhi: Reg::R5,
            elide_zero_guard: false,
        });
        assert!(result.is_err(), "swapped rd pair must be rejected loudly");
    }

    /// #632: the I64Popcnt expansion's own scratch restore (`POP {R3,R4,R5}`)
    /// must not clobber the result. Pre-fix the total was materialized with
    /// `ADDS rd, R4, R5` BEFORE the pop, so any allocator-assigned
    /// rd ∈ {R3,R4,R5} received stale stack garbage. Post-fix the count is
    /// carried across the restore in R12 (never allocatable, never restored)
    /// and moved into rd only after the pop — structurally rd-independent.
    #[test]
    fn test_632_i64_popcnt_result_survives_scratch_restore() {
        let encoder = ArmEncoder::new_thumb2();
        // Every allocatable rd, including the restore set {R3,R4,R5} and R8.
        for rd in [
            Reg::R0,
            Reg::R2,
            Reg::R3,
            Reg::R4,
            Reg::R5,
            Reg::R6,
            Reg::R8,
        ] {
            let code = encoder
                .encode(&ArmOp::I64Popcnt {
                    rd,
                    rnlo: Reg::R6,
                    rnhi: Reg::R7,
                })
                .unwrap();
            assert_eq!(code.len(), 176, "register-independent size (estimator pin)");
            let hw: Vec<u16> = code
                .chunks(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect();
            let pop = hw
                .iter()
                .position(|&h| h == 0xBC38)
                .expect("POP {R3,R4,R5} present");
            // Immediately before the POP: ADD.W R12, R4, R5 (the total lives
            // in R12, which the POP cannot touch).
            assert_eq!(
                &hw[pop - 2..pop],
                &[0xEB04, 0x0C05],
                "total must be carried in R12 across the restore"
            );
            // Immediately after the POP: MOV rd, R12.
            let rd_bits = match rd {
                Reg::R8 => 8u16,
                Reg::R6 => 6,
                Reg::R5 => 5,
                Reg::R4 => 4,
                Reg::R3 => 3,
                Reg::R2 => 2,
                _ => 0,
            };
            let expect_mov = 0x4600 | (((rd_bits >> 3) & 1) << 7) | (12 << 3) | (rd_bits & 7);
            assert_eq!(hw[pop + 1], expect_mov, "MOV rd, R12 after the restore");
            // No write into rd between the PUSH and the POP (the old
            // pre-restore ADDS is gone).
            assert!(
                !hw[..pop].contains(&(0x1800 | (5 << 6) | (4 << 3) | rd_bits)),
                "no ADDS rd, R4, R5 before the restore pop"
            );
        }
    }

    /// #632 audit: the entry marshal must be permutation-safe. Pre-fix
    /// `MOV R4, rnlo; MOV R5, rnhi` read a clobbered R4 when the operand
    /// pair lived at (R3, R4). Post-fix rnlo routes through R12.
    #[test]
    fn test_632_i64_popcnt_marshal_pair_at_r3_r4() {
        let encoder = ArmEncoder::new_thumb2();
        let code = encoder
            .encode(&ArmOp::I64Popcnt {
                rd: Reg::R0,
                rnlo: Reg::R3,
                rnhi: Reg::R4,
            })
            .unwrap();
        let hw: Vec<u16> = code
            .chunks(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        // PUSH {R3,R4,R5}; MOV R12, R3; MOV R5, R4 (rnhi read BEFORE any
        // write to R4); MOV R4, R12.
        assert_eq!(hw[0], 0xB438);
        assert_eq!(hw[1], 0x4600 | (1 << 7) | (3 << 3) | 4, "MOV R12, rnlo");
        assert_eq!(hw[2], 0x4600 | (4 << 3) | 5, "MOV R5, rnhi");
        assert_eq!(hw[3], 0x4664, "MOV R4, R12");
    }

    /// #632: A32 twin — same structural fix on the ARM-mode path
    /// (`--target cortex-r5`): total carried in R12 across the restore.
    #[test]
    fn test_632_a32_i64_popcnt_result_survives_scratch_restore() {
        let encoder = ArmEncoder::new_arm32();
        for rd in [Reg::R0, Reg::R3, Reg::R4, Reg::R5, Reg::R8] {
            let code = encoder
                .encode(&ArmOp::I64Popcnt {
                    rd,
                    rnlo: Reg::R6,
                    rnhi: Reg::R7,
                })
                .unwrap();
            let words: Vec<u32> = code
                .chunks(4)
                .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
                .collect();
            let pop = words
                .iter()
                .position(|&w| w == 0xE8BD_0038)
                .expect("POP {R3,R4,R5} present");
            assert_eq!(words[pop - 1], 0xE084_C005, "ADD R12, R4, R5 before POP");
            let rd_bits = match rd {
                Reg::R8 => 8u32,
                Reg::R5 => 5,
                Reg::R4 => 4,
                Reg::R3 => 3,
                _ => 0,
            };
            assert_eq!(
                words[pop + 1],
                0xE1A0_0000 | (rd_bits << 12) | 12,
                "MOV rd, R12 after the restore"
            );
        }
    }

    /// #633: I64DivS must carry the INT64_MIN/-1 overflow guard (mirroring
    /// the i32 path) right after the zero-divisor guard — dividend in R0:R1,
    /// divisor in R2:R3 on the #610/#613 fixed-ABI wrapper path.
    #[test]
    fn test_633_i64_divs_overflow_guard_emitted() {
        let encoder = ArmEncoder::new_thumb2();
        let code = encoder
            .encode(&ArmOp::I64DivS {
                rdlo: Reg::R4,
                rdhi: Reg::R5,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
                elide_zero_guard: false,
                elide_overflow_guard: false,
            })
            .unwrap();
        // 26-byte marshal + 8-byte zero-trap, then the 22-byte overflow guard.
        let guard: Vec<u16> = code[34..56]
            .chunks(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        assert_eq!(
            guard,
            vec![
                0xEA02, 0x0C03, // AND.W R12, R2, R3
                0xF11C, 0x0F01, // CMN.W R12, #1
                0xD105, // BNE .no_trap
                0x2800, // CMP R0, #0
                0xD103, // BNE .no_trap
                0xF1B1, 0x4F00, // CMP.W R1, #0x80000000
                0xD100, // BNE .no_trap
                0xDE00, // UDF #0 — signed-division overflow
            ],
            "INT64_MIN/-1 overflow guard after the zero-divisor guard"
        );
    }

    /// #633 fix-guard twin: I64RemS must NOT carry the overflow guard —
    /// rem_s(INT64_MIN, -1) is defined as 0 and must not trap. Exactly one
    /// UDF (the zero-divisor trap) in the whole expansion.
    #[test]
    fn test_633_i64_rems_has_no_overflow_guard() {
        let encoder = ArmEncoder::new_thumb2();
        for (is_rem_s, op) in [
            (
                true,
                ArmOp::I64RemS {
                    rdlo: Reg::R4,
                    rdhi: Reg::R5,
                    rnlo: Reg::R0,
                    rnhi: Reg::R1,
                    rmlo: Reg::R2,
                    rmhi: Reg::R3,
                    elide_zero_guard: false,
                },
            ),
            (
                false,
                ArmOp::I64DivS {
                    rdlo: Reg::R4,
                    rdhi: Reg::R5,
                    rnlo: Reg::R0,
                    rnhi: Reg::R1,
                    rmlo: Reg::R2,
                    rmhi: Reg::R3,
                    elide_zero_guard: false,
                    elide_overflow_guard: false,
                },
            ),
        ] {
            let code = encoder.encode(&op).unwrap();
            let udfs = code
                .chunks(2)
                .filter(|c| u16::from_le_bytes([c[0], c[1]]) == 0xDE00)
                .count();
            let want = if is_rem_s { 1 } else { 2 };
            assert_eq!(
                udfs, want,
                "rem_s: zero-trap only; div_s: zero-trap + overflow trap"
            );
        }
    }

    /// #494 phase 2b: `elide_zero_guard` drops EXACTLY the 8-byte fused
    /// zero-trap (`ORRS.W R12,R2,R3; BNE; UDF #0`) and nothing else — the
    /// rest of the expansion is byte-identical (splice check).
    #[test]
    fn test_494_i64_zero_guard_elision_is_exact_splice() {
        let encoder = ArmEncoder::new_thumb2();
        let mk = |elide_zero_guard: bool| {
            encoder
                .encode(&ArmOp::I64DivU {
                    rdlo: Reg::R4,
                    rdhi: Reg::R5,
                    rnlo: Reg::R0,
                    rnhi: Reg::R1,
                    rmlo: Reg::R2,
                    rmhi: Reg::R3,
                    elide_zero_guard,
                })
                .unwrap()
        };
        let full = mk(false);
        let elided = mk(true);
        assert_eq!(full.len(), elided.len() + 8, "zero guard is 8 bytes");
        // Marshal prologue (26 B) unchanged, guard (8 B) gone, tail identical.
        assert_eq!(&full[..26], &elided[..26]);
        assert_eq!(
            &full[26..34],
            &[0x52, 0xEA, 0x03, 0x0C, 0x00, 0xD1, 0x00, 0xDE],
            "the spliced-out bytes are exactly ORRS.W; BNE; UDF #0"
        );
        assert_eq!(&full[34..], &elided[26..]);
    }

    /// #494 phase 2b two-guard distinction (the #633/#634 synergy): a
    /// divisor-nonzero fact elides ONLY the zero guard — the INT64_MIN/-1
    /// OVERFLOW guard is a separate obligation and must survive
    /// `elide_zero_guard: true`. Pinned on div_s in all flag states.
    #[test]
    fn test_494_i64_divs_overflow_guard_retained_when_only_zero_elided() {
        let encoder = ArmEncoder::new_thumb2();
        let mk = |zero: bool, ovf: bool| {
            encoder
                .encode(&ArmOp::I64DivS {
                    rdlo: Reg::R4,
                    rdhi: Reg::R5,
                    rnlo: Reg::R0,
                    rnhi: Reg::R1,
                    rmlo: Reg::R2,
                    rmhi: Reg::R3,
                    elide_zero_guard: zero,
                    elide_overflow_guard: ovf,
                })
                .unwrap()
        };
        let udf_count = |code: &[u8]| {
            code.chunks(2)
                .filter(|c| u16::from_le_bytes([c[0], c[1]]) == 0xDE00)
                .count()
        };
        let full = mk(false, false);
        let zero_only = mk(true, false);
        let both = mk(true, true);
        assert_eq!(udf_count(&full), 2, "baseline: zero trap + overflow trap");
        assert_eq!(
            udf_count(&zero_only),
            1,
            "divisor-nonzero elides the zero trap ONLY — the #633 overflow \
             guard must be retained"
        );
        // The retained guard is the 22-byte overflow sequence, now right
        // after the 26-byte marshal prologue.
        let guard: Vec<u16> = zero_only[26..48]
            .chunks(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        assert_eq!(
            guard,
            vec![
                0xEA02, 0x0C03, 0xF11C, 0x0F01, 0xD105, 0x2800, 0xD103, 0xF1B1, 0x4F00, 0xD100,
                0xDE00,
            ],
            "the surviving guard is the INT64_MIN/-1 overflow trap"
        );
        assert_eq!(full.len(), zero_only.len() + 8);
        assert_eq!(zero_only.len(), both.len() + 22);
        assert_eq!(udf_count(&both), 0, "both obligations discharged ⇒ no UDF");
    }

    /// #494 phase 2b A32 twin: zero-guard elision is an exact 12-byte splice
    /// and the A32 overflow guard survives a zero-only elision.
    #[test]
    fn test_494_a32_i64_guard_elision() {
        let encoder = ArmEncoder::new_arm32();
        let mk = |zero: bool, ovf: bool| {
            encoder
                .encode(&ArmOp::I64DivS {
                    rdlo: Reg::R4,
                    rdhi: Reg::R5,
                    rnlo: Reg::R0,
                    rnhi: Reg::R1,
                    rmlo: Reg::R2,
                    rmhi: Reg::R3,
                    elide_zero_guard: zero,
                    elide_overflow_guard: ovf,
                })
                .unwrap()
        };
        let full = mk(false, false);
        let zero_only = mk(true, false);
        let both = mk(true, true);
        // A32 zero guard = 3 words (ORRS/BNE/UDF), overflow guard = 6 words.
        assert_eq!(full.len(), zero_only.len() + 12);
        assert_eq!(zero_only.len(), both.len() + 24);
        let udf_count = |code: &[u8]| {
            code.chunks(4)
                .filter(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]) == 0xE7F0_00F0)
                .count()
        };
        assert_eq!(udf_count(&full), 2);
        assert_eq!(
            udf_count(&zero_only),
            1,
            "A32: overflow guard retained under zero-only elision"
        );
        assert_eq!(udf_count(&both), 0);
    }

    /// #633: A32 twin — the conditional-execution overflow guard on the
    /// ARM-mode I64DivS, and its absence from I64RemS.
    #[test]
    fn test_633_a32_i64_divs_overflow_guard() {
        let encoder = ArmEncoder::new_arm32();
        let mk_divs = ArmOp::I64DivS {
            rdlo: Reg::R4,
            rdhi: Reg::R5,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
            elide_zero_guard: false,
            elide_overflow_guard: false,
        };
        let code = encoder.encode(&mk_divs).unwrap();
        let words: Vec<u32> = code
            .chunks(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        let guard = [
            0xE002_C003u32, // AND   R12, R2, R3
            0xE37C_0001,    // CMN   R12, #1
            0x0350_0000,    // CMPEQ R0, #0
            0x0351_0102,    // CMPEQ R1, #0x80000000
            0x1A00_0000,    // BNE +1 insn
            0xE7F0_00F0,    // UDF #0
        ];
        assert!(
            words.windows(6).any(|w| w == guard),
            "A32 I64DivS carries the INT64_MIN/-1 overflow guard"
        );
        let rems = encoder
            .encode(&ArmOp::I64RemS {
                rdlo: Reg::R4,
                rdhi: Reg::R5,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
                elide_zero_guard: false,
            })
            .unwrap();
        let rems_udfs = rems
            .chunks(4)
            .filter(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]) == 0xE7F0_00F0)
            .count();
        assert_eq!(rems_udfs, 1, "A32 I64RemS keeps only the zero-divisor trap");
    }

    #[test]
    fn test_encode_nop_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Nop;
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2); // 16-bit

        // NOP: 0xBF00 in little-endian
        assert_eq!(code, vec![0x00, 0xBF]);
    }

    // =========================================================================
    // i64 Thumb-2 encoding tests
    // =========================================================================

    #[test]
    fn test_encode_i64_add_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Add {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        };
        let code = encoder.encode(&op).unwrap();
        // Should emit ADDS (2 bytes) + ADC.W (4 bytes) = 6 bytes
        assert_eq!(code.len(), 6, "I64Add should be 6 bytes (ADDS + ADC.W)");
    }

    #[test]
    fn test_encode_i64_sub_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Sub {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        };
        let code = encoder.encode(&op).unwrap();
        // Should emit SUBS (2 bytes) + SBC.W (4 bytes) = 6 bytes
        assert_eq!(code.len(), 6, "I64Sub should be 6 bytes (SUBS + SBC.W)");
    }

    #[test]
    fn test_encode_i64_and_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64And {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        };
        let code = encoder.encode(&op).unwrap();
        // AND.W (4 bytes) + AND.W (4 bytes) = 8 bytes
        assert!(code.len() >= 4, "I64And should emit at least 4 bytes");
    }

    #[test]
    fn test_encode_i64_or_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Or {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        };
        let code = encoder.encode(&op).unwrap();
        assert!(code.len() >= 4, "I64Or should emit at least 4 bytes");
    }

    #[test]
    fn test_encode_i64_xor_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Xor {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        };
        let code = encoder.encode(&op).unwrap();
        assert!(code.len() >= 4, "I64Xor should emit at least 4 bytes");
    }

    #[test]
    fn test_encode_i64_const_small_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        // Small constant: only needs MOVW for each half
        let op = ArmOp::I64Const {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            value: 42,
        };
        let code = encoder.encode(&op).unwrap();
        // MOVW R0, #42 (4 bytes) + MOVW R1, #0 (4 bytes) = 8 bytes minimum
        assert!(code.len() >= 8, "I64Const should emit at least 8 bytes");
    }

    #[test]
    fn test_encode_i64_const_large_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        // Large constant: needs MOVW+MOVT for each half
        let op = ArmOp::I64Const {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            value: 0x1234_5678_9ABC_DEF0_u64 as i64,
        };
        let code = encoder.encode(&op).unwrap();
        // MOVW + MOVT for lo (8 bytes) + MOVW + MOVT for hi (8 bytes) = 16 bytes
        assert_eq!(
            code.len(),
            16,
            "I64Const with large value should be 16 bytes"
        );
    }

    #[test]
    fn test_encode_i64_extend_i32_s_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64ExtendI32S {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rn: Reg::R0,
        };
        let code = encoder.encode(&op).unwrap();
        // When rdlo == rn, only ASR (4 bytes) is emitted
        assert_eq!(
            code.len(),
            4,
            "I64ExtendI32S (same reg) should be 4 bytes (ASR only)"
        );
    }

    #[test]
    fn test_encode_i64_extend_i32_s_diff_reg_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64ExtendI32S {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rn: Reg::R2,
        };
        let code = encoder.encode(&op).unwrap();
        // MOV rdlo, rn (2 bytes for low regs) + ASR rdhi, rdlo, #31 (4 bytes) = 6 bytes
        assert!(
            code.len() >= 6,
            "I64ExtendI32S (diff reg) should be at least 6 bytes"
        );
    }

    #[test]
    fn test_encode_i64_extend_i32_u_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64ExtendI32U {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            rn: Reg::R0,
        };
        let code = encoder.encode(&op).unwrap();
        // When rdlo == rn, only MOV rdhi, #0 (2 bytes) is emitted
        assert_eq!(
            code.len(),
            2,
            "I64ExtendI32U (same reg) should be 2 bytes (MOV #0 only)"
        );
    }

    #[test]
    fn test_encode_i32_wrap_i64_nop_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        // When rd == rnlo, should be a NOP
        let op = ArmOp::I32WrapI64 {
            rd: Reg::R0,
            rnlo: Reg::R0,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 2, "I32WrapI64 same reg should be NOP (2 bytes)");
        assert_eq!(code, vec![0x00, 0xBF]); // NOP
    }

    #[test]
    fn test_encode_i32_wrap_i64_diff_reg_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I32WrapI64 {
            rd: Reg::R2,
            rnlo: Reg::R0,
        };
        let code = encoder.encode(&op).unwrap();
        // MOV R2, R0 (2 or 4 bytes)
        assert!(
            code.len() >= 2,
            "I32WrapI64 diff reg should emit at least 2 bytes"
        );
    }

    #[test]
    fn test_encode_i64_eqz_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Eqz {
            rd: Reg::R0,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
        };
        let code = encoder.encode(&op).unwrap();
        // Delegates to I64SetCondZ which is already encoded
        assert!(
            code.len() >= 6,
            "I64Eqz should emit at least 6 bytes for ORR+ITE+MOV+MOV"
        );
    }

    #[test]
    fn test_encode_i64_eq_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Eq {
            rd: Reg::R0,
            rnlo: Reg::R0,
            rnhi: Reg::R1,
            rmlo: Reg::R2,
            rmhi: Reg::R3,
        };
        let code = encoder.encode(&op).unwrap();
        // Delegates to I64SetCond EQ: CMP lo + IT EQ + CMPEQ hi + ITE EQ + MOV 1 + MOV 0
        assert!(code.len() >= 10, "I64Eq should emit at least 10 bytes");
    }

    #[test]
    fn test_encode_i64_ldr_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Ldr {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr::imm(Reg::SP, 0),
        };
        let code = encoder.encode(&op).unwrap();
        // Two LDR instructions (lo at offset, hi at offset+4)
        assert!(code.len() >= 4, "I64Ldr should emit at least 4 bytes");
    }

    #[test]
    fn test_372_i64_ldr_indexed_materializes_address() {
        // #372: a memory i64.load carries an index register (R11 + addr + off).
        // The encoder must materialize `ip = base + index` (ADD.W) and load via
        // `[ip,#off]` — NOT drop the index. A frame (non-indexed) i64.load must
        // stay byte-identical (plain `[base,#off]`, no ADD).
        let encoder = ArmEncoder::new_thumb2();
        let indexed = encoder
            .encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, 0),
            })
            .unwrap();
        // ADD.W ip, fp, r0 = eb0b 0c00 (byte-verified vs arm-none-eabi-as).
        assert_eq!(
            &indexed[0..4],
            &[0x0b, 0xeb, 0x00, 0x0c],
            "indexed I64Ldr must start with ADD.W ip, base, index"
        );
        let frame = encoder
            .encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::imm(Reg::SP, 8),
            })
            .unwrap();
        // No index -> no ADD.W prefix (byte-identical frame access).
        assert_ne!(
            &frame[0..2],
            &[0x0b, 0xeb],
            "frame (non-indexed) I64Ldr must NOT emit an ADD.W"
        );
    }

    #[test]
    fn test_382_i64_ldst_large_offset_materializes_not_skips() {
        // #382: an indexed i64.load/store whose static offset > 0xFFF must
        // MATERIALIZE the offset into the base — NOT return Err (skip the fn).
        // Sequence for reg_imm(R11, R0, 5000): MOVW ip,#5000 ; ADD ip,r0,ip ;
        // ADD ip,ip,fp ; LDR/STR halves at [ip,#0] / [ip,#4]. Byte-verified tail
        // vs arm-none-eabi-as.
        let encoder = ArmEncoder::new_thumb2();
        // 0x1388 > 0xFFF (MemAddr is not Copy, so build it per use).

        let ld = encoder
            .encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, 5000),
            })
            .expect("large-offset i64.load must lower, not skip");
        // MOVW ip,#0x1388 (4) + ADD ip,r0,ip (4) + ADD ip,ip,fp (4) + 2 LDR (8).
        assert_eq!(ld.len(), 20, "expected MOVW + 2×ADD + 2×LDR");
        // Must NOT be the small-offset `ADD.W ip, fp, r0` (0x0b 0xeb) prefix —
        // that path can only reach imm12 offsets.
        assert_ne!(
            &ld[0..2],
            &[0x0b, 0xeb],
            "must materialize the large offset"
        );
        // Effective base built in ip, then halves at [ip,#0] / [ip,#4].
        assert_eq!(
            &ld[4..20],
            &[
                0x00, 0xeb, 0x0c, 0x0c, // ADD.W ip, r0, ip
                0x0c, 0xeb, 0x0b, 0x0c, // ADD.W ip, ip, fp
                0xdc, 0xf8, 0x00, 0x00, // LDR.W r0, [ip, #0]
                0xdc, 0xf8, 0x04, 0x10, // LDR.W r1, [ip, #4]
            ],
            "large-offset i64.load must fold offset into ip and access [ip,#0]/[ip,#4]"
        );

        // Store: same base materialization, STR halves.
        let st = encoder
            .encode(&ArmOp::I64Str {
                rdlo: Reg::R2,
                rdhi: Reg::R3,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, 5000),
            })
            .expect("large-offset i64.store must lower, not skip");
        assert_eq!(st.len(), 20);
        assert_eq!(
            &st[4..20],
            &[
                0x00, 0xeb, 0x0c, 0x0c, // ADD.W ip, r0, ip
                0x0c, 0xeb, 0x0b, 0x0c, // ADD.W ip, ip, fp
                0xcc, 0xf8, 0x00, 0x20, // STR.W r2, [ip, #0]
                0xcc, 0xf8, 0x04, 0x30, // STR.W r3, [ip, #4]
            ],
            "large-offset i64.store must fold offset into ip and access [ip,#0]/[ip,#4]"
        );

        // Small-offset (imm12) indexed access stays byte-identical (#372): the
        // effective base is a single `ADD.W ip, fp, r0` and the halves keep the
        // folded immediates — NO extra MOVW/ADD.
        let small = encoder
            .encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, 8),
            })
            .unwrap();
        assert_eq!(
            &small[0..4],
            &[0x0b, 0xeb, 0x00, 0x0c],
            "small-offset indexed i64 must keep the single ADD.W ip, fp, r0"
        );
        assert_eq!(small.len(), 12, "ADD.W + 2×LDR.W (offset folded in imm12)");
    }

    /// RQ-63-ARMI64OFF (#1165): A32 `I64Ldr`/`I64Str` at and past the pair
    /// form's immediate boundary. Bytes verified against `arm-none-eabi-as`
    /// (`.arch armv7-r`, `.arm`). 4091 is the last offset the pair folds (the
    /// high half sits at 4095 = imm12 max); 4092 is the straddle the v0.62
    /// census declined on (low half fits, high half does not).
    #[test]
    fn test_1165_a32_i64_ldst_offset_boundary_materializes() {
        let enc = ArmEncoder::new_arm32();
        let le = |ws: &[u32]| ws.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let ld = |off: i32| {
            enc.encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, off),
            })
        };
        // AT the boundary (4091): folded, byte-identical to the pre-#1165 form.
        assert_eq!(
            ld(4091).unwrap(),
            le(&[0xE08BC000, 0xE59C0FFB, 0xE59C1FFF]),
            "4091: add ip,fp,r0 ; ldr r0,[ip,#4091] ; ldr r1,[ip,#4095]"
        );
        // ONE ABOVE (4092): the high half would need #4096 → materialize.
        assert_eq!(
            ld(4092).unwrap(),
            le(&[0xE300CFFC, 0xE08CC00B, 0xE08CC000, 0xE59C0000, 0xE59C1004]),
            "4092: movw ip,#4092 ; add ip,ip,fp ; add ip,ip,r0 ; ldr r0,[ip] ; ldr r1,[ip,#4]"
        );
        // 4095 (low half at the imm12 max), 4096 (both out), 5000.
        assert_eq!(ld(4095).unwrap()[..4], le(&[0xE300CFFF])[..]);
        assert_eq!(ld(4096).unwrap()[..4], le(&[0xE301C000])[..]);
        assert_eq!(
            ld(5000).unwrap(),
            le(&[0xE301C388, 0xE08CC00B, 0xE08CC000, 0xE59C0000, 0xE59C1004])
        );
        // 70000 needs MOVT; store form.
        assert_eq!(
            enc.encode(&ArmOp::I64Str {
                rdlo: Reg::R2,
                rdhi: Reg::R3,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, 70000),
            })
            .unwrap(),
            le(&[
                0xE301C170, 0xE340C001, 0xE08CC00B, 0xE08CC000, 0xE58C2000, 0xE58C3004
            ]),
            "70000: movw ip,#0x1170 ; movt ip,#1 ; add ip,ip,fp ; add ip,ip,r0 ; str r2,[ip] ; str r3,[ip,#4]"
        );
        // A memarg >= 2^31 arrives negative (0xFFFFFFF8 as i32 = -8): the full
        // 32 bits are materialized, mod 2^32 — never clamped, never masked.
        assert_eq!(
            ld(-8).unwrap(),
            le(&[
                0xE30FCFF8, 0xE34FCFFF, 0xE08CC00B, 0xE08CC000, 0xE59C0000, 0xE59C1004
            ]),
            "0xfffffff8: movw ip,#0xfff8 ; movt ip,#0xffff ; add ; add ; ldr ; ldr"
        );
        // No index register (frame-style base), out of range: MOVW ; ADD ip,ip,base.
        assert_eq!(
            enc.encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::imm(Reg::SP, 5000),
            })
            .unwrap(),
            le(&[0xE301C388, 0xE08CC00D, 0xE59C0000, 0xE59C1004])
        );
        // The base IS the scratch: no free register → typed error, not a clobber.
        assert!(
            enc.encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::imm(Reg::R12, 5000),
            })
            .is_err(),
            "materializing over an R12 base must be refused, not clobber it"
        );
    }

    /// RQ-63-ARMI64OFF (#1165): the A32 WORD and SUB-WORD immediate arms used
    /// to MASK an out-of-range offset (`& 0xFFF` / `& 0xFF`) — a silent wrong
    /// address (`i32.load offset=5000` → `ldr r0,[ip,#904]`, `i32.load16_u
    /// offset=256` → `ldrh r0,[ip]`). At the field maximum the bytes are
    /// unchanged; one above, the offset is materialized. Bytes verified
    /// against `arm-none-eabi-as`.
    #[test]
    fn test_1165_a32_word_subword_offset_boundary_materializes_not_masks() {
        let enc = ArmEncoder::new_arm32();
        let le = |ws: &[u32]| ws.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let idx = |off: i32| MemAddr::reg_imm(Reg::R11, Reg::R0, off);
        let ldr = |addr| enc.encode(&ArmOp::Ldr { rd: Reg::R0, addr }).unwrap();
        let ldrh = |addr| enc.encode(&ArmOp::Ldrh { rd: Reg::R0, addr }).unwrap();
        let ldrsb = |addr| enc.encode(&ArmOp::Ldrsb { rd: Reg::R0, addr }).unwrap();
        let strh = |addr| enc.encode(&ArmOp::Strh { rd: Reg::R1, addr }).unwrap();
        let ldrb = |addr| enc.encode(&ArmOp::Ldrb { rd: Reg::R0, addr }).unwrap();
        // LDR imm12: 4095 at, 4096 above.
        assert_eq!(ldr(idx(4095)), le(&[0xE08BC000, 0xE59C0FFF]));
        assert_eq!(
            ldr(idx(4096)),
            le(&[0xE301C000, 0xE08CC00B, 0xE08CC000, 0xE59C0000]),
            "ldr 4096 must materialize, not mask to #0"
        );
        // LDRH imm8: 255 at, 256 above (the pre-fix bytes were `ldrh r0,[ip]`).
        assert_eq!(ldrh(idx(255)), le(&[0xE08BC000, 0xE1DC0FBF]));
        assert_eq!(
            ldrh(idx(256)),
            le(&[0xE300C100, 0xE08CC00B, 0xE08CC000, 0xE1DC00B0]),
            "ldrh 256 must materialize, not mask to #0"
        );
        // LDRSB imm8 (256 above), STRH imm8 (300 above).
        assert_eq!(
            ldrsb(idx(256)),
            le(&[0xE300C100, 0xE08CC00B, 0xE08CC000, 0xE1DC00D0])
        );
        assert_eq!(
            strh(idx(300)),
            le(&[0xE300C12C, 0xE08CC00B, 0xE08CC000, 0xE1CC10B0])
        );
        // LDRB is an imm12 form: 4095 at, 4096 above.
        assert_eq!(ldrb(idx(4095)), le(&[0xE08BC000, 0xE5DC0FFF]));
        assert_eq!(
            ldrb(idx(4096)),
            le(&[0xE301C000, 0xE08CC00B, 0xE08CC000, 0xE5DC0000])
        );
        // No index, out of range: MOVW ; ADD ip,ip,base ; access [ip].
        assert_eq!(
            ldr(MemAddr::imm(Reg::R0, 5000)),
            le(&[0xE301C388, 0xE08CC000, 0xE59C0000])
        );
        // The immediate arms are now a TRIPWIRE, never a mask.
        assert!(encode_mem_addr(&MemAddr::imm(Reg::R1, 0xFFF)).is_ok());
        assert!(
            encode_mem_addr(&MemAddr::imm(Reg::R1, 0x1000)).is_err(),
            "imm12 arm must refuse 0x1000, not mask it to #0"
        );
        assert!(encode_mem_addr_imm8(&MemAddr::imm(Reg::R1, 0xFF)).is_ok());
        assert!(
            encode_mem_addr_imm8(&MemAddr::imm(Reg::R1, 0x100)).is_err(),
            "imm8 arm must refuse 0x100, not mask it to #0"
        );
        // Base is the scratch: refused, not clobbered.
        assert!(
            enc.encode(&ArmOp::Ldr {
                rd: Reg::R0,
                addr: MemAddr::imm(Reg::R12, 5000),
            })
            .is_err()
        );
    }

    /// RQ-63-ARMI64OFF (#1165): Thumb-2 `i64_effective_base` used to CLAMP a
    /// negative offset (a memarg >= 2^31 after the selector's `as i32` cast)
    /// to 0 — `i64.load offset=0xfffffff8` read `[R11+addr]`. It now
    /// materializes the full 32 bits (MOVW+MOVT), the arithmetic the i32 word
    /// path uses for the same memarg. Bytes verified against
    /// `arm-none-eabi-as` (`.arch armv7e-m`, `.thumb`). A FRAME access with a
    /// negative offset (no index register) is refused loudly by
    /// `check_ldst_imm12`, never clamped.
    #[test]
    fn test_1165_thumb2_i64_negative_offset_materializes_not_clamps() {
        let enc = ArmEncoder::new_thumb2();
        let ld = enc
            .encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, -8),
            })
            .unwrap();
        assert_eq!(
            ld,
            vec![
                0x4f, 0xf6, 0xf8, 0x7c, // movw ip, #0xfff8
                0xcf, 0xf6, 0xff, 0x7c, // movt ip, #0xffff
                0x00, 0xeb, 0x0c, 0x0c, // add.w ip, r0, ip
                0x0c, 0xeb, 0x0b, 0x0c, // add.w ip, ip, fp
                0xdc, 0xf8, 0x00, 0x00, // ldr.w r0, [ip]
                0xdc, 0xf8, 0x04, 0x10, // ldr.w r1, [ip, #4]
            ],
            "0xfffffff8 must be materialized in full, not clamped to [ip,#0]"
        );
        let st = enc
            .encode(&ArmOp::I64Str {
                rdlo: Reg::R2,
                rdhi: Reg::R3,
                addr: MemAddr::reg_imm(Reg::R11, Reg::R0, i32::MIN),
            })
            .unwrap();
        assert_eq!(
            st,
            vec![
                0x40, 0xf2, 0x00, 0x0c, // movw ip, #0
                0xc8, 0xf2, 0x00, 0x0c, // movt ip, #0x8000
                0x00, 0xeb, 0x0c, 0x0c, // add.w ip, r0, ip
                0x0c, 0xeb, 0x0b, 0x0c, // add.w ip, ip, fp
                0xcc, 0xf8, 0x00, 0x20, // str.w r2, [ip]
                0xcc, 0xf8, 0x04, 0x30, // str.w r3, [ip, #4]
            ]
        );
        assert!(
            enc.encode(&ArmOp::I64Ldr {
                rdlo: Reg::R0,
                rdhi: Reg::R1,
                addr: MemAddr::imm(Reg::SP, -8),
            })
            .is_err(),
            "a negative frame offset must be refused, not clamped to [sp,#0]"
        );
    }

    #[test]
    fn test_encode_i64_str_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Str {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            addr: MemAddr::imm(Reg::SP, 0),
        };
        let code = encoder.encode(&op).unwrap();
        // Two STR instructions (lo at offset, hi at offset+4)
        assert!(code.len() >= 4, "I64Str should emit at least 4 bytes");
    }

    #[test]
    fn test_encode_i64_all_comparisons_thumb2() {
        let encoder = ArmEncoder::new_thumb2();

        let ops = vec![
            ArmOp::I64Ne {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64LtS {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64LtU {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64LeS {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64LeU {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64GtS {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64GtU {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64GeS {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
            ArmOp::I64GeU {
                rd: Reg::R0,
                rnlo: Reg::R0,
                rnhi: Reg::R1,
                rmlo: Reg::R2,
                rmhi: Reg::R3,
            },
        ];

        for op in &ops {
            let code = encoder.encode(op).unwrap();
            assert!(
                code.len() >= 8,
                "i64 comparison {:?} should emit at least 8 bytes, got {}",
                op,
                code.len()
            );
        }
    }

    #[test]
    fn test_encode_i64_const_zero_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Const {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            value: 0,
        };
        let code = encoder.encode(&op).unwrap();
        // MOVW R0, #0 (4 bytes) + MOVW R1, #0 (4 bytes) = 8 bytes
        assert_eq!(code.len(), 8, "I64Const(0) should be 8 bytes");
    }

    #[test]
    fn test_encode_i64_const_negative_one_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::I64Const {
            rdlo: Reg::R0,
            rdhi: Reg::R1,
            value: -1, // 0xFFFF_FFFF_FFFF_FFFF
        };
        let code = encoder.encode(&op).unwrap();
        // MOVW + MOVT for lo (8 bytes) + MOVW + MOVT for hi (8 bytes) = 16 bytes
        assert_eq!(code.len(), 16, "I64Const(-1) should be 16 bytes");
    }

    // =========================================================================
    // Sub-word load/store encoding tests
    // =========================================================================

    #[test]
    fn test_encode_ldrb_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Ldrb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 4),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "ARM32 LDRB should be 4 bytes");
        // LDRB R0, [R1, #4] = 0xE5D10004
        let encoded = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!(encoded, 0xE5D10004, "Should encode LDRB R0, [R1, #4]");
    }

    #[test]
    fn test_encode_strb_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Strb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "ARM32 STRB should be 4 bytes");
        // STRB R0, [R1, #0] = 0xE5C10000
        let encoded = u32::from_le_bytes([code[0], code[1], code[2], code[3]]);
        assert_eq!(encoded, 0xE5C10000, "Should encode STRB R0, [R1, #0]");
    }

    #[test]
    fn test_encode_ldrh_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Ldrh {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 2),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "ARM32 LDRH should be 4 bytes");
    }

    #[test]
    fn test_encode_strh_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Strh {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "ARM32 STRH should be 4 bytes");
    }

    #[test]
    fn test_encode_ldrsb_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Ldrsb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "ARM32 LDRSB should be 4 bytes");
    }

    #[test]
    fn test_encode_ldrsh_arm32() {
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::Ldrsh {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "ARM32 LDRSH should be 4 bytes");
    }

    #[test]
    fn test_encode_ldrb_thumb2_16bit() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Ldrb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 4),
        };
        let code = encoder.encode(&op).unwrap();
        // Low registers + small offset -> 16-bit encoding
        assert_eq!(
            code.len(),
            2,
            "Thumb-2 LDRB with small offset should be 16-bit"
        );
    }

    #[test]
    fn test_encode_ldrb_thumb2_32bit() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Ldrb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 100), // offset > 31 needs 32-bit
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            4,
            "Thumb-2 LDRB with large offset should be 32-bit"
        );
    }

    #[test]
    fn test_encode_strb_thumb2_16bit() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Strb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 10),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            2,
            "Thumb-2 STRB with small offset should be 16-bit"
        );
    }

    #[test]
    fn test_encode_ldrh_thumb2_16bit() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Ldrh {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 4), // offset aligned to 2, <= 62
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            2,
            "Thumb-2 LDRH with small aligned offset should be 16-bit"
        );
    }

    #[test]
    fn test_encode_strh_thumb2_16bit() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Strh {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 4),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            2,
            "Thumb-2 STRH with small aligned offset should be 16-bit"
        );
    }

    #[test]
    fn test_encode_ldrsb_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Ldrsb {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&op).unwrap();
        // LDRSB has no 16-bit immediate form, always 32-bit
        assert_eq!(code.len(), 4, "Thumb-2 LDRSB should be 32-bit");
    }

    #[test]
    fn test_encode_ldrsh_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::Ldrsh {
            rd: Reg::R0,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "Thumb-2 LDRSH should be 32-bit");
    }

    #[test]
    fn test_encode_memory_size_thumb2() {
        // #1441: EXACT BYTES, both page sizes. The previous assertion was
        // `!code.is_empty()`, which passes for ANY encoding — including the
        // shift-of-32 this lane's whole risk is about.
        let encoder = ArmEncoder::new_thumb2();

        // Default 64 KiB page: LSR.W R0, R10, #16.
        // 1110 1010 010 0 1111 | 0 imm3=100 Rd=0000 imm2=00 01 Rm=1010
        let dflt = encoder
            .encode(&ArmOp::MemorySize {
                rd: Reg::R0,
                page_log2: 16,
            })
            .unwrap();
        assert_eq!(
            dflt,
            vec![0x4F, 0xEA, 0x1A, 0x40],
            "the DEFAULT page must stay BYTE-IDENTICAL to the pre-#1441 \
             encoding — every frozen fixture depends on it"
        );

        // `(pagesize 1)`: the byte count IS the page count, so MOV.W R0, R10.
        // NOT an LSR with a zero immediate, which encodes a shift BY 32 and
        // would make `memory.size` return 0 for every byte-paged memory.
        let ps1 = encoder
            .encode(&ArmOp::MemorySize {
                rd: Reg::R0,
                page_log2: 0,
            })
            .unwrap();
        assert_eq!(
            ps1,
            vec![0x4F, 0xEA, 0x0A, 0x00],
            "(pagesize 1) must encode MOV.W R0, R10 — a shift of 0 is not an LSR"
        );
        assert_ne!(ps1, dflt, "the two page sizes must not emit the same word");

        // An unencodable shift REFUSES rather than emitting a wrong word
        // (#180/#185: the encoder is Ok-or-Err, never silently wrong).
        assert!(
            encoder
                .encode(&ArmOp::MemorySize {
                    rd: Reg::R0,
                    page_log2: 32,
                })
                .is_err(),
            "page_log2 = 32 is not an encodable shift and must be refused"
        );
    }

    #[test]
    fn test_encode_memory_grow_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MemoryGrow {
            rd: Reg::R0,
            rn: Reg::R0,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MemoryGrow (MVN) should be 32-bit Thumb-2");
    }

    #[test]
    fn test_encode_subword_reg_offset_thumb2() {
        let encoder = ArmEncoder::new_thumb2();

        // LDRB with register offset
        let op = ArmOp::Ldrb {
            rd: Reg::R0,
            addr: MemAddr::reg(Reg::R1, Reg::R2),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            4,
            "Thumb-2 LDRB with reg offset should be 32-bit"
        );

        // STRB with register offset
        let op = ArmOp::Strb {
            rd: Reg::R0,
            addr: MemAddr::reg(Reg::R1, Reg::R2),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            4,
            "Thumb-2 STRB with reg offset should be 32-bit"
        );

        // LDRH with register offset
        let op = ArmOp::Ldrh {
            rd: Reg::R0,
            addr: MemAddr::reg(Reg::R1, Reg::R2),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            4,
            "Thumb-2 LDRH with reg offset should be 32-bit"
        );

        // STRH with register offset
        let op = ArmOp::Strh {
            rd: Reg::R0,
            addr: MemAddr::reg(Reg::R1, Reg::R2),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            4,
            "Thumb-2 STRH with reg offset should be 32-bit"
        );
    }

    #[test]
    fn test_encode_subword_reg_imm_offset_thumb2() {
        let encoder = ArmEncoder::new_thumb2();

        // LDRB with both register and immediate offset
        let op = ArmOp::Ldrb {
            rd: Reg::R0,
            addr: MemAddr::reg_imm(Reg::R1, Reg::R2, 4),
        };
        let code = encoder.encode(&op).unwrap();
        // ADD R12, R2, #4 (4 bytes) + LDRB R0, [R1, R12] (4 bytes) = 8 bytes
        assert_eq!(
            code.len(),
            8,
            "Thumb-2 LDRB with reg+imm offset should be 8 bytes"
        );
    }

    // ========================================================================
    // Helium MVE encoding tests
    // ========================================================================

    #[test]
    fn test_encode_mve_addi32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveAddI {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
            size: MveSize::S32,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code.len(),
            4,
            "MVE VADD.I32 should be 4 bytes (Thumb-2 32-bit)"
        );
    }

    #[test]
    fn test_encode_mve_subi16_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveSubI {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
            size: MveSize::S16,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VSUB.I16 should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_muli8_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveMulI {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
            size: MveSize::S8,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VMUL.I8 should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_bitwise_thumb2() {
        let encoder = ArmEncoder::new_thumb2();

        let ops = vec![
            ArmOp::MveAnd {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
            },
            ArmOp::MveOrr {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
            },
            ArmOp::MveEor {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
            },
            ArmOp::MveBic {
                qd: QReg::Q0,
                qn: QReg::Q1,
                qm: QReg::Q2,
            },
        ];
        for op in ops {
            let code = encoder.encode(&op).unwrap();
            assert_eq!(code.len(), 4, "MVE bitwise op should be 4 bytes");
        }
    }

    #[test]
    fn test_encode_mve_mvn_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveMvn {
            qd: QReg::Q0,
            qm: QReg::Q1,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VMVN should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_load_store_thumb2() {
        let encoder = ArmEncoder::new_thumb2();

        let load = ArmOp::MveLoad {
            qd: QReg::Q0,
            addr: MemAddr::imm(Reg::R0, 16),
        };
        let code = encoder.encode(&load).unwrap();
        assert_eq!(code.len(), 4, "MVE VLDRW.32 should be 4 bytes");

        let store = ArmOp::MveStore {
            qd: QReg::Q1,
            addr: MemAddr::imm(Reg::R1, 0),
        };
        let code = encoder.encode(&store).unwrap();
        assert_eq!(code.len(), 4, "MVE VSTRW.32 should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_const_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveConst {
            qd: QReg::Q0,
            bytes: [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0],
        };
        let code = encoder.encode(&op).unwrap();
        // Should be 4 words of (MOVW R12 + VMOV Sn) = 4 * (4+4) = 32 bytes min
        // Some words with hi16=0 skip MOVT, so length varies
        assert!(
            code.len() >= 24,
            "MVE const should produce multiple instructions"
        );
    }

    #[test]
    fn test_encode_mve_dup_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveDup {
            qd: QReg::Q0,
            rn: Reg::R0,
            size: MveSize::S32,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VDUP.32 should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_extract_lane_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveExtractLane {
            rd: Reg::R0,
            qn: QReg::Q1,
            lane: 2,
            size: MveSize::S32,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE extract lane should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_insert_lane_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveInsertLane {
            qd: QReg::Q0,
            rn: Reg::R1,
            lane: 3,
            size: MveSize::S32,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE insert lane should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_addf32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveAddF32 {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VADD.F32 should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_divf32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveDivF32 {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
        };
        let code = encoder.encode(&op).unwrap();
        // Lane-wise: 4 x VDIV.F32 = 4 x 4 = 16 bytes
        assert_eq!(
            code.len(),
            16,
            "MVE VDIV.F32 (lane-wise) should be 16 bytes"
        );
    }

    #[test]
    fn test_encode_mve_sqrtf32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveSqrtF32 {
            qd: QReg::Q0,
            qm: QReg::Q1,
        };
        let code = encoder.encode(&op).unwrap();
        // Lane-wise: 4 x VSQRT.F32 = 4 x 4 = 16 bytes
        assert_eq!(
            code.len(),
            16,
            "MVE VSQRT.F32 (lane-wise) should be 16 bytes"
        );
    }

    #[test]
    fn test_encode_mve_negf32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveNegF32 {
            qd: QReg::Q0,
            qm: QReg::Q1,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VNEG.F32 should be 4 bytes");
    }

    #[test]
    fn test_encode_mve_absf32_thumb2() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::MveAbsF32 {
            qd: QReg::Q0,
            qm: QReg::Q1,
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(code.len(), 4, "MVE VABS.F32 should be 4 bytes");
    }

    /// VCR-RA-001 / immediate-folding precondition: pins the Thumb-2 `AND`
    /// immediate encoding for the byte range and documents its bound.
    ///
    /// The `And { Operand2::Imm }` encoder packs the low 12 bits straight into
    /// the `i:imm3:imm8` field WITHOUT applying ThumbExpandImm (the modified-
    /// immediate expansion). For `imm <= 0xFF` (e.g. gale's int8 clamps
    /// `#0x7e` / `#0x7f`) that is correct — `i:imm3 = 0000` means "imm8
    /// zero-extended". So `and r2, r0, #0x7e` encodes to the canonical
    /// `00 f0 7e 02`. For `imm >= 0x100` the field would need a true
    /// ThumbExpandImm pattern (rotation / replication), which is NOT
    /// implemented here — so **immediate folding must gate on `imm <= 0xFF`**
    /// until the encoder is hardened to ThumbExpandImm/Ok-or-Err (the
    /// "encoder must be Ok-or-Err, never silently wrong" principle, #180/#185).
    /// This bound covers the measured `flat_flight` waste (#209).
    #[test]
    fn and_immediate_encodes_correctly_in_byte_range_documents_fold_bound() {
        let encoder = ArmEncoder::new_thumb2();
        let op = ArmOp::And {
            rd: Reg::R2,
            rn: Reg::R0,
            op2: Operand2::Imm(0x7e),
        };
        let code = encoder.encode(&op).unwrap();
        assert_eq!(
            code,
            vec![0x00, 0xf0, 0x7e, 0x02],
            "and r2, r0, #0x7e must encode to the canonical AND.W T1 (imm8=0x7e)"
        );
    }

    /// #255: the shared ThumbExpandImm reverse-encoder underpinning the
    /// data-processing immediate fix. Encodable modified immediates round-trip to
    /// the expected `i:imm3:imm8` field; a genuinely non-modified value is `None`
    /// (caller must materialize into a register). Note `1000 = 0xFA ror 30` *is*
    /// representable (field 0xF7A) — the old encoder mis-encoded it (raw 0x3E8);
    /// this encodes it correctly.
    /// The software bounds guard decides in the SELECTOR whether its constant
    /// is an immediate (`thumb_modified_imm` / `a32_rotated_imm`), and the
    /// selector cannot see this encoder. Pin its two predicates against the
    /// encoder's own tables, and every guard the selector builds against the
    /// encoders themselves: Thumb-2 encodes all of them, and the inline form's
    /// `BCS +1` really spans the 2-byte CMP and the 2-byte skip.
    #[test]
    fn guard_immediate_predicates_match_the_encoder() {
        use synth_synthesis::instruction_selector::{
            GuardTrap, InstructionSelector, a32_rotated_imm, thumb_modified_imm,
        };
        let mut values: Vec<u32> = (0..=0x2000).chain((0x2000..=0x2_0000).step_by(7)).collect();
        for b in 0..=0xFFu32 {
            values.extend([b << 16 | b, b << 24 | b << 8, b * 0x0101_0101]);
            for rot in 0..32 {
                values.push(b.rotate_left(rot));
            }
        }
        values.extend([
            u32::MAX,
            u32::MAX - 1,
            0x8000_0000,
            0x7FFF_FFFF,
            0x1234_5678,
        ]);
        for &v in &values {
            assert_eq!(
                thumb_modified_imm(v),
                try_thumb_expand_imm(v).is_some(),
                "thumb {v:#x}"
            );
            assert_eq!(
                a32_rotated_imm(v),
                try_encode_rotated_imm(v).is_some(),
                "a32 {v:#x}"
            );
        }

        let thumb = ArmEncoder::new_thumb2();
        let a32 = ArmEncoder::new_arm32();
        let mut a32_refused = 0usize;
        for &k in &values {
            if k == 0 {
                continue;
            }
            // k = offset + 1 with a byte access.
            let offset = (k - 1) as i32;
            for (floor, trap) in [
                (0, GuardTrap::Shared),
                (0, GuardTrap::Inline),
                (u32::MAX, GuardTrap::Shared),
                (u32::MAX, GuardTrap::Inline),
            ] {
                let ops = InstructionSelector::software_bounds_guard(
                    Reg::R10,
                    Reg::R0,
                    offset,
                    1,
                    floor,
                    trap,
                );
                let mut sizes = Vec::new();
                for op in &ops {
                    let bytes = thumb
                        .encode(op)
                        .unwrap_or_else(|e| panic!("k={k:#x} {op:?}: {e}"));
                    assert_eq!(
                        bytes.len(),
                        synth_synthesis::estimate_arm_byte_size(op),
                        "estimator k={k:#x} {op:?}"
                    );
                    sizes.push(bytes.len());
                }
                if trap == GuardTrap::Inline && floor == 0 {
                    // ADDS ; BCS +1 ; CMP ; BLS +0 ; UDF — the BCS lands on the UDF.
                    let n = ops.len();
                    assert!(matches!(ops[n - 4], ArmOp::BCondOffset { offset: 1, .. }));
                    assert_eq!(sizes[n - 4..], [2, 2, 2, 2], "k={k:#x}");
                }
                // A32: the full form refuses nothing the old `SUB R12, size, #k`
                // (immediate up to 0xFFF) accepted.
                if floor == 0 && trap == GuardTrap::Shared {
                    let ok = ops.iter().all(|op| a32.encode(op).is_ok());
                    let old_ok = k > 0xFFF || a32_rotated_imm(k);
                    assert!(ok || !old_ok, "A32 newly refuses k={k:#x}");
                    a32_refused += usize::from(!ok);
                }
            }
        }
        // Non-vacuity of the A32 leg: some k really is refused there (as before).
        assert!(a32_refused > 0);
    }

    #[test]
    fn try_thumb_expand_imm_encodes_modified_immediates() {
        assert_eq!(try_thumb_expand_imm(0x7e), Some(0x07e)); // zero-extended byte
        assert_eq!(try_thumb_expand_imm(0xff), Some(0x0ff));
        assert_eq!(try_thumb_expand_imm(0x0001_0001), Some(0x101)); // 0x00XY00XY
        assert_eq!(try_thumb_expand_imm(0xff00_ff00), Some(0x2ff)); // 0xXY00XY00
        assert_eq!(try_thumb_expand_imm(0xffff_ffff), Some(0x3ff)); // 0xXYXYXYXY
        assert_eq!(try_thumb_expand_imm(0x100), Some(0xf80)); // 0x80 ror 31
        assert_eq!(try_thumb_expand_imm(0x8000_0000), Some(0x400)); // 0x80 ror 8
        assert_eq!(try_thumb_expand_imm(1000), Some(0xf7a)); // 0xFA ror 30
        // Genuinely unrepresentable (bits too far apart for an 8-bit window).
        assert_eq!(try_thumb_expand_imm(0x101), None);
        assert_eq!(try_thumb_expand_imm(0x12345), None);
    }

    /// #255: CMP/ADDS/SUBS encode any valid modified immediate correctly, and
    /// ERROR (not silently mis-encode) on a genuinely unrepresentable one,
    /// forcing the selector to materialize into a register — closing the
    /// silent-miscompile class of #251/#253.
    #[test]
    fn cmp_adds_subs_immediate_error_on_non_modified_imm() {
        let encoder = ArmEncoder::new_thumb2();
        // cmp r0, #0xff → valid → Ok; cmp r0, #1000 → valid (0xFA ror 30) → Ok.
        assert!(encoder.encode_thumb32_cmp_imm(&Reg::R0, 0xff).is_ok());
        assert!(encoder.encode_thumb32_cmp_imm(&Reg::R0, 1000).is_ok());
        // cmp r0, #0x101 → NOT a modified immediate → Err (materialize-reg).
        assert!(
            encoder.encode_thumb32_cmp_imm(&Reg::R0, 0x101).is_err(),
            "cmp #0x101 must error, not compare the wrong constant"
        );
        assert!(
            encoder
                .encode_thumb32_adds(&Reg::R0, &Reg::R0, 0x101)
                .is_err()
        );
        assert!(
            encoder
                .encode_thumb32_subs(&Reg::R0, &Reg::R0, 0x101)
                .is_err()
        );
        // ...but a valid modified immediate still encodes.
        assert!(
            encoder
                .encode_thumb32_adds(&Reg::R0, &Reg::R0, 0x80)
                .is_ok()
        );
    }

    /// #1828: Thumb-2 `ADDS`/`SUBS` with an immediate operand encode THAT
    /// immediate. Both arms passed a literal 0 to the encoding helper, so
    /// every immediate came out as `#0`. Expected bytes are GNU as's
    /// (`adds.w`/`subs.w`, arm-none-eabi-as 2.x, `.cpu cortex-m4`).
    // rivet: verifies RQ-92-ADDSIMM
    #[test]
    fn thumb2_adds_subs_encode_their_immediate_1828() {
        let enc = ArmEncoder::new_thumb2();
        let adds = |rd, rn, imm| ArmOp::Adds {
            rd,
            rn,
            op2: Operand2::Imm(imm),
        };
        let subs = |rd, rn, imm| ArmOp::Subs {
            rd,
            rn,
            op2: Operand2::Imm(imm),
        };
        // (op, first halfword, second halfword)
        let cases = [
            (adds(Reg::R2, Reg::R2, 4), 0xF112u16, 0x0204u16),
            (subs(Reg::R2, Reg::R2, 4), 0xF1B2, 0x0204),
            (subs(Reg::R0, Reg::R1, 1), 0xF1B1, 0x0001),
            (adds(Reg::R0, Reg::R0, 0x100), 0xF510, 0x7080),
            (subs(Reg::R12, Reg::R8, 0xFF), 0xF1B8, 0x0CFF),
            (adds(Reg::R3, Reg::R5, 0xFF00), 0xF515, 0x437F),
            (subs(Reg::R7, Reg::R7, 0), 0xF1B7, 0x0700),
        ];
        for (op, hw1, hw2) in cases {
            let mut want = hw1.to_le_bytes().to_vec();
            want.extend_from_slice(&hw2.to_le_bytes());
            assert_eq!(enc.encode(&op).unwrap(), want, "{op:?}");
        }
        // Not a modified immediate: refused, as before.
        assert!(enc.encode(&adds(Reg::R0, Reg::R0, 0x101)).is_err());
        // A shifted-register operand has no encoding in these arms.
        let shifted = Operand2::RegShift {
            rm: Reg::R1,
            shift: ShiftType::LSL,
            amount: 2,
        };
        for op in [
            ArmOp::Adds {
                rd: Reg::R0,
                rn: Reg::R0,
                op2: shifted.clone(),
            },
            ArmOp::Subs {
                rd: Reg::R0,
                rn: Reg::R0,
                op2: shifted,
            },
        ] {
            assert!(enc.encode(&op).is_err(), "{op:?}");
        }
    }

    /// #1828: an A32 store whose address needs the IP scratch (a register
    /// offset) and whose VALUE register is IP is refused. It used to encode
    /// `add ip, rn, rm; str ip, [ip]`, storing the address. A load into IP
    /// through the same expansion is fine and still encodes, as does the
    /// same store from any other register.
    #[test]
    fn a32_register_offset_store_from_ip_is_refused_1828() {
        let enc = ArmEncoder::new_arm32();
        let addr = MemAddr::reg(Reg::R0, Reg::R2);
        for op in [
            ArmOp::Str {
                rd: Reg::R12,
                addr: addr.clone(),
            },
            ArmOp::Strb {
                rd: Reg::R12,
                addr: addr.clone(),
            },
            ArmOp::Strh {
                rd: Reg::R12,
                addr: addr.clone(),
            },
        ] {
            assert!(enc.encode(&op).is_err(), "{op:?}");
        }
        // `add ip, r0, r2; ldr ip, [ip]` and `add ip, r0, r2; str r1, [ip]`.
        let load = ArmOp::Ldr {
            rd: Reg::R12,
            addr: addr.clone(),
        };
        assert_eq!(
            enc.encode(&load).unwrap(),
            [0x02, 0xC0, 0x80, 0xE0, 0x00, 0xC0, 0x9C, 0xE5]
        );
        let store = ArmOp::Str { rd: Reg::R1, addr };
        assert_eq!(
            enc.encode(&store).unwrap(),
            [0x02, 0xC0, 0x80, 0xE0, 0x00, 0x10, 0x8C, 0xE5]
        );
    }

    /// #257: MLA (multiply-accumulate) encodes as MLS without the bit-4 op flag.
    /// `mla r2, r3, r4, r8` (rd=r2, rn=r3, rm=r4, ra=r8) → Thumb-2 `03 fb 04 82`.
    #[test]
    fn mla_thumb2_encodes_correctly() {
        let encoder = ArmEncoder::new_thumb2();
        let code = encoder
            .encode(&ArmOp::Mla {
                rd: Reg::R2,
                rn: Reg::R3,
                rm: Reg::R4,
                ra: Reg::R8,
            })
            .unwrap();
        // hw1 = 0xFB03, hw2 = (8<<12)|(2<<8)|4 = 0x8204
        assert_eq!(code, vec![0x03, 0xfb, 0x04, 0x82]);
    }

    /// #259: LDR/STR (and sub-word) immediate-offset encoders truncated
    /// `offset & 0xFFF`, silently targeting the wrong address for offset >= 4096.
    /// They now error (the selector must use register-offset addressing) — the
    /// load/store sibling of the #253/#255 class. Offsets <= 4095 still encode.
    #[test]
    fn ldst_imm12_offset_errors_when_out_of_range() {
        let encoder = ArmEncoder::new_thumb2();
        // offset 0xFFF (4095): valid → Ok; ldr r0, [r1, #4095].
        assert!(
            encoder
                .encode_thumb32_ldr(&Reg::R0, &Reg::R1, 0xFFF)
                .is_ok()
        );
        // offset 0x1000 (4096): out of imm12 range → Err (not & 0xFFF → #0).
        assert!(
            encoder
                .encode_thumb32_ldr(&Reg::R0, &Reg::R1, 0x1000)
                .is_err(),
            "ldr offset 4096 must error, not wrap to 0"
        );
        assert!(
            encoder
                .encode_thumb32_str(&Reg::R0, &Reg::R1, 0x1000)
                .is_err()
        );
        assert!(
            encoder
                .encode_thumb32_ldrb_imm(&Reg::R0, &Reg::R1, 5000)
                .is_err()
        );
        assert!(
            encoder
                .encode_thumb32_strh_imm(&Reg::R0, &Reg::R1, 5000)
                .is_err()
        );
    }

    /// Latent miscompile fix: ADD/SUB with a >0xFF immediate (e.g.
    /// `add sp, sp, #frame` for a >=256-byte frame) used ADD.W (T3), whose
    /// `i:imm3:imm8` is a ThumbExpandImm modified immediate — so `#256` silently
    /// encoded as `#0` (stack corruption). Use ADDW/SUBW (T4), a PLAIN 12-bit
    /// immediate, for 0x100..=0xFFF; keep T3 for <=0xFF (bit-identical); error
    /// beyond 4095.
    #[test]
    fn add_sub_large_immediate_use_addw_subw_not_misencoded() {
        let encoder = ArmEncoder::new_thumb2();
        // add sp, sp, #256  →  ADDW (T4) SP, SP, #256  =  0d f2 00 1d
        assert_eq!(
            encoder
                .encode(&ArmOp::Add {
                    rd: Reg::SP,
                    rn: Reg::SP,
                    op2: Operand2::Imm(256),
                })
                .unwrap(),
            vec![0x0d, 0xf2, 0x00, 0x1d],
            "add sp,sp,#256 must be ADDW (plain imm12), not a mis-encoded ADD.W"
        );
        // sub sp, sp, #256  →  SUBW (T4) SP, SP, #256  =  ad f2 00 1d
        assert_eq!(
            encoder
                .encode(&ArmOp::Sub {
                    rd: Reg::SP,
                    rn: Reg::SP,
                    op2: Operand2::Imm(256),
                })
                .unwrap(),
            vec![0xad, 0xf2, 0x00, 0x1d],
        );
        // > 4095 has no single-instruction encoding → error, not silent wrong.
        assert!(
            encoder
                .encode(&ArmOp::Add {
                    rd: Reg::SP,
                    rn: Reg::SP,
                    op2: Operand2::Imm(5000),
                })
                .is_err(),
            "add #5000 must error (no single ADDW), not mis-encode"
        );
    }

    /// Closes the data-proc immediate class: AND and CMN now go through
    /// `try_thumb_expand_imm` like ORR/EOR/CMP — correct for any modified
    /// immediate, `Err` (not raw-pack / NOP) on an un-encodable one. The byte
    /// range stays bit-identical (`and r2,r0,#0x7e` is unchanged).
    #[test]
    fn and_cmn_immediate_thumb_expand_else_error() {
        let encoder = ArmEncoder::new_thumb2();
        // byte range unchanged (bit-identical with the pre-retrofit encoding)
        assert_eq!(
            encoder
                .encode(&ArmOp::And {
                    rd: Reg::R2,
                    rn: Reg::R0,
                    op2: Operand2::Imm(0x7e),
                })
                .unwrap(),
            vec![0x00, 0xf0, 0x7e, 0x02],
        );
        // a valid replicated modified immediate now encodes (was silently wrong)
        assert!(
            encoder
                .encode(&ArmOp::And {
                    rd: Reg::R2,
                    rn: Reg::R0,
                    op2: Operand2::Imm(0xff00ff00u32 as i32),
                })
                .is_ok()
        );
        // a genuinely un-encodable immediate errors (AND was raw-pack; CMN NOP)
        assert!(
            encoder
                .encode(&ArmOp::And {
                    rd: Reg::R2,
                    rn: Reg::R0,
                    op2: Operand2::Imm(0x101),
                })
                .is_err()
        );
        assert!(
            encoder
                .encode(&ArmOp::Cmn {
                    rn: Reg::R0,
                    op2: Operand2::Imm(0x101),
                })
                .is_err(),
            "CMN #0x101 must error, not emit a NOP"
        );
    }

    /// VCR-RA-001: ORR/EOR with a small immediate must encode the real
    /// instruction (not a silent `0xBF00` NOP). Pins the byte range and the
    /// Ok-or-Err bound that makes future Or/Eor immediate folding safe.
    #[test]
    fn orr_eor_immediate_encode_in_byte_range_else_error() {
        let encoder = ArmEncoder::new_thumb2();
        // orr r2, r0, #0x7e  →  ORR.W T1, imm8=0x7e
        assert_eq!(
            encoder
                .encode(&ArmOp::Orr {
                    rd: Reg::R2,
                    rn: Reg::R0,
                    op2: Operand2::Imm(0x7e),
                })
                .unwrap(),
            vec![0x40, 0xf0, 0x7e, 0x02],
        );
        // eor r2, r0, #0x7e  →  EOR.W T1, imm8=0x7e
        assert_eq!(
            encoder
                .encode(&ArmOp::Eor {
                    rd: Reg::R2,
                    rn: Reg::R0,
                    op2: Operand2::Imm(0x7e),
                })
                .unwrap(),
            vec![0x80, 0xf0, 0x7e, 0x02],
        );
        // Out-of-range immediates error rather than silently mis-encode / NOP.
        assert!(
            encoder
                .encode(&ArmOp::Orr {
                    rd: Reg::R2,
                    rn: Reg::R0,
                    op2: Operand2::Imm(0x140),
                })
                .is_err(),
            "ORR #0x140 must error, not emit a NOP"
        );
    }

    #[test]
    fn test_encode_mve_different_qregs() {
        let encoder = ArmEncoder::new_thumb2();

        // Test that different Q-register numbers produce different encodings
        let op1 = ArmOp::MveAddI {
            qd: QReg::Q0,
            qn: QReg::Q0,
            qm: QReg::Q0,
            size: MveSize::S32,
        };
        let op2 = ArmOp::MveAddI {
            qd: QReg::Q3,
            qn: QReg::Q5,
            qm: QReg::Q7,
            size: MveSize::S32,
        };
        let code1 = encoder.encode(&op1).unwrap();
        let code2 = encoder.encode(&op2).unwrap();
        assert_ne!(
            code1, code2,
            "Different Q-registers should produce different encodings"
        );
    }

    #[test]
    fn test_encode_mve_arm32_loud_err() {
        // #615: MVE (Helium) is Thumb-2-only. The ARM32 encoder used to emit
        // a silent NOP here (dropping the vector op); it must now be a typed
        // Err so a broken "MVE implies Thumb" invariant fails loudly.
        let encoder = ArmEncoder::new_arm32();
        let op = ArmOp::MveAddI {
            qd: QReg::Q0,
            qn: QReg::Q1,
            qm: QReg::Q2,
            size: MveSize::S32,
        };
        let err = encoder
            .encode(&op)
            .expect_err("ARM32 MVE must be a loud Err, not a silent NOP (#615)");
        assert!(
            err.to_string().contains("Thumb-2 only"),
            "unexpected error message: {err}"
        );
    }
}
