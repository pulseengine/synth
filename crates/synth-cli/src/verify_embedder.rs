//! `synth verify-embedder` — the EMBEDDER side of the `--relocatable` ARM
//! register contract, checked mechanically (RQ-62-VERIFYEMBED, #1132/#1131).
//!
//! # Why this exists
//!
//! `docs/embedder-abi-relocatable-arm.md` states the contract: R9 (globals
//! base), R10 (linear-memory size) and R11 (linear-memory base) are set by
//! the embedder before the first export runs and NEVER written afterwards —
//! not by synth's code (audited: `scripts/embedder_abi_audit_1131.py`,
//! pinned: `SYNTH-EMBEDDER-ABI-RELOCATABLE-1131`) and not by anything the
//! embedder links beside it. #1131's consumer conformed to that contract
//! correctly BY LUCK, twice: their C shim happened to compile to a bare
//! tail-branch, so GCC never allocated R11 as a frame pointer between boot
//! establishing the registers and synth's code reading them. One more local
//! variable and the linear-memory base silently becomes a frame pointer —
//! the symptom is a wrong value on a control loop, not a build error.
//!
//! `-ffixed-r9 -ffixed-r10 -ffixed-r11` is the fix on the embedder's side,
//! and it is exactly the kind of fix that must be checked on the EMITTED
//! CODE: a flag that silently stopped applying looks identical to one that
//! works. So this subcommand disassembles the linked artifact and REFUSES
//! when any instruction writes R9, R10 or R11.
//!
//! # Design: objdump text, classified fail-closed
//!
//! The disassembly comes from the embedder's own toolchain (`objdump`),
//! which every Cortex-M embedder has and which decodes the full ISA with
//! mapping-symbol code/data separation — synth deliberately does not carry a
//! second full-ISA decoder of its own here, the drift-prone duplicate shape
//! the RQ-58-METRIC ratchets exist to shrink. What synth owns is the
//! CLASSIFICATION:
//! for every instruction that MENTIONS a reserved register, decide
//! read-vs-write from the mnemonic's operand semantics, and REFUSE
//! ("cannot classify") on any mnemonic the table does not know. Unknown
//! never passes.
//!
//! The check is deliberately STRICTER than the dynamic contract: a function
//! that saves, repurposes and restores R11 is AAPCS-legal *as long as
//! nothing on that path enters synth code*, but whether it does is not
//! statically evident — so any write refuses, and the establishment site
//! itself (the boot code that legitimately sets the three registers) must be
//! named explicitly with `--allow-writer <symbol>`. The flag is an
//! acknowledgement, not a behaviour change — the honest-refusal shape of
//! `--embedder-data-init`/`--embedder-global-init` (#1041/#1052).
//!
//! # What this CANNOT see (stated, not implied)
//!
//! * **Code not in the ELF you hand it** — a bootloader, ROM routines,
//!   another image, a debugger, or a callee resolved at a later link. Run it
//!   on the final linked image, not only on individual objects.
//! * **Runtime register-context switches** — an RTOS restoring a saved task
//!   context rewrites R9-R11 from memory; the `ldm`/`pop` doing it IS
//!   flagged here, but whether the restored VALUES honour the contract is a
//!   runtime property no static check sees.
//! * **Exception handlers installed at runtime** whose code is outside the
//!   scanned sections, and any runtime-generated or self-modifying code.
//! * **The disassembler's code/data separation.** Literal pools are skipped
//!   as `.word`/`.short` data lines when ARM mapping symbols (`$t`/`$d`) are
//!   present — GNU and LLVM toolchain objects carry them. On a STRIPPED
//!   object the decode of a pool word can desynchronise the stream; the
//!   failure direction is a false refusal or an undecodable line (which also
//!   refuses), but it is objdump's separation being trusted, so it is named
//!   here.
//! * It DOES see inline asm and hand-written `.s` — those are emitted code,
//!   which is the whole point of checking bytes instead of build flags.
//!
//! An indirect STORE through a computed pointer cannot modify a register, so
//! "indirect writes" are not a hole for the registers themselves — the
//! indirect hazard is the context-restore class above.

use anyhow::{Context, Result};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

/// The reserved set of the `--relocatable` embedder contract
/// (docs/embedder-abi-relocatable-arm.md): R9 globals base, R10 linear-memory
/// size in bytes, R11 linear-memory base.
const RESERVED: [&str; 3] = ["r9", "r10", "r11"];

/// How a mnemonic treats its general-purpose register operands.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Class {
    /// Data lines objdump emits for `$d`-mapped regions (`.word`, `.short`,
    /// `.byte`) — not executed, skipped. Counted separately.
    Data,
    /// No GP-register operand of this mnemonic is ever WRITTEN (stores,
    /// compares, branches, hints, `push`/`stm` register lists, `msr`, ...).
    /// Base-register writeback is still caught by the addressing-mode rule,
    /// which applies to every class.
    ReadOnly,
    /// First operand is the destination (the bulk of the ISA: data
    /// processing, single loads, `mrs`, `strex` status, ...).
    DestFirst,
    /// First TWO operands are destinations (`umull`/`smull`/`umlal`/
    /// `smlal`/`umaal`/`smlald`/`smlsld`, `ldrd`, `ldrexd`).
    DestFirstTwo,
    /// Coprocessor read: GP destination is the THIRD operand (`mrc`,
    /// `mrc2`); for `mrrc`/`mrrc2` the third AND fourth.
    MrcThird,
    /// `mrrc`/`mrrc2`: third and fourth operands are GP destinations.
    MrrcThirdFourth,
    /// `pop`/`ldm*`: every register in the `{...}` list is written.
    LoadMultiple,
    /// `vmov` is direction-ambiguous in text: GP operands are written iff
    /// they come BEFORE the FP operand (`vmov r0, s0` writes r0;
    /// `vmov s0, r0` reads it; `vmov r0, r1, d0` writes both).
    Vmov,
}

/// Mnemonic classification table, matched by PREFIX after stripping a
/// trailing `.w`/`.n` width suffix — condition-code and flag-setting
/// suffixes (`moveq`, `adds`, `strexbne`) never change operand direction, so
/// prefix matching absorbs them. LONGEST match wins (`strex*` before `str`,
/// `ldrd`/`ldrexd` before `ldr`, `smull` before `smul`, `bic` before `b`).
///
/// FAIL-CLOSED: a mnemonic matching NO entry, on a line that mentions a
/// reserved register, is a refusal — never a silent pass.
const MNEMONICS: &[(&str, Class)] = &[
    // -- data lines (objdump's $d rendering) ------------------------------
    (".word", Class::Data),
    (".short", Class::Data),
    (".byte", Class::Data),
    (".long", Class::Data),
    // -- loads: multiple, pairs, exclusives, singles ----------------------
    ("ldmia", Class::LoadMultiple),
    ("ldmdb", Class::LoadMultiple),
    ("ldmea", Class::LoadMultiple),
    ("ldmfd", Class::LoadMultiple),
    ("ldm", Class::LoadMultiple),
    ("pop", Class::LoadMultiple),
    ("ldrexd", Class::DestFirstTwo),
    ("ldrex", Class::DestFirst),
    ("ldrd", Class::DestFirstTwo),
    ("ldr", Class::DestFirst), // ldrb/ldrh/ldrsb/ldrsh/ldrbt/... by prefix
    // -- stores (all operands read; writeback caught separately) ----------
    ("strex", Class::DestFirst), // status register destination is first
    ("str", Class::ReadOnly),    // str/strb/strh/strd/strbt/...
    ("push", Class::ReadOnly),
    ("stm", Class::ReadOnly), // stmia/stmdb/...
    // -- VFP/NEON: GP regs appear only as bases (read) except vmov/vmrs ---
    ("vmrs", Class::DestFirst), // vmrs r0, fpscr (APSR_nzcv form: op0 not GP)
    ("vmsr", Class::ReadOnly),
    ("vmov", Class::Vmov),
    ("vldm", Class::ReadOnly), // FP reglist; GP base writeback rule applies
    ("vstm", Class::ReadOnly),
    ("vpop", Class::ReadOnly),
    ("vpush", Class::ReadOnly),
    ("vldr", Class::ReadOnly), // FP destination; GP only as base
    ("vstr", Class::ReadOnly),
    ("vld", Class::ReadOnly), // vld1-4
    ("vst", Class::ReadOnly), // vst1-4
    // every other v* (vadd, vcvt, vcmp, vabs, vneg, vmul, vsqrt, vdiv, vsel,
    // vfma, ...) writes FP registers only; GP regs cannot appear outside the
    // forms above, but keep them classified so an unexpected GP mention
    // fail-closes via ReadOnly? NO — an unknown v-form mentioning a GP reg
    // should refuse, so v* deliberately has NO catch-all entry.
    // -- compares / tests -------------------------------------------------
    ("cmp", Class::ReadOnly),
    ("cmn", Class::ReadOnly),
    ("tst", Class::ReadOnly),
    ("teq", Class::ReadOnly),
    // -- coprocessor ------------------------------------------------------
    ("mrrc2", Class::MrrcThirdFourth),
    ("mrrc", Class::MrrcThirdFourth),
    ("mrc2", Class::MrcThird),
    ("mrc", Class::MrcThird),
    ("mcrr", Class::ReadOnly),
    ("mcr", Class::ReadOnly),
    ("cdp", Class::ReadOnly),
    ("ldc", Class::ReadOnly), // GP only as base; writeback rule applies
    ("stc", Class::ReadOnly),
    // -- system / status --------------------------------------------------
    ("mrs", Class::DestFirst),
    ("msr", Class::ReadOnly),
    // -- branches (LR/PC writes are out of scope: not reserved) -----------
    ("bic", Class::DestFirst), // before the greedy "b"
    ("bfi", Class::DestFirst),
    ("bfc", Class::DestFirst),
    ("bkpt", Class::ReadOnly),
    ("bxns", Class::ReadOnly),
    ("blxns", Class::ReadOnly),
    ("blx", Class::ReadOnly),
    ("bl", Class::ReadOnly),
    ("bx", Class::ReadOnly),
    ("b", Class::ReadOnly), // b/beq/bne.w/ble/... — all conditions
    ("cbz", Class::ReadOnly),
    ("cbnz", Class::ReadOnly),
    ("tbb", Class::ReadOnly),
    ("tbh", Class::ReadOnly),
    // -- hints / barriers / misc no-GP-write ------------------------------
    ("it", Class::ReadOnly), // it/itt/ite/ittt/... (predication only)
    ("nop", Class::ReadOnly),
    ("sev", Class::ReadOnly),
    ("wfe", Class::ReadOnly),
    ("wfi", Class::ReadOnly),
    ("yield", Class::ReadOnly),
    ("dbg", Class::ReadOnly),
    ("dmb", Class::ReadOnly),
    ("dsb", Class::ReadOnly),
    ("isb", Class::ReadOnly),
    ("csdb", Class::ReadOnly),
    ("pldw", Class::ReadOnly),
    ("pld", Class::ReadOnly),
    ("pli", Class::ReadOnly),
    ("svc", Class::ReadOnly),
    ("udf", Class::ReadOnly),
    ("hlt", Class::ReadOnly),
    ("cps", Class::ReadOnly), // cpsie/cpsid
    ("clrex", Class::ReadOnly),
    ("setend", Class::ReadOnly),
    ("sg", Class::ReadOnly),  // v8-M secure gateway
    ("tt", Class::DestFirst), // v8-M tt/tta/ttt/ttat: result into first op
    // -- long multiplies: two destinations --------------------------------
    ("umull", Class::DestFirstTwo),
    ("umlal", Class::DestFirstTwo),
    ("umaal", Class::DestFirstTwo),
    ("smull", Class::DestFirstTwo),
    ("smlald", Class::DestFirstTwo),
    ("smlal", Class::DestFirstTwo), // smlal + smlalbb/bt/tb/tt/d variants
    ("smlsld", Class::DestFirstTwo),
    // -- everything else that writes its first operand --------------------
    ("adc", Class::DestFirst),
    ("addw", Class::DestFirst),
    ("add", Class::DestFirst),
    ("adr", Class::DestFirst),
    ("and", Class::DestFirst),
    ("asr", Class::DestFirst),
    ("clz", Class::DestFirst),
    ("crc32", Class::DestFirst),
    ("eor", Class::DestFirst),
    ("lsl", Class::DestFirst),
    ("lsr", Class::DestFirst),
    ("mla", Class::DestFirst),
    ("mls", Class::DestFirst),
    ("movt", Class::DestFirst),
    ("movw", Class::DestFirst),
    ("mov", Class::DestFirst),
    ("mul", Class::DestFirst),
    ("mvn", Class::DestFirst),
    ("orn", Class::DestFirst),
    ("orr", Class::DestFirst),
    ("pkhbt", Class::DestFirst),
    ("pkhtb", Class::DestFirst),
    ("qadd", Class::DestFirst),
    ("qasx", Class::DestFirst),
    ("qdadd", Class::DestFirst),
    ("qdsub", Class::DestFirst),
    ("qsax", Class::DestFirst),
    ("qsub", Class::DestFirst),
    ("rbit", Class::DestFirst),
    ("rev", Class::DestFirst), // rev/rev16/revsh
    ("ror", Class::DestFirst),
    ("rrx", Class::DestFirst),
    ("rsb", Class::DestFirst),
    ("sadd", Class::DestFirst),
    ("sasx", Class::DestFirst),
    ("sbc", Class::DestFirst),
    ("sbfx", Class::DestFirst),
    ("sdiv", Class::DestFirst),
    ("sel", Class::DestFirst),
    ("shadd", Class::DestFirst),
    ("shasx", Class::DestFirst),
    ("shsax", Class::DestFirst),
    ("shsub", Class::DestFirst),
    ("smla", Class::DestFirst), // smlabb/bt/tb/tt/wb/wt/d/dx (32-bit acc)
    ("smmla", Class::DestFirst),
    ("smmls", Class::DestFirst),
    ("smmul", Class::DestFirst),
    ("smuad", Class::DestFirst),
    ("smul", Class::DestFirst), // smulbb/bt/tb/tt/wb/wt
    ("smusd", Class::DestFirst),
    ("ssat", Class::DestFirst),
    ("ssax", Class::DestFirst),
    ("ssub", Class::DestFirst),
    ("subw", Class::DestFirst),
    ("sub", Class::DestFirst),
    ("sxtab", Class::DestFirst),
    ("sxtah", Class::DestFirst),
    ("sxtb", Class::DestFirst),
    ("sxth", Class::DestFirst),
    ("uadd", Class::DestFirst),
    ("uasx", Class::DestFirst),
    ("ubfx", Class::DestFirst),
    ("udiv", Class::DestFirst),
    ("uhadd", Class::DestFirst),
    ("uhasx", Class::DestFirst),
    ("uhsax", Class::DestFirst),
    ("uhsub", Class::DestFirst),
    ("uqadd", Class::DestFirst),
    ("uqasx", Class::DestFirst),
    ("uqsax", Class::DestFirst),
    ("uqsub", Class::DestFirst),
    ("usad8", Class::DestFirst),
    ("usada8", Class::DestFirst),
    ("usat", Class::DestFirst),
    ("usax", Class::DestFirst),
    ("usub", Class::DestFirst),
    ("uxtab", Class::DestFirst),
    ("uxtah", Class::DestFirst),
    ("uxtb", Class::DestFirst),
    ("uxth", Class::DestFirst),
];

/// One reserved-register write (or unclassifiable instruction) found in the
/// disassembly.
#[derive(Debug)]
pub struct Violation {
    pub symbol: String,
    pub address: String,
    pub text: String,
    pub regs: Vec<String>,
    pub reason: &'static str,
}

/// The result of scanning one disassembly.
#[derive(Debug, Default)]
pub struct ScanReport {
    /// Instruction lines classified (data lines excluded).
    pub instructions: usize,
    /// `<symbol>:` labels seen.
    pub symbols: usize,
    /// Fatal findings, in file order.
    pub violations: Vec<Violation>,
    /// Writes inside `--allow-writer` symbols: symbol -> count.
    pub acknowledged: BTreeMap<String, usize>,
}

/// Normalise one operand token: strip GNU register aliases to plain `rN` and
/// drop syntax adornments that stick to register tokens.
fn norm_reg(tok: &str) -> String {
    let t = tok
        .trim()
        .trim_start_matches('-')
        .trim_end_matches('!')
        .to_ascii_lowercase();
    match t.as_str() {
        "sb" => "r9".into(),
        "sl" => "r10".into(),
        "fp" => "r11".into(),
        "ip" => "r12".into(),
        _ => t,
    }
}

fn is_gp_reg(tok: &str) -> bool {
    matches!(
        tok,
        "r0" | "r1"
            | "r2"
            | "r3"
            | "r4"
            | "r5"
            | "r6"
            | "r7"
            | "r8"
            | "r9"
            | "r10"
            | "r11"
            | "r12"
            | "sp"
            | "lr"
            | "pc"
    )
}

fn is_reserved(tok: &str) -> bool {
    RESERVED.contains(&tok)
}

/// Split an operand string into top-level operands (commas at bracket/brace
/// depth 0), e.g. `"r2, [r11, r12]"` -> `["r2", "[r11, r12]"]`.
fn split_operands(ops: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (i, c) in ops.char_indices() {
        match c {
            '[' | '{' | '(' => depth += 1,
            ']' | '}' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(ops[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    let last = ops[start..].trim();
    if !last.is_empty() {
        out.push(last);
    }
    out.retain(|s| !s.is_empty());
    out
}

/// All register-shaped tokens in a string (any nesting), normalised.
fn reg_tokens(s: &str) -> Vec<String> {
    s.split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|t| !t.is_empty())
        .map(norm_reg)
        .filter(|t| is_gp_reg(t))
        .collect()
}

/// The first register operand of an operand slice, normalised (e.g. the
/// `r2` of `r2, [r11]`, or the `sp` of `sp!, {r4, pc}`).
fn first_reg(op: &str) -> Option<String> {
    let t = norm_reg(op.split([',', ' ']).next()?);
    is_gp_reg(&t).then_some(t)
}

/// Registers WRITTEN via addressing-mode writeback: pre-indexed `[rN, ...]!`
/// and post-indexed `[rN], ...`, plus the `rN!` base of `ldm`/`stm`.
fn writeback_regs(ops: &str) -> Vec<String> {
    let mut out = Vec::new();
    // `[base, ...]!` / `[base]!`  and post-index `[base], ...`
    if let Some(open) = ops.find('[')
        && let Some(close) = ops[open..].find(']').map(|i| open + i)
    {
        let after = ops[close + 1..].trim_start();
        if (after.starts_with('!') || after.starts_with(','))
            && let Some(base) = reg_tokens(&ops[open..close]).first()
        {
            out.push(base.clone());
        }
    }
    // `ldmia sp!, {...}` — a bare `reg!` operand outside brackets.
    for op in split_operands(ops) {
        if let Some(stripped) = op.strip_suffix('!')
            && !op.contains('[')
        {
            let t = norm_reg(stripped);
            if is_gp_reg(&t) {
                out.push(t);
            }
        }
    }
    out
}

/// Classify one mnemonic against [`MNEMONICS`] — longest prefix wins, after
/// stripping the objdump width suffix. `None` = unknown (fail-closed).
fn classify(mnemonic: &str) -> Option<Class> {
    let m = mnemonic.to_ascii_lowercase();
    let m = m
        .strip_suffix(".w")
        .or_else(|| m.strip_suffix(".n"))
        .unwrap_or(&m);
    MNEMONICS
        .iter()
        .filter(|(p, _)| m.starts_with(p))
        .max_by_key(|(p, _)| p.len())
        .map(|(_, c)| *c)
}

/// The set of GP registers this instruction WRITES, per its class — or
/// `Err(reason)` when the line cannot be classified (fail-closed).
fn written_regs(mnemonic: &str, ops: &str) -> Result<Vec<String>, &'static str> {
    let Some(class) = classify(mnemonic) else {
        return Err("unknown mnemonic — cannot classify, refused (fail-closed)");
    };
    if class == Class::Data {
        return Ok(Vec::new());
    }

    let operands = split_operands(ops);
    let mut written = writeback_regs(ops);

    match class {
        Class::Data | Class::ReadOnly => {}
        Class::DestFirst => {
            if let Some(r) = operands.first().and_then(|o| first_reg(o)) {
                written.push(r);
            }
        }
        Class::DestFirstTwo => {
            for op in operands.iter().take(2) {
                if let Some(r) = first_reg(op) {
                    written.push(r);
                }
            }
        }
        Class::MrcThird => {
            if let Some(r) = operands.get(2).and_then(|o| first_reg(o)) {
                written.push(r);
            }
        }
        Class::MrrcThirdFourth => {
            for idx in [2usize, 3] {
                if let Some(r) = operands.get(idx).and_then(|o| first_reg(o)) {
                    written.push(r);
                }
            }
        }
        Class::LoadMultiple => {
            // Every register inside the {...} list is loaded (written).
            if let Some(open) = ops.find('{') {
                let inner = ops[open..].trim_start_matches('{').trim_end_matches('}');
                written.extend(reg_tokens(inner));
            }
        }
        Class::Vmov => {
            // GP operands are destinations iff they LEAD the operand list.
            for op in &operands {
                match first_reg(op) {
                    Some(r) => written.push(r),
                    None => break, // first FP operand — the rest are sources
                }
            }
        }
    }
    Ok(written)
}

/// Parse one objdump line into `(address, mnemonic, operands)` if it is an
/// instruction/data line. Handles both GNU (`   1a:\tf85b 200c \tldr.w\t...`)
/// and LLVM (`      1a: f85b 200c    \tldr.w\t...`) shapes.
fn parse_insn_line(line: &str) -> Option<(String, String, String)> {
    let trimmed = line.trim_start();
    let colon = trimmed.find(':')?;
    let (addr, rest) = trimmed.split_at(colon);
    if addr.is_empty() || !addr.chars().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    let rest = &rest[1..]; // past ':'
    // Skip the encoding bytes: whitespace-separated groups of 2/4/8 hex digits.
    let mut toks = rest.split_whitespace().peekable();
    let mut saw_bytes = false;
    while let Some(&t) = toks.peek() {
        let is_bytes = matches!(t.len(), 2 | 4 | 8) && t.chars().all(|c| c.is_ascii_hexdigit());
        if is_bytes {
            saw_bytes = true;
            toks.next();
        } else {
            break;
        }
    }
    if !saw_bytes {
        return None; // symbol line, header, relocation note, ...
    }
    let mnemonic = toks.next()?.to_string();
    // Operands: everything after the mnemonic, up to an objdump comment
    // (`; ...` LLVM, `@ ...` GNU) or a `<symbol+off>` annotation.
    let ops_raw: String = toks.collect::<Vec<_>>().join(" ");
    let mut ops = ops_raw.as_str();
    for sep in [" ;", " @", " //", "<"] {
        if let Some(i) = ops.find(sep) {
            ops = &ops[..i];
        }
    }
    Some((addr.to_string(), mnemonic, ops.trim().to_string()))
}

/// Scan a full objdump disassembly. `allow` lists symbols whose writes are
/// acknowledged (the register-establishment site, e.g. the boot handler).
pub fn scan_disassembly(text: &str, allow: &[String]) -> ScanReport {
    let mut report = ScanReport::default();
    let mut current_symbol = String::from("(before first symbol)");

    for line in text.lines() {
        // Symbol labels: `00000118 <jess_call_rate>:`
        let t = line.trim();
        if t.ends_with(">:")
            && let Some(open) = t.find('<')
        {
            current_symbol = t[open + 1..t.len() - 2].to_string();
            report.symbols += 1;
            continue;
        }
        let Some((addr, mnemonic, ops)) = parse_insn_line(line) else {
            continue;
        };
        // Data lines don't count as instructions; everything else does.
        let is_data = classify(&mnemonic) == Some(Class::Data);
        if !is_data {
            report.instructions += 1;
        }

        // Undecodable code bytes come in several spellings: LLVM `<unknown>`,
        // GNU `.inst 0x...` / `; <UNDEFINED> instruction`. A mnemonic that
        // does not START like a mnemonic is the same class.
        let undecodable = mnemonic.contains("unknown")
            || mnemonic.starts_with(".inst")
            || line.contains("<UNDEFINED>") // GNU's undecodable spelling
            || !mnemonic
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '.');

        let mentioned: Vec<String> = reg_tokens(&ops)
            .into_iter()
            .filter(|r| is_reserved(r))
            .collect();
        if mentioned.is_empty() && !undecodable {
            continue; // cannot write a reserved register it never names
        }

        // Undecodable code bytes: objdump could not classify them, so
        // neither can this check — refuse (fail-closed).
        if undecodable {
            let v = Violation {
                symbol: current_symbol.clone(),
                address: addr,
                text: format!("{mnemonic} {ops}"),
                regs: Vec::new(),
                reason: "undecodable bytes in an executable region — refused (fail-closed)",
            };
            if allow.contains(&current_symbol) {
                *report
                    .acknowledged
                    .entry(current_symbol.clone())
                    .or_default() += 1;
            } else {
                report.violations.push(v);
            }
            continue;
        }

        match written_regs(&mnemonic, &ops) {
            Ok(written) => {
                let hit: Vec<String> = written.into_iter().filter(|r| is_reserved(r)).collect();
                if hit.is_empty() {
                    continue;
                }
                if allow.contains(&current_symbol) {
                    *report
                        .acknowledged
                        .entry(current_symbol.clone())
                        .or_default() += 1;
                } else {
                    report.violations.push(Violation {
                        symbol: current_symbol.clone(),
                        address: addr,
                        text: format!("{mnemonic} {ops}"),
                        regs: hit,
                        reason: "writes a reserved register",
                    });
                }
            }
            Err(reason) => {
                if allow.contains(&current_symbol) {
                    *report
                        .acknowledged
                        .entry(current_symbol.clone())
                        .or_default() += 1;
                } else {
                    report.violations.push(Violation {
                        symbol: current_symbol.clone(),
                        address: addr,
                        text: format!("{mnemonic} {ops}"),
                        regs: mentioned,
                        reason,
                    });
                }
            }
        }
    }
    report
}

/// Run the first working ARM-capable objdump over `input`.
/// Order: `$SYNTH_OBJDUMP` (explicit override, loud failure if it does not
/// work) -> `arm-none-eabi-objdump` -> `llvm-objdump --triple=...` ->
/// `objdump --triple=...` (Apple LLVM) -> `objdump` (GNU multiarch).
fn run_objdump(input: &Path, thumb: bool) -> Result<(String, String)> {
    let triple = if thumb {
        "thumbv7em-none-eabi"
    } else {
        "armv7r-none-eabi"
    };
    let try_tool = |tool: &str, args: &[String]| -> Option<String> {
        let out = Command::new(tool).args(args).arg(input).output().ok()?;
        if !out.status.success() {
            return None;
        }
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        // Must have decoded at least one instruction to count as "working".
        text.lines()
            .any(|l| parse_insn_line(l).is_some())
            .then_some(text)
    };

    if let Ok(tool) = std::env::var("SYNTH_OBJDUMP") {
        let out = Command::new(&tool)
            .arg("-d")
            .arg(input)
            .output()
            .with_context(|| format!("SYNTH_OBJDUMP={tool} could not be executed"))?;
        anyhow::ensure!(
            out.status.success(),
            "SYNTH_OBJDUMP={tool} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        return Ok((String::from_utf8_lossy(&out.stdout).into_owned(), tool));
    }

    let candidates: [(&str, Vec<String>); 4] = [
        ("arm-none-eabi-objdump", vec!["-d".into()]),
        (
            "llvm-objdump",
            vec!["-d".into(), format!("--triple={triple}")],
        ),
        ("objdump", vec!["-d".into(), format!("--triple={triple}")]),
        ("objdump", vec!["-d".into()]),
    ];
    for (tool, args) in &candidates {
        if let Some(text) = try_tool(tool, args) {
            return Ok((text, (*tool).to_string()));
        }
    }
    anyhow::bail!(
        "no ARM-capable objdump found (tried arm-none-eabi-objdump, \
         llvm-objdump, objdump; set SYNTH_OBJDUMP=<path> to point at one). \
         verify-embedder checks emitted code, so it needs a disassembler."
    )
}

// ---------------------------------------------------------------------------
// The ARMv6-M leg (RQ-92-WDGTHIN, #1741).
//
// A Cortex-M0/M0+ executes ARMv6-M: the 16-bit Thumb set plus BL, MSR, MRS and
// the barriers. Code assembled for ARMv7-M (`movw`/`movt`, `ldr.w`, `mov.w`,
// `push.w`, IT, CBZ) links without complaint and takes a HardFault on the
// first such instruction — in a boot shim, before the first export runs. The
// register scan above cannot see that: `movw r11, #0` in the establishment
// site is an ACKNOWLEDGED write, and objdump renders it the same for either
// architecture. So this leg reads the BYTES of every executable section and
// refuses any instruction that is not ARMv6-M
// (`synth_backend::armv6m::arch_violations`: the frozen LLVM-derived 16-bit
// table and the architecture's 32-bit set). `--allow-writer` does not waive
// it: an acknowledged symbol still has to execute on the core.
//
// Code is separated from data by the ELF's own markers: ARM mapping symbols
// (`$t` Thumb, `$d` data, `$a` ARM) and `STT_FUNC` symbols (Thumb bit set =
// Thumb code from there; clear = ARM code). Every disagreement is read the
// fail-closed way, since treating code as data would skip it: a region that
// begins before any marker is decoded AS THUMB CODE, and where a `$d` and a
// function symbol name the same address the function wins. The second case
// is not hypothetical: synth's own objects carried function symbols but no
// mapping symbols before #1831, so in a linked image a function of synth's
// that followed another object's literal pool sat under that object's `$d`
// (GNU objdump rendered it as `.word` data). Objects from older synth
// releases are still that shape. ARM-state code is itself a refusal: an
// M-profile core has no ARM state.
// ---------------------------------------------------------------------------

/// One thing the ARMv6-M leg refuses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V6mFinding {
    /// The executable section it is in.
    pub section: String,
    /// Its address (section-relative in an object, absolute in an image).
    pub address: u64,
    /// The nearest preceding named symbol of that section.
    pub symbol: String,
    /// The instruction bytes, as halfwords in hex (empty for a region).
    pub bytes: String,
    /// The ARMv6-M restriction it hits.
    pub class: &'static str,
}

/// What the ARMv6-M leg read.
#[derive(Debug, Default)]
pub struct V6mReport {
    /// Bytes decoded as Thumb code.
    pub code_bytes: usize,
    /// Bytes skipped as data (`$d` regions).
    pub data_bytes: usize,
    /// Non-empty executable sections read.
    pub sections: usize,
    /// Executable sections that carry no code/data marker at all.
    pub unmarked_sections: usize,
    pub findings: Vec<V6mFinding>,
}

/// Ordered by who wins at one address: `Data < Thumb < Arm`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Region {
    Data,
    Thumb,
    Arm,
}

/// Scan every executable section of the ELF32 ARM file `elf` for
/// instructions that are not ARMv6-M.
pub fn scan_armv6m(elf: &[u8]) -> Result<V6mReport> {
    use object::{Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind};
    let file = object::File::parse(elf).context("not a readable ELF")?;
    let mut report = V6mReport::default();
    for section in file.sections() {
        // `SectionKind::Text` is how `object` reports an ELF `SHF_EXECINSTR`
        // section with file contents.
        if section.kind() != SectionKind::Text {
            continue;
        }
        let data = section.data().context("unreadable executable section")?;
        if data.is_empty() {
            continue;
        }
        let name = section.name().unwrap_or("?").to_string();
        let base = section.address();
        // (offset, region), sorted so that at one offset the fail-closed
        // region is applied last and wins (see `Region`'s order).
        let mut marks: Vec<(u64, Region)> = Vec::new();
        let mut labels: Vec<(u64, String)> = Vec::new();
        for sym in file.symbols() {
            if sym.section_index() != Some(section.index()) {
                continue;
            }
            let Ok(sname) = sym.name() else { continue };
            let raw = sym.address().wrapping_sub(base);
            let mapping = |p: &str| sname == p || sname.starts_with(&format!("{p}."));
            if mapping("$t") {
                marks.push((raw, Region::Thumb));
            } else if mapping("$d") {
                marks.push((raw, Region::Data));
            } else if mapping("$a") {
                marks.push((raw, Region::Arm));
            } else {
                if sym.kind() == SymbolKind::Text {
                    let region = if raw & 1 == 1 {
                        Region::Thumb
                    } else {
                        Region::Arm
                    };
                    marks.push((raw & !1, region));
                }
                if !sname.is_empty() {
                    labels.push((raw & !1, sname.to_string()));
                }
            }
        }
        marks.sort();
        labels.sort();
        report.sections += 1;
        if marks.is_empty() {
            report.unmarked_sections += 1;
        }
        let label_at = |off: u64| -> String {
            labels
                .iter()
                .rev()
                .find(|(o, _)| *o <= off)
                .map(|(_, n)| n.clone())
                .unwrap_or_else(|| "(before first symbol)".to_string())
        };
        // Regions: Thumb until the first marker says otherwise.
        let len = data.len() as u64;
        let mut cuts: Vec<(u64, Region)> = vec![(0, Region::Thumb)];
        for (off, region) in marks {
            if off >= len {
                continue;
            }
            match cuts.last_mut() {
                Some(last) if last.0 == off => last.1 = region,
                _ => cuts.push((off, region)),
            }
        }
        for (k, &(start, region)) in cuts.iter().enumerate() {
            let end = cuts.get(k + 1).map_or(len, |c| c.0);
            let bytes = &data[start as usize..end as usize];
            match region {
                Region::Data => report.data_bytes += bytes.len(),
                Region::Arm => report.findings.push(V6mFinding {
                    section: name.clone(),
                    address: base + start,
                    symbol: label_at(start),
                    bytes: String::new(),
                    class: "ARM-state (A32) code: an ARMv6-M core executes Thumb only",
                }),
                Region::Thumb => {
                    report.code_bytes += bytes.len();
                    for (off, v) in synth_backend::armv6m::arch_violations(bytes) {
                        report.findings.push(V6mFinding {
                            section: name.clone(),
                            address: base + start + off as u64,
                            symbol: label_at(start + off as u64),
                            bytes: v.bytes_hex(),
                            class: v.class(),
                        });
                    }
                }
            }
        }
    }
    Ok(report)
}

/// Whether `--target` asks for the ARMv6-M leg. An unknown name is an error:
/// a misspelled target must not silently skip the check it was meant to add.
fn target_is_armv6m(target: Option<&str>) -> Result<bool> {
    let Some(name) = target else { return Ok(false) };
    let spec = synth_core::target::TargetSpec::from_triple(name)
        .map_err(|e| anyhow::anyhow!("verify-embedder --target {name}: {e}"))?;
    Ok(spec.is_armv6m())
}

/// Run the ARMv6-M leg and print its verdict. `Err` on any finding.
fn verify_armv6m(input: &Path, bytes: &[u8], why: &str) -> Result<()> {
    let report = scan_armv6m(bytes)?;
    if report.findings.is_empty() {
        // NON-VACUITY FLOOR, as for the register scan.
        anyhow::ensure!(
            report.code_bytes > 0,
            "verify-embedder ARMv6-M leg decoded 0 bytes of Thumb code in {} — \
             refusing to report conformance about nothing",
            input.display()
        );
        println!(
            "verify-embedder ARMv6-M OK: {} — every instruction in {} bytes of \
             Thumb code across {} executable section(s) is ARMv6-M ({} data \
             bytes skipped) [{why}]",
            input.display(),
            report.code_bytes,
            report.sections,
            report.data_bytes,
        );
        if report.unmarked_sections > 0 {
            println!(
                "  bounds: {} executable section(s) carry no mapping or function \
                 symbol and were decoded whole as Thumb code — literal data in \
                 such a section is decoded as instructions",
                report.unmarked_sections
            );
        }
        return Ok(());
    }
    eprintln!(
        "verify-embedder REFUSED: {} — {} instruction(s) that are not ARMv6-M \
         (Cortex-M0/M0+ takes a HardFault on each) [{why}]:",
        input.display(),
        report.findings.len(),
    );
    for f in &report.findings {
        eprintln!(
            "  <{}> {}+0x{:x}: `{}` — {}",
            f.symbol, f.section, f.address, f.bytes, f.class
        );
    }
    eprintln!(
        "  fix: build every object in the image for ARMv6-M (-mcpu=cortex-m0 / \
         cortex-m0plus, -march=armv6-m) and rewrite hand-written assembly that \
         uses ARMv7-M encodings (movw/movt, ldr.w, mov.w, push.w, IT, CBZ); \
         --allow-writer does not waive this check"
    );
    anyhow::bail!(
        "{} non-ARMv6-M instruction(s) — the linked code cannot run on an \
         ARMv6-M core",
        report.findings.len()
    )
}

// ---------------------------------------------------------------------------
// The R10 floor leg.
//
// An ARM `--relocatable --safety-bounds software` object is compiled under an
// embedder obligation: R10, memory 0's size in bytes, is AT LEAST the
// module's declared initial size (`embedder_r10_min_bytes` in the object's
// safety manifest). The bounds guard of an access no larger than that omits
// its "memory smaller than the access" arm, so a boot shim that sets R10
// below the floor turns out-of-bounds accesses into silent reads and writes.
//
// The register scan above knows WHERE R10 is written. This leg evaluates WHAT
// is written, for the writes it acknowledges (`--allow-writer`), with a
// constant propagation over the establishment symbol's disassembly:
//
//   movw/movt, mov/movs/mov.w #imm, mvn #imm, register moves,
//   lsl(s)/add(s)/sub(s) by an immediate, and a PC-relative literal load
//   (the word is read from the ELF).
//
// Everything else — a load from RAM, an arithmetic result, a `pop`, a value
// that reaches the write on only some paths — is NOT A LINK-TIME CONSTANT,
// and this leg says so and refuses, rather than passing a floor it did not
// check. A literal word or an instruction that still carries a relocation
// (an unlinked object) is the same: its value is the linker's, not yet the
// file's. Control flow is handled conservatively: every in-symbol branch
// target forgets all register values, a call forgets the AAPCS caller-saved
// registers, and a symbol with an indirect jump is not analysed at all.
//
// A write to R10 that the very next instruction overwrites (`movw` then
// `movt`) is never observed by an export and is not judged.
// ---------------------------------------------------------------------------

/// What one observed write leaves in R10.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum R10Value {
    /// A value fixed in this ELF.
    Const(u32),
    /// Not a link-time constant, with the reason.
    Unknown(&'static str),
}

/// One write to R10 in an acknowledged establishment symbol.
#[derive(Debug)]
pub struct R10Write {
    pub symbol: String,
    pub address: String,
    pub text: String,
    pub value: R10Value,
}

const NOT_CONSTANT: &str =
    "its value is computed or loaded at run time, or set on only some paths to this write";
const RELOCATED: &str = "it depends on a relocation — an unlinked object; check the linked image";
const INDIRECT_FLOW: &str =
    "the establishment symbol has an indirect jump, so its paths are not known";
const UNCLASSIFIED: &str = "an instruction before it could not be classified";

/// The bytes and relocation sites of the ELF's sections, by section name —
/// what the constant propagation needs beyond the disassembly text.
#[derive(Debug, Default)]
pub struct ElfFacts {
    /// (name, address, contents, relocated offsets within the section).
    sections: Vec<(String, u64, Vec<u8>, Vec<u64>)>,
}

impl ElfFacts {
    pub fn parse(elf: &[u8]) -> Result<Self> {
        use object::{Object, ObjectSection};
        let file = object::File::parse(elf).context("not a readable ELF")?;
        let mut sections = Vec::new();
        for s in file.sections() {
            let Ok(name) = s.name() else { continue };
            let data = s.data().map(<[u8]>::to_vec).unwrap_or_default();
            let relocs = s.relocations().map(|(off, _)| off).collect();
            sections.push((name.to_string(), s.address(), data, relocs));
        }
        Ok(Self { sections })
    }

    /// The one section of that name; `None` when absent or ambiguous.
    fn section(&self, name: &str) -> Option<&(String, u64, Vec<u8>, Vec<u64>)> {
        let mut it = self.sections.iter().filter(|s| s.0 == name);
        let first = it.next()?;
        it.next().is_none().then_some(first)
    }

    /// Whether a relocation applies to `[addr, addr + len)` of `section`.
    /// An unknown section reads as relocated (fail-closed).
    fn relocated(&self, section: &str, addr: u64, len: u64) -> bool {
        let Some((_, base, _, relocs)) = self.section(section) else {
            return true;
        };
        let off = addr.wrapping_sub(*base);
        relocs.iter().any(|&r| r >= off && r < off + len)
    }

    /// The little-endian word at `addr` of `section`.
    fn word(&self, section: &str, addr: u64) -> Option<u32> {
        let (_, base, data, _) = self.section(section)?;
        let off = usize::try_from(addr.checked_sub(*base)?).ok()?;
        let b = data.get(off..off.checked_add(4)?)?;
        Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
}

/// `#imm` in either objdump spelling (`#65536`, `#0x10000`, `#-4`).
fn parse_imm(op: &str) -> Option<i64> {
    let t = op.trim().strip_prefix('#')?.trim();
    let (neg, t) = match t.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, t),
    };
    let v = match t.strip_prefix("0x") {
        Some(h) => i64::from_str_radix(h, 16).ok()?,
        None => t.parse::<i64>().ok()?,
    };
    Some(if neg { -v } else { v })
}

/// A direct branch target: GNU prints bare hex (`5c`), LLVM `0x5c`.
fn parse_target(op: &str) -> Option<u64> {
    let t = op.trim();
    u64::from_str_radix(t.strip_prefix("0x").unwrap_or(t), 16).ok()
}

/// How an instruction transfers control, for the constant propagation.
#[derive(Debug, PartialEq)]
enum Flow {
    None,
    /// `bl`/`blx`: returns to the next instruction; caller-saved registers die.
    Call,
    /// A branch to a known address in the image.
    Direct(u64),
    /// `bx lr`, `pop {.., pc}`: leaves the symbol.
    Return,
    /// A jump whose target is not in the text.
    Indirect,
}

fn flow_of(mnemonic: &str, ops: &str) -> Flow {
    const CONDS: [&str; 17] = [
        "eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt",
        "le", "al",
    ];
    let m = mnemonic.to_ascii_lowercase();
    let m = m
        .strip_suffix(".w")
        .or_else(|| m.strip_suffix(".n"))
        .unwrap_or(&m);
    let with_cond = |base: &str| {
        m.strip_prefix(base)
            .is_some_and(|rest| rest.is_empty() || CONDS.contains(&rest))
    };
    let operands = split_operands(ops);
    let direct = |op: Option<&&str>| {
        op.and_then(|o| parse_target(o))
            .map_or(Flow::Indirect, Flow::Direct)
    };
    // `b<cond>` before `bl<cond>`: `bls`/`blt`/`ble`/`blo` are branches.
    if with_cond("b") {
        return direct(operands.last());
    }
    if with_cond("bl") || with_cond("blx") {
        return Flow::Call;
    }
    if with_cond("bx") {
        return if operands.first().map(|o| norm_reg(o)) == Some("lr".into()) {
            Flow::Return
        } else {
            Flow::Indirect
        };
    }
    if m == "cbz" || m == "cbnz" {
        return direct(operands.last());
    }
    if m == "tbb" || m == "tbh" {
        return Flow::Indirect;
    }
    match written_regs(mnemonic, ops) {
        Ok(w) if w.iter().any(|r| r == "pc") => {
            if m.starts_with("pop") || m.starts_with("ldm") {
                Flow::Return
            } else {
                Flow::Indirect
            }
        }
        _ => Flow::None,
    }
}

/// An operand that is exactly one register (no shift, no brackets).
fn plain_reg(op: &str) -> Option<String> {
    let t = op.trim();
    let r = norm_reg(t);
    (t.chars().all(|c| c.is_ascii_alphanumeric()) && is_gp_reg(&r)).then_some(r)
}

/// The byte length of the instruction on an objdump line: its encoding is
/// printed as groups of 2, 4 or 8 hex digits after the address.
fn insn_len(line: &str) -> u64 {
    let Some((_, rest)) = line.trim_start().split_once(':') else {
        return 4;
    };
    let digits: usize = rest
        .split_whitespace()
        .take_while(|t| matches!(t.len(), 2 | 4 | 8) && t.chars().all(|c| c.is_ascii_hexdigit()))
        .map(str::len)
        .sum();
    (digits as u64 / 2).max(2)
}

/// One instruction of an acknowledged symbol.
struct EstInsn {
    section: String,
    symbol: String,
    addr: u64,
    len: u64,
    address: String,
    mnemonic: String,
    ops: String,
}

/// Every observed write to R10 inside the `allow`ed symbols of `text` (an
/// objdump disassembly of the ELF described by `elf`), with the value it
/// leaves. `thumb` selects the PC bias of a literal load (4, or 8 for A32).
pub fn r10_writes(text: &str, allow: &[String], elf: &ElfFacts, thumb: bool) -> Vec<R10Write> {
    // 1. The instructions of each acknowledged symbol, in file order.
    let mut groups: Vec<Vec<EstInsn>> = Vec::new();
    let mut section = String::new();
    let mut symbol: Option<String> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Disassembly of section ") {
            section = rest.trim_end_matches(':').to_string();
            symbol = None;
            continue;
        }
        if t.ends_with(">:")
            && let Some(open) = t.find('<')
        {
            let name = t[open + 1..t.len() - 2].to_string();
            symbol = allow.contains(&name).then_some(name);
            if symbol.is_some() {
                groups.push(Vec::new());
            }
            continue;
        }
        let (Some(sym), Some((address, mnemonic, ops))) = (&symbol, parse_insn_line(line)) else {
            continue;
        };
        if classify(&mnemonic) == Some(Class::Data) {
            continue;
        }
        let Ok(addr) = u64::from_str_radix(&address, 16) else {
            continue;
        };
        if let Some(g) = groups.last_mut() {
            g.push(EstInsn {
                section: section.clone(),
                symbol: sym.clone(),
                addr,
                len: insn_len(line),
                address,
                mnemonic,
                ops,
            });
        }
    }

    let mut out = Vec::new();
    for g in &groups {
        // 2. Joins: every direct branch target forgets the register state.
        let flows: Vec<Flow> = g.iter().map(|i| flow_of(&i.mnemonic, &i.ops)).collect();
        let indirect = flows.contains(&Flow::Indirect);
        let joins: Vec<u64> = flows
            .iter()
            .filter_map(|f| match f {
                Flow::Direct(t) => Some(*t),
                _ => None,
            })
            .collect();

        // 3. Straight-line constant propagation between joins.
        let mut known: BTreeMap<String, Result<u32, &'static str>> = BTreeMap::new();
        let mut writes: Vec<(usize, R10Write)> = Vec::new();
        for (k, insn) in g.iter().enumerate() {
            if joins.contains(&insn.addr) {
                known.clear();
            }
            let wrote_r10 = step(insn, &flows[k], &mut known, elf, thumb);
            if wrote_r10 {
                let value = if indirect {
                    R10Value::Unknown(INDIRECT_FLOW)
                } else {
                    match known.get("r10") {
                        Some(Ok(v)) => R10Value::Const(*v),
                        Some(Err(why)) => R10Value::Unknown(why),
                        None => R10Value::Unknown(NOT_CONSTANT),
                    }
                };
                writes.push((
                    k,
                    R10Write {
                        symbol: insn.symbol.clone(),
                        address: insn.address.clone(),
                        text: format!("{} {}", insn.mnemonic, insn.ops),
                        value,
                    },
                ));
            }
        }
        // 4. A write the next instruction overwrites is never observed.
        let written_at: Vec<usize> = writes.iter().map(|(k, _)| *k).collect();
        out.extend(
            writes
                .into_iter()
                .filter(|(k, _)| !written_at.contains(&(k + 1)))
                .map(|(_, w)| w),
        );
    }
    out
}

/// Apply one instruction to the known-constant map. Returns whether it
/// writes R10.
fn step(
    insn: &EstInsn,
    flow: &Flow,
    known: &mut BTreeMap<String, Result<u32, &'static str>>,
    elf: &ElfFacts,
    thumb: bool,
) -> bool {
    let m = insn.mnemonic.to_ascii_lowercase();
    let m = m
        .strip_suffix(".w")
        .or_else(|| m.strip_suffix(".n"))
        .unwrap_or(&m);
    let ops = split_operands(&insn.ops);
    let reg = plain_reg;
    let written = match written_regs(&insn.mnemonic, &insn.ops) {
        Ok(w) => w,
        Err(_) => {
            // Unclassifiable: nothing is known afterwards.
            let mentions = reg_tokens(&insn.ops).iter().any(|r| r == "r10");
            known.clear();
            if mentions {
                known.insert("r10".into(), Err(UNCLASSIFIED));
            }
            return mentions;
        }
    };
    if *flow == Flow::Call {
        for r in ["r0", "r1", "r2", "r3", "r12", "lr"] {
            known.remove(r);
        }
        return false;
    }
    // An instruction with a relocation: its immediate is the linker's.
    let relocated = elf.relocated(&insn.section, insn.addr, insn.len);

    let get = |known: &BTreeMap<String, Result<u32, &'static str>>, r: &str| known.get(r).copied();
    let value: Option<Result<u32, &'static str>> = match (m, ops.as_slice()) {
        ("mov" | "movs" | "movw", [_, src]) => match (parse_imm(src), reg(src)) {
            (Some(i), _) => Some(Ok(i as u32)),
            (None, Some(rs)) => get(known, &rs),
            _ => None,
        },
        ("movt", [rd, src]) => match (reg(rd).and_then(|r| get(known, &r)), parse_imm(src)) {
            (Some(Ok(v)), Some(i)) => Some(Ok((v & 0xFFFF) | ((i as u32) << 16))),
            (Some(Err(why)), _) => Some(Err(why)),
            _ => None,
        },
        ("mvn" | "mvns", [_, src]) => parse_imm(src).map(|i| Ok(!(i as u32))),
        ("ldr", [_, src]) => literal_address(src, insn.addr, thumb).map(|lit| {
            if elf.relocated(&insn.section, lit, 4) {
                Err(RELOCATED)
            } else {
                elf.word(&insn.section, lit).ok_or(NOT_CONSTANT)
            }
        }),
        ("lsl" | "lsls" | "add" | "adds" | "sub" | "subs", [rd, rest @ ..]) => {
            // `op rd, rs, #imm` or the two-operand `op rd, #imm`.
            let (src, imm) = match rest {
                [rs, imm] => (reg(rs), parse_imm(imm)),
                [imm] => (reg(rd), parse_imm(imm)),
                _ => (None, None),
            };
            match (src.and_then(|r| get(known, &r)), imm) {
                (Some(Ok(v)), Some(i)) => Some(Ok(match &m[..3] {
                    "lsl" => v.checked_shl(i as u32).unwrap_or(0),
                    "add" => v.wrapping_add(i as u32),
                    _ => v.wrapping_sub(i as u32),
                })),
                (Some(Err(why)), _) => Some(Err(why)),
                _ => None,
            }
        }
        _ => None,
    };
    // Exactly one destination takes the computed value; every other written
    // register (and the destination, when nothing was computed) is unknown.
    let dest = (written.len() == 1).then(|| written[0].clone());
    for r in &written {
        known.remove(r);
    }
    if let (Some(d), Some(v)) = (dest, value) {
        known.insert(d, if relocated { Err(RELOCATED) } else { v });
    }
    written.iter().any(|r| r == "r10")
}

/// The address a `[pc, #imm]` literal operand reads: `Align(PC, 4) + imm`,
/// PC being the instruction's address + 4 (Thumb) or + 8 (A32).
fn literal_address(op: &str, insn_addr: u64, thumb: bool) -> Option<u64> {
    let inner = op.trim().strip_prefix('[')?.strip_suffix(']')?;
    let parts = split_operands(inner);
    let (base, imm) = match parts.as_slice() {
        [base] => (*base, 0),
        [base, imm] => (*base, parse_imm(imm)?),
        _ => return None,
    };
    if norm_reg(base) != "pc" {
        return None;
    }
    let pc = (insn_addr + if thumb { 4 } else { 8 }) & !3;
    u64::try_from(pc as i64 + imm).ok()
}

/// The R10 floor stated by a synth safety manifest
/// (`<object>.safety-manifest.json`, key `embedder_r10_min_bytes`), or `None`
/// when that object was compiled under no such assumption.
pub fn manifest_r10_floor(path: &Path) -> Result<Option<u32>> {
    let text = std::fs::read_to_string(path)
        .with_context(|| format!("cannot read safety manifest {}", path.display()))?;
    let json: serde_json::Value =
        serde_json::from_str(&text).with_context(|| format!("{} is not JSON", path.display()))?;
    anyhow::ensure!(
        json.get("safety_bounds").is_some(),
        "{} is not a synth safety manifest (no `safety_bounds` key)",
        path.display()
    );
    match json.get("embedder_r10_min_bytes") {
        None => Ok(None),
        Some(v) => {
            let n = v.as_u64().and_then(|n| u32::try_from(n).ok());
            n.map(Some).with_context(|| {
                format!(
                    "{}: `embedder_r10_min_bytes` is not a 32-bit byte count",
                    path.display()
                )
            })
        }
    }
}

/// Judge the acknowledged R10 writes against `floor`. `Ok(n)` = `n` writes,
/// each a constant `>= floor`; `Err` lists every write that is below it or
/// not a constant, and the case of no write at all.
pub fn judge_r10_floor(writes: &[R10Write], floor: u32) -> std::result::Result<usize, Vec<String>> {
    if writes.is_empty() {
        return Err(vec![format!(
            "no write to R10 in an --allow-writer symbol, so there is no value to check \
             against the {floor}-byte floor — name the boot code that establishes R10"
        )]);
    }
    let bad: Vec<String> = writes
        .iter()
        .filter_map(|w| {
            let why = match &w.value {
                R10Value::Const(v) if *v >= floor => return None,
                R10Value::Const(v) => format!(
                    "sets R10 = {v} ({v:#x}) bytes, BELOW the object's declared \
                     initial memory size {floor} ({floor:#x})"
                ),
                R10Value::Unknown(why) => {
                    format!("the value written to R10 cannot be checked: {why}")
                }
            };
            Some(format!(
                "<{}> {}: `{}` — {why}",
                w.symbol, w.address, w.text
            ))
        })
        .collect();
    if bad.is_empty() {
        Ok(writes.len())
    } else {
        Err(bad)
    }
}

/// Entry point for `synth verify-embedder`.
pub fn verify_embedder_command(
    input: &Path,
    allow_writer: Vec<String>,
    target: Option<&str>,
    safety_manifests: &[std::path::PathBuf],
) -> Result<()> {
    anyhow::ensure!(input.exists(), "File not found: {}", input.display());
    let bytes = std::fs::read(input).context("failed to read input")?;
    let Some(thumb) = crate::detect_arm_thumb(&bytes) else {
        anyhow::bail!(
            "{} is not a little-endian ELF32 EM_ARM file — verify-embedder \
             checks the ARM --relocatable embedder contract (R9/R10/R11, \
             docs/embedder-abi-relocatable-arm.md) and has nothing to say \
             about other architectures",
            input.display()
        );
    };

    // RQ-92-WDGTHIN (#1741): the ARMv6-M leg, BEFORE the register scan (it needs
    // no disassembler, and code that cannot execute has no contract to keep).
    // Asked for with `--target cortex-m0|cortex-m0plus`; also run when the
    // ELF's own build attributes say ARMv6-M. The explicit flag is the one to
    // rely on: a linker MERGES `Tag_CPU_arch` upward, so one ARMv7-M object in
    // the image retags the whole image as ARMv7-M.
    let tagged = matches!(crate::elf_cpu_arch(&bytes), Some(11 | 12));
    if target_is_armv6m(target)? {
        verify_armv6m(
            input,
            &bytes,
            &format!("--target {}", target.unwrap_or_default()),
        )?;
    } else if tagged {
        verify_armv6m(input, &bytes, "Tag_CPU_arch says ARMv6-M")?;
    }

    let (text, tool) = run_objdump(input, thumb)?;
    let report = scan_disassembly(&text, &allow_writer);

    // NON-VACUITY FLOOR: a scan that decoded nothing must not pass — an
    // empty disassembly is indistinguishable from a conforming one only to a
    // check that never looks.
    anyhow::ensure!(
        report.instructions > 0,
        "verify-embedder scanned 0 instructions in {} (via {tool}) — refusing \
         to report conformance about nothing",
        input.display()
    );

    let acknowledged: usize = report.acknowledged.values().sum();
    // --allow-writer names that matched nothing are suspicious: a typo'd
    // symbol silently waives nothing today and masks a future violation.
    for name in &allow_writer {
        if !report.acknowledged.contains_key(name) && !text.contains(&format!("<{name}>:")) {
            anyhow::bail!(
                "--allow-writer {name}: no symbol of that name in {} — refusing \
                 (a misspelled acknowledgement waives nothing and hides drift)",
                input.display()
            );
        }
    }

    // The R10 floor leg: judged BEFORE anything reports conformance. The
    // floor is the largest one any given manifest records (several synth
    // objects in one image share the one R10).
    let mut floor: Option<u32> = None;
    for manifest in safety_manifests {
        if let Some(f) = manifest_r10_floor(manifest)? {
            floor = Some(floor.map_or(f, |g| g.max(f)));
        }
    }
    let floor_line = match floor {
        Some(floor) if report.violations.is_empty() => {
            let writes = r10_writes(&text, &allow_writer, &ElfFacts::parse(&bytes)?, thumb);
            match judge_r10_floor(&writes, floor) {
                Ok(n) => format!(
                    "  R10 floor: {n} acknowledged write(s) to R10, each a link-time constant \
                     >= {floor} bytes (embedder_r10_min_bytes, the object's declared initial \
                     memory size)"
                ),
                Err(bad) => {
                    eprintln!(
                        "verify-embedder REFUSED: {} — R10 (memory 0's size in bytes) is not \
                         shown to be at least {floor} bytes, the floor the object's \
                         `--safety-bounds software` guards were compiled under \
                         (embedder_r10_min_bytes; docs/embedder-abi-relocatable-arm.md):",
                        input.display()
                    );
                    for line in &bad {
                        eprintln!("  {line}");
                    }
                    eprintln!(
                        "  with R10 below the floor, out-of-bounds accesses can go UNTRAPPED; \
                         set R10 to the reserved size (>= the declared initial size) with a \
                         constant this check can read"
                    );
                    anyhow::bail!(
                        "{} R10 write(s) not shown to meet the {floor}-byte floor",
                        bad.len()
                    )
                }
            }
        }
        Some(floor) => format!("  R10 floor: {floor} bytes — not judged (refused above)"),
        None if safety_manifests.is_empty() => "  R10 floor: NOT CHECKED — pass \
             --safety-manifest <object>.safety-manifest.json to check the value boot \
             writes to R10 against the object's declared initial memory size"
            .to_string(),
        None => "  R10 floor: the given manifest(s) record none (not an ARM --relocatable \
             --safety-bounds software object) — nothing to check"
            .to_string(),
    };

    if report.violations.is_empty() {
        println!(
            "verify-embedder OK: {} — 0 reserved-register writes in {} \
             instructions across {} symbols (via {tool})",
            input.display(),
            report.instructions,
            report.symbols,
        );
        for (sym, n) in &report.acknowledged {
            println!(
                "  acknowledged (--allow-writer): {sym} — {n} write(s) [the establishment site]"
            );
        }
        println!(
            "  contract: R9=globals base, R10=linmem size, R11=linmem base \
             (docs/embedder-abi-relocatable-arm.md)"
        );
        println!("{floor_line}");
        println!(
            "  bounds: direct writes in THIS ELF's code only — cannot see code \
             outside the image, runtime context switches/exception installs, or \
             stripped-object literal-pool decode; see the doc's verify-embedder \
             section"
        );
        if acknowledged == 0 && allow_writer.is_empty() {
            println!(
                "  note: no --allow-writer given and no writes found — if this \
                 image is supposed to CONTAIN its boot code, the establishment \
                 writes should exist somewhere; an object checked before \
                 linking boot is fine"
            );
        }
        return Ok(());
    }

    eprintln!(
        "verify-embedder REFUSED: {} — {} write(s) to reserved registers \
         R9/R10/R11 (the --relocatable embedder contract, \
         docs/embedder-abi-relocatable-arm.md):",
        input.display(),
        report.violations.len(),
    );
    for v in &report.violations {
        let regs = if v.regs.is_empty() {
            String::new()
        } else {
            format!(" [{}]", v.regs.join(", "))
        };
        eprintln!(
            "  <{}> {}: `{}` — {}{}",
            v.symbol, v.address, v.text, v.reason, regs
        );
    }
    eprintln!(
        "  fix: compile embedder objects with -ffixed-r9 -ffixed-r10 \
         -ffixed-r11; name the register-establishment site (boot code) with \
         --allow-writer <symbol> to acknowledge it"
    );
    anyhow::bail!(
        "{} reserved-register write(s) — the linked code violates the \
         embedder ABI",
        report.violations.len()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan(text: &str) -> ScanReport {
        scan_disassembly(text, &[])
    }

    /// GNU-format: a real direct write to R11 (`mov fp, r0`) is refused.
    #[test]
    fn gnu_direct_write_refused() {
        let t = "00000000 <bad_shim>:\n   0:\t4683      \tmov\tfp, r0\n   2:\t4770      \tbx\tlr\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].regs, vec!["r11"]);
        assert_eq!(r.violations[0].symbol, "bad_shim");
        assert_eq!(r.instructions, 2);
    }

    /// LLVM-format: `mov r11, r0` spelled with plain register names.
    #[test]
    fn llvm_direct_write_refused() {
        let t = "00000000 <bad_shim>:\n       0: 4683         \tmov\tr11, r0\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].regs, vec!["r11"]);
    }

    /// Reads through the reserved registers are the CONTRACT — never flagged.
    #[test]
    fn reads_pass() {
        let t = concat!(
            "00000008 <run>:\n",
            "   8:\tf85b 200c \tldr.w\tr2, [fp, ip]\n",
            "   c:\tf8d9 3000 \tldr.w\tr3, [r9]\n",
            "  10:\tea4f 451a \tmov.w\tr5, sl, lsr #16\n", // GNU shifted-reg read of sl
            "  14:\t4630      \tmov\tr0, r6\n",
            "  16:\tf8cb 0000 \tstr.w\tr0, [fp]\n",
        );
        let r = scan(t);
        assert!(r.violations.is_empty(), "{:?}", r.violations);
        assert_eq!(r.instructions, 5);
    }

    /// `pop {..., r11, ...}` (frame-pointer save/restore) writes R11.
    #[test]
    fn pop_reglist_refused() {
        let t =
            "00000000 <f>:\n   0:\te8bd 8bf0 \tldmia.w\tsp!, {r4, r5, r6, r7, r8, r9, fp, pc}\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].regs, vec!["r9", "r11"]);
    }

    /// `push {r11}` READS r11 — allowed (the write is the later pop).
    #[test]
    fn push_reglist_passes() {
        let t = "00000000 <f>:\n   0:\te92d 4880 \tstmdb\tsp!, {r7, fp, lr}\n";
        assert!(scan(t).violations.is_empty());
    }

    /// Writeback addressing writes the base: post-index and pre-index.
    #[test]
    fn writeback_refused() {
        let t = concat!(
            "00000000 <f>:\n",
            "   0:\tf84b 0b04 \tstr.w\tr0, [fp], #4\n",
            "   4:\tf85a 0f04 \tldr.w\tr0, [sl, #4]!\n",
        );
        let r = scan(t);
        assert_eq!(r.violations.len(), 2);
        assert_eq!(r.violations[0].regs, vec!["r11"]);
        assert_eq!(r.violations[1].regs, vec!["r10"]);
    }

    /// Long multiply writes its first TWO operands.
    #[test]
    fn umull_second_dest_refused() {
        let t = "00000000 <f>:\n   0:\tfba0 9b01 \tumull\tr0, fp, r0, r1\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].regs, vec!["r11"]);
    }

    /// `mrc` writes its THIRD operand (not the first).
    #[test]
    fn mrc_third_operand_refused() {
        let t = "00000000 <f>:\n   0:\tee1d 9f50 \tmrc\tp15, #0, r9, c13, c0, #2\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].regs, vec!["r9"]);
    }

    /// vmov GP-destination form is a write; FP-destination form is a read.
    #[test]
    fn vmov_direction() {
        let t = "00000000 <f>:\n   0:\tee10 9a10 \tvmov\tr9, s0\n";
        assert_eq!(scan(t).violations.len(), 1);
        let t2 = "00000000 <f>:\n   0:\tee00 9a10 \tvmov\ts0, r9\n";
        assert!(scan(t2).violations.is_empty());
    }

    /// An UNKNOWN mnemonic naming a reserved register refuses (fail-closed).
    #[test]
    fn unknown_mnemonic_fail_closed() {
        let t = "00000000 <f>:\n   0:\tffff ffff \tfrobnicate\tfp, r0\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert!(r.violations[0].reason.contains("cannot classify"));
    }

    /// An unknown mnemonic NOT touching reserved registers passes — the
    /// check is about the three registers, not about decoding the ISA.
    #[test]
    fn unknown_mnemonic_without_reserved_passes() {
        let t = "00000000 <f>:\n   0:\tffff ffff \tfrobnicate\tr0, r1\n";
        assert!(scan(t).violations.is_empty());
    }

    /// Undecodable bytes in an executable region refuse.
    #[test]
    fn undecodable_refused() {
        let t = "00000000 <f>:\n       0: ffff ffff    \t<unknown>\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert!(r.violations[0].reason.contains("undecodable"));
    }

    /// Literal-pool data lines (`.word`) are skipped, not refused.
    #[test]
    fn literal_pool_skipped() {
        let t = "00000000 <f>:\n   0:\t4770      \tbx\tlr\n   4:\t20000100 \t.word\t0x20000100\n";
        let r = scan(t);
        assert!(r.violations.is_empty());
        assert_eq!(r.instructions, 1); // .word is not an instruction
    }

    /// --allow-writer converts violations in that symbol to acknowledgements
    /// — and ONLY in that symbol.
    #[test]
    fn allow_writer_scoped() {
        let t = concat!(
            "00000000 <boot_entry>:\n",
            "   0:\t4683      \tmov\tfp, r0\n",
            "00000004 <shim>:\n",
            "   4:\t46b3      \tmov\tfp, r6\n",
        );
        let r = scan_disassembly(t, &["boot_entry".to_string()]);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].symbol, "shim");
        assert_eq!(r.acknowledged.get("boot_entry"), Some(&1));
    }

    /// Predicated writes (IT blocks) are still writes.
    #[test]
    fn predicated_write_refused() {
        let t = "00000000 <f>:\n   0:\tbf08      \tit\teq\n   2:\t4683      \tmoveq\tfp, r0\n";
        assert_eq!(scan(t).violations.len(), 1);
    }

    /// GNU spells `ldr r9, [pc, #16]` — a load INTO r9 is a write.
    #[test]
    fn load_into_reserved_refused() {
        let t = "00000000 <f>:\n   0:\tf8df 9010 \tldr.w\tr9, [pc, #16]\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.violations[0].regs, vec!["r9"]);
    }

    /// A32 (Cortex-R5 path) format: 8-hex-digit encodings parse too.
    #[test]
    fn a32_format_parses() {
        let t = "00000000 <f>:\n   0:\te1a0b000 \tmov\tfp, r0\n   4:\te12fff1e \tbx\tlr\n";
        let r = scan(t);
        assert_eq!(r.violations.len(), 1);
        assert_eq!(r.instructions, 2);
    }

    /// The empty scan reports zero instructions (the caller's non-vacuity
    /// floor turns that into a refusal).
    #[test]
    fn empty_scan_is_vacuous() {
        assert_eq!(scan("no disassembly here\n").instructions, 0);
    }

    // --- the R10 floor leg ---------------------------------------------------

    /// `arm-none-eabi-as` output for tests/fixtures/embedder_r10_floor_shims.s,
    /// and the two disassemblies of it this scan has to read.
    const SHIMS_O: &[u8] = include_bytes!("../tests/fixtures/embedder_r10_floor_shims.elf");
    const SHIMS_GNU: &str = include_str!("../tests/fixtures/embedder_r10_floor_shims.gnu.txt");
    const SHIMS_LLVM: &str = include_str!("../tests/fixtures/embedder_r10_floor_shims.llvm.txt");

    fn shim_writes(text: &str, symbol: &str) -> Vec<R10Write> {
        let elf = ElfFacts::parse(SHIMS_O).expect("fixture ELF");
        r10_writes(text, &[symbol.to_string()], &elf, true)
    }

    fn shim_values(text: &str, symbol: &str) -> Vec<Option<u32>> {
        shim_writes(text, symbol)
            .iter()
            .map(|w| match w.value {
                R10Value::Const(v) => Some(v),
                R10Value::Unknown(_) => None,
            })
            .collect()
    }

    /// Every establishment shape in the fixture is read to the value the
    /// source states — or to "not a constant" — from BOTH objdump renderings.
    #[test]
    fn r10_floor_reads_each_establishment_shape() {
        let expect: [(&str, Vec<Option<u32>>); 7] = [
            ("boot_ok", vec![Some(65536)]),
            // movw then movt: ONE observed write, the pair's value.
            ("boot_small", vec![Some(0x8000)]),
            // A literal-pool word, moved through r0.
            ("boot_lit", vec![Some(200_000)]),
            // Loaded from RAM.
            ("boot_runtime", vec![None]),
            // Two paths reach the write with different values.
            ("boot_branchy", vec![None]),
            // Rewritten after a call: both writes are observed.
            ("boot_two", vec![Some(65536), Some(256)]),
            ("boot_shift", vec![Some(1 << 17)]),
        ];
        for (name, text) in [("gnu", SHIMS_GNU), ("llvm", SHIMS_LLVM)] {
            for (symbol, values) in &expect {
                assert_eq!(&shim_values(text, symbol), values, "{name} {symbol}");
            }
            // A symbol that is not acknowledged contributes nothing, and
            // neither does one that never writes R10.
            assert!(shim_values(text, "run").is_empty(), "{name}");
            assert!(shim_values(text, "no_such_symbol").is_empty(), "{name}");
        }
    }

    /// THE NEGATIVE CONTROL: a shim that sets R10 below the declared initial
    /// size is REFUSED; equal and larger are accepted; a value that cannot be
    /// read is refused as unchecked, never passed.
    #[test]
    fn r10_floor_refuses_a_smaller_r10_and_accepts_equal_or_larger() {
        const FLOOR: u32 = 65536;
        for text in [SHIMS_GNU, SHIMS_LLVM] {
            let judge =
                |symbol: &str, floor: u32| judge_r10_floor(&shim_writes(text, symbol), floor);
            // Equal, larger (literal), larger (shifted).
            assert_eq!(judge("boot_ok", FLOOR), Ok(1));
            assert_eq!(judge("boot_lit", FLOOR), Ok(1));
            assert_eq!(judge("boot_shift", FLOOR), Ok(1));
            // Smaller.
            let bad = judge("boot_small", FLOOR).unwrap_err();
            assert_eq!(bad.len(), 1);
            assert!(
                bad[0].contains("R10 = 32768") && bad[0].contains("BELOW"),
                "{bad:?}"
            );
            assert!(bad[0].contains("<boot_small>"), "{bad:?}");
            // The floor is a `>=`: one byte above the value refuses it.
            assert_eq!(judge("boot_ok", FLOOR + 1).unwrap_err().len(), 1);
            assert_eq!(judge("boot_small", 0x8000), Ok(1));
            // A later, lower write is caught even though the first was fine.
            let bad = judge("boot_two", FLOOR).unwrap_err();
            assert_eq!(bad.len(), 1);
            assert!(bad[0].contains("R10 = 256"), "{bad:?}");
            // Not readable: refused by name, not passed.
            for symbol in ["boot_runtime", "boot_branchy"] {
                let bad = judge(symbol, FLOOR).unwrap_err();
                assert!(bad[0].contains("cannot be checked"), "{symbol}: {bad:?}");
            }
            // Nothing to judge is a refusal too.
            let bad = judge("run", FLOOR).unwrap_err();
            assert!(bad[0].contains("no write to R10"), "{bad:?}");
        }
    }

    /// A literal word, or an instruction, that still carries a relocation is
    /// the linker's value, not the file's.
    #[test]
    fn r10_floor_does_not_read_through_a_relocation() {
        let text = concat!(
            "Disassembly of section .text:\n",
            "00000000 <boot>:\n",
            "   0:\tf8df a004 \tldr.w\tsl, [pc, #4]\t@ 8 <boot+0x8>\n",
            "   4:\t4770      \tbx\tlr\n",
            "   6:\t0000      \t.short\t0x0000\n",
            "   8:\t00010000 \t.word\t0x00010000\n",
        );
        let mut data = vec![0u8; 12];
        data[8..12].copy_from_slice(&0x0001_0000u32.to_le_bytes());
        let facts = |relocs: Vec<u64>| ElfFacts {
            sections: vec![(".text".to_string(), 0, data.clone(), relocs)],
        };
        let value = |relocs| {
            r10_writes(text, &["boot".to_string()], &facts(relocs), true)[0]
                .value
                .clone()
        };
        assert_eq!(value(vec![]), R10Value::Const(0x1_0000));
        assert_eq!(value(vec![8]), R10Value::Unknown(RELOCATED));
        // A movw whose immediate is a relocation (`#:lower16:sym`).
        let text = concat!(
            "Disassembly of section .text:\n",
            "00000000 <boot>:\n",
            "   0:\tf240 0a00 \tmovw\tsl, #0\n",
            "   4:\tf2c0 0a00 \tmovt\tsl, #0\n",
            "   8:\t4770      \tbx\tlr\n",
        );
        let value = |relocs| {
            r10_writes(text, &["boot".to_string()], &facts(relocs), true)[0]
                .value
                .clone()
        };
        assert_eq!(value(vec![]), R10Value::Const(0));
        assert_eq!(value(vec![0, 4]), R10Value::Unknown(RELOCATED));
        // A section this ELF does not have reads as relocated (fail-closed).
        let other = ElfFacts::default();
        let w = r10_writes(text, &["boot".to_string()], &other, true);
        assert_eq!(w[0].value, R10Value::Unknown(RELOCATED));
    }

    /// The control-flow classes the propagation relies on, including the
    /// `bl`/`bls`/`ble` spellings that differ by one letter.
    #[test]
    fn r10_floor_flow_classes() {
        for (m, ops, want) in [
            ("b.n", "16", Flow::Direct(0x16)),
            ("b", "0x16", Flow::Direct(0x16)),
            ("bls", "20", Flow::Direct(0x20)),
            ("ble.w", "20", Flow::Direct(0x20)),
            ("blt", "20", Flow::Direct(0x20)),
            ("blo", "20", Flow::Direct(0x20)),
            ("cbz", "r1, 5c", Flow::Direct(0x5c)),
            ("cbnz", "r1, 0x5c", Flow::Direct(0x5c)),
            ("bl", "7a", Flow::Call),
            ("bleq", "7a", Flow::Call),
            ("blx", "r3", Flow::Call),
            ("bx", "lr", Flow::Return),
            ("pop", "{r4, pc}", Flow::Return),
            ("bx", "r3", Flow::Indirect),
            ("mov", "pc, r0", Flow::Indirect),
            ("tbb", "[pc, r0]", Flow::Indirect),
            ("b", "#-4", Flow::Indirect),
            ("bic", "r0, r1", Flow::None),
            ("mov", "sl, r0", Flow::None),
        ] {
            assert_eq!(flow_of(m, ops), want, "{m} {ops}");
        }
    }

    /// An indirect jump in the establishment symbol: nothing is judged.
    #[test]
    fn r10_floor_declines_a_symbol_with_an_indirect_jump() {
        let text = concat!(
            "Disassembly of section .text:\n",
            "00000000 <boot>:\n",
            "   0:\tf44f 3a80 \tmov.w\tsl, #65536\t@ 0x10000\n",
            "   4:\t4718      \tbx\tr3\n",
        );
        let w = r10_writes(
            text,
            &["boot".to_string()],
            &ElfFacts::parse(SHIMS_O).unwrap(),
            true,
        );
        assert_eq!(w[0].value, R10Value::Unknown(INDIRECT_FLOW));
    }

    /// The manifest key is read as the floor; a manifest without it states
    /// none; a file that is not a safety manifest is an error.
    #[test]
    fn manifest_r10_floor_reads_the_recorded_floor() {
        let dir = std::env::temp_dir().join(format!("synth_ve_r10_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let write = |name: &str, body: &str| {
            let p = dir.join(name);
            std::fs::write(&p, body).unwrap();
            p
        };
        let with = write(
            "with.json",
            "{\n  \"safety_bounds\": \"software\",\n  \"embedder_r10_min_bytes\": 131072\n}\n",
        );
        assert_eq!(manifest_r10_floor(&with).unwrap(), Some(131_072));
        let without = write("without.json", "{ \"safety_bounds\": \"software\" }");
        assert_eq!(manifest_r10_floor(&without).unwrap(), None);
        let not_manifest = write("other.json", "{ \"name\": \"x\" }");
        assert!(manifest_r10_floor(&not_manifest).is_err());
        let bad = write(
            "bad.json",
            "{ \"safety_bounds\": \"software\", \"embedder_r10_min_bytes\": \"big\" }",
        );
        assert!(manifest_r10_floor(&bad).is_err());
        assert!(manifest_r10_floor(&dir.join("absent.json")).is_err());
    }
}
