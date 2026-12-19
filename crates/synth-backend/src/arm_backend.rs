//! ARM Backend — wraps the instruction selector + optimizer + encoder as a Backend
//!
//! This is Synth's custom ARM compiler targeting Cortex-M (Thumb-2).
//! It's the only backend that supports per-rule formal verification (ASIL D path).

use crate::ArmEncoder;
use synth_core::backend::{
    Backend, BackendCapabilities, BackendError, CodeRelocation, CompilationResult, CompileConfig,
    CompiledFunction, LineMap, SafetyBounds,
};
use synth_core::target::{IsaVariant, TargetSpec};
use synth_core::wasm_decoder::DecodedModule;
use synth_core::wasm_op::WasmOp;
use synth_synthesis::{
    ArmInstruction, ArmOp, BoundsCheckConfig, InstructionSelector, OptimizationConfig,
    OptimizerBridge, RuleDatabase, function_i64_locals, validate_instructions,
};

/// ARM Cortex-M backend using Synth's custom compiler pipeline
pub struct ArmBackend;

/// RQ-89-PAGESIZEAPI (#1339): the custom-page-size decision for the PUBLISHED
/// `Backend` API, per memory, matching what `synth compile` decides on the
/// same path (`refuse_custom_page_size` in `synth-cli`).
///
/// `(pagesize 1)` is HONOURED on `relocatable`: that forces the direct
/// selector (#197), whose `memory.size` shifts by the declared log2 (#1441).
/// Off it, the optimized path's `memory.size` hardcodes a 16-bit shift and the
/// self-contained image is sized in 64 KiB pages, so it is REFUSED. Any other
/// log2 is not valid wasm (the proposal permits exactly 1 and 65536).
///
/// This lives in the BACKEND, not in the `synth-core` decoder: gale asked on
/// #1145 that the library HONOUR the declaration rather than refuse it
/// (RQ-71-PAGELIB), and RQ-81-PAGESIZE3 built a decoder-level refusal and
/// reverted it. The decoder still reports every declaration; only a backend
/// that cannot lower one refuses it.
fn check_page_sizes(
    memories: &[synth_core::wasm_decoder::WasmMemory],
    relocatable: bool,
) -> Result<(), BackendError> {
    for mem in memories {
        if let Some(log2) = mem.page_size_log2 {
            check_page_log2(mem.index, log2, relocatable)?;
        }
    }
    Ok(())
}

fn check_page_log2(idx: u32, log2: u32, relocatable: bool) -> Result<(), BackendError> {
    match log2 {
        16 => Ok(()),
        0 if relocatable => Ok(()),
        0 => Err(BackendError::CompilationFailed(format!(
            "memory {idx} declares a custom page size of 1 byte (`(pagesize 1)`), \
             which the ARM backend honours only with `relocatable` set (#1441): \
             off it, the optimized path lowers `memory.size` with a literal \
             16-bit shift and the image is sized in 64 KiB pages, so the module \
             would be silently mis-sized. Refusing (#1339)."
        ))),
        _ => Err(BackendError::CompilationFailed(format!(
            "memory {idx} declares a page size of 2^{log2} bytes; the \
             custom-page-sizes proposal permits exactly 1 and 65536, so this is \
             not valid wasm. Refusing rather than choosing an interpretation \
             (#1339)."
        ))),
    }
}

impl ArmBackend {
    pub fn new() -> Self {
        Self
    }
}

impl Default for ArmBackend {
    fn default() -> Self {
        Self::new()
    }
}

impl Backend for ArmBackend {
    fn name(&self) -> &str {
        "arm"
    }

    fn capabilities(&self) -> BackendCapabilities {
        BackendCapabilities {
            produces_elf: false,
            supports_rule_verification: true,
            supports_binary_verification: true,
            is_external: false,
        }
    }

    fn supported_targets(&self) -> Vec<TargetSpec> {
        vec![
            TargetSpec::cortex_m3(),
            TargetSpec::cortex_m4(),
            TargetSpec::cortex_m4f(),
            TargetSpec::cortex_m7(),
            TargetSpec::cortex_m7dp(),
        ]
    }

    fn compile_module(
        &self,
        module: &DecodedModule,
        config: &CompileConfig,
    ) -> Result<CompilationResult, BackendError> {
        let exports: Vec<_> = module
            .functions
            .iter()
            .filter(|f| f.export_name.is_some())
            .collect();

        if exports.is_empty() {
            return Err(BackendError::CompilationFailed(
                "no exported functions found".into(),
            ));
        }

        // RQ-89-PAGESIZEAPI (#1339): DERIVE memory 0's page size from the
        // module this call was handed, rather than trusting the caller's
        // config. `CompileConfig::default()` says 16, so a library caller that
        // decoded a `(pagesize 1)` module and compiled it got `memory.size`
        // lowered as `R10 >> 16` — 0 for a 20000-byte memory where wasmtime
        // answers 20000. Honoured where the CLI honours it (`relocatable`),
        // refused where the CLI refuses it — see `check_page_sizes`.
        //
        // RQ-89-IMPSIZE (#1339 residual): an IMPORTED memory is memory 0 when
        // the module imports one, and its declaration is checked and read
        // like a defined one's (both used to read the DEFINED list only).
        check_page_sizes(&module.memory_index_space(), config.relocatable)?;
        let mem0_page_log2 = module
            .memory0()
            .and_then(|m| m.page_size_log2)
            .unwrap_or(16);
        let derived;
        let config = if config.memory0_page_log2 == mem0_page_log2 {
            config
        } else {
            derived = CompileConfig {
                memory0_page_log2: mem0_page_log2,
                ..config.clone()
            };
            &derived
        };

        let mut functions = Vec::new();
        for func in &exports {
            let name = func.export_name.clone().unwrap();
            // #1450: an exported multi-result function has no return
            // convention to be compiled against — refuse the module.
            if let Some(reason) = synth_core::multi_result_function_decline(
                module
                    .func_result_counts
                    .get(func.index as usize)
                    .copied()
                    .unwrap_or(0),
                "exported",
            ) {
                return Err(BackendError::CompilationFailed(format!(
                    "function '{name}': {reason}"
                )));
            }
            // #1450 / RQ-91-MVDROP: the call-site refusal reads the CONFIG's
            // result tables, which a library caller's default config leaves
            // empty — an in-module call to a multi-result function then
            // compiled as a one-value call. Check against the MODULE's tables.
            if let Some((what, index, count)) = synth_core::find_multi_result_call(
                &func.ops,
                &module.func_result_counts,
                &module.type_result_counts,
            ) {
                return Err(BackendError::CompilationFailed(
                    synth_core::multi_result_call_decline_msg("ARM", what, index, count),
                ));
            }
            // THIS function's facts, from the MODULE (#1745): declared param
            // count (#457), i64/f32/f64 param masks (#359, GI-FPU-002
            // #619/#369), f32/f64 return flags (#719), blocktype arity (#509)
            // and declared i64/float locals (#1214, #1594). `compile_function`
            // carries no function index, so they travel in the config. They
            // were read from the CALLER's config tables, which a library
            // caller leaves empty: a zero-initialised local was then read
            // from an argument register and an i64 param from the wrong
            // register pair, with `Ok` returned.
            let func_config = config.for_function(module, func);
            let cfg = &func_config;
            let compiled = self.compile_function(&name, &func.ops, cfg)?;
            functions.push(compiled);
        }

        Ok(CompilationResult {
            functions,
            elf: None,
            backend_name: self.name().to_string(),
        })
    }

    fn compile_function(
        &self,
        name: &str,
        ops: &[WasmOp],
        config: &CompileConfig,
    ) -> Result<CompiledFunction, BackendError> {
        // RQ-89-PAGESIZEAPI (#1339): no module here, but the config can still
        // say memory 0 is byte-paged — and off `relocatable` the optimized
        // path's `memory.size` would ignore that and shift by a literal 16.
        check_page_log2(0, config.memory0_page_log2, config.relocatable)?;
        let (code, relocations, line_map, branch_map, final_instrs, data_ranges) =
            compile_wasm_to_arm(ops, config).map_err(BackendError::CompilationFailed)?;

        // #778: derive the SOUND static WCET intermediate from the final Thumb-2
        // stream. Only present for the Thumb-2 path; the core class (from the
        // CPU when the target knows it, else the triple, #1829) decides whether
        // the bound is sound (M3/M4/M4F) or declined (M7).
        // Phase 2: any --wcet-hints entry for THIS function is verified (never
        // trusted) by the loop analyzer. Phase 3: the intermediate carries the
        // own-body cycles + direct call sites; the module driver composes it across
        // the call graph. `wcet` here is the SINGLE-FUNCTION view (unresolved direct
        // calls decline `call`) — a valid standalone answer, overwritten by the
        // composed result when the driver runs the second pass.
        let wcet_intermediate = final_instrs.as_ref().map(|(instrs, traps)| {
            let hints = config
                .wcet_hints
                .as_ref()
                .and_then(|h| h.functions.get(name));
            let self_label = config.current_func_index.map(|i| format!("func_{i}"));
            crate::wcet::function_wcet_intermediate(
                name,
                instrs,
                crate::wcet::wcet_core_key(&config.target),
                hints,
                self_label.as_deref(),
                traps,
            )
        });
        // The SINGLE-FUNCTION standalone view (unresolved direct calls decline
        // `call`). Kept as a per-function fallback for any consumer that reads a
        // lone `CompiledFunction` without running the module composer; the CLI
        // `--emit-wcet` path IGNORES this and composes `wcet_intermediate` across
        // the whole call graph instead (its result overwrites the report).
        // RQ-71-STACKDEPTH (#1341): the native-stack profile, from the SAME
        // final stream. Unconditional and cheap (one linear walk); the CLI
        // decides whether to report it. It is NOT gated on the WCET decline —
        // a data-dependent loop is WCET-unbounded and stack-bounded.
        let stack_frame = final_instrs
            .as_ref()
            .map(|(instrs, _)| crate::stack_depth::analyze_function(name, instrs));
        let wcet = final_instrs.map(|(instrs, traps)| {
            let hints = config
                .wcet_hints
                .as_ref()
                .and_then(|h| h.functions.get(name));
            crate::wcet::function_wcet_with_hints(
                name,
                &instrs,
                crate::wcet::wcet_core_key(&config.target),
                hints,
                &traps,
            )
        });

        Ok(CompiledFunction {
            name: name.to_string(),
            code,
            wasm_ops: ops.to_vec(),
            relocations,
            line_map,
            branch_map,
            wcet,
            wcet_intermediate,
            stack_frame,
            data_ranges,
        })
    }

    fn is_available(&self) -> bool {
        true // Always available — it's a library backend
    }
}

/// Count the number of function parameters by analyzing LocalGet patterns
/// RQ-58-MIRRORS (#242): was a private copy of the read-before-write param
/// heuristic, byte-equivalent to the other two backends'. Now the ONE shared
/// definition in `synth-core`, so a correction reaches every backend.
fn count_params(wasm_ops: &[WasmOp]) -> u32 {
    synth_core::count_params_heuristic(wasm_ops)
}

/// #457/#970: the parameter count the selector is given.
///
/// With a DECLARED count from the driver the bound is
/// `min(`[`synth_core::referenced_locals`]`(ops), declared)` — the highest
/// local index the body touches, clamped by the signature. That is exact in
/// both directions: the clamp stops a read-before-write NON-PARAM local (which
/// WASM zero-initializes) from being homed in an argument register and reading
/// caller garbage (#457), and taking the max over ALL accesses — writes as well
/// as reads — stops a PARAM from being demoted to a local.
///
/// The previous rule capped [`count_params`] (a READ-FIRST heuristic) with the
/// declared count, which got the second direction wrong: a param written on ONE
/// arm of an `if` is "written first" in linear op order, so it was demoted, and
/// because the demoted local's first access is a WRITE the #457 zero-init
/// skipped it too. The arm that does NOT write it then read an UNINITIALISED
/// frame slot — measured under unicorn with the sub-SP stack poisoned,
/// `cond_write_param(0, 42)` returned the poison word, i.e. previous-frame
/// bytes rather than 42 (#970; the aarch64 instance was #851).
///
/// `min` rather than a plain `declared` override preserves the leniency for a
/// body that only touches the first few of many declared params.
///
/// `None` (no declared signature: hand-built op streams, direct
/// `compile_function` callers) keeps the legacy pure inference — see the
/// residual documented on [`CompileConfig::current_func_param_count`].
fn effective_num_params(wasm_ops: &[WasmOp], config: &CompileConfig) -> u32 {
    match config.current_func_param_count {
        Some(declared) => synth_core::referenced_locals(wasm_ops).min(declared),
        None => count_params(wasm_ops),
    }
}

/// #539: fold the `i32.const 0; memory.grow m` idiom to `memory.size m`.
/// Moved to `synth_core::rewrite_memory_grow_zero` (#242, VCR-SEL-005) so the
/// ARM and RISC-V backends share ONE implementation and cannot drift; re-export
/// here keeps the existing `rewrite_memory_grow_zero(...)` call sites working.
use synth_core::rewrite_memory_grow_zero;

/// #1145: map `i32.const` op indices of `old` onto `new`, where `new` differs
/// from `old` only by dropped `i32.const 0` ops (the #539 fold). Each index
/// must name a non-zero constant, and the same constant at the same ordinal
/// in `new`.
fn remap_nonzero_consts(
    old: &[WasmOp],
    new: &[WasmOp],
    idx: &[usize],
) -> Result<Vec<usize>, String> {
    if idx.is_empty() || old.len() == new.len() {
        return Ok(idx.to_vec());
    }
    let nz = |ops: &[WasmOp]| -> Vec<usize> {
        (0..ops.len())
            .filter(|&i| matches!(ops[i], WasmOp::I32Const(c) if c != 0))
            .collect()
    };
    let (o, n) = (nz(old), nz(new));
    idx.iter()
        .map(|i| {
            let k = o.binary_search(i).ok();
            match k.and_then(|k| n.get(k).map(|&j| (k, j))) {
                Some((_, j)) if old[*i] == new[j] => Ok(j),
                _ => Err(format!(
                    "#1145: native-pointer raw-constant mark at op {i} does not \
                     survive the memory.grow(0) fold — refusing to key a rewrite \
                     to the wrong op"
                )),
            }
        })
        .collect()
}

/// RQ-91-NPAMODEL: re-key `i32.const` op indices across the
/// `memory.grow(0)` fold, which replaces `i32.const 0; memory.grow` by
/// `memory.size` and nothing else. Walks both streams in lockstep; a marked
/// op that does not survive as the SAME constant is an internal error.
fn remap_consts_across_grow_fold(
    old: &[WasmOp],
    new: &[WasmOp],
    idx: &[usize],
) -> Result<Vec<usize>, String> {
    if idx.is_empty() || old.len() == new.len() {
        return Ok(idx.to_vec());
    }
    let mut map: std::collections::HashMap<usize, usize> = Default::default();
    let (mut i, mut j) = (0, 0);
    while i < old.len() && j < new.len() {
        if old[i] == new[j] {
            map.insert(i, j);
            i += 1;
            j += 1;
        } else if matches!(old[i], WasmOp::I32Const(0))
            && matches!(old.get(i + 1), Some(WasmOp::MemoryGrow(_)))
        {
            i += 2;
            j += 1;
        } else {
            break;
        }
    }
    idx.iter()
        .map(|i| {
            map.get(i)
                .copied()
                .filter(|&j| old[*i] == new[j])
                .ok_or_else(|| {
                    format!(
                        "RQ-91-NPAMODEL: native-pointer relocated-constant mark at op {i} does \
                         not survive the memory.grow(0) fold — refusing to key a rewrite to the \
                         wrong op"
                    )
                })
        })
        .collect()
}

/// #509: does the op stream contain a `br`/`br_if`/`br_table` that CARRIES a
/// value — i.e. one targeting a result-typed block/if (forward edge with
/// results > 0) or a parameterized loop header (backward edge with loop
/// params > 0)?
///
/// The optimized path's wasm→IR lowering drops the carried value on such
/// edges (the taken arm returns the fall-through result — same class as the
/// #507 `br_table` drop, observed on `pick_br`/`pick_br_fall`), so — like
/// #507 — the shape is detected on the raw op stream and routed to the direct
/// selector, whose #509 designated-result-register lowering lands the value
/// correctly. `block_arity` is the decoder's ordinal blocktype-arity
/// side-table; when it is empty (hand-built op streams) every block reads as
/// void and this never fires, keeping the optimized path byte-identical for
/// every existing caller. Frozen-safe for the same reason as #507: the frozen
/// fixtures compile `--relocatable` (already direct), and no optimized-path
/// fixture branches to a result-typed block.
fn has_value_carrying_branch(wasm_ops: &[WasmOp], block_arity: &[(u8, u8)]) -> bool {
    // Open control constructs: (is_loop, params, results), innermost last.
    let mut open: Vec<(bool, u8, u8)> = Vec::new();
    let mut ctrl_ord = 0usize;
    // A branch edge carries a value when its target is a result-typed forward
    // join (block/if) or a parameterized loop header.
    let carries = |open: &[(bool, u8, u8)], depth: u32| -> bool {
        let Some(&(is_loop, params, results)) = open
            .len()
            .checked_sub(1 + depth as usize)
            .and_then(|i| open.get(i))
        else {
            return false; // function-level target — handled by Return lowering
        };
        if is_loop { params > 0 } else { results > 0 }
    };
    for op in wasm_ops {
        match op {
            WasmOp::Block | WasmOp::If => {
                let (p, r) = block_arity.get(ctrl_ord).copied().unwrap_or((0, 0));
                ctrl_ord += 1;
                open.push((false, p, r));
            }
            WasmOp::Loop => {
                let (p, r) = block_arity.get(ctrl_ord).copied().unwrap_or((0, 0));
                ctrl_ord += 1;
                open.push((true, p, r));
            }
            WasmOp::End => {
                open.pop(); // None only at the function-level end — harmless
            }
            WasmOp::Br(d) | WasmOp::BrIf(d) if carries(&open, *d) => return true,
            WasmOp::BrTable { targets, default }
                if targets
                    .iter()
                    .chain(std::iter::once(default))
                    .any(|d| carries(&open, *d)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Core compilation: WASM ops → ARM machine code bytes + relocations
///
/// Returns (code_bytes, relocations) where relocations record BL instructions
/// that target external symbols (e.g., `__meld_dispatch_import` for import calls).
type CompileArmOutput = (
    Vec<u8>,
    Vec<CodeRelocation>,
    LineMap,
    synth_core::backend::BranchMap,
    // #778: the SOUND static WCET result over the final Thumb-2 stream, computed
    // by `compile_function` (which knows the function name); `None` for the A32
    // path. Purely additive metadata — does not touch `code`.
    // #1856: plus the indices of its conditional branches whose target, in
    // the EMITTED bytes, is a `UDF` (see `trap_branch_indices`).
    Option<(Vec<synth_synthesis::ArmInstruction>, Vec<usize>)>,
    // #1831: the `[start, end)` byte ranges of `code` that are literal-pool
    // DATA (the pooled words), for the AAELF mapping symbols. Additive
    // metadata, recorded as the pool is written — does not touch `code`.
    Vec<std::ops::Range<u32>>,
);

/// RQ-71-STACKDEPTH/#345: one deferred `LdrSym` — where its placeholder LDR
/// sits, and what word the pool must carry for it.
struct PendingLiteral {
    ldr_offset: u32,
    symbol: String,
    addend: i32,
    /// #1563: the proven access width the loaded address feeds (see
    /// [`literal_access_width`]), carried onto the word's relocation.
    access_width: Option<u32>,
}

/// #1563 (VCR-VER-003): the width, in bytes, of every linear-memory access
/// that reads the address `instrs[i]` (an `LdrSym`) loads — derived from the
/// FINAL instruction stream the encoder is about to ship, never from what the
/// selector intended.
///
/// Walks forward from the `LdrSym rd` until `rd` is killed (redefined).
/// Every instruction in between that READS `rd` must be a plain access through
/// it — `LDR`/`LDRB`/`LDRSB`/`LDRH`/`LDRSH` or `STR`/`STRB`/`STRH` with base
/// `rd`, immediate offset exactly 0 and no index register, and, for a store, a
/// value register other than `rd` (storing the pointer lets it escape). The
/// result is the MAXIMUM width over those readers, so an address that some
/// later pass made two accesses share is spanned at the wider one.
///
/// The walk follows the single fall-through path: it passes labels, and passes
/// a `BL`/`BLX` by its AAPCS effect (`call_effect`: R0-R3 read, caller-saved
/// set clobbered), so a callee-saved address register survives a call.
///
/// `None` — unknown, the caller keeps the conservative maximum — whenever:
/// the instruction is not an `LdrSym`; any other instruction reads `rd` (the
/// dynamic-index `Add` of the #359/#739 paths, a copy, an escaping
/// `i32.const` pointer, a push/spill, a call argument); an instruction whose
/// register effect neither `reg_effect` nor `call_effect` models is reached
/// before the kill (every branch, `BX`, the i64-pair and FP pseudo-ops, the
/// `Call`/`CallIndirect` pseudo-ops); a return (`POP {.., pc}` / `BX lr`)
/// after which `rd` may still be observed — R0/R1 (results) or an unrestored
/// callee-saved register; the stream ends first; or no access reads `rd` at
/// all. The kill itself may be the access (a load whose destination is `rd` —
/// the const-address load shape), a later full definition of `rd`, a call
/// that clobbers it, or a return after which it is dead (restored by the
/// epilogue, or R2/R3/R12).
pub(crate) fn literal_access_width(
    instrs: &[synth_synthesis::ArmInstruction],
    i: usize,
) -> Option<u32> {
    use synth_synthesis::rules::MemAddr;
    let ArmOp::LdrSym { rd, .. } = &instrs.get(i)?.op else {
        return None;
    };
    let rd = *rd;
    let plain = |a: &MemAddr| a.base == rd && a.offset == 0 && a.offset_reg.is_none();
    let dead_at_return = |r: synth_synthesis::Reg| {
        use synth_synthesis::Reg::{R2, R3, R12};
        matches!(r, R2 | R3 | R12)
    };
    let mut width: Option<u32> = None;
    for ins in &instrs[i + 1..] {
        let (w, dst) = match &ins.op {
            ArmOp::Ldr { rd: d, addr } if plain(addr) => (4, Some(*d)),
            ArmOp::Ldrb { rd: d, addr } | ArmOp::Ldrsb { rd: d, addr } if plain(addr) => {
                (1, Some(*d))
            }
            ArmOp::Ldrh { rd: d, addr } | ArmOp::Ldrsh { rd: d, addr } if plain(addr) => {
                (2, Some(*d))
            }
            ArmOp::Str { rd: v, addr } if plain(addr) && *v != rd => (4, None),
            ArmOp::Strb { rd: v, addr } if plain(addr) && *v != rd => (1, None),
            ArmOp::Strh { rd: v, addr } if plain(addr) && *v != rd => (2, None),
            // A fall-through label is a join point, not a transfer: the walk
            // follows the one path out of the `LdrSym`, and any extra reader a
            // joining path brings can only make the answer more conservative.
            ArmOp::Label { .. } => continue,
            // A return (`POP {.., pc}` / `BX lr`). `rd` is dead past it when
            // the epilogue restores it, or when it is R2/R3/R12 — AAPCS
            // caller-saved registers that carry no result. R0/R1 may carry the
            // function's result and a callee-saved register that is not
            // restored would be visible to the caller, so both stay None.
            ArmOp::Pop { regs } if regs.contains(&synth_synthesis::Reg::PC) => {
                return if regs.contains(&rd) || dead_at_return(rd) {
                    width
                } else {
                    None
                };
            }
            ArmOp::Bx {
                rm: synth_synthesis::Reg::LR,
            } => return if dead_at_return(rd) { width } else { None },
            other => {
                // `call_effect` models a direct/indirect call (`BL`/`BLX`) by
                // AAPCS: R0-R3 are read (an address passed as an argument
                // escapes → None) and the caller-saved set is clobbered (a
                // kill); a callee-saved `rd` survives the call untouched and
                // the walk continues. Every branch, and every op neither
                // function models, ends the walk with None.
                let eff = synth_synthesis::liveness::reg_effect(other)
                    .or_else(|| synth_synthesis::liveness::call_effect(other))?;
                if eff.uses.contains(&rd) {
                    return None;
                }
                if eff.defs.contains(&rd) {
                    return width;
                }
                continue;
            }
        };
        width = Some(width.map_or(w, |m: u32| m.max(w)));
        if dst == Some(rd) {
            return width;
        }
    }
    None
}

/// RQ-91-NPAMODEL: the `--native-pointer-abi` EMITTED-STREAM validator.
///
/// The module-level provenance decision
/// (`synth_core::npa_multi_memory::Provenance::memory0_plan`) says which
/// constants are wasm statics; this checks the instructions the backend is
/// about to encode, independently of how the selector got there. Under the
/// ABI R11 is 0, so a memory access dereferences its address register as a
/// NATIVE pointer: an address that is a COMPILE-TIME CONSTANT inside memory
/// 0's static range `[lo, hi)` was baked raw — the wasm offset of a static,
/// not its native address `__synth_wasm_data + C`. That is the class every
/// per-shape guard before v0.91 chased (#739, #1568, #1604), and it is
/// refused here as `npa-addr-validate`, whatever lowering produced it.
///
/// The walk tracks, per core register, a known constant (`MOVW` / `MOVT` /
/// `MVN` / `MOV #imm`, `ADD`/`SUB` of constants, R11 = 0) or a relocated
/// static (`LdrSym __synth_wasm_data + A`, plus constants). Any other
/// definition, a label (a join), a branch or a call forgets everything, so
/// the check sees straight-line constant addressing only — a constant
/// carried through a frame slot or across a branch is outside it (and is
/// the provenance decision's to get right). `lo` is the lowest static
/// (`min(stack-pointer init, lowest data segment)`, or 0 without a stack
/// pointer); anything at or above `hi` is native (MMIO, a host buffer).
pub(crate) fn npa_stream_validate(
    instrs: &[synth_synthesis::ArmInstruction],
    lo: u64,
    hi: u64,
) -> Result<(), String> {
    use synth_synthesis::{Operand2, Reg};
    #[derive(Clone, Copy, PartialEq)]
    enum V {
        Unknown,
        Const(u32),
        Rel,
    }
    fn ix(r: Reg) -> usize {
        r as usize
    }
    let reset = |s: &mut [V; 16]| {
        *s = [V::Unknown; 16];
        s[ix(Reg::R11)] = V::Const(0);
    };
    let mut s = [V::Unknown; 16];
    reset(&mut s);
    let op2 = |s: &[V; 16], o: &Operand2| match o {
        Operand2::Imm(i) => V::Const(*i as u32),
        Operand2::Reg(r) => s[ix(*r)],
        _ => V::Unknown,
    };
    let comb = |a: V, b: V, sub: bool| match (a, b) {
        (V::Const(x), V::Const(y)) => V::Const(if sub {
            x.wrapping_sub(y)
        } else {
            x.wrapping_add(y)
        }),
        (V::Rel, V::Const(_)) | (V::Const(_), V::Rel) if !sub => V::Rel,
        (V::Rel, V::Const(_)) => V::Rel,
        _ => V::Unknown,
    };
    for (i, ins) in instrs.iter().enumerate() {
        use ArmOp::*;
        let addr = match &ins.op {
            Ldr { addr, .. }
            | Str { addr, .. }
            | Ldrb { addr, .. }
            | Strb { addr, .. }
            | Ldrh { addr, .. }
            | Strh { addr, .. }
            | Ldrsb { addr, .. }
            | Ldrsh { addr, .. }
            | I64Ldr { addr, .. }
            | I64Str { addr, .. }
            | F32Load { addr, .. }
            | F32Store { addr, .. }
            | F64Load { addr, .. }
            | F64Store { addr, .. }
            | MveLoad { addr, .. }
            | MveStore { addr, .. } => Some(addr),
            _ => None,
        };
        if let Some(a) = addr {
            let base = s[ix(a.base)];
            let off = a.offset_reg.map_or(V::Const(0), |r| s[ix(r)]);
            if let V::Const(ea) = comb(comb(base, off, false), V::Const(a.offset as u32), false)
                && u64::from(ea) >= lo
                && u64::from(ea) < hi
            {
                return Err(format!(
                    "npa-addr-validate (#739): --native-pointer-abi emitted-stream validation \
                     FAILED — instruction {i} ({:?}, wasm op {:?}) dereferences the constant \
                     address 0x{ea:x}, which lies in memory 0's static range [0x{lo:x}, \
                     0x{hi:x}) but carries no relocation. Under the native-pointer ABI R11 is \
                     0, so the access would read or write absolute 0x{ea:x} instead of the \
                     static at __synth_wasm_data + 0x{ea:x}. This is a compiler defect; the \
                     compile is refused rather than shipped.",
                    ins.op, ins.source_line
                ));
            }
        }
        let def = |s: &mut [V; 16], r: Reg, v: V| s[ix(r)] = v;
        match &ins.op {
            Label { .. } => reset(&mut s),
            Movw { rd, imm16 } => def(&mut s, *rd, V::Const(u32::from(*imm16))),
            Movt { rd, imm16 } => {
                let v = match s[ix(*rd)] {
                    V::Const(x) => V::Const((x & 0xFFFF) | (u32::from(*imm16) << 16)),
                    _ => V::Unknown,
                };
                def(&mut s, *rd, v)
            }
            Mov { rd, op2: o } => {
                let v = op2(&s, o);
                def(&mut s, *rd, v)
            }
            Mvn { rd, op2: o } => {
                let v = match op2(&s, o) {
                    V::Const(x) => V::Const(!x),
                    _ => V::Unknown,
                };
                def(&mut s, *rd, v)
            }
            Add { rd, rn, op2: o } | Sub { rd, rn, op2: o } => {
                let v = comb(s[ix(*rn)], op2(&s, o), matches!(ins.op, Sub { .. }));
                def(&mut s, *rd, v)
            }
            LdrSym { rd, symbol, .. } => {
                let v = if symbol == "__synth_wasm_data" {
                    V::Rel
                } else {
                    V::Unknown
                };
                def(&mut s, *rd, v)
            }
            other => match synth_synthesis::liveness::reg_effect(other) {
                Some(eff) => {
                    for r in eff.defs {
                        def(&mut s, r, V::Unknown);
                    }
                }
                None => reset(&mut s),
            },
        }
    }
    Ok(())
}

/// RQ-72-ISLANDS (#345, cpetig via #1331): emit ONE constant island — the
/// pooled words, optionally preceded by a branch over them — and patch each
/// pending LDR's `imm12` in place.
///
/// SINGLE SOURCE for both placements. The inline island and the
/// end-of-function pool differ in exactly one thing: whether execution can
/// fall into the words. That is `branch_over`. Writing the patch arithmetic
/// twice is how the two would drift, which is the failure this repo's North
/// Star correction is about.
///
/// THE REFUSAL IS PRESERVED, DELIBERATELY. If a literal is out of range even
/// from here, this still returns the #345 error rather than patching a wrong
/// offset. Islands widen WHERE a pool may sit; they do not widen the Thumb-2
/// LDR-literal encoding, which is a 12-bit unsigned field and always will be.
fn emit_literal_pool(
    code: &mut Vec<u8>,
    relocations: &mut Vec<CodeRelocation>,
    pending: &[PendingLiteral],
    branch_over: Option<&ArmEncoder>,
) -> Result<usize, String> {
    if pending.is_empty() {
        return Ok(0);
    }
    // RQ-91-M0FLAGS (#1301): the branch-over's byte length is returned so the
    // NZCV verifier can decode it as an instruction (the pool words after it
    // are data and are never decoded).
    let mut branch_len = 0;
    // A mid-stream island sits in the instruction stream, so execution must be
    // carried over it. The end-of-function pool needs no branch: those bytes
    // are past the final return and are never reached.
    if let Some(enc) = branch_over {
        let n = pending.len();
        // The branch's own size decides the distance it must cover, and the
        // distance decides the size (B.N is 2 bytes, B.W is 4). Iterate to the
        // fixed point rather than assuming one — the same shape
        // `resolve_label_branches` already uses for label branches.
        let (bytes, _pad) = island_branch_over(code.len(), n, enc)?;
        branch_len = bytes.len();
        code.extend_from_slice(&bytes);
    }
    // 4-byte align the pool start (Thumb-2 word loads require it, and
    // `Align(PC,4)` in the LDR-literal semantics assumes a word-aligned pool).
    while !code.len().is_multiple_of(4) {
        code.push(0x00);
    }
    // One distinct pooled word per LdrSym (no dedup: different sites carry
    // different addends, and the REL addend lives in the word).
    for lit in pending {
        let word_offset = code.len() as u32;

        // REL semantics: the linker computes `S + A`, where A is the in-place
        // value of the relocated word. Initialize the word to the addend so
        // the final loaded address is `symbol + addend`.
        code.extend_from_slice(&(lit.addend as u32).to_le_bytes());
        relocations.push(CodeRelocation {
            offset: word_offset,
            symbol: lit.symbol.clone(),
            kind: synth_core::backend::RelocKind::Abs32,
            access_width: lit.access_width,
            addend: 0,
        });

        // Patch the placeholder `LDR.W rd,[pc,#imm12]`. Thumb-2 LDR (literal):
        // address = Align(PC,4) + imm12, with PC = ldr_offset + 4. The pool is
        // always after the LDR, so U=1 (already set in hw1 = 0xF8DF).
        let pc = lit.ldr_offset + 4;
        let aligned_pc = pc & !3u32;
        let imm12 = word_offset.wrapping_sub(aligned_pc);
        if word_offset < aligned_pc || imm12 > 0xFFF {
            return Err(format!(
                "LdrSym literal pool out of range (#345): imm12={} > 4095 \
                 for symbol {}",
                imm12, lit.symbol
            ));
        }
        let hw2_off = (lit.ldr_offset + 2) as usize;
        let mut hw2 = u16::from_le_bytes([code[hw2_off], code[hw2_off + 1]]);
        hw2 = (hw2 & 0xF000) | (imm12 as u16); // keep Rt, set imm12
        let hw2_bytes = hw2.to_le_bytes();
        code[hw2_off] = hw2_bytes[0];
        code[hw2_off + 1] = hw2_bytes[1];
    }
    Ok(branch_len)
}

fn compile_wasm_to_arm(
    wasm_ops: &[WasmOp],
    config: &CompileConfig,
) -> Result<CompileArmOutput, String> {
    // #1093: a PARAMETER-taking block type (`if`/`block`/`loop (param ..)`,
    // wasm multi-value) declines LOUDLY here — the single choke point BOTH
    // ARM codegen paths pass through, so neither the optimized route nor the
    // #197 direct route can reach the selectors' frame-entry stack
    // checkpoints, which cannot represent params consumed below them (the
    // `split_off` panic with an `else`; a silently-wrong false-path value
    // without one — see `find_param_block_type`). This is the aarch64
    // VCR-A64-CF-001 frame-open refusal ported, NOT multi-value support.
    // Checked on the driver's ORIGINAL stream, which is what the ordinal
    // side-table was built against. Empty side-table (hand-built op streams)
    // ⇒ never fires ⇒ byte-identical for every existing caller.
    //
    // RQ-64-MVLOWER (#1093): the guard is relaxed PER CONSTRUCT and PER PATH,
    // from the one policy in synth-core (`arm_param_block_lowering`), on the
    // configuration the #1097 oracle executes — `--relocatable`. The
    // self-contained image path keeps the full decline: no oracle leg
    // executes its images, so there is no evidence to relax on.
    let lowered = synth_core::arm_param_block_lowering(config.relocatable);
    if let Some((what, ord, arity)) = synth_core::find_unlowered_param_block_type(
        wasm_ops,
        &config.current_func_block_arity,
        lowered,
    ) {
        return Err(synth_core::param_block_decline_msg(
            if config.relocatable {
                "the ARM direct selector (--relocatable)"
            } else {
                "the ARM selector (self-contained image path — no #1097 oracle \
                 leg executes it)"
            },
            what,
            ord,
            arity,
        ));
    }
    // RQ-91-MVDROP: a call whose callee (or call_indirect type) returns more
    // than one result is refused here, at the choke point both ARM selectors
    // and the optimized path's import calls pass through. Missing table
    // entries never fire, so a path that threads no table is unchanged.
    if let Some((what, index, count)) = synth_core::find_multi_result_call(
        wasm_ops,
        &config.func_result_counts,
        &config.type_result_counts,
    ) {
        return Err(synth_core::multi_result_call_decline_msg(
            "ARM", what, index, count,
        ));
    }
    // RQ-92-WDGTHIN (#1741): on ARMv6-M a direct call is lowered only when it
    // passes at most four argument words; see `refuse_stack_argument_call`.
    if config.target.isa == IsaVariant::Thumb {
        crate::armv6m_lower::refuse_stack_argument_call(wasm_ops, &config.func_arg_counts)?;
    }
    // #539: `memory.grow(0)` must return the CURRENT page count, not the
    // fixed-memory `-1` sentinel — growing by zero pages can never fail (WASM
    // Core §4.4.7), so a guest doing `if (memory.grow(0) < 0) trap;` wrongly
    // faulted. Every lowering path emitted a delta-agnostic `-1`. `memory.grow(0)`
    // is semantically identical to `memory.size`, which the backend already
    // computes from the runtime memory-size register (R10 >> 16 = pages), so fold
    // the `i32.const 0; memory.grow` idiom to `memory.size` up front — backend-
    // and path-agnostic. A non-zero delta keeps `-1` (fixed memory genuinely
    // cannot grow); a runtime delta that happens to be 0 is the documented
    // follow-up.
    let rewritten = rewrite_memory_grow_zero(wasm_ops);
    // #494 phase 2b: the fact-spec guard-elision marks are keyed by op index
    // into the stream the DRIVER handed us. The memory.grow(0) fold above can
    // only shift indices AT OR AFTER a `memory.grow` — an op the fact-spec
    // walk never crosses (it stops at the first untracked op, so no mark can
    // follow one). Defense in depth: if the fold fired at all, drop the marks
    // loudly rather than risk keying a guard elision to the wrong op.
    //
    // VCR-MEM-004 (#901): scry's externally-proven bounds-guard marks ride the
    // SAME defensive gate for the SAME reason — they are op-index keyed, so an
    // index shift would strip the guard off the wrong access. They are unioned
    // with #494's certificate-discharged marks here (one consumption point,
    // two authorities; `CompileConfig` keeps them separate so the attestation
    // can say which one covered each site).
    let (fact_div_zero_elide, fact_div_ovf_elide, mem_bounds_elide): (
        &[usize],
        &[usize],
        Vec<usize>,
    ) = if rewritten.len() == wasm_ops.len() {
        let mut mem = config.fact_mem_bounds_elide.clone();
        mem.extend_from_slice(&config.proven_safe_mem_elide);
        mem.sort_unstable();
        mem.dedup();
        (&config.fact_div_zero_elide, &config.fact_div_ovf_elide, mem)
    } else {
        if !config.fact_div_zero_elide.is_empty()
            || !config.fact_div_ovf_elide.is_empty()
            || !config.fact_mem_bounds_elide.is_empty()
        {
            eprintln!(
                "fact-spec: DECLINE guard elision marks dropped — the                      memory.grow(0) fold shifted op indices (#494 defensive gate);                      general lowering emitted"
            );
        }
        if !config.proven_safe_mem_elide.is_empty() {
            eprintln!(
                "proven-safe: DECLINE {} bounds-guard elision mark(s) dropped — the \
                 memory.grow(0) fold shifted op indices, so the (func, pc) keys no longer \
                 name the accesses scry proved (VCR-MEM-004 defensive gate, #901); every \
                 guard is retained",
                config.proven_safe_mem_elide.len()
            );
        }
        (&[], &[], Vec::new())
    };
    // #1145: the provenance pass keyed its raw constants by index into the
    // DRIVER's stream; the fold above removes only `i32.const 0`, so the
    // non-zero `i32.const`s correspond one-to-one by ordinal. Remap through
    // that ordinal and check the op is the same constant — a mismatch is an
    // internal error, never a silently mis-keyed rewrite.
    let npa_raw_consts =
        remap_nonzero_consts(wasm_ops, &rewritten, &config.current_func_npa_raw_consts)?;
    let npa_reloc_consts =
        remap_consts_across_grow_fold(wasm_ops, &rewritten, &config.current_func_npa_reloc_consts)?;
    let wasm_ops: &[WasmOp] = &rewritten;

    // #457: `count_params` INFERS the param count from access patterns (a local
    // whose first access is a read is assumed to be a param), so a
    // read-before-write NON-PARAM local — which WASM zero-initializes — was
    // indistinguishable from a param: it got homed in a parameter register and
    // read caller garbage instead of 0. The driver supplies the DECLARED count
    // (`current_func_param_count`, from the module's type section) to settle it.
    //
    // #970 (RQ-57-CONDPARAM): see [`effective_num_params`] for the bound and
    // why the read-first inference is not it.
    let inferred_params = count_params(wasm_ops);
    let num_params = effective_num_params(wasm_ops, config);
    // A read-before-write non-param local exists iff the ACCESS-PATTERN
    // inference overshot the declared count — the read-first rule can only
    // exceed it via a read-first index >= the declared count, which is exactly
    // such a local. (Unchanged by #970: `referenced >= inferred` always, so
    // `num_params < inferred_params` still holds iff `inferred > declared`;
    // stated directly here rather than left to that algebra.)
    let has_rbw_local = match config.current_func_param_count {
        Some(declared) => inferred_params > declared,
        None => false,
    };

    let bounds_config = match config.effective_safety_bounds() {
        SafetyBounds::None => BoundsCheckConfig::None,
        SafetyBounds::Mpu => BoundsCheckConfig::Mpu,
        SafetyBounds::Software => BoundsCheckConfig::Software,
        SafetyBounds::Mask => {
            // #651 (mirroring the RISC-V backend's compile-time decline):
            // index masking wraps `ea & (size-1)` — a modulo only when the
            // linear-memory size is a power of two. With a non-power-of-two
            // size the AND would silently REMAP in-bounds addresses (e.g.
            // 0x18000 & 0x2FFFF = 0x8000 for a 192 KiB memory). Decline
            // loudly rather than miscompile.
            //
            // RQ-57-SENTINEL (#953 sibling): `bytes == 0` used to be EXEMPT
            // from this check, because 0 was read as "unknown — plain
            // per-function path, no module context". But 0 is also exactly
            // what a module declaring `(memory 0)` produces, and for that
            // module the emitted guard (`SUB R12, R10, #1; AND addr, R12`,
            // R10 = 0 baked by the startup) computes `0 - 1 = 0xFFFFFFFF` —
            // an IDENTITY mask. Every access then executes unmasked at
            // `[R11 + addr]` for any 32-bit addr: an unbounded OOB read/write
            // in the mode whose purpose is bounding. Same sentinel/value
            // collision as #932/#953, third backend-mode instance.
            //
            // 0 now means what #953 made it mean everywhere: a zero-byte
            // memory. No mask can bound an access into a memory with no bytes
            // (wasm semantics: every access traps), and wrap-not-trap has
            // nothing to wrap into — refuse. Callers with no module context
            // must state the size (the #953 contract; the CLI single-function
            // path now threads the module's declared size for all backends).
            let bytes = config.linear_memory_bytes;
            if bytes == 0 {
                return Err("--safety-bounds mask: the linear memory has ZERO bytes \
                     (`(memory 0)`, or a driver that did not state the size) — \
                     every access is out of bounds and a mask cannot express a \
                     trap. Use --safety-bounds software (traps every access) \
                     or declare a non-zero memory (RQ-57-SENTINEL, #953)"
                    .to_string());
            }
            if !bytes.is_power_of_two() {
                return Err(format!(
                    "--safety-bounds mask requires a power-of-two linear-memory \
                     size, got {bytes} bytes — switch to --safety-bounds software \
                     for the deterministic check (#651)"
                ));
            }
            BoundsCheckConfig::Masking
        }
    };

    // The non-optimized (direct) instruction-selection path. Handles f32 via
    // VFP/FPU. Used directly when `--no-optimize` is set, and as the fallback
    // when the optimized path declines a module (see issue #120 below).
    //
    // VCR-RA-001 step 3b-lite (#242): a FRESH selector per attempt, with
    // `spill_on_exhaustion` set only on the retry — the first pass is the
    // unmodified default, so every function that compiles today is selected by
    // exactly the code that compiled it yesterday (bit-identity is structural,
    // not behavioural).
    // #1321: the allocator spill areas the direct selector reserved for the
    // attempt that actually produced the returned stream, as
    // `(frame_size, areas)`. Written only on a SUCCESSFUL selection, so after
    // the recovery ladder it holds the rung that won. Left `None` on the
    // optimized path, which supplies no layout — and `None` means "police every
    // offset", i.e. exactly today's behaviour.
    let selected_spill_areas: std::cell::RefCell<Option<(i32, Vec<std::ops::Range<i32>>)>> =
        std::cell::RefCell::new(None);
    // RQ-71-VFPALIAS (#881/#1069): the companion record — the PERMANENT frame
    // homes of frame-resident f32/f64 locals. Kept beside the spill areas rather
    // than folded into them because it is a different KIND of fact: the areas say
    // where the allocator's slots live, this says which offsets inside that same
    // pool are a wasm local's own home and carry no single-value obligation.
    let selected_vfp_frame_homes: std::cell::RefCell<Option<(i32, Vec<i32>)>> =
        std::cell::RefCell::new(None);
    let select_direct_attempt = |spill_on_exhaustion: bool,
                                 param_backing_on_exhaustion: bool,
                                 local_promote: bool,
                                 i64_spill_slots: Option<usize>,
                                 vfp_spill_on_exhaustion: bool,
                                 vfp_frame_home_locals: bool,
                                 vfp_wide_file: bool|
     -> Result<Vec<ArmInstruction>, synth_core::Error> {
        let db = RuleDatabase::with_standard_rules();
        let mut selector =
            InstructionSelector::with_bounds_check(db.rules().to_vec(), bounds_config);
        selector.set_target(config.target.fpu, &config.target.triple);
        if config.num_imports > 0 {
            selector.set_num_imports(config.num_imports);
        }
        // #195: plumb the callee argument-count tables so the direct selector can
        // marshal call arguments into R0–R3 per AAPCS.
        selector.set_func_arg_counts(
            config.func_arg_counts.clone(),
            config.type_arg_counts.clone(),
        );
        // #1785: declared callee param widths, so an i64 call argument is
        // marshalled as an AAPCS register pair / 8-aligned stack slot.
        selector.set_callee_params_i64(config.func_params_i64.clone());
        // #1785: the per-TYPE twins, so a call_indirect's i64 argument is
        // marshalled by the same layout as a direct call's.
        selector.set_callee_type_params(
            config.type_params_i64.clone(),
            config.type_params_f32.clone(),
            config.type_params_f64.clone(),
        );
        // #197: in relocatable host-link mode, emit direct `func_N` BLs for
        // imports (rewritten to the wasm field name by build_relocatable_elf)
        // instead of `__meld_dispatch_import`.
        selector.set_relocatable(config.relocatable);
        // #642: call_indirect guard inputs (compile-time table size for the
        // bounds guard + closed-world type verdicts). Without them, every
        // call_indirect lowering declines loudly.
        selector.set_call_indirect_guards(config.call_indirect_guards.clone());
        // #275: on the self-contained image path (NOT --relocatable) the R11
        // funcref-table dispatch is a silent miscompile — the region is only
        // populated by an external runtime, which a self-contained ELF does
        // not have, so the dispatch would read function pointers from
        // linear-memory data. Two outcomes:
        //  - the Thumb-2 `--cortex-m` image path (CLI-flagged: the builder
        //    that emits and patches the flash-resident funcref table will
        //    run) lowers call_indirect through that table, PC-relative,
        //    never via R11;
        //  - every OTHER self-contained configuration (A32/Cortex-R5, the
        //    simple-ELF builder, imports present) keeps the loud decline.
        // The host-linked (--relocatable) path keeps the guarded R11
        // dispatch: there a runtime places the table region at R11.
        let self_contained_table = config.self_contained_funcref_table
            && matches!(config.target.isa, IsaVariant::Thumb2 | IsaVariant::Thumb);
        selector
            .set_reject_self_contained_call_indirect(!config.relocatable && !self_contained_table);
        selector.set_self_contained_funcref_table(self_contained_table);
        // #237: native-pointer ABI — wasm statics become __synth_wasm_data-relative.
        selector.set_native_pointer_abi(config.native_pointer_abi, config.linear_memory_bytes);
        // #1580: the data regions a relocated constant must stay inside.
        selector.set_npa_data_regions(config.npa_data_regions.clone());
        // VCR-MEM-002 phase 1 (#406): per-memory initial page counts — enables
        // the multi-memory arms (memory-0 lowering never reads it; empty ⇒
        // every multi-memory op declines loudly).
        selector.set_memory_pages(config.memory_pages.clone());
        selector.set_memory0_page_log2(config.memory0_page_log2);
        // The R10 floor that licenses the bounds guard's three-instruction
        // form: the embedder obligation of an ARM `--relocatable` object, 0
        // (no assumption) everywhere else.
        selector.set_memory0_size_floor(config.arm_memory0_size_floor());
        // #311: i64 call results are register PAIRS — tag them.
        selector.set_result_types(config.func_ret_i64.clone(), config.type_ret_i64.clone());
        // #1210: per-function result COUNT (0 = void) — `func_ret_i64` alone
        // cannot tell a void callee from an i32-returning one.
        selector.set_func_result_counts(config.func_result_counts.clone());
        selector.set_type_result_counts(config.type_result_counts.clone());
        // #359: declared param widths of THIS function, so the AAPCS stack-arg
        // path can refuse 64-bit params (Ok-or-Err). Empty ⇒ assume i32.
        selector.set_params_i64(config.current_func_params_i64.clone());
        // GI-FPU-002 (#619/#369): declared f32-param mask — home hard-float f32
        // args in S0..S15 (AAPCS-VFP) instead of the R0..R3 integer path.
        selector.set_params_f32(config.current_func_params_f32.clone());
        // GI-FPU-002 phase 2 (#369): declared f64-param mask — hard-float
        // targets decline f64-param functions loudly (no D-register homing yet).
        selector.set_params_f64(config.current_func_params_f64.clone());
        // GI-FPU-002 phase 2 (#719/#369): THIS function's f32/f64 return flag, so
        // the epilogue loudly declines a float result reaching it in a core
        // register (never a silent integer R0 return where a caller reads S0/D0).
        selector.set_ret_float(config.current_func_ret_f32, config.current_func_ret_f64);
        // GI-FPU-002 phase 3 (#369): per-callee float-signature tables. `Call`
        // marshals the AAPCS-VFP boundary from these (float args into S0../D0..,
        // float results out of S0/D0); `CallIndirect` still declines a
        // float-returning static type loudly.
        selector.set_float_call_signatures(
            config.func_ret_f32.clone(),
            config.func_ret_f64.clone(),
            config.type_ret_f32.clone(),
            config.type_ret_f64.clone(),
            config.func_params_f32.clone(),
            config.func_params_f64.clone(),
        );
        // #509: blocktype-arity side-table of THIS function, so value-carrying
        // br/br_if/br_table land the carried value in the target block's
        // designated result register instead of dropping it. Empty ⇒ legacy
        // void-block lowering.
        selector.set_block_arity(config.current_func_block_arity.clone());
        // #1214: THIS function's declared-i64-local side-table — see
        // `compute_local_layout`'s use of it. Empty ⇒ exactly the prior
        // dataflow-only width inference.
        selector.set_declared_i64_locals(config.current_func_declared_i64_locals.clone());
        // #1594: THIS function's declared-float-local side-table — the entry
        // zero-init of a read-before-write float local's VFP home. Empty ⇒
        // no float zero-init (the pre-#1594 behaviour).
        selector.set_declared_float_locals(config.current_func_declared_float_locals.clone());
        // #1145: memory-k offsets inside memory 0's NPA window stay raw.
        selector.set_npa_raw_consts(npa_raw_consts.clone());
        // RQ-91-NPAMODEL: constant statics below the stack-pointer window.
        selector.set_npa_reloc_consts(npa_reloc_consts.clone());
        // Stack-pointer promotion is meaningful only under the native-pointer ABI;
        // gating here keeps every non-native compile (all frozen fixtures) on the
        // legacy R9 globals-table path, bit-identical.
        if config.native_pointer_abi
            && let Some((sp_idx, sp_init)) = config.stack_pointer_global
        {
            selector.set_native_pointer_stack(sp_idx, sp_init);
        }
        // #643: per-global slot widths — i64/f64 globals occupy 8-byte slots
        // (register-pair store/load) and shift every later global's offset.
        // Empty for i32-only modules ⇒ the legacy `idx * 4` layout, unchanged.
        selector.set_global_widths(config.global_widths.clone());
        selector.set_spill_on_exhaustion(spill_on_exhaustion);
        selector.set_param_backing_on_exhaustion(param_backing_on_exhaustion);
        // #881 (VCR-RA-004): VFP register-file spilling, set ONLY on the retry
        // after an attempt failed with a GI-FPU-002 exhaustion Err — functions
        // that compile without it keep byte-identical output by construction.
        selector.set_vfp_spill_on_exhaustion(vfp_spill_on_exhaustion);
        // #1069: LAST-resort residence lever — set ONLY by the final VFP
        // retry below, after the plain #881 rung also exhausted, so every
        // function that compiles through base path or plain rung is produced
        // by exactly yesterday's path (byte-identity is structural).
        selector.set_vfp_frame_home_locals(vfp_frame_home_locals);
        // RQ-67-VFPREACH (#1267): the AAPCS callee-saved VFP half.
        selector.set_vfp_wide_file(vfp_wide_file);
        // #587 pool-grow rung: a larger i64 spill-slot pool, set ONLY on the
        // retry after an attempt failed with the slot-pool-exhausted Err —
        // functions that compile with the default pool keep their frame
        // byte-identical by construction.
        if let Some(slots) = i64_spill_slots {
            selector.set_i64_spill_slots(slots);
        }
        // VCR-RA local promotion (#390, #242): keep eligible non-param i32 locals
        // in callee-saved registers instead of frame slots — the structural lever
        // toward native parity. DEFAULT-ON as of v0.14.0: gale's G474RE DWT gate
        // cleared it as a net win (gust_mix dissolved 58→50 cyc/call −14%, all 5
        // stack spill/reloads eliminated, correctness bit-identical over [0,2047],
        // 2.00×→1.72× vs LLVM). Escape hatch: `SYNTH_NO_LOCAL_PROMOTE=1` restores
        // the frame-slot path. Leaf-only / i32-only / ARM-only (see
        // compute_local_promotion); the leaf-only lift + i64 locals are follow-ons.
        // #474: `local_promote` is now a per-attempt parameter so the retry ladder
        // can drop promotion as an exhaustion-recovery rung (promotion pins r4-r8,
        // which on a dense function leaves the spill allocator with nothing to
        // free → the frame-slot path is the escape that restores compilability).
        // RQ-91-M0I32 (#1301): on ARMv6-M promotion is off (it pins R4-R8, and
        // R7/R8 are not allocatable there), and R7/R8 are excluded from the
        // temp and pair allocators: R7 is the v6-M lowering's scratch
        // (`armv6m_lower`), and R8 has no 16-bit load, store or push.
        let armv6m = config.target.isa == IsaVariant::Thumb;
        selector.set_local_promote(local_promote && !armv6m);
        if armv6m {
            selector.set_excluded_alloc_regs(crate::armv6m_lower::EXCLUDED_ALLOC);
        }
        // #494 phase 2b: certificate-discharged div/rem trap-guard elision
        // marks (empty in every compile without SYNTH_FACT_SPEC + facts).
        selector
            .set_fact_div_guard_elisions(fact_div_zero_elide.to_vec(), fact_div_ovf_elide.to_vec());
        // #494 bounds-elision + VCR-MEM-004 (#901): per-site memory
        // bounds-guard marks, unioned above. Empty in every compile without
        // SYNTH_FACT_SPEC + facts or --proven-safe.
        selector.set_fact_mem_bounds_elisions(mem_bounds_elide.clone());
        let selected = selector.select_with_stack(wasm_ops, num_params);
        if selected.is_ok() {
            // #1321: only a SUCCESSFUL attempt's layout describes the stream we
            // return; a failed rung's frame is discarded with it.
            *selected_spill_areas.borrow_mut() = selector.frame_spill_areas().cloned();
            *selected_vfp_frame_homes.borrow_mut() = selector.vfp_frame_home_halves().cloned();
        }
        selected
    };
    let select_direct = || -> Result<Vec<ArmInstruction>, String> {
        const SINGLE_EXHAUSTION: &str = "all allocatable registers are live on the stack";
        const PAIR_EXHAUSTION: &str = "no consecutive pair of free registers for i64";
        const SLOT_EXHAUSTION: &str = "i64 spill-slot pool exhausted";
        // The full exhaustion-recovery ladder, parameterized on whether local
        // promotion is enabled. Each rung is reached only when the previous one
        // returned a recoverable register-exhaustion Err, so a function that
        // compiles on the first attempt is untouched by the later rungs. Returns
        // the result AND which rung produced it (for the #242 measurement below).
        let recovery_ladder =
            |promote: bool,
             i64_spill_slots: Option<usize>,
             vfp_spill: bool,
             vfp_frame: bool,
             vfp_wide: bool|
             -> (Result<Vec<ArmInstruction>, synth_core::Error>, &'static str) {
                let mut attempt = select_direct_attempt(
                    false,
                    false,
                    promote,
                    i64_spill_slots,
                    vfp_spill,
                    vfp_frame,
                    vfp_wide,
                );
                let mut rung = "base";
                // VCR-RA-001 step 3b-lite (#242): the i32 register-exhaustion
                // hard-fail is recoverable — retry with spill-on-exhaustion, which
                // reserves the spill area and spills the deepest stack value when
                // the pool is full.
                if let Err(e) = &attempt
                    && e.to_string().contains(SINGLE_EXHAUSTION)
                {
                    attempt = select_direct_attempt(
                        true,
                        false,
                        promote,
                        i64_spill_slots,
                        vfp_spill,
                        vfp_frame,
                        vfp_wide,
                    );
                    rung = "spill";
                }
                // VCR-RA-001 acceptance increment (#242): the i64 consecutive-PAIR
                // exhaustion is recoverable too — not by stack spilling (the pair
                // allocator already spills stack values, #171) but by frame-backing
                // the params (#204) so they stop pinning R0-R3, with spill kept on.
                if let Err(e) = &attempt
                    && e.to_string().contains(PAIR_EXHAUSTION)
                {
                    attempt = select_direct_attempt(
                        true,
                        true,
                        promote,
                        i64_spill_slots,
                        vfp_spill,
                        vfp_frame,
                        vfp_wide,
                    );
                    rung = "param-backing";
                }
                (attempt, rung)
            };
        // #474: local promotion (default-on since v0.14.0) is an OPTIMIZATION — it
        // must never be the reason a function fails to compile. Run the full ladder
        // with promotion first (so every function that compiles today is
        // bit-identical), and if it still ends in register exhaustion, fall back to
        // the promotion-off ladder (the v0.12.0 frame-slot lowering — exactly what
        // the `SYNTH_NO_LOCAL_PROMOTE=1` workaround does, now automatic). Promotion
        // pins r4-r8 for the locals; on a dense function that leaves the allocator
        // with nothing to free, so dropping it restores compilability. The fallback
        // is reached ONLY by functions that exhaust WITH promotion, so promotion-on
        // output is untouched by construction (frozen byte gate stays green).
        let promote = std::env::var("SYNTH_NO_LOCAL_PROMOTE").is_err();
        // RQ-69-FALCON (#1318): per-rung reporting, because the summary line
        // below CANNOT distinguish the two failures it is asked about. `rung`
        // is only assigned when an attempt SUCCEEDS, so a function that climbs
        // the whole ladder and exhausts every rung prints `rung=base
        // result=exhausted` — identical to one that never climbed at all. Worse,
        // the Err the caller finally reports is stage 2's, so a stage-3
        // (wide-file) failure is invisible even in the user-facing message:
        // #1318's `step` reports the #1069 slot-pool message while the wide-file
        // rung it also failed says nothing. Measured on the reporter's module
        // before this was written; reading the source was the only way to tell
        // which of the two had happened.
        //
        // Logging only, behind the same env var, so emitted bytes are unchanged
        // and the frozen byte gate is unaffected.
        let stats = std::env::var("SYNTH_RECOVERY_STATS").is_ok();
        // Every rung's Err, in attempt order (#1318). The ladder keeps the
        // EARLIER attempt's Err whenever a later rung also fails — stage 3
        // falls back to stage 2's `fh`, each pool-grow falls back to its
        // ungrown attempt — so the reporter of #1318 was told "spill-slot pool
        // exhausted" while the wall three of the four rungs actually hit was
        // the VSTR/VLDR [sp,#imm] window. Reporting the LAST rung's Err is no
        // better: the last rung attempted is the wide-file one, whose Err is
        // the pool message again. So report what was actually tried, deduped.
        // Control flow is untouched — every rung still runs exactly when it
        // ran before, and the substrings other code matches on are all still
        // present in the joined message.
        let tried: std::cell::RefCell<Vec<(String, String)>> = std::cell::RefCell::new(Vec::new());
        let note = |name: &str, r: &Result<Vec<ArmInstruction>, synth_core::Error>| {
            if let Err(e) = r {
                let m = e.to_string();
                let first = m.lines().next().unwrap_or("").to_string();
                tried.borrow_mut().push((name.to_string(), first));
            }
            if stats {
                match r {
                    Ok(_) => eprintln!("[recovery-stats]   tried rung={name} -> ok"),
                    Err(e) => {
                        let m = e.to_string();
                        let first = m
                            .lines()
                            .next()
                            .unwrap_or("")
                            .chars()
                            .take(140)
                            .collect::<String>();
                        eprintln!("[recovery-stats]   tried rung={name} -> exhausted: {first}");
                    }
                }
            }
        };
        // The full pre-#587 recovery sequence (promotion-on ladder, then the
        // #474 promotion-off fallback), parameterized on the pool size so the
        // pool-grow retry below reruns it verbatim.
        let full_sequence = |slots: Option<usize>,
                             vfp_spill: bool,
                             vfp_frame: bool,
                             vfp_wide: bool|
         -> (
            Result<Vec<ArmInstruction>, synth_core::Error>,
            &'static str,
            bool,
        ) {
            let (mut attempt, mut rung) =
                recovery_ladder(promote, slots, vfp_spill, vfp_frame, vfp_wide);
            let mut promotion_dropped = false;
            if promote
                && attempt
                    .as_ref()
                    .err()
                    .is_some_and(|e| e.to_string().contains("register exhaustion"))
            {
                let (rescued, off_rung) =
                    recovery_ladder(false, slots, vfp_spill, vfp_frame, vfp_wide);
                if rescued.is_ok() {
                    attempt = rescued;
                    rung = off_rung;
                    promotion_dropped = true;
                }
            }
            (attempt, rung, promotion_dropped)
        };
        let (mut attempt, mut rung, mut promotion_dropped) =
            full_sequence(None, false, false, false);
        // #587 pool-grow retry (the falcon func_60/func_73 remainder): the fixed
        // 8-slot i64 spill pool can exhaust while spilling is otherwise working —
        // an i64-dense function simply has more values simultaneously live than
        // the pool holds. Rerun the ENTIRE sequence (every rung, both promotion
        // modes) with the pool sized from a conservative operand-stack-depth
        // bound: the number of simultaneously spilled values can never exceed
        // the operand-stack depth, plus a few transient slots (the arg-move
        // cycle resolver and call-result parking each borrow one). The selector
        // clamps the request to its 12-bit-friendly cap; a function that still
        // exhausts stays an honest loud skip. Deliberately LAST — after the #474
        // promotion-off fallback — so any function that compiled yesterday
        // (through any rung or fallback) is produced by exactly yesterday's
        // path, byte-identical; the grown pool only ever fires for functions
        // whose every existing escape ended in the slot-pool Err.
        if attempt
            .as_ref()
            .err()
            .is_some_and(|e| e.to_string().contains(SLOT_EXHAUSTION))
        {
            let depth = synth_core::wasm_stack_check::max_depth_bound(wasm_ops) as usize;
            let (grown, _, grown_dropped) =
                full_sequence(Some(depth.saturating_add(4)), false, false, false);
            note("pool-grow", &grown);
            if grown.is_ok() {
                attempt = grown;
                rung = "pool-grow";
                promotion_dropped = grown_dropped;
            }
        }
        // #881 (VCR-RA-004): the GI-FPU-002 VFP register-file exhaustion is
        // recoverable too — retry the ENTIRE sequence with VFP spilling
        // enabled (the pre-op pressure guard spills the deepest segment-local
        // f32/f64 stack value into the shared spill area and reloads spilled
        // operands before their consumers). Deliberately LAST, after every
        // integer rung, so any function that compiled yesterday is produced
        // by exactly yesterday's path; the VFP rung only ever fires for
        // functions whose every existing escape ended in a GI-FPU-002
        // exhaustion Err (previously an unconditional loud skip). A VFP-
        // spilling function can in turn exhaust the shared slot pool — the
        // #587 pool-grow retry composes inside the rung.
        const VFP_S_EXHAUSTION: &str = "VFP register file exhausted";
        const VFP_D_EXHAUSTION: &str = "VFP D-register file exhausted";
        if attempt.as_ref().err().is_some_and(|e| {
            let msg = e.to_string();
            msg.contains(VFP_S_EXHAUSTION) || msg.contains(VFP_D_EXHAUSTION)
        }) {
            // Stage 1 — the plain #881 rung, exactly yesterday's path
            // (sequence, pool sizing and all): any function it rescues is
            // byte-identical to what it shipped yesterday, by construction.
            let (vfp, vfp_rung, vfp_dropped) = full_sequence(None, true, false, false);
            note("vfp-spill", &vfp);
            let (vfp, vfp_rung, vfp_dropped) = if vfp.as_ref().err().is_some_and(|e| {
                let msg = e.to_string();
                msg.contains(SLOT_EXHAUSTION) || msg.contains("spilling the VFP register file")
            }) {
                let depth = synth_core::wasm_stack_check::max_depth_bound(wasm_ops) as usize;
                let (grown, grown_rung, grown_dropped) =
                    full_sequence(Some(depth.saturating_add(4)), true, false, false);
                note("vfp-spill+pool-grow", &grown);
                if grown.is_ok() {
                    (grown, grown_rung, grown_dropped)
                } else {
                    (vfp, vfp_rung, vfp_dropped)
                }
            } else {
                (vfp, vfp_rung, vfp_dropped)
            };
            if vfp.is_ok() {
                attempt = vfp;
                rung = match vfp_rung {
                    "base" => "vfp-spill",
                    _ => "vfp-spill+int",
                };
                promotion_dropped = vfp_dropped;
            } else {
                // Stage 2 (#1069, RQ-60-VFPPRESSURE increment 2) — LAST
                // resort: the plain rung ALSO failed, i.e. the pressure is
                // not (only) operand-stack values but PINNED LOCAL HOMES,
                // which the #881 victim search rightly never touches (a home
                // lives for the function's extent). Rerun the entire
                // sequence with frame-homed overflow locals: a fresh
                // f32/f64 local whose home grant would pin above the S7/D3
                // cap lives in the frame from its first def. Reached ONLY by
                // functions that failed every prior escape, so nothing that
                // compiles today moves a byte.
                let (fh, fh_rung, fh_dropped) = full_sequence(None, true, true, false);
                note("vfp-frame-locals", &fh);
                let (fh, fh_rung, fh_dropped) = if fh.as_ref().err().is_some_and(|e| {
                    let msg = e.to_string();
                    // The frame-homed-local slot demand (a PERMANENT slot per
                    // frame-resident float local) is a third way the shared
                    // pool exhausts — its trigger substring is the selector's
                    // own pub const, not a second copy that could drift (the
                    // #881 substring-is-control-flow lesson, pinned red-first
                    // by the live24 fixture test).
                    msg.contains(SLOT_EXHAUSTION)
                        || msg.contains("spilling the VFP register file")
                        || msg.contains(
                            synth_synthesis::instruction_selector::VFP_FRAME_HOME_SLOT_EXHAUSTION,
                        )
                }) {
                    let depth = synth_core::wasm_stack_check::max_depth_bound(wasm_ops) as usize;
                    // Frame-homed locals hold their slots for the function's
                    // extent, OUTSIDE the operand-stack depth bound — size
                    // the grown pool for both. Distinct `local.set`/
                    // `local.tee` targets over-approximate the frame-homed
                    // local count; the selector clamps the request to its
                    // cap, and a function that still exhausts stays an
                    // honest loud skip.
                    let local_targets: std::collections::HashSet<u32> = wasm_ops
                        .iter()
                        .filter_map(|op| match op {
                            synth_synthesis::WasmOp::LocalSet(i)
                            | synth_synthesis::WasmOp::LocalTee(i) => Some(*i),
                            _ => None,
                        })
                        .collect();
                    let (grown, grown_rung, grown_dropped) = full_sequence(
                        Some(depth.saturating_add(local_targets.len()).saturating_add(4)),
                        true,
                        true,
                        false,
                    );
                    note(
                        &format!(
                            "vfp-frame-locals+pool-grow({})",
                            depth.saturating_add(local_targets.len()).saturating_add(4)
                        ),
                        &grown,
                    );
                    if grown.is_ok() {
                        (grown, grown_rung, grown_dropped)
                    } else {
                        (fh, fh_rung, fh_dropped)
                    }
                } else {
                    (fh, fh_rung, fh_dropped)
                };
                if fh.is_ok() {
                    attempt = fh;
                    rung = match fh_rung {
                        "base" => "vfp-frame-locals",
                        _ => "vfp-frame-locals+int",
                    };
                    promotion_dropped = fh_dropped;
                } else {
                    // Stage 3 (#1267, RQ-67-VFPREACH) — THE LAST RESORT, and the
                    // reach half of #1204's root shape. Every escape above has
                    // now ended in GI-FPU-002, so this function DECLINES today.
                    //
                    // It declines against HALF the register file: synth
                    // allocates S0-S15/D0-D7 because S16-S31/D8-D15 are AAPCS
                    // CALLEE-saved and, until this release, nothing could save
                    // them — VPUSH/VPOP did not exist in the encoder. Every FPU
                    // target synth supports actually has D0-D15 = S0-S31.
                    //
                    // Reached ONLY here, so a function that compiles today is
                    // produced by exactly today's path and cannot move a byte —
                    // the #881 rung discipline, measured over the corpus rather
                    // than asserted. The selector emits the VPUSH/VPOP pair and
                    // REFUSES functions with stack-passed params (#1273), so a
                    // failure here stays the honest loud decline it already was.
                    let (wide, wide_rung, wide_dropped) = full_sequence(None, true, true, true);
                    note("vfp-wide-file", &wide);
                    // #1439: stage 3's pool-grow retry, mirroring stage 2's.
                    // The wide file relieves the register-file wall stage 2's
                    // grown pool dies on, and runs out of SLOTS with the default
                    // pool while frame-homing — so the two only rescue together.
                    // Added only after the wide file's S16..S31 aliasing
                    // miscompile was fixed and the rung given an execution
                    // differential (vfp_local_pressure_1069_differential.py).
                    let (wide, wide_rung, wide_dropped) = if wide.as_ref().err().is_some_and(|e| {
                        let msg = e.to_string();
                        msg.contains(SLOT_EXHAUSTION)
                            || msg.contains("spilling the VFP register file")
                            || msg.contains(
                                synth_synthesis::instruction_selector::VFP_FRAME_HOME_SLOT_EXHAUSTION,
                            )
                    }) {
                        let depth = synth_core::wasm_stack_check::max_depth_bound(wasm_ops) as usize;
                        let local_targets: std::collections::HashSet<u32> = wasm_ops
                            .iter()
                            .filter_map(|op| match op {
                                synth_synthesis::WasmOp::LocalSet(i)
                                | synth_synthesis::WasmOp::LocalTee(i) => Some(*i),
                                _ => None,
                            })
                            .collect();
                        let slots = depth.saturating_add(local_targets.len()).saturating_add(4);
                        let (grown, grown_rung, grown_dropped) =
                            full_sequence(Some(slots), true, true, true);
                        note(&format!("vfp-wide-file+pool-grow({slots})"), &grown);
                        if grown.is_ok() {
                            (grown, grown_rung, grown_dropped)
                        } else {
                            (wide, wide_rung, wide_dropped)
                        }
                    } else {
                        (wide, wide_rung, wide_dropped)
                    };
                    if wide.is_ok() {
                        attempt = wide;
                        rung = match wide_rung {
                            "base" => "vfp-wide-file",
                            _ => "vfp-wide-file+int",
                        };
                        promotion_dropped = wide_dropped;
                    } else {
                        attempt = fh;
                        promotion_dropped = fh_dropped;
                    }
                }
            }
        }
        // RQ-91-M0I32 (#1301, cold review 15 F1): on ARMv6-M only the `base`
        // rung ships. Code selected on the exhaustion-recovery rungs (spill,
        // pool-grow, ...) returned wrong values on 100 of 39,627 accepted fuzz
        // functions there: a reload landing in a just-popped operand's register
        // (the #973 class) and a spill stored on one if-arm but reloaded after
        // the join. The R0-R6 pool sends v6-M functions onto those rungs about
        // twice as often as v7-M, so until they carry a pressure oracle the
        // function is declined, loudly, instead. Measured: 0 mismatches on the
        // same fuzz seeds, acceptance on pressure-heavy code 91 % -> 79 %.
        if config.target.isa == IsaVariant::Thumb && attempt.is_ok() && rung != "base" {
            attempt = Err(synth_core::Error::synthesis(format!(
                "ARMv6-M (RQ-91-M0I32, #1301): this function is selectable only on the \
                 `{rung}` register-pressure recovery rung, which is not used on ARMv6-M \
                 (it miscompiled under the R0-R6 pool); refused rather than emitted"
            )));
        }
        // VCR-RA measurement (#242): log which recovery rung produced the result,
        // so the per-rung distribution across a corpus can be measured — the size
        // of the failure surface a verified allocator must subsume (see
        // scripts/repro/register_exhaustion_recovery_ladder.md). Logging only:
        // emitted bytes are unchanged, so the frozen byte gate is unaffected.
        if stats {
            // `rung` holds the last SUCCESSFUL rung; on total exhaustion it is
            // still "base", which said nothing about how far the ladder climbed
            // (#1318). Report it as `none` and let the per-rung lines above
            // carry the detail.
            let rung = if attempt.is_ok() { rung } else { "none" };
            eprintln!(
                "[recovery-stats] rung={rung}{} result={}",
                if promotion_dropped {
                    " promotion-off"
                } else {
                    ""
                },
                if attempt.is_ok() { "ok" } else { "exhausted" },
            );
        }
        attempt.map_err(|e| {
            // The kept Err first (so every substring any caller or test matches
            // on is exactly where it was), then the rungs that were tried and
            // what each one hit. Deduped by message: three rungs reporting one
            // wall should say so once, and name the three (#1318).
            let base = format!("instruction selection failed: {}", e);
            let rungs = tried.borrow();
            if rungs.len() < 2 {
                return base;
            }
            let mut by_msg: Vec<(String, Vec<String>)> = Vec::new();
            for (rung, msg) in rungs.iter() {
                match by_msg.iter_mut().find(|(m, _)| m == msg) {
                    Some((_, names)) => names.push(rung.clone()),
                    None => by_msg.push((msg.clone(), vec![rung.clone()])),
                }
            }
            let detail = by_msg
                .iter()
                .map(|(msg, names)| format!("{} -> {}", names.join(" + "), msg))
                .collect::<Vec<_>>()
                .join(" | ");
            format!("{base} [every recovery rung failed: {detail}]")
        })
    };

    // Instruction selection: optimized or direct.
    //
    // #197: `--relocatable` (host-link ET_REL) forces the direct selector. The
    // optimized path materializes an absolute linmem base (0x20000100) and does
    // not preserve caller-saved registers across calls — both wrong for a
    // host-linked object, where the linmem base arrives via `fp` at runtime and
    // callees follow AAPCS. `select_with_stack` (now i64-spill capable after
    // #171) handles fp-relative memory + caller-saved preservation correctly.
    //
    // #507: `br_table` is DROPPED during the optimized path's wasm→IR lowering
    // (`optimize_full`), so `ir_to_arm` never sees the dispatch — it emits the
    // arm bodies in fall-through sequence with no `cmp`/branch on the selector, a
    // SILENT miscompile (every input hits the last arm). The selector value isn't
    // even loaded. Because the drop happens before `ir_to_arm`, there's no `Err`
    // to fall back on; detect it on the raw wasm op stream here and force the
    // direct selector (`select_with_stack` lowers `br_table` correctly as a
    // cmp-chain — confirmed on the `--relocatable` path). Same honest-degradation
    // contract as the issue-#120 f32 decline: the function still compiles
    // correctly, just without IR-level optimization. Frozen-safe: the frozen
    // fixtures compile `--relocatable` (already direct), and no optimized-path
    // fixture (control_step, flight_algo) contains `br_table`.
    let has_br_table = wasm_ops
        .iter()
        .any(|op| matches!(op, WasmOp::BrTable { .. }));
    // #509: the optimized path also drops the value carried by a `br`/`br_if`
    // to a result-typed block (the taken edge returns the wrong arm's value —
    // same silent-miscompile class as the #507 br_table drop). Route the shape
    // to the direct selector, whose designated-result-register lowering (#509)
    // lands the carried value at the join. Never fires for void-block control
    // flow (all frozen/optimized fixtures), so those stay byte-identical.
    let has_value_carry = has_value_carrying_branch(wasm_ops, &config.current_func_block_arity);
    // #503-i64/#518: route any signature with a 64-bit (i64/f64) param to the
    // direct selector. The optimized path's param homing is width-naive — its
    // #518 decline covers only functions that READ an i64 param (an `I64Load`
    // from a param index), so a function that reads an i32 param whose AAPCS
    // home a preceding wide param SHIFTED (e.g. p1 of `(i64 i32)` lives in R2,
    // not R1; p3 of `(i64 i32 i32 i32)` lives on the stack, not in R3) was
    // silently miscompiled rather than falling back. The direct selector's
    // `aapcs_param_layout` homing handles every such shape (i64-param READS
    // already fell back to it via the ir_to_arm Err, so those functions emit
    // the same bytes as before). `num_params` counts read-first locals, so a
    // function that never touches any param keeps the optimized path.
    let has_wide_param = config
        .current_func_params_i64
        .iter()
        .take(num_params as usize)
        .any(|&w| w);
    // #782(b): a HARD-float (FPU) target passes f32 args in VFP S-registers
    // and returns floats in S0/D0 (AAPCS-VFP) — but the optimized path's
    // param/return homing is float-naive (integer R0..R3 args, R0 return). A
    // function whose ops ALL lower on the optimized path but whose SIGNATURE
    // carries a float — e.g. the pure value-pick
    // `(param f32 f32 i32) (result f32) select`, no float OP to trip the
    // issue-#120 ir_to_arm fallback — was silently compiled with the integer
    // ABI: callers marshal S0/S1, the body reads R0/R1. Route every
    // float-signature function to the direct selector (AAPCS-VFP homing, or
    // an honest decline). Soft-float targets (no FPU) keep the optimized
    // path: the integer treatment IS the ABI there — byte-identical. (f64
    // params already route direct via `has_wide_param`; this adds f32 params
    // and f32/f64 returns.)
    let has_float_sig = config.target.fpu.is_some()
        && (config.current_func_ret_f32
            || config.current_func_ret_f64
            || config
                .current_func_params_f32
                .iter()
                .take(num_params as usize)
                .any(|&f| f)
            || config
                .current_func_params_f64
                .iter()
                .take(num_params as usize)
                .any(|&f| f));
    // #494 phase 2b: div/rem guard-elision marks are consumed by the DIRECT
    // selector only — the optimized path's IR passes (const-fold/CSE/DCE)
    // renumber instructions, so an op-index-keyed mark cannot soundly survive
    // them. Route marked functions direct (the #507/#509 honest-degradation
    // pattern). Never fires without SYNTH_FACT_SPEC + facts + a discharged
    // obligation, so every existing compile keeps its path byte-identical.
    let has_fact_div_elide = !fact_div_zero_elide.is_empty()
        || !fact_div_ovf_elide.is_empty()
        // #494 bounds-elision + VCR-MEM-004 (#901): memory bounds-guard marks
        // are direct-selector keyed for the same reason (IR passes renumber
        // instructions). This is ALSO why the optimized path's
        // `push_software_bounds_guard` sites never need mark plumbing: a
        // marked function is routed away from that path entirely.
        || !mem_bounds_elide.is_empty();
    // #643: the optimized path's global lowering is width-naive — `GlobalGet`/
    // `GlobalSet` are single-word `[R9, idx*4]` accesses, which (a) silently
    // dropped the high word of every i64 global and (b) mis-address every
    // global whose offset an earlier wide (i64/f64) slot shifted. When the
    // module has any wide global, route every global-touching function to the
    // direct selector, whose type-aware summed layout pairs the access (or
    // declines loudly). Modules with only 4-byte globals — every existing
    // fixture — keep the optimized path byte-identical.
    let has_wide_global_module = config.global_widths.iter().any(|&w| w > 4);
    let has_global_access = has_wide_global_module
        && wasm_ops
            .iter()
            .any(|op| matches!(op, WasmOp::GlobalGet(_) | WasmOp::GlobalSet(_)));
    // #1713 / #1241: the optimized path has no model of a 64-bit NON-PARAM
    // local. Its `Store` moves ONE register into the local's home (an i64
    // occupies two slot-stack entries, so `local.set` stored the HIGH half and
    // left the low half on the stack), and its `I64Load` of a non-param local
    // hands out a fresh register pair that was never written. The executed
    // result was the high half in both words, or an unrelated pair (#1241's
    // three corpus shapes). Route every function that touches a 64-bit
    // non-param local to the direct selector, whose operand stack carries an
    // i64 as one entry and whose frame/promotion homes are width-aware. The
    // width set is the SAME declaration-seeded one the direct selector
    // consults (`function_i64_locals`), so the two paths cannot disagree
    // about which locals are 64-bit.
    let has_i64_local = {
        // Declarations are indexed from the DECLARED param count (the
        // access-pattern `num_params` can be smaller when trailing params are
        // never read).
        let wide = function_i64_locals(
            wasm_ops,
            config.current_func_param_count.unwrap_or(num_params),
            &config.current_func_params_i64,
            &config.current_func_declared_i64_locals,
            &config.func_ret_i64,
            &config.type_ret_i64,
            &config.func_arg_counts,
            &config.type_arg_counts,
        );
        wasm_ops.iter().any(|op| {
            matches!(op, WasmOp::LocalGet(i) | WasmOp::LocalSet(i) | WasmOp::LocalTee(i)
                if *i >= num_params && wide.contains(i))
        })
    };
    // VCR-VER-001 (#242): `post_exhaust` scopes the post-exhaustion cleanup
    // extensions to functions whose bytes the #580 spill-on-exhaustion
    // machinery actually shaped (bridge-reported). Everything else — the
    // direct path, non-exhausted optimized functions — stays byte-identical
    // flag-on (the `vcr_ver_001_gate_242` lock's contract).
    // #1206: set when `ir_to_arm` produced this stream, i.e. when its numeric
    // branch displacements were resolved by summing `estimate_arm_byte_size`.
    // `validate_estimated_branch_landings` checks exactly those branches.
    let estimator_resolved = std::cell::Cell::new(false);
    let (arm_instrs, post_exhaust) = if config.no_optimize
        || config.relocatable
        || has_br_table
        || has_value_carry
        || has_wide_param
        || has_float_sig
        || has_global_access
        || has_fact_div_elide
        // #457: route read-before-write non-param locals to the direct
        // selector, whose prologue zero-init lands the wasm-mandated 0.
        || has_rbw_local
        || has_i64_local
    {
        if std::env::var("SYNTH_PATH_DEBUG").is_ok() {
            // RQ-65-PARITY (#197): name WHICH pre-gate predicate diverted the
            // function and which function it was, so the selector-parity
            // oracle can record every "only one path accepted this" case with
            // its reason instead of a bare count. The leading text is kept
            // verbatim — the #377/#1021 harnesses match on it.
            let reasons: Vec<&str> = [
                (config.no_optimize, "no-optimize"),
                (config.relocatable, "relocatable"),
                (has_br_table, "br-table"),
                (has_value_carry, "value-carry"),
                (has_wide_param, "wide-param"),
                (has_float_sig, "float-sig"),
                (has_global_access, "wide-global-access"),
                (has_fact_div_elide, "fact-elide"),
                (has_rbw_local, "rbw-local"),
                (has_i64_local, "i64-local"),
            ]
            .iter()
            .filter(|(on, _)| *on)
            .map(|(_, name)| *name)
            .collect();
            eprintln!(
                "[path-debug] direct (pre-gate) func={} reasons={}",
                config
                    .current_func_index
                    .map_or("?".to_string(), |i| i.to_string()),
                reasons.join(",")
            );
        }
        (select_direct()?, false)
    } else {
        let opt_config = if config.loom_compat {
            OptimizationConfig::loom_compat()
        } else {
            OptimizationConfig::all()
        };

        let mut bridge = OptimizerBridge::with_config(opt_config);
        // #543 Phase 2: thread the integrator-marked volatile DMA-window ranges
        // (`--volatile-segment <base>:<len>`) to the bridge's address-caching
        // levers — base-CSE (#468) excludes any access inside a marked range
        // from its fold set, and the bridge-level const-CSE declines wholesale
        // while any range is marked. Empty (the default) ⇒ byte-identical.
        bridge.set_volatile_segments(config.volatile_segments.clone());
        // #377: thread `--safety-bounds` to the bridge. Pre-fix the optimized
        // path ignored it — `software`/`mask` were SILENT NO-OPS on the path
        // that lowers the bulk of a flight loop's i32 loads/stores (byte-
        // identical to `none`, while the safety manifest claimed otherwise).
        // `Software` now emits the inline guard per access; `Masking` declines
        // memory-accessing functions to the direct selector; `None`/`Mpu` are
        // byte-identical to before.
        bridge.set_bounds_check(bounds_config);
        // #687: thread the absolute linear-memory base the optimized path
        // materializes. Defaults to 0x2000_0100 (byte-identical);
        // `--stack-layout=low` shifts it up by the reserved stack size so
        // const-address accesses follow the moved linear memory.
        bridge.set_linmem_base(config.linmem_base);
        // `ir_to_arm` now returns `Result` — an `Err` means the optimized path
        // hit an unmapped vreg (issue-#93-class). Treat it identically to an
        // `optimize_full` failure: fall back to the direct selector rather
        // than propagating, so the function still compiles correctly.
        match bridge
            .optimize_full(wasm_ops)
            .and_then(|(opt_ir, _cfg, _stats)| bridge.ir_to_arm(&opt_ir, num_params as usize))
        {
            Ok(arm_ops) => {
                estimator_resolved.set(true);
                if std::env::var("SYNTH_PATH_DEBUG").is_ok() {
                    eprintln!(
                        "[path-debug] optimized (ir_to_arm ok) func={}",
                        config
                            .current_func_index
                            .map_or("?".to_string(), |i| i.to_string())
                    );
                }
                (
                    arm_ops
                        .into_iter()
                        .map(|op| ArmInstruction {
                            op,
                            source_line: None,
                        })
                        .collect(),
                    bridge.spill_on_exhaust_fired(),
                )
            }
            // Issue #120: the optimized path declines modules it cannot lower
            // (notably scalar f32/f64 ops — the IR has no float opcodes). Fall
            // back to the direct instruction selector, which handles f32 via
            // VFP/FPU. This is honest degradation: the function still compiles
            // correctly, just without IR-level optimization.
            Err(e) => {
                if std::env::var("SYNTH_PATH_DEBUG").is_ok() {
                    eprintln!(
                        "[path-debug] direct (fallback: {e}) func={}",
                        config
                            .current_func_index
                            .map_or("?".to_string(), |i| i.to_string())
                    );
                }
                (select_direct()?, false)
            }
        }
    };

    // #257/#277: `mul`+`add`→`mla` fusion is intentionally NOT wired here.
    // The transform is correct and ready (`synth_synthesis::liveness::fuse_mul_add`,
    // fully tested), but it is **register-allocation-coupled**: over the current
    // greedy single-pass selector, folding `mul rM,..; add rD,rM,rX` → `mla`
    // extends the live ranges of the mul inputs to the mla point, and the added
    // pressure (extra moves/spills) costs more than the single-cycle MLA saves —
    // gale measured a +2 cyc on-target REGRESSION (flat_flight 255→257, G474RE)
    // even though it removes 2 instructions and the seam stays 0x07FDF307. So the
    // fusion stays unwired until the spill-aware allocator (VCR-RA-001) chooses
    // registers, at which point it becomes net-positive (per #272's plan and the
    // wiring design note). Lesson (#277): a register-pressure-affecting transform
    // needs an on-target/allocator-aware gate, not a byte-count gate, before it
    // can default on.

    // VCR-RA-001 const-CSE / rematerialization-avoidance (#209): moved to run
    // LAST, after the immediate-folds — see the apply_const_cse call below
    // (#242). Earlier it ran here (before range-realloc and the folds), which is
    // what let it grow gale's --relocatable `gust_mix` 90→92 B (#242 burndown,
    // 2026-06-26): retargeting a read defeated a *downstream* immediate-fold that
    // would otherwise have absorbed the constant. Running CSE-last makes those
    // foldable consts already-folded-and-gone, so CSE only ever touches genuinely
    // redundant materializations.

    // VCR-RA-001 RANGE RE-ALLOCATION (#209/#242, wiring step 3a) — the first
    // CONSEQUENTIAL allocator pass: re-colour each maximal straight-line
    // segment over the R0-R8 pool with value ranges as the allocation unit
    // (segment inputs + per-register live-outs pinned to their original
    // registers, reserved R9-R12/SP identity-assigned — each segment is
    // independently sound, no cross-segment liveness assumed). Renames
    // registers only: never adds, removes, or reorders instructions, so
    // labels/branch offsets are unaffected.
    //
    // DEFAULT-ON since v0.11.36: gale cleared the gate on-target (G474RE,
    // #209 2026-06-10) — flag-on output byte-identical to flag-off on
    // flat_flight/controller/control_step, fires on the filter family with
    // zero cycle delta and a small size win, all selfchecks green on silicon.
    // Opt out with `SYNTH_RANGE_REALLOC=0`; per-function stats with
    // `SYNTH_REALLOC_STATS=1`.
    //
    // The companion dead callee-saved-save elimination (gale's "next
    // consequential lever", same issue comment) then shrinks the prologue
    // `push {r4-r8,lr}` / epilogue `pop {r4-r8,pc}` to the callee-saved
    // registers the re-allocated body still touches (leaf-only,
    // SP-untouched, even-count-padded — see shrink_callee_saved_saves):
    // ~12 cycles of pure save/restore overhead removed on small leaves.
    let realloc_on = std::env::var("SYNTH_RANGE_REALLOC").map_or(true, |v| v != "0");
    let (arm_instrs, ran_realloc) = if realloc_on {
        use synth_synthesis::rules::Reg;
        const V7_POOL: [Reg; 9] = synth_synthesis::reg_contract::ALLOCATABLE;
        // RQ-91-M0I32 (#1301): the re-allocator must not move a value INTO
        // R7/R8 on ARMv6-M either (the selector already keeps them out).
        let pool: &[Reg] = if config.target.isa == IsaVariant::Thumb {
            &crate::armv6m_lower::ALLOC_POOL
        } else {
            &V7_POOL
        };
        // VCR-DEC-001 (epic #242, the North Star's first foothold): the
        // SYNTH_GRAPH_ALLOC graph-colouring allocator SPIKE. When enabled it
        // replaces STEP 1 of the re-allocation (the segment-based
        // `reallocate_function`) with a whole-function Chaitin/Briggs colouring
        // (`graph_alloc::reallocate`) built against the SAME acceptance oracle
        // (`validate_segment_rewrite` trace-equality); the later dead-frame /
        // callee-saved-prologue / shrink passes still run on its output, so a
        // value it homes in R4-R8 still gets its callee-saved push (the
        // invariant the unconditional VCR-RA-003 validator guards). It is
        // BOUNDED to whole straight-line functions and DECLINES (returns None)
        // to the shipping `reallocate_function` on any control flow, spill, or
        // unmodeled op — never a hard-fail. Flag-OFF (`SYNTH_GRAPH_ALLOC` unset)
        // never enters this branch, so the shipping bytes are byte-identical
        // (the GOLDEN trick — frozen fixtures unchanged). NO default flip: the
        // spike ships flag-off; the flip is a later, evidence-gated step.
        //
        // VCR-VER-001 (#242): on a function the spill-on-exhaustion machinery
        // shaped, the terminal segment gets relaxed live-out pinning (only
        // R0/R1 are observable past `bx lr` at this pre-prologue position) so
        // the colourer can lower R4-R8-homed tails into caller-saved R0-R3 —
        // shrinking the `push {r4-r8,lr}` the #580 exhaustion shapes pay for.
        // `post_exhaust == false` selects the shipping pass bit for bit.
        let (out, stats) = if synth_synthesis::graph_alloc::enabled() {
            // RQ-60-RACOST increment 2 (#242): the colourer prices every
            // colour choice in REAL-ENCODER bytes. The sizer is the same
            // encoder family the emit loop below constructs — Thumb-2 (with
            // the target's FPU) or A32 — asked per candidate instruction, so
            // there is no hand size table to drift (#936). On the fixed-width
            // A32 ISA every candidate ties and the cost model degenerates to
            // the identity hint (zero churn).
            let sizing_encoder =
                if matches!(config.target.isa, IsaVariant::Thumb2 | IsaVariant::Thumb) {
                    ArmEncoder::new_thumb2_with_fpu(config.target.fpu)
                } else {
                    ArmEncoder::new_arm32()
                };
            let enc = |op: &synth_synthesis::rules::ArmOp| {
                sizing_encoder.encode(op).ok().map(|b| b.len())
            };
            let stats_on = std::env::var("SYNTH_GRAPH_ALLOC_STATS").is_ok();
            match synth_synthesis::graph_alloc::reallocate(&arm_instrs, pool, &enc) {
                // SYNTH_GRAPH_ALLOC_FORCE (test seam, RQ-60-RACOST
                // increment 2): ship every validated candidate WITHOUT the
                // final-byte arbiter — the pre-arbiter behaviour. Used by
                // `vcr_dec_001_join_alloc_execution_differential.py` so the
                // unicorn-vs-wasmtime oracle executes the colourer's
                // proposals on EVERY reachable shape (call, i64-pair,
                // shift-expansion), not only the ones the arbiter lets ship —
                // an arbiter-declined candidate is still a candidate a future
                // change could promote, and the execution teeth must stay
                // ahead of that. Never set in production; the arbiter is the
                // shipping behaviour.
                Some(candidate)
                    if std::env::var("SYNTH_GRAPH_ALLOC_FORCE").is_ok_and(|v| v != "0") =>
                {
                    if stats_on {
                        eprintln!(
                            "[graph-alloc] whole-function colouring APPLIED \
                             (validated; FORCED — arbiter bypassed)"
                        );
                    }
                    (
                        candidate,
                        synth_synthesis::liveness::ReallocStats::default(),
                    )
                }
                Some(candidate) => {
                    // FINAL-BYTE ARBITER (RQ-60-RACOST increment 2). A
                    // colour-time cost model — however faithful its byte sizes
                    // — cannot price DOWNSTREAM PASS INTERACTIONS: measured on
                    // const_cse.wat::spill12, an identity-shaped colouring
                    // that merely PRESERVED the greedy allocator's register
                    // rotation defeated const-CSE's canonicalization and grew
                    // the function 148 -> 244 B (+96), with not one occurrence
                    // priced differently at colour time. So the candidate is
                    // sized through the REAL downstream pipeline
                    // (`finish_allocated_stream` — the exact passes the
                    // shipped stream runs, not a mirror) plus label resolution
                    // and the REAL encoder, against the shipping allocator's
                    // stream sized identically, and it ships only when it is
                    // STRICTLY smaller. A tie or a refusal keeps the shipping
                    // bytes — growth on an applied function is structurally
                    // impossible, which is exactly the wired
                    // vcr_dec_001_graph_alloc_differential no-growth
                    // assertion, promoted from a gate into a construction.
                    let ship = synth_synthesis::liveness::reallocate_function_post_exhaust(
                        &arm_instrs,
                        pool,
                        post_exhaust,
                    );
                    let size_of = |stream: &[synth_synthesis::ArmInstruction]| -> Option<usize> {
                        let finished = match finish_allocated_stream(
                            stream.to_vec(),
                            config,
                            post_exhaust,
                            true,
                            selected_spill_areas.borrow().as_ref(),
                            selected_vfp_frame_homes.borrow().as_ref(),
                        ) {
                            Ok(f) => f,
                            Err(e) => {
                                if stats_on {
                                    // The differential greps for the RA-003
                                    // hard-error string to detect a SHIPPED
                                    // violation; a candidate refused during
                                    // sizing is a decline, not a shipped
                                    // violation, so that marker is rewritten.
                                    let e = e.replace(
                                        "register-allocation validation FAILED",
                                        "register-allocation validation refused the candidate",
                                    );
                                    eprintln!(
                                        "[graph-alloc] arbiter: stream refused by the \
                                         pipeline/validators: {e}"
                                    );
                                }
                                return None;
                            }
                        };
                        let finished = if matches!(
                            config.target.isa,
                            IsaVariant::Thumb2 | IsaVariant::Thumb
                        ) {
                            resolve_label_branches(finished, &sizing_encoder).ok()?
                        } else {
                            finished
                        };
                        let mut total = 0usize;
                        let mut literals = 0usize;
                        for ins in &finished {
                            total += sizing_encoder.encode(&ins.op).ok()?.len();
                            if matches!(ins.op, synth_synthesis::rules::ArmOp::LdrSym { .. }) {
                                literals += 1;
                            }
                        }
                        if literals > 0 {
                            // The emit loop 4-aligns the literal pool and
                            // appends one word per LdrSym (no dedup — each
                            // site carries its own addend).
                            total += (4 - total % 4) % 4 + 4 * literals;
                        }
                        Some(total)
                    };
                    match (size_of(&candidate), size_of(&ship.0)) {
                        (Some(cand), Some(base)) if cand < base => {
                            if stats_on {
                                eprintln!(
                                    "[graph-alloc] whole-function colouring APPLIED \
                                     (validated; arbiter: {cand} B < shipping {base} B)"
                                );
                            }
                            (
                                candidate,
                                synth_synthesis::liveness::ReallocStats::default(),
                            )
                        }
                        (cand, base) => {
                            if stats_on {
                                eprintln!(
                                    "[graph-alloc] arbiter kept shipping bytes \
                                     (candidate {cand:?} B vs shipping {base:?} B) → \
                                     shipping reallocate_function"
                                );
                            }
                            ship
                        }
                    }
                }
                None => {
                    if stats_on {
                        eprintln!("[graph-alloc] DECLINED → shipping reallocate_function");
                    }
                    synth_synthesis::liveness::reallocate_function_post_exhaust(
                        &arm_instrs,
                        pool,
                        post_exhaust,
                    )
                }
            }
        } else {
            synth_synthesis::liveness::reallocate_function_post_exhaust(
                &arm_instrs,
                pool,
                post_exhaust,
            )
        };
        if std::env::var("SYNTH_REALLOC_STATS").is_ok() {
            eprintln!(
                "[range-realloc] {} segments: {} reallocated, {} declined ({} validator-rejected), {} need spill (step 4)",
                stats.segments,
                stats.reallocated,
                stats.declined,
                stats.validator_rejects,
                stats.needs_spill
            );
        }
        // VCR-VER-004 AUDIT (#242) — report-only, opt-in, never gating.
        //
        // The ABI observable-contract validator is a GATE on the flag-off
        // graph-colouring spike. This hook asks the same question of the
        // SHIPPING allocator's rewrite, so the answer is a MEASUREMENT rather
        // than a claim: how much of the shipping path can a value-level,
        // ABI-anchored check actually see today? Report-only DELIBERATELY —
        // making it gate here would risk a false rejection on the default
        // path, and the honest sequence is measure first, flip on evidence.
        // `SYNTH_ABI_CONTRACT_AUDIT=1` prints one verdict per function.
        if std::env::var_os("SYNTH_ABI_CONTRACT_AUDIT").is_some() {
            eprintln!(
                "[abi-contract-audit] {:?}",
                synth_synthesis::abi_contract::validate_abi_contract(&arm_instrs, &out)
            );
        }
        (out, true)
    } else {
        (arm_instrs, false)
    };
    // RQ-60-RACOST increment 2 (#242): every rewrite pass between the chosen
    // allocation and the encoder now lives in `finish_allocated_stream`, so
    // the SYNTH_GRAPH_ALLOC final-byte arbiter can size a candidate through
    // the REAL pipeline. Flag-off this is the exact pre-extraction sequence,
    // called once, in the same place.
    let arm_instrs = finish_allocated_stream(
        arm_instrs,
        config,
        post_exhaust,
        ran_realloc,
        selected_spill_areas.borrow().as_ref(),
        selected_vfp_frame_homes.borrow().as_ref(),
    )?;

    // RQ-91-M0I32 (#1301): ARMv6-M lowers the allocated stream to 16-bit
    // forms (constants, IT diamonds, two-operand data processing) and encodes
    // it with the v6-M encoder mode. No other target reaches either, so their
    // bytes are unchanged by construction.
    let armv6m = config.target.isa == IsaVariant::Thumb;
    let arm_instrs = if armv6m {
        crate::armv6m_lower::lower(arm_instrs, config.current_func_index.unwrap_or(0) as usize)?
    } else {
        arm_instrs
    };

    // Encode to binary — use Thumb-2 for Cortex-M targets
    let use_thumb2 = matches!(config.target.isa, IsaVariant::Thumb2 | IsaVariant::Thumb);

    let encoder = if armv6m {
        ArmEncoder::new_armv6m()
    } else if use_thumb2 {
        ArmEncoder::new_thumb2_with_fpu(config.target.fpu)
    } else {
        ArmEncoder::new_arm32()
    };

    // RQ-72-ISLANDS (#345): the documented opt-out. With islands disabled the
    // pool is emitted exactly where it always was — one block at the end — so
    // the two legs of `litpool_islands_345_differential.py` are a real
    // differential and not two names for the same path. Read HERE, above the
    // fixed point, because the placement decision is now part of it.
    let islands_disabled = std::env::var_os("SYNTH_NO_LITPOOL_ISLANDS").is_some();

    // #202 / RQ-73-ISLANDPASS (#1331): resolve local label branches
    // (Bcc/B/Bhs/Blo) to byte-accurate offsets AND decide literal-island
    // placements, in ONE fixed point. `select_with_stack` emits branches as
    // label placeholders and never resolves them — without this they encode as
    // `bne.n #0` and land mid-instruction whenever a 32-bit Thumb-2 instruction
    // sits between the branch and its target (UsageFault on real hardware).
    // Only meaningful for Thumb-2 (the offset units are halfword/PC+4).
    //
    // `planned_islands` maps an instruction index to the number of pooled words
    // to flush immediately BEFORE it. The emit loop obeys it rather than
    // re-deciding, so the offsets branches were resolved against and the
    // offsets the stream actually gets are the same numbers by construction.
    validate_oob_trap_pad(&arm_instrs)?;
    let (arm_instrs, planned_islands) = if use_thumb2 {
        // PROTOTYPE (#1856): opt-in out-of-line traps, ARMv7-M only (ARMv6-M's
        // 16-bit B<c> reaches +-256 B, so a far trap would need a branch
        // island the lowering does not have). When the pass rewrites the
        // stream, every numeric branch is now a label branch whose estimator
        // landing it already checked, so the #1206 check has nothing left.
        let mut estimator_resolved = estimator_resolved.get();
        let arm_instrs = if !armv6m && std::env::var_os("SYNTH_OUTLINE_TRAPS").is_some() {
            match outline_trap_guards(&arm_instrs, estimator_resolved, &encoder)? {
                Some(rewritten) => {
                    estimator_resolved = false;
                    rewritten
                }
                None => arm_instrs,
            }
        } else {
            arm_instrs
        };
        resolve_and_gate_thumb2_branches(
            arm_instrs,
            estimator_resolved,
            &encoder,
            !islands_disabled,
        )?
    } else {
        // #1639 / #1641: A32 (Cortex-R5, and every ARM build with no
        // `--target`). Before this, the A32 stream went to the encoder with
        // its label branches still placeholders (`bne pc+8`, no relocation)
        // and its numeric branches still in the producers' THUMB units (a
        // `--safety-bounds software` / div-guard `offset: 0` encoded as a
        // branch to itself). Both are translated to A32 word units here and
        // then gated. No literal islands: A32 has no `LdrSym` lowering at all
        // (the encoder refuses it, and the post-loop pool refuses it again).
        let thumb_sizer = ArmEncoder::new_thumb2_with_fpu(config.target.fpu);
        let resolved = resolve_a32_branches(arm_instrs, &encoder, &thumb_sizer)?;
        validate_a32_branch_targets(&resolved, &encoder)?;
        (resolved, std::collections::BTreeMap::new())
    };

    // #778: capture the FINAL Thumb-2 instruction stream (post label-resolution,
    // the exact list the encode loop below consumes) so `compile_function` can
    // derive the sound WCET bound. Cheap clone; frozen-safe (the WCET walk is a
    // pure observation and never touches `code`). Only the Thumb-2 path — the A32
    // (Cortex-R5) cycle model is a follow-up.
    let final_instrs_for_wcet: Option<Vec<synth_synthesis::ArmInstruction>> = if use_thumb2 {
        Some(arm_instrs.clone())
    } else {
        None
    };

    let mut code = Vec::new();
    let mut relocations = Vec::new();

    // #345: literal-pool address loads. Each `LdrSym` was encoded as a placeholder
    // `LDR.W rd,[pc,#0]`; record where its instruction sits and what it loads so
    // we can append a pooled word (carrying the symbol address via R_ARM_ABS32)
    // and patch the PC-relative offset once the pool position is known.
    let mut pending_literals: Vec<PendingLiteral> = Vec::new();
    // RQ-73-ISLANDPASS (#1331): the span guard and its decline are GONE, and
    // their absence is the deliverable. v0.72 computed `branch_spans` in
    // PRE-ISLAND coordinates and refused any placement that separated a branch
    // from its target, because the branch offsets had already been baked. The
    // fixed point above resolves branches against ISLAND-INCLUSIVE positions,
    // so there is no stale coordinate system left to invalidate — a spanning
    // placement is now correct rather than refused.

    // VCR-DBG-001: per-instruction source map for DWARF `.debug_line`. Captured
    // here because `code.len()` immediately before `encode()` is the final
    // machine offset of the instruction within this function's `.text` — nothing
    // after the loop shifts earlier instructions (the literal pool is appended at
    // the end; the LDR patch below is in-place/length-preserving). Purely
    // additive: it does not touch `code`, so `.text` is byte-identical.
    let mut line_map: LineMap = Vec::new();
    // VCR-DEC-003 (#396): object-branch class per emitted instruction, parallel
    // to `line_map`. Cheap, additive, does not touch `code`.
    let mut branch_map: synth_core::backend::BranchMap = Vec::new();
    // RQ-91-M0FLAGS (#1301): the byte range each op emitted, with its flag
    // contract, for the NZCV-liveness verifier after the loop. Additive: it
    // does not touch `code`.
    let mut nzcv_segments: Vec<crate::nzcv::Segment> = Vec::new();
    let mut nzcv_segment_op: Vec<Option<usize>> = Vec::new();
    // #1831 (AAELF32 "Mapping symbols"): every byte range `emit_literal_pool`
    // writes as pooled DATA words. The alignment halfword before a pool stays
    // in the code run, where GNU `as` puts it: a `$d` on the unaligned padding
    // makes llvm-objdump print every pool word one halfword out of phase
    // (measured). The pool starts at the next 4-byte boundary — the rule
    // `emit_literal_pool` pads to, and functions are 4-aligned in `.text`, so
    // the function offset and the section offset agree on it. Recorded HERE,
    // where the pool is written, so the `$d`/`$t` the ELF writers emit come
    // from the same decision that placed the bytes, not from a re-read of
    // them. Additive: it does not touch `code`.
    let mut data_ranges: Vec<std::ops::Range<u32>> = Vec::new();
    // #1856: the final byte offset of every instruction that reaches the
    // line-map push below (after any island before it), for
    // `trap_branch_indices`.
    let mut instr_offsets: Vec<Option<u32>> = vec![None; arm_instrs.len()];

    for (instr_index, instr) in arm_instrs.iter().enumerate() {
        // ORDER IS LOAD-BEARING, and getting it wrong was a SILENT MISCOMPILE.
        //
        // Encoding and the island decision happen FIRST, before anything below
        // records a `code.len()`. The v0.72 round-2 cold review found the
        // previous order — record, then encode, then maybe insert an island —
        // shifting the instruction forward by the island's size while its
        // ALREADY-RECORDED offset stayed put. Measured, both rc=0, on objects
        // v0.71 had refused loudly:
        //
        //   an `R_ARM_THM_CALL` recorded at 0x1014, which after the flush holds
        //   the island's own `b.n +8`; the real BL sits at 0x101c. The linker
        //   writes a BL over the branch-over and execution falls into a pooled
        //   address word as instructions.
        //
        //   an `LdrSym` whose `ldr_offset` pointed INTO the island, so the
        //   imm12 patch landed there and the real LDR kept imm12=0 — loading
        //   CODE as a pointer.
        //
        // Four sites record an offset (`Bl`, `MovwSym`, `MovtSym`, `LdrSym`)
        // and all four were wrong the same way. Hoisting the flush above them
        // makes `code.len()` FINAL for this instruction at every one.
        //
        // "A pool can never precede the LDR it serves" is PRESERVED, and is now
        // structural rather than arithmetic: this instruction's own `LdrSym` is
        // pushed BELOW, so `pending_literals` cannot contain it here.
        // Encode BEFORE deciding whether to flush, so the island trigger below
        // works from this instruction's EXACT size rather than an upper bound.
        // An over-estimate here would flush early (merely wasteful); an
        // under-estimate would let the 4 KB window close and patch a wrong
        // `imm12` — a MISCOMPILE, which is the defect #1341/#345 exist to
        // prevent. Knowing the real length removes the estimate entirely.
        let encoded = encoder
            .encode(&instr.op)
            .map_err(|e| format!("ARM encoding failed: {}", e))?;

        // RQ-72-ISLANDS (#345): flush the pool INLINE, before the window closes.
        //
        // WHY INLINE AND NOT A POST-PASS THAT INSERTS: `line_map` and
        // `branch_map` are (offset, _) PAIRS captured as `code.len()` just
        // below, so appending here leaves every later pair correct, while
        // inserting into an already-built `code` would silently desynchronise
        // all of them — and `.text` byte-identity on modules that need no
        // island would not notice.
        //
        // If `instr` is itself the `LdrSym` just pushed, its `ldr_offset`
        // equals `code.len()`, so the computed distance is ~0 and this cannot
        // fire before the LDR it serves. That is the ordering that would
        // otherwise place a pool BEFORE its own load.
        // RQ-73-ISLANDPASS (#1331): OBEY the plan, do not re-derive it. The
        // flush rule now lives in `island_walk`, which is also what the branch
        // offsets were resolved against. Deciding again here would be a second
        // source of truth for "where does a pool go", and the two could
        // disagree by exactly the amount that mis-targets every branch over the
        // placement — the v0.72 defect, reintroduced one layer up.
        if let Some(&planned_n) = planned_islands.get(&instr_index) {
            // DRIFT GUARD, and it is the reason obeying a plan is safe. The
            // walk predicted this flush would carry `planned_n` words; if the
            // emit loop has a different number pending, the two walks have
            // diverged and every offset resolved against the prediction is
            // wrong. Refuse rather than emit a stream nobody checked.
            if pending_literals.len() != planned_n {
                return Err(format!(
                    "literal-island plan drift (#1331): the fixed point placed an \
                     island of {} pooled word(s) before instruction {}, but {} \
                     literal(s) are pending there. Branch offsets were resolved \
                     against the plan, so emitting this stream would mis-target \
                     every branch spanning the placement.",
                    planned_n,
                    instr_index,
                    pending_literals.len()
                ));
            }
            let island_at = code.len();
            let branch_len = emit_literal_pool(
                &mut code,
                &mut relocations,
                &pending_literals,
                Some(&encoder),
            )?;
            // RQ-91-M0FLAGS (#1301): the island's branch-over is an
            // instruction (an unconditional B over the pool); its pool words
            // are data and stay outside every segment.
            nzcv_segments.push(crate::nzcv::Segment {
                start: island_at,
                len: branch_len,
                contract: crate::nzcv::FlagContract::Preserves,
            });
            nzcv_segment_op.push(None);
            // #1831: everything after the branch-over is data; the next
            // instruction (this one) resumes code at `code.len()`.
            let data_at = ((island_at + branch_len) as u32).next_multiple_of(4);
            if data_at < code.len() as u32 {
                data_ranges.push(data_at..code.len() as u32);
            }
            pending_literals.clear();
        }

        // Record a relocation for every BL: the encoder emits `bl #0` and
        // relies on a relocation to patch the target. This covers BOTH import
        // dispatch stubs (`__meld_*`, undefined externals) AND internal calls
        // (`func_N`, defined in this object). Previously only `__meld_*` was
        // recorded, so internal `BL func_N` calls were left as unpatched
        // `bl #0` placeholders branching to a garbage address (#167).
        if let ArmOp::Bl { label } = &instr.op {
            // #1040: the relocation type is ISA-STATE-dependent and this is the
            // only site that knows the state. An A32 (Cortex-R) `bl` is
            // R_ARM_CALL (28); a Thumb `bl` is R_ARM_THM_CALL (10). Emitting
            // the Thumb type for an A32 word made any consumer that trusts the
            // declared type patch Thumb halfwords into an ARM-state
            // instruction. Decided here rather than in the ELF emitter, where
            // `config.target` is no longer in scope and the ISA would have to
            // be re-derived — the shape that produced the bug.
            let kind = if config.target.isa == synth_core::target::IsaVariant::Arm32 {
                synth_core::backend::RelocKind::ArmCall
            } else {
                synth_core::backend::RelocKind::ThmCall
            };
            relocations.push(CodeRelocation {
                offset: code.len() as u32,
                symbol: label.clone(),
                kind,
                access_width: None,
                addend: 0,
            });
        }
        // #237: symbol-relative MOVW/MOVT (the `--native-pointer-abi` static-data
        // addressing). The encoder writes the addend in place; record the matching
        // R_ARM_MOVW_ABS_NC / R_ARM_MOVT_ABS so the linker adds the symbol address.
        if let ArmOp::MovwSym { symbol, .. } = &instr.op {
            relocations.push(CodeRelocation {
                offset: code.len() as u32,
                symbol: symbol.clone(),
                kind: synth_core::backend::RelocKind::MovwAbs,
                access_width: None,
                addend: 0,
            });
        }
        if let ArmOp::MovtSym { symbol, .. } = &instr.op {
            relocations.push(CodeRelocation {
                offset: code.len() as u32,
                symbol: symbol.clone(),
                kind: synth_core::backend::RelocKind::MovtAbs,
                access_width: None,
                addend: 0,
            });
        }
        // #345: defer the literal-pool word + reloc + offset patch to the
        // post-loop pass (the pool address is not yet known).
        if let ArmOp::LdrSym { symbol, addend, .. } = &instr.op {
            pending_literals.push(PendingLiteral {
                ldr_offset: code.len() as u32,
                symbol: symbol.clone(),
                addend: *addend,
                access_width: literal_access_width(&arm_instrs, instr_index),
            });
        }

        // RQ-91-ARMV6M (#1301): on an ARMv6-M profile, every encoded
        // instruction must be ARMv6-M. Checked on the ENCODED BYTES (the
        // encoder expands one op into a sequence in many arms) and only on
        // instruction bytes: pool and island words are written by
        // `emit_literal_pool`, never through here. The offset is FINAL — any
        // island for this instruction is already flushed above.
        if config.target.isa == IsaVariant::Thumb
            && let Err((at, v)) = crate::armv6m::check_bytes(&encoded)
        {
            return Err(format!(
                "ARMv6-M (cortex-m0/cortex-m0plus, experimental): the instruction \
                 at function offset +0x{:x} is not an ARMv6-M instruction — {} \
                 ({}), emitted for `{:?}`. synth has no ARMv6-M lowering for this \
                 shape, so the function is refused rather than emitted (#1301).",
                code.len() + at,
                v.class(),
                v.bytes_hex(),
                instr.op
            ));
        }

        // The machine offset of this instruction is the current code length,
        // captured before the bytes are appended (and AFTER any island above,
        // so the recorded offset is where the instruction really lands).
        line_map.push((code.len() as u32, instr.source_line));
        instr_offsets[instr_index] = Some(code.len() as u32);
        branch_map.push((code.len() as u32, classify_arm_branch(&instr.op)));
        nzcv_segments.push(crate::nzcv::Segment {
            start: code.len(),
            len: encoded.len(),
            contract: crate::nzcv::op_flag_contract(&instr.op),
        });
        nzcv_segment_op.push(Some(instr_index));

        code.extend_from_slice(&encoded);
    }

    // #345: place any REMAINING literals at the end of this function's `.text`.
    // Gated on there being at least one un-flushed `LdrSym` — functions without
    // one are byte-identical to before (no trailing padding, so downstream
    // `func_offsets` are unchanged and the frozen differential fixtures stay
    // bit-for-bit equal). No branch is emitted: these bytes sit past the final
    // return and are never executed.
    if !pending_literals.is_empty() {
        if !use_thumb2 {
            return Err("LdrSym literal-pool addressing requires Thumb-2".to_string());
        }
        // RQ-73-ISLANDPASS (#1331): the `island_declined_for_branch` wrapper
        // that used to sit here is GONE. It explained that a placement had been
        // refused because it fell between a branch and its target, and ended
        // "serving this shape needs branch resolution and island placement in
        // one fixed point". That fixed point now exists, so the refusal it
        // described is unreachable and an explanation of it would be a false
        // statement. What remains is the genuine out-of-range case: a pool that
        // no placement can bring within the 12-bit window.
        let pool_at = (code.len() as u32).next_multiple_of(4);
        emit_literal_pool(&mut code, &mut relocations, &pending_literals, None)?;
        // #1831: the trailing pool's words run to the function end.
        if pool_at < code.len() as u32 {
            data_ranges.push(pool_at..code.len() as u32);
        }
    }

    // RQ-73-ISLANDPASS (#1331): every planned island must have been emitted.
    // The plan is what branch offsets were resolved against, so a placement the
    // emit loop skipped leaves every branch over it pointing past bytes that
    // were never written. `instr_index` only ever advances, so a key beyond the
    // last instruction would be silently ignored without this.
    if let Some((&last, _)) = planned_islands.iter().next_back()
        && last >= arm_instrs.len()
    {
        return Err(format!(
            "literal-island plan drift (#1331): an island was planned before \
                 instruction {}, but the stream has only {} instruction(s).",
            last,
            arm_instrs.len()
        ));
    }

    // RQ-91-M0FLAGS (#1301): NZCV liveness over the ENCODED bytes. Every
    // flag a flag-preserving op's bytes write must be dead — see `nzcv`.
    // ARMv6-M: always (every 16-bit data-processing form sets flags there).
    // ARMv7-M: on by default too, because the hazard is live there today —
    // `ArmOp::Mov rd, #imm8` is `MOVS`, `ArmOp::Add` on low registers is
    // `ADDS`, and #709 shipped exactly this clobber inside an f32 compare.
    // MEASURED before turning it on (artifact RQ-91-M0FLAGS: 14 ARM
    // configurations incl. --native-pointer-abi, main vs branch): 0
    // rejections, 0 output bytes changed. The check is read-only, so the
    // bytes are unchanged whenever it passes. `SYNTH_NO_NZCV_VERIFY` (set,
    // any value — the `SYNTH_NO_*` convention) skips it on ARMv7-M only, an
    // escape hatch for a false rejection, and says so on stderr; ARMv6-M
    // always runs it. Its wiring is pinned by
    // `crates/synth-cli/tests/nzcv_verifier_wiring_1301.rs`.
    let nzcv_on = match config.target.isa {
        IsaVariant::Thumb => true,
        IsaVariant::Thumb2 => {
            let off = std::env::var_os("SYNTH_NO_NZCV_VERIFY").is_some();
            if off {
                static NOTICE: std::sync::Once = std::sync::Once::new();
                NOTICE.call_once(|| {
                    eprintln!(
                        "warning: SYNTH_NO_NZCV_VERIFY is set: the NZCV-liveness check over \
                         the emitted Thumb bytes is DISABLED for ARMv7-M (RQ-91-M0FLAGS, #1301)"
                    )
                });
            }
            !off
        }
        _ => false,
    };
    if nzcv_on {
        // Wiring self-test (DEBUG BUILDS ONLY, never a release binary):
        // `SYNTH_NZCV_SELFTEST_PLANT` re-labels every `Cmp` as
        // flag-PRESERVING without changing a byte, so any compare whose flags
        // reach a branch must be refused. The wiring test uses it to prove
        // this call site runs; the bytes emitted are never affected.
        let plant =
            cfg!(debug_assertions) && std::env::var_os("SYNTH_NZCV_SELFTEST_PLANT").is_some();
        let segments: Vec<crate::nzcv::Segment> = if plant {
            nzcv_segments
                .iter()
                .zip(&nzcv_segment_op)
                .map(|(s, k)| match k.and_then(|k| arm_instrs.get(k)) {
                    Some(i) if matches!(i.op, ArmOp::Cmp { .. }) => crate::nzcv::Segment {
                        contract: crate::nzcv::FlagContract::Preserves,
                        ..*s
                    },
                    _ => *s,
                })
                .collect()
        } else {
            nzcv_segments.clone()
        };
        if let Err(v) = crate::nzcv::verify(&code, &segments) {
            let op = segments
                .iter()
                .position(|s| s.start <= v.at && v.at < s.start + s.len)
                .map(
                    |k| match nzcv_segment_op[k].and_then(|i| arm_instrs.get(i)) {
                        Some(i) => format!(", emitted for `{:?}`", i.op),
                        None => ", in a literal island's branch-over".to_string(),
                    },
                )
                .unwrap_or_default();
            return Err(format!(
                "{v}{op}. The emitted bytes write flags that are live afterwards, \
                 which the op's model does not allow: refusing to emit \
                 (RQ-91-M0FLAGS, #1301)."
            ));
        }
    }

    let final_instrs_for_wcet = final_instrs_for_wcet.map(|instrs| {
        let traps = trap_branch_indices(&instrs, &instr_offsets, &code);
        (instrs, traps)
    });

    Ok((
        code,
        relocations,
        line_map,
        branch_map,
        final_instrs_for_wcet,
        data_ranges,
    ))
}

/// #1856: the conditional branches of a finished Thumb-2 function whose
/// target is a `UDF`, read off the EMITTED code, for the WCET model's
/// not-taken pricing (`wcet::trap_branch_pricing`).
///
/// A branch qualifies only when all of these hold on the final layout,
/// literal islands included:
/// * it is a `BCondOffset` with a recorded offset;
/// * `offset + 4 + 2 * displacement` is the recorded offset of an instruction
///   that is a `UDF` in the stream;
/// * the halfword in `code` at that offset is a Thumb `UDF` (`0xDExx`).
///
/// Nothing here trusts the pass that moved the traps: a branch that does not
/// meet every condition keeps the taken price.
fn trap_branch_indices(
    instrs: &[ArmInstruction],
    offsets: &[Option<u32>],
    code: &[u8],
) -> Vec<usize> {
    let udf_at: std::collections::HashSet<u32> = instrs
        .iter()
        .zip(offsets)
        .filter_map(|(i, o)| match (&i.op, o) {
            (ArmOp::Udf { .. }, Some(o)) => Some(*o),
            _ => None,
        })
        .collect();
    instrs
        .iter()
        .zip(offsets)
        .enumerate()
        .filter_map(|(k, (i, o))| {
            let (ArmOp::BCondOffset { offset, .. }, Some(at)) = (&i.op, o) else {
                return None;
            };
            let target = i64::from(*at) + 4 + 2 * i64::from(*offset);
            let t = u32::try_from(target).ok()?;
            let hw = code.get(t as usize..t as usize + 2)?;
            (udf_at.contains(&t) && hw[1] == 0xDE).then_some(k)
        })
        .collect()
}

/// RQ-60-RACOST increment 2 (#242): every rewrite pass between a CHOSEN
/// register allocation and the encoder, as ONE reusable sequence.
///
/// Extracted VERBATIM from `compile_wasm_to_arm` (pure code motion) so the
/// `SYNTH_GRAPH_ALLOC` final-byte arbiter can size a candidate allocation
/// through the REAL downstream pipeline — the same passes, in the same order,
/// reading the same flags — rather than through a hand-mirrored predicate of
/// them (the #936 drift class: a hand mirror of the encoder's offset-fold
/// threshold was UNSOUND at authoring; a hand mirror of eleven rewrite passes
/// would be worse). Flag-off behaviour is byte-identical: the shipping path
/// calls this exactly once, on the same stream, in the same place it always
/// ran.
///
/// `ran_realloc` selects the historical branch: the dead-frame /
/// callee-saved-prologue / shrink trio runs only downstream of the range
/// re-allocation lever (`SYNTH_RANGE_REALLOC` on), exactly as before the
/// extraction. Diagnostics inside (SYNTH_FUSE_STATS, SYNTH_SHADOW_ALLOC,
/// SYNTH_SPILL_REPORT) print once per CALL, so an arbiter sizing run repeats
/// them — measurement noise under two opt-in flags, never a byte change.
fn finish_allocated_stream(
    arm_instrs: Vec<synth_synthesis::ArmInstruction>,
    config: &CompileConfig,
    post_exhaust: bool,
    ran_realloc: bool,
    // #1321: `(frame_size, areas)` recorded by the direct selector for the
    // attempt that produced this stream — the frame regions that are genuinely
    // allocator SPILL slots. Used to scope VCR-RA-003's #331 check, and ONLY
    // after `frame_size` is re-proven against this stream (see the use site).
    // `None` on the optimized path and whenever no area was reserved.
    recorded_spill_areas: Option<&(i32, Vec<std::ops::Range<i32>>)>,
    // RQ-71-VFPALIAS (#881/#1069): the permanent VFP frame homes from that same
    // attempt, proven against this stream by the identical `frame_size` test.
    // `None` on the optimized path and whenever selection granted no home.
    recorded_vfp_frame_homes: Option<&(i32, Vec<i32>)>,
) -> Result<Vec<synth_synthesis::ArmInstruction>, String> {
    let arm_instrs = if ran_realloc {
        let out = arm_instrs;
        // VCR-RA-002 (#390, epic #242): eliminate a provably-dead stack frame
        // (`sub sp,#N`/`add sp,#N` reserved by `compute_local_layout` for locals
        // that promotion homed in registers, never accessed). Removing it saves
        // the two instructions AND restores the SP-untouched precondition that
        // `shrink_callee_saved_saves` requires — so it must run FIRST.
        // DEFAULT-ON (#242 flag audit flip-wave, #592 audit item): evidence
        // basis was the 2-path × repro-corpus sweep — 0 functions grow, 58
        // shrink (flight_seam controller_step 250→242 −8 / filter_step 180→168
        // −12, native_pointer frame_roundtrip 46→34 −12), locked by the
        // `dead_frame_elim_no_grow_corpus_242` cargo gate; execution
        // differentials re-run green on the new default bytes BEFORE the
        // frozen ARM anchors were re-pinned (leaf_dead_frame, flight_seam,
        // frame_slot_dce — see the flip PR). Escape hatch:
        // `SYNTH_DEAD_FRAME_ELIM=0` opts out and restores the pre-flip bytes
        // (CI-gated in `frozen_codegen_bytes.rs`).
        let out = if !std::env::var("SYNTH_DEAD_FRAME_ELIM").is_ok_and(|v| v == "0") {
            synth_synthesis::liveness::elide_dead_frame(&out).unwrap_or(out)
        } else {
            out
        };
        // #490 (epic #242): the optimized selector uses r4-r8 as scratch /
        // promoted locals but emits no prologue, silently clobbering a caller's
        // callee-saved registers. Add the missing `push {r4-r8,lr}` /
        // `pop {r4-r8,pc}` HERE — on the post-realloc body, where realloc has
        // lowered low-pressure r4-r8 scratch back to r0-r3, so a save is added
        // only for registers genuinely clobbered. `shrink_callee_saved_saves`
        // (next) then trims it to the used set. No-op on the direct path (it
        // already has its own prologue) and on callee-saved-free leaves.
        let out = synth_synthesis::liveness::ensure_callee_saved_prologue(&out);
        synth_synthesis::liveness::shrink_callee_saved_saves(&out).unwrap_or(out)
    } else {
        // Range-realloc off (`SYNTH_RANGE_REALLOC=0`): the optimized path still
        // must preserve the callee-saved registers it clobbers (#490). No shrink
        // (it is coupled to the realloc lever), so the conservative full save
        // stays — correct, just not minimised in this debug configuration.
        synth_synthesis::liveness::ensure_callee_saved_prologue(&arm_instrs)
    };
    // VCR-RA-001 SHADOW ALLOCATION (#209/#242): run the register allocator on
    // the selected stream and LOG what it finds — without changing a single
    // emitted byte. This is the measure-only bridge between the built analysis
    // layer and the eventual virtual-register wiring: it shows, per real
    // function, whether the allocator can colour it within the R0–R8 pool and
    // how much const-CSE / rematerialization headroom exists (#209). Enable with
    // `SYNTH_SHADOW_ALLOC=1`; off by default and side-effect-free either way.
    if std::env::var("SYNTH_SHADOW_ALLOC").is_ok() {
        use synth_synthesis::liveness::{
            AllocationOutcome, allocate_function, function_peak_pressure,
        };
        // R9 globals / R10 mem-size / R11 mem-base / R12 IP-scratch are reserved;
        // pin them above the 0..9 allocatable pool so the colourer keeps R0–R8.
        let precolored = std::collections::BTreeMap::from([
            (synth_synthesis::rules::Reg::R9, 9usize),
            (synth_synthesis::rules::Reg::R10, 10),
            (synth_synthesis::rules::Reg::R11, 11),
            (synth_synthesis::rules::Reg::R12, 12),
        ]);
        // True VALUE pressure (one node per value, not per reused physical reg):
        // a NeedsSpill with peak ≤ 9 is a SPURIOUS physical-register spill — the
        // function fits once virtually allocated.
        let peak = function_peak_pressure(&arm_instrs);
        match allocate_function(&arm_instrs, 9, &precolored) {
            AllocationOutcome::Allocated {
                remat_opportunities,
                coloring,
            } => eprintln!(
                "[shadow-alloc] OK: {} pregs coloured within R0-R8 pool, peak value-pressure {}, {} const-CSE/remat opportunities",
                coloring.len(),
                peak,
                remat_opportunities
            ),
            AllocationOutcome::NeedsSpill(s) => eprintln!(
                "[shadow-alloc] physical-graph would spill {:?}, but peak value-pressure is {} (≤9 ⇒ spurious; fits once virtually allocated)",
                s, peak
            ),
            AllocationOutcome::Declined => {
                eprintln!(
                    "[shadow-alloc] declined (unmodeled construct — calls/i64/fp/offset-branch)"
                )
            }
        }
    }

    // VCR-SEL-004 cmp→select → IT-block predication fusion (#242). The selector
    // lowers a `select` whose condition is a comparison to a *materialize then
    // re-test* sequence (`cmp a,b; SetCond D,c; cmp D,#0; movne dst,v1; moveq
    // dst,v2`); this collapses it onto the comparison's own flags — deleting the
    // `SetCond` and the `cmp D,#0` and retargeting the predicated moves to `c` /
    // `invert(c)` — yielding the textbook predicated clamp (`cmp a,b; movc dst,v1;
    // mov{!c} dst,v2`). −2 instructions per fused select. gale #428 measured this
    // as the #1 hot-path size/cycle lever on the gust_mix clamp chain.
    //
    // Run LATE: after range re-allocation (so the dead-D proof sees final register
    // identities) and before encode. Removal-only + rename-only ⇒ no spill
    // regression and labels/branch offsets are unaffected. Each fusion is proven
    // sound (flags reused only when nothing clobbers them in the window; the
    // boolean deleted only when provably dead) — see `fuse_cmp_select`.
    //
    // DEFAULT-ON as of v0.13.0 (#428): cmp→select fusion ships by default. The
    // byte-changing flip is validated by (a) the unicorn execution oracle that runs
    // the two-move `mov{invert(c)}` arm (cmp_select_two_move_differential.py), (b)
    // gale's gale_decider_diff 10,596-case sweep across all 8 verified primitives
    // (native ≡ flag-off ≡ flag-on = 0x88e73178d232bcf5), and (c) the named-anchor
    // differentials re-run with fusion ON — control_step still 0x00210A55, flat+
    // inlined flight_algo still 0x07FDF307 (results preserved; bytes deliberately
    // changed, re-frozen on this commit). Escape hatch: `SYNTH_NO_CMP_SELECT_FUSE=1`
    // reverts to the pre-fusion lowering. The on-silicon G474RE DWT no-regression
    // check is a tracked post-ship follow-up (gale owns it).
    let arm_instrs = if std::env::var("SYNTH_NO_CMP_SELECT_FUSE").is_err() {
        // The rewritten stream is identical to `fuse_cmp_select`'s 2-tuple form;
        // the extra `two_move` count is diagnostic only (the fusion census /
        // blast-radius datum — #7 made that arm reachable).
        let (out, fused, two_move) =
            synth_synthesis::liveness::fuse_cmp_select_with_stats(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            let in_place = fused - two_move;
            eprintln!(
                "[cmp-select-fuse] {fused} select(s) fused to predicated moves \
                 ({two_move} two-move, {in_place} in-place)"
            );
        }
        out
    } else {
        arm_instrs
    };

    // Perf lever 1 toward native parity (#390): redundant stack-reload elimination.
    // synth lowers every wasm local to a frame slot, so `local.set; local.get` emits
    // `str rX,[sp,#N]; … ; ldr rY,[sp,#N]`; when rX still holds the value the reload
    // (a ~2-cycle M4 load) becomes `mov rY,rX`. Removal-of-a-load + rename only ⇒ no
    // new instruction form and no label/offset change. DEFAULT-ON (#242 feature
    // loop): validated bit-identical RESULTS on every frozen anchor (control_step
    // 0x00210A55 13/13, flat+inlined flight_algo 0x07FDF307) with .text reduced on
    // the shipped --relocatable path, plus 8 unit tests + the frame_slot_dce
    // execution differential — the same gated path cmp→select took to default-on in
    // v0.13.0 (G474RE silicon confirms perf post-ship). Escape hatch:
    // `SYNTH_NO_STACK_FWD=1` restores the frame-resident bytes (frozen-old goldens).
    let stack_fwd = std::env::var("SYNTH_NO_STACK_FWD").is_err();
    let arm_instrs = if stack_fwd {
        let (out, fwd) = synth_synthesis::liveness::forward_stack_reloads(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!("[stack-fwd] {fwd} stack reload(s) forwarded to register moves");
        }
        out
    } else {
        arm_instrs
    };

    // VCR-RA frame-slot DCE (#242): once `forward_stack_reloads` has turned the
    // reloads of a spill slot into register moves, the `str rX,[sp,#N]` that fed
    // them is a dead store — its slot is never loaded again. Remove it. Pairs
    // with (and only pays after) stack-reload forwarding, so it shares the flag.
    let arm_instrs = if stack_fwd {
        let (out, n) = synth_synthesis::liveness::eliminate_dead_frame_stores(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!("[frame-slot-dce] {n} dead frame store(s) removed");
        }
        out
    } else {
        arm_instrs
    };

    // VCR-RA-001 spill re-choice (#242), two stages behind one flag.
    // Stage 1 (the #569 spike): slot-value forwarding BETWEEN reloads.
    // `forward_stack_reloads` (above) forwards only from a spill store's
    // SOURCE register, so when register pressure clobbers that source its
    // reloads survive; this stage tracks which registers provably still hold
    // a frame slot's value (through earlier reloads and reg-reg moves) and
    // turns reload #2..#n into a 1-cycle `mov` (or deletes it when the target
    // already holds the value). Stage 2 (the Belady re-choice): where NO
    // register still holds the value — the genuine-spill case, flat_flight's
    // peak-11 hot segment — the value was usually evicted while a dead
    // register existed; the clobbering def(s) are renamed onto a provably-dead
    // register (`spill_rechoice_segment`) so the value stays resident and the
    // reload dissolves outright. A dissolved reload can leave the feeding
    // store dead, so the frame-slot DCE sweep runs once more behind the same
    // flag. Per-segment commit gates: executable same-value-flow trace
    // equality, strict shrink, pool-pressure fit, sub-word/unknown-slot
    // conservatism (see `apply_spill_realloc` / `spill_rechoice_segment`).
    // Stage 3 (whole-function slot liveness): the segment-local DCE keeps a
    // store whose slot reaches function end ("reach-end ≠ dead" — it cannot
    // see other segments); `eliminate_unread_frame_stores` walks the whole
    // function (labels/branches/loops, SP-displacement tracked) and drops a
    // store whose slot NO reachable instruction can read — flat_flight's two
    // surviving stores (#576), completing Belady's 0-load side with a 0-store
    // side. Same flag: the three stages are one lever, flipped together.
    // DEFAULT-ON (#242 feature loop, the v0.14.0 local-promotion pattern):
    // Belady spilling ships by default. Evidence basis for the flip: three
    // landed flag-off increments (#569 forwarding, #576 Belady re-choice,
    // #579 whole-fn slot liveness), 40+ functions shrink / 0 grow across the
    // 68-fixture × 2-path sweep, per-segment executable value-trace equality
    // guards, and the unicorn-vs-wasmtime execution differentials re-run
    // green on the new default bytes (flat+inlined flight_algo 0x07FDF307,
    // const_cse, frame_slot_dce, spill_rung_581, r12_spill_496 — which covers
    // control_step_decide vs wasmtime; control_step's .text is byte-identical
    // under the flip) BEFORE the frozen goldens were re-pinned. Escape hatch:
    // `SYNTH_SPILL_REALLOC=0` is the OPT-OUT — it disables all three stages
    // and restores the pre-flip bytes (CI-gated by
    // `frozen_fixtures_spill_realloc_escape_hatch_restores_old_bytes`). Any
    // other value (or unset) runs the pass.
    // VCR-VER-001 post-exhaustion extensions (#242, the PR #659 verdict): with
    // `SYNTH_SPILL_ON_EXHAUST` active the #580 allocation-time Belady spill
    // keeps exhausted functions on the optimized path, and its slots present
    // shapes the shipping pass structurally cannot fire on (fresh-monotonic
    // slots defeat the overwrite-only DCE; the eviction store's source is
    // redefined immediately, defeating store→reload forwarding; R2/R3 are
    // never touched again, so the rename-target deadness proof declines them).
    // `post_exhaust` (bridge-scoped, see above) enables const
    // rematerialization of spilled constants, R2/R3 exit-dead rename targets,
    // and per-pair pressure commit — see `apply_spill_realloc_post_exhaust`.
    // Flag off (the default): `false` selects the shipping behavior bit for
    // bit.
    // RQ-91-M0I32 (#1301): not on ARMv6-M. It re-homes frame values into
    // free R0-R8 registers, and R7/R8 are not allocatable there.
    let arm_instrs = if !std::env::var("SYNTH_SPILL_REALLOC").is_ok_and(|v| v == "0")
        && config.target.isa != IsaVariant::Thumb
    {
        let (out, n) =
            synth_synthesis::liveness::apply_spill_realloc_post_exhaust(&arm_instrs, post_exhaust);
        let (out, d) = synth_synthesis::liveness::eliminate_dead_frame_stores(&out);
        let (mut out, u) = synth_synthesis::liveness::eliminate_unread_frame_stores(&out);
        let (mut tn, mut td, mut tu) = (n, d, u);
        // Post-exhaustion only: iterate the triple to a bounded fixpoint. Each
        // dissolved spill pair frees registers and removes stores, exposing
        // rename windows and holder chains the previous iteration could not
        // prove — the allocation-time Belady slots (#580) routinely need two
        // or three rounds where the shipping single round suffices for the
        // default path's slots. Every iteration is individually gate-proven
        // (value-trace equality, pool pressure, strict shrink), so iterating
        // composes soundly; the bound keeps compile time deterministic.
        if post_exhaust {
            let mut progress = n + d + u > 0;
            for _ in 0..3 {
                if !progress {
                    break;
                }
                let (o, n) =
                    synth_synthesis::liveness::apply_spill_realloc_post_exhaust(&out, true);
                let (o, d) = synth_synthesis::liveness::eliminate_dead_frame_stores(&o);
                let (o, u) = synth_synthesis::liveness::eliminate_unread_frame_stores(&o);
                progress = n + d + u > 0;
                (tn, td, tu) = (tn + n, td + d, tu + u);
                out = o;
            }
            // The cleanup can leave the spill frame with zero surviving
            // accesses (every reload rematerialized/dissolved, every store
            // swept) — the balanced `sub sp,#K`/`add sp,#K` is then pure
            // overhead. `elide_dead_frame` proves that and removes the pair;
            // its early run (post-realloc) could not, because the spill
            // traffic was still in the stream at that point.
            out = synth_synthesis::liveness::elide_dead_frame(&out).unwrap_or(out);
        }
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!(
                "[spill-realloc] {tn} reload(s) forwarded/eliminated, {td} newly-dead frame store(s) removed, {tu} unread-slot store(s) removed"
            );
        }
        out
    } else {
        arm_instrs
    };

    // VCR-RA immediate-shift folding (#390, #242): a constant shift amount the
    // stack selector materialized into a scratch register (`movw rM,#C; lsl rD,rN,rM`)
    // folds to the immediate form (`lsl rD,rN,#C`), removing the dead `movw` — −1
    // instruction, −1 live register. Removal-only (offset-neutral before branch
    // resolution, like the dead-store pass). DEFAULT-ON as of v0.15.0: validated
    // bit-identical results + a net cycle win on the dissolved hot path (−2
    // cyc/call, .text 100→90 B on gust_mix). Escape hatch: `SYNTH_NO_IMM_SHIFT_FOLD=1`.
    let arm_instrs = if std::env::var("SYNTH_NO_IMM_SHIFT_FOLD").is_err() {
        let (out, folds) = synth_synthesis::liveness::fold_immediate_shifts(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!(
                "[imm-shift-fold] {folds} register shift(s) folded to immediate, movw dropped"
            );
        }
        out
    } else {
        arm_instrs
    };

    // #686: elide the #682 mod-32 shift-amount mask (`and r12,rK,#31` before
    // every register-controlled i32 shl/shr) when the amount is STATICALLY
    // provable < 32 — a const amount folds to the immediate-shift form
    // (reduced mod 32, so >= 32 shrinks too), and an already-masked amount
    // (`rK = rX & c`, c < 32) drops the redundant re-mask. gale measured the
    // unconditional mask at ~12% cyc/call (+14 B) on gust_mix, whose Q8
    // fixed-point shifts are all constants (#686). The mask stays wherever
    // the bound is unproven — elision is an optimization, the mask is the
    // sound default (`liveness::elide_shift_masks` has the proof
    // obligations). Runs after `fold_immediate_shifts` (whose movw→shift
    // window the #682 mask intercepts, so it declines every masked const
    // shift) and before branch resolution (removal/rewrite-only ⇒
    // offset-neutral).
    //
    // DEFAULT-ON since v0.50.1 (opt-out via `SYNTH_SHIFT_MASK_ELIDE=0`; #846).
    // gale's gpio-thin driver regressed +44 B / +9% on synth 0.49 — its pin
    // bit-arithmetic (`pin & 31` then a register shift) emits the source
    // `and rN,#0x1f` IMMEDIATELY followed by the #682 mod-32 re-mask
    // `and r12,rN,#0x1f`; the second is provably redundant (Pattern B: an
    // operand produced by `and X,#c`, c<32, is already in [0,31]), so the
    // pass drops it. Flipping default-on is a deliberate byte-changing
    // refreeze: the elision also moves the frozen anchors (const-amount
    // shifts fold back to the immediate form) — control_step −20 B,
    // flight_seam −166 B, flight_seam_flat −168 B — all size DECREASES with
    // the mask soundly kept for every unproven amount. All differentials were
    // re-run on the new bytes and the goldens re-pinned (see #846 PR /
    // `frozen_codegen_bytes.rs`). `SYNTH_SHIFT_MASK_ELIDE=0` restores the
    // pre-flip bytes (opt-out gate in `shift_mask_elide_686.rs`).
    let arm_instrs = if std::env::var("SYNTH_SHIFT_MASK_ELIDE").is_ok_and(|v| v == "0") {
        arm_instrs
    } else {
        let (out, elisions) = synth_synthesis::liveness::elide_shift_masks(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!(
                "[shift-mask-elide] {elisions} provably-<32 shift-amount mask(s) elided (#686)"
            );
        }
        out
    };

    // VCR-RA uxth/uxtb fold (#428, #242): `movw rM,#0xffff; and rD,rN,rM` →
    // `uxth rD,rN` (and the 0xff/uxtb form), removing the dead `movw` — −1
    // instruction, −1 live register per 16/8-bit mask. 0xffff/0xff are not Thumb-2
    // modified immediates so the selector materializes them into a register; the
    // dedicated zero-extend expresses the same masking inline. Removal-only +
    // rewrite-in-place (offset-neutral). DEFAULT-ON (#242 flag audit flip-wave,
    // #592 audit item): evidence basis was the 2-path × repro-corpus sweep —
    // 0 functions grow, 13 shrink (control_step 300→294 −6, gust_mix 38→32 −6,
    // uxth_fold pack 36→24 −12), locked by the `uxth_fold_no_grow_corpus_242`
    // cargo gate; execution differentials re-run green on the new default
    // bytes BEFORE the frozen ARM anchors were re-pinned (uxth_fold,
    // control_step — see the flip PR). Escape hatch: `SYNTH_UXTH_FOLD=0` opts
    // out and restores the pre-flip bytes (CI-gated in
    // `frozen_codegen_bytes.rs`).
    let arm_instrs = if !std::env::var("SYNTH_UXTH_FOLD").is_ok_and(|v| v == "0") {
        let (out, folds) = synth_synthesis::liveness::fold_uxth(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!("[uxth-fold] {folds} mask-and folded to uxth/uxtb, movw dropped");
        }
        out
    } else {
        arm_instrs
    };

    // VCR-RA-001 const-CSE / rematerialization-avoidance (#209, #242). Drops a
    // `movw`/`mov #imm` that re-materializes a constant already resident in
    // another register and retargets the reads — every rewrite proven by the
    // liveness analysis. Runs LAST, after every immediate-fold (shift, uxth) and
    // range-realloc, but BEFORE branch resolution/encoding (it removes
    // instructions, shifting byte offsets). CSE-last is the #242 no-regression
    // fix: the folds have already absorbed every foldable constant, so CSE can no
    // longer defeat one (the gust_mix 90→92 mechanism). The pass additionally
    // size-guards each segment via the byte-estimator — it commits a segment's
    // rewrites only if they do not grow its estimated size — so a retarget that
    // would flip a 16-bit encoding to 32-bit (higher base register) is declined.
    // DEFAULT-ON (#242 flip-wave, the SYNTH_SPILL_REALLOC/SYNTH_BASE_CSE
    // template): const-CSE ships by default. The flip prerequisites recorded in
    // `const_cse_reduction_242.rs` were retired first — the bridge-level INLINE
    // aliasing (the alias-eviction spill-bijection hazard) was DELETED from
    // `optimizer_bridge::ir_to_arm`, so this post-hoc, liveness-proven pass is
    // the flag's ONLY effect. Evidence basis: 152 fixture×path corpus sweep — 0
    // functions grow (size-guarded per segment), 40 shrink (const_cse::spill12
    // 236→148 B), total −536 B — and the execution differentials re-run green
    // on the new default bytes BEFORE the frozen goldens were re-pinned
    // (const_cse, frame_slot_dce, flight_seam 0x07FDF307, spill_rung_581,
    // volatile_segment_543, control_step 0x00210A55). Escape hatch:
    // `SYNTH_CONST_CSE=0` is the OPT-OUT — it restores the pre-flip bytes
    // (CI-gated by `const_cse_escape_hatch_restores_old_bytes_242` and the
    // frozen-anchor escape-hatch gate). Any other value (or unset) runs the pass.
    //
    // #543 Phase 2: const-CSE declines WHOLESALE while any volatile DMA range
    // (`--volatile-segment`) is marked. At the ArmOp level a cached constant
    // cannot be classified as address-vs-data (a retargeted read may be a
    // memory-access base carrying a per-use immediate offset), so the
    // conservative stance for statically-unknown addressing is to decline every
    // aliasing rewrite — each constant is re-materialized at each occurrence,
    // the documented volatile contract (`CompileConfig::volatile_segments`).
    let arm_instrs = if !std::env::var("SYNTH_CONST_CSE").is_ok_and(|v| v == "0")
        && config.volatile_segments.is_empty()
    {
        let (out, removed) = synth_synthesis::liveness::apply_const_cse(&arm_instrs);
        if std::env::var("SYNTH_FUSE_STATS").is_ok() {
            eprintln!("[const-cse] {removed} redundant constant materialization(s) removed");
        }
        out
    } else {
        arm_instrs
    };

    // VCR-RA-001 spill-choice REPORT (#242): measure-only, like SYNTH_SHADOW_ALLOC.
    // Per straight-line segment, the frame-slot traffic actually emitted vs the
    // reload/store count a farthest-next-use (Belady) allocation over the R0-R8
    // pool would need — the measured headroom for the full spill-choice rewrite.
    // Printed on the FINAL stream (post all rewrite passes), so a flag-off run
    // reports the greedy baseline and a flag-on run reports what remains.
    if std::env::var("SYNTH_SPILL_REPORT").is_ok() {
        for seg in synth_synthesis::liveness::spill_choice_report(&arm_instrs, 9) {
            if seg.actual_reloads + seg.actual_spill_stores > 0 || seg.peak_pressure > 9 {
                eprintln!(
                    "[spill-report] seg@{} len={} peak={} actual={}ld+{}st belady(k=9)={}ld+{}st",
                    seg.start,
                    seg.len,
                    seg.peak_pressure,
                    seg.actual_reloads,
                    seg.actual_spill_stores,
                    seg.belady_reloads,
                    seg.belady_spill_stores
                );
            }
        }
    }

    // ISA feature gate: validate that all generated instructions are supported
    // by the target. This catches FPU instructions on no-FPU targets, double-precision
    // instructions on single-precision targets, etc.
    validate_instructions(&arm_instrs, config.target.fpu, &config.target.triple)
        .map_err(|e| format!("ISA validation failed: {}", e))?;

    // RQ-91-NPAMODEL: the emitted stream must not dereference a wasm static
    // address as a raw native one (R11 = 0 under the native-pointer ABI).
    if config.native_pointer_abi && config.relocatable {
        let lowest = config
            .npa_data_regions
            .iter()
            .filter(|&&(_, len)| len > 0)
            .map(|&(off, _)| off)
            .min();
        let data_end = config
            .npa_data_regions
            .iter()
            .map(|&(off, len)| u64::from(off) + u64::from(len))
            .max()
            .unwrap_or(0);
        let lo = match config.stack_pointer_global.filter(|&(_, v)| v > 0) {
            Some((_, sp)) => lowest.map_or(sp as u32, |l| l.min(sp as u32)),
            None => 0,
        };
        let hi = u64::from(config.linear_memory_bytes).max(data_end);
        npa_stream_validate(&arm_instrs, u64::from(lo), hi)?;
    }

    // VCR-RA-003 (epic #242): UNCONDITIONAL per-compilation register-allocation
    // validation. The register allocator is the last major unverified codegen
    // component; this whole-function checker proves — by construction, on the
    // EXACT emitted stream about to be encoded — that the allocation preserves
    // FOUR invariants whose reference lives in the stream (or the ABI): (1)
    // callee-saved preservation (#490), (2) spill-slot non-aliasing (#331), and
    // — PHASE 2 (#49), extending past straight-line — (3) caller-saved
    // preservation across calls (a value in R2/R3/R12 live across a `bl` the
    // AAPCS boundary destroys), and (4) value availability across control-flow
    // joins (a live-in to a join must be defined on every incoming edge). It runs
    // on every ARM compile in the DEFAULT shipping build (NOT behind
    // `--features verify`; a verify-gated check would be dormant in exactly the
    // build that ships — the #757 / VCR-VER-003 lesson) and hard-errors the
    // compile on a VIOLATION. A `NotAttempted` verdict (the join check declines
    // on an unmodeled-CF function: numeric branch, `BrTable`, etc.) is NON-FATAL
    // — the compile proceeds; the other three invariants were still checked and
    // held. This is the decline>guess doctrine applied to the checker itself: it
    // never claims join coherence it cannot prove, but it also never blocks a
    // correct compile for a construct it simply doesn't model yet. Frozen-safe:
    // it emits nothing, so `.text` is byte-identical (proven by the frozen suite).
    // #1321: scope the #331 spill-slot check to the frame regions the allocator
    // actually hands out as spill slots — but ONLY while the record provably
    // still describes THIS stream. Between selection and here the stream passes
    // through re-allocation, dead-frame elimination and prologue shrink, any of
    // which can re-lay or remove the frame. A stale area list would narrow the
    // check over the wrong offsets — the silent weakening this lane exists to
    // avoid — so the areas are used only if the final stream still allocates
    // EXACTLY the frame they were computed for. On any mismatch (re-laid frame,
    // eliminated frame, optimized path, no record) we pass `None` and every
    // `[sp,#N]` offset is policed, bit for bit as before. The fix can go stale;
    // it cannot go wrong.
    // The staleness proof, shared by both records: this stream still allocates
    // EXACTLY the frame they were computed for. Factored into one closure so the
    // spill areas and the VFP frame homes cannot drift apart — they come from
    // the same selection and must stand or fall together.
    let frame_still_matches = |frame_size: &i32| {
        arm_instrs.iter().any(|ins| {
            matches!(
                &ins.op,
                synth_synthesis::rules::ArmOp::Sub {
                    rd: synth_synthesis::rules::Reg::SP,
                    rn: synth_synthesis::rules::Reg::SP,
                    op2: synth_synthesis::rules::Operand2::Imm(n),
                } if n == frame_size
            )
        })
    };
    let spill_areas: Option<&[std::ops::Range<i32>]> = match recorded_spill_areas {
        Some((frame_size, areas)) if frame_still_matches(frame_size) => Some(areas.as_slice()),
        _ => None,
    };
    // RQ-71-VFPALIAS (#881/#1069): same gate, same failure direction. A stale or
    // absent home set means the #881 twin polices every VFP `[sp,#N]` offset,
    // which is what it did before this narrowing existed.
    let vfp_frame_homes: Option<&[i32]> = match recorded_vfp_frame_homes {
        Some((frame_size, halves)) if frame_still_matches(frame_size) => Some(halves.as_slice()),
        _ => None,
    };
    match synth_synthesis::liveness::validate_final_allocation_in_areas_with_vfp_homes(
        &arm_instrs,
        spill_areas,
        vfp_frame_homes,
    ) {
        synth_synthesis::liveness::RaFinalVerdict::Violation(v) => {
            return Err(format!(
                "VCR-RA-003: register-allocation validation FAILED — {v:?}. \
                 The emitted stream violates a register-allocation invariant \
                 (callee-saved preservation #490 / spill-slot non-aliasing #331 \
                 / caller-saved-across-call / join-value-availability / the #881 \
                 VFP twins); this is a \
                 compiler bug, not a program error. Refusing to emit a \
                 miscompiled object."
            ));
        }
        // Loud honest decline (join reasoning skipped for an unmodeled-CF
        // function). Non-fatal — the straight-line / callee-saved / across-call
        // invariants still ran and held; only the across-JOIN availability
        // reasoning is skipped. Since the #819 redo the optimized path's
        // pre-resolved NUMERIC branches are modeled too (build_join_cfg_numeric
        // + the PRESERVED entry-availability discriminator), so this fires only
        // on genuinely unmodeled shapes: BrTable, computed Bx, mixed
        // label+numeric streams, off-boundary numeric targets.
        // Surfaced only under `SYNTH_RA003_VERBOSE` so a production compile stays
        // quiet: emitting it unconditionally would print on every branchy
        // optimized-path compile (new stderr noise phase 1 never produced), yet
        // it must remain observable on demand for the honest-scope audit.
        synth_synthesis::liveness::RaFinalVerdict::NotAttempted { reason } => {
            if std::env::var_os("SYNTH_RA003_VERBOSE").is_some() {
                eprintln!(
                    "VCR-RA-003: across-join validation NOT ATTEMPTED ({reason}) — \
                     straight-line / callee-saved / across-call invariants held; \
                     join-availability reasoning declined on this control-flow shape."
                );
            }
        }
        synth_synthesis::liveness::RaFinalVerdict::Consistent => {
            if std::env::var_os("SYNTH_RA003_VERBOSE").is_some() {
                eprintln!("VCR-RA-003: Consistent");
            }
        }
    }
    Ok(arm_instrs)
}

/// VCR-DEC-003 (#396): classify one emitted `ArmOp` into its object-level
/// control-flow role for the `synth-provenance-v1` map. Conditional branches are
/// the object decision points MC/DC must reconcile; `SelectMove` is the folded
/// (IT-block) predicated form the cmp→select fuse produces — a decision with no
/// branch.
fn classify_arm_branch(op: &ArmOp) -> synth_core::backend::BranchClass {
    use synth_core::backend::BranchClass;
    match op {
        ArmOp::Bcc { .. } | ArmOp::Bhs { .. } | ArmOp::Blo { .. } | ArmOp::BCondOffset { .. } => {
            BranchClass::CondBranch
        }
        ArmOp::B { .. } | ArmOp::BOffset { .. } => BranchClass::UncondBranch,
        ArmOp::SelectMove { .. } => BranchClass::Predicated,
        _ => BranchClass::Other,
    }
}

/// The branch-over for a literal island at `at`, and the alignment padding
/// after it. SINGLE SOURCE for the island's byte length (#1331).
///
/// `emit_literal_pool` needs the BYTES; `island_walk` needs the LENGTH before
/// any bytes exist. Both call this, so the "how big is an island" question has
/// exactly one answer. A second copy is what the v0.72 header means by drift.
///
/// The branch's own size decides the distance it must cover, and the distance
/// decides the size (B.N is 2 bytes, B.W is 4), so this iterates to its own
/// small fixed point rather than assuming one.
fn island_branch_over(at: usize, n: usize, enc: &ArmEncoder) -> Result<(Vec<u8>, usize), String> {
    let mut branch_len = 2usize;
    loop {
        let pad = (4 - ((at + branch_len) % 4)) % 4;
        let skip = branch_len + pad + 4 * n;
        // `BOffset` takes the halfword displacement (target - branch - 4)/2.
        // `at` is even at any Thumb instruction boundary and `branch_len` is
        // even, so `pad` is even and `skip` is even.
        let off = ((skip as i32) - 4) / 2;
        let e = enc
            .encode(&ArmOp::BOffset { offset: off })
            .map_err(|x| format!("island branch encoding failed: {}", x))?;
        if e.len() == branch_len {
            return Ok((e, pad));
        }
        branch_len = e.len();
        if branch_len > 4 {
            return Err(format!(
                "literal-pool island (#345): branch over {} pooled word(s) \
                 would need {} bytes, which is not a Thumb-2 B encoding",
                n, branch_len
            ));
        }
    }
}

/// #1830: which elements of a stream are POSITIONAL branches — `BOffset` /
/// `BCondOffset` whose displacement a producer baked in against the
/// island-FREE layout (the bounds-guard skips `BHS +0; UDF`, the div/rem trap
/// guards, the optimized path's pre-resolved branches).
///
/// Taken from the stream BEFORE the label fixed point rewrites any label
/// branch into the same two ops: those are re-resolved against island-
/// INCLUSIVE positions every iteration, so an island inside their span is
/// correct and must stay allowed. Only the producer's numeric branches are
/// frozen, and the fixed point never touches them.
fn positional_branch_mask(instrs: &[ArmInstruction]) -> Vec<bool> {
    instrs
        .iter()
        .map(|i| matches!(i.op, ArmOp::BOffset { .. } | ArmOp::BCondOffset { .. }))
        .collect()
}

/// #1830: the element indices before which NO literal island may be flushed,
/// because the island would sit inside the span of a positional branch.
///
/// A positional branch's target is a fixed byte distance from the branch. An
/// island moves only what comes AFTER it, so one placed strictly between a
/// positional branch and its target moves the target and not the branch: the
/// branch then lands inside the island, on its branch-over or a pooled word.
/// cpetig's #1830 is exactly that, at the smallest span there is — the
/// software bounds guard `BHS +0; UDF` with the island flushed after the
/// `UDF`, so the skip lands on the island's branch-over and SC-5 refuses the
/// function. The refusal was right; the placement was wrong.
///
/// Spans are measured in island-free positions, the coordinates the producer
/// resolved them in:
///   * forward (`T > branch`): every element after the branch at a position
///     `<= T` — the island may not go before the target either, or the target
///     instruction moves past the branch's fixed landing;
///   * backward (`T <= branch`): every element up to and including the branch
///     at a position `> T` — an island there moves the branch and not the
///     target. An island before the target itself moves both, and is allowed.
fn island_forbidden_sites(
    sizes: &[usize],
    positional: &[bool],
    instrs: &[ArmInstruction],
) -> Vec<bool> {
    let n = sizes.len();
    let mut forbidden = vec![false; n];
    if positional.is_empty() {
        return forbidden;
    }
    let mut free = Vec::with_capacity(n);
    let mut p = 0i64;
    for &s in sizes {
        free.push(p);
        p += s as i64;
    }
    for b in 0..n {
        if !positional.get(b).copied().unwrap_or(false) {
            continue;
        }
        let offset = match &instrs[b].op {
            ArmOp::BOffset { offset } | ArmOp::BCondOffset { offset, .. } => *offset as i64,
            _ => continue,
        };
        // Thumb branch semantics: target = branch_pc + 4 + 2*offset.
        let target = free[b] + 4 + 2 * offset;
        if target > free[b] {
            for i in (b + 1)..n {
                if free[i] > target {
                    break;
                }
                forbidden[i] = true;
            }
        } else {
            for i in (0..=b).rev() {
                if free[i] <= target {
                    break;
                }
                forbidden[i] = true;
            }
        }
    }
    forbidden
}

/// One left-to-right walk that decides island placements AND the byte position
/// of every instruction, in the SAME coordinates (#1331).
///
/// An island only moves code that comes AFTER it, so placements can be decided
/// in a single pass: by the time this reaches instruction `i`, every island
/// before it is already counted in `pos`. That is why the outer fixed point
/// below iterates over BRANCH SIZES only — the island decision is not itself
/// circular, the branch encodings are.
///
/// The flush rule is the one the emit loop used to apply inline, moved here
/// unchanged: if the LAST pooled word would fall outside the 12-bit unsigned
/// `LDR(literal)` window measured from the FIRST pending LDR, the pool must be
/// flushed before this instruction.
///
/// #1830: an island may not be flushed inside the span of a POSITIONAL branch
/// (`positional`, see `island_forbidden_sites`). Where the window would close
/// inside such a span, the flush moves EARLIER, to the last permitted site
/// before it — decided by running the same window test over every element up
/// to the end of the forbidden run. Where no earlier site can serve (the
/// span's own literals would overflow the window inside it), the walk REFUSES
/// rather than place an island the branch would land in.
///
/// Returns (position of each instruction, instruction index -> pooled words
/// flushed immediately before it).
fn island_walk(
    instrs: &[ArmInstruction],
    encoder: &ArmEncoder,
    enabled: bool,
    positional: &[bool],
) -> Result<(Vec<usize>, std::collections::BTreeMap<usize, usize>), String> {
    let mut positions = Vec::with_capacity(instrs.len());
    let mut islands = std::collections::BTreeMap::new();
    let mut pending: Vec<usize> = Vec::new();
    let mut pos: usize = 0;

    let sizes: Vec<usize> = instrs
        .iter()
        .map(|instr| {
            encoder
                .encode(&instr.op)
                .map(|e| e.len())
                .map_err(|e| format!("island-walk size probe failed: {}", e))
        })
        .collect::<Result<_, _>>()?;
    let forbidden = if enabled {
        island_forbidden_sites(&sizes, positional, instrs)
    } else {
        vec![false; instrs.len()]
    };

    // Worst case if we DON'T flush before an element of `size` at `at`: it
    // lands, then a branch (<= 4 B) and alignment (<= 3 B) precede the words.
    // Same arithmetic the emit loop used, in the same coordinates.
    let window_closes = |at: usize, size: usize, first: usize, words: usize| -> bool {
        let start = at + size + 4;
        let pad = (4 - (start % 4)) % 4;
        let last_word = (start + pad + 4 * (words - 1)) as u32;
        let aligned_pc = ((first + 4) & !3usize) as u32;
        last_word.saturating_sub(aligned_pc) > 0xFFF
    };

    for (i, instr) in instrs.iter().enumerate() {
        let size = sizes[i];

        if enabled && !pending.is_empty() {
            if forbidden[i] {
                // The run's first permitted site already looked ahead through
                // this element; reaching a closing window here means no site
                // could serve it. Refuse rather than land a branch in a pool.
                if window_closes(pos, size, pending[0], pending.len()) {
                    return Err(format!(
                        "literal-pool island (#345/#1830): the 4 KB LDR(literal) \
                         window closes at instruction {} inside the span of a \
                         positional branch, and no island site before the span \
                         can hold the pending literal(s). An island there would \
                         move the branch's target. Refusing to emit a branch \
                         that lands inside a literal pool.",
                        i
                    ));
                }
            } else {
                // Look ahead through the forbidden run that follows: the next
                // site after this one is past its end, so the window must hold
                // until then. With no forbidden run this is exactly the
                // single-element test the walk always applied.
                let mut closes = false;
                let mut at = pos;
                let mut words = pending.len();
                let mut j = i;
                loop {
                    if window_closes(at, sizes[j], pending[0], words) {
                        closes = true;
                        break;
                    }
                    if matches!(instrs[j].op, ArmOp::LdrSym { .. }) {
                        words += 1;
                    }
                    at += sizes[j];
                    j += 1;
                    if j >= instrs.len() || !forbidden[j] {
                        break;
                    }
                }
                if closes {
                    let n = pending.len();
                    let (b, pad2) = island_branch_over(pos, n, encoder)?;
                    islands.insert(i, n);
                    pos += b.len() + pad2 + 4 * n;
                    pending.clear();
                }
            }
        }

        positions.push(pos);
        // The LDR this instruction IS registers only AFTER the decision above,
        // exactly as the emit loop pushes it below the flush. That ordering is
        // what makes "a pool can never precede the LDR it serves" structural.
        if matches!(instr.op, ArmOp::LdrSym { .. }) {
            pending.push(pos);
        }
        pos += size;
    }
    Ok((positions, islands))
}

/// RQ-73-ISLANDPASS (#1331): ONE fixed point over branch offsets AND literal
/// island placement.
///
/// THE DEFECT THIS CLOSES. Branch offsets used to be byte-resolved BEFORE the
/// encode loop, and islands were then inserted DURING it. An island between a
/// branch and its target moves the target and not the branch, by exactly the
/// island's size. v0.72 could only REFUSE such placements (loudly, which was
/// right) — so a 4 KB+ function with any control flow spanning its pool did not
/// compile at all. That is cpetig's #1331.
///
/// WHY IT NEEDS A FIXED POINT AND NOT AN ADJUSTMENT. Islands change sizes,
/// which change positions, which change which branches need 32-bit encodings,
/// which change sizes again. That is LLVM's `ARMConstantIslandPass` shape.
/// Note what is and is NOT circular here: an island only moves code AFTER it,
/// so `island_walk` decides every placement in ONE left-to-right pass. The
/// iteration below exists for the BRANCH ENCODINGS, exactly as it always did —
/// the loop is unchanged in kind, it just now walks island-inclusive positions.
///
/// Returns the resolved stream and `instruction index -> pooled words to flush
/// immediately before it`. The emit loop CONSUMES that map instead of deciding
/// anything itself, which is what makes one answer rather than two.
fn place_literal_islands_fixedpoint(
    arm_instrs: Vec<ArmInstruction>,
    encoder: &ArmEncoder,
    islands_enabled: bool,
    positional: &[bool],
) -> Result<
    (
        Vec<ArmInstruction>,
        std::collections::BTreeMap<usize, usize>,
    ),
    String,
> {
    use std::collections::HashMap;
    use synth_synthesis::Condition;

    enum BKind {
        Cond(Condition),
        Uncond,
    }
    // Record each label branch ONCE — indices are stable across iterations.
    let mut branches: Vec<(usize, BKind, String)> = Vec::new();
    for (i, instr) in arm_instrs.iter().enumerate() {
        match &instr.op {
            ArmOp::Bcc { cond, label } => branches.push((i, BKind::Cond(*cond), label.clone())),
            ArmOp::Bhs { label } => branches.push((i, BKind::Cond(Condition::HS), label.clone())),
            ArmOp::Blo { label } => branches.push((i, BKind::Cond(Condition::LO), label.clone())),
            ArmOp::B { label } => branches.push((i, BKind::Uncond, label.clone())),
            _ => {}
        }
    }
    if branches.is_empty() {
        // No label branches, but islands may still be needed — a 4 KB+
        // straight-line function is exactly the #345 case. Walk once.
        let (_, islands) = island_walk(&arm_instrs, encoder, islands_enabled, positional)?;
        return Ok((arm_instrs, islands));
    }

    let mut resolved = arm_instrs;
    let mut islands = std::collections::BTreeMap::new();
    // Sizes only grow (16→32-bit), so this converges quickly; cap for safety.
    // The cap is now load-bearing in a second way: with islands in the loop a
    // pathological oscillation is conceivable, and a NON-converging placement
    // must be a loud error rather than whatever the last iteration happened to
    // hold. `converged` below is that guard.
    let mut converged = false;
    for _ in 0..16 {
        // 1. Byte position of each instruction, ISLAND-INCLUSIVE. This is the
        //    whole change: the positions branches are resolved against are the
        //    ones the emitted stream will actually have.
        let (pos_usize, islands_now) =
            island_walk(&resolved, encoder, islands_enabled, positional)?;
        let positions: Vec<i64> = pos_usize.iter().map(|&p| p as i64).collect();
        islands = islands_now;
        // 2. Label name -> byte position (owned keys so the borrow ends here).
        let mut labels: HashMap<String, i64> = HashMap::new();
        for (i, instr) in resolved.iter().enumerate() {
            if let ArmOp::Label { name } = &instr.op {
                labels.insert(name.clone(), positions[i]);
            }
        }
        // 3. Rewrite each branch to its byte-accurate offset.
        let mut changed = false;
        for (idx, kind, label) in &branches {
            // A label not defined locally is an EXTERNAL target (e.g.
            // `Trap_Handler` resolved by a relocation / the vector table). Leave
            // such branches as their placeholder for the existing relocation
            // path — only local control-flow labels are byte-resolved here.
            let Some(&target) = labels.get(label) else {
                continue;
            };
            // Encoder consumes the field as (target - branch - 4) / 2 halfwords.
            // Positions are always even, so this division is exact.
            let halfword_offset = ((target - positions[*idx] - 4) / 2) as i32;
            let new_op = match kind {
                BKind::Cond(c) => ArmOp::BCondOffset {
                    cond: *c,
                    offset: halfword_offset,
                },
                BKind::Uncond => ArmOp::BOffset {
                    offset: halfword_offset,
                },
            };
            if resolved[*idx].op != new_op {
                resolved[*idx].op = new_op;
                changed = true;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return Err(
            "literal-island placement (#1331) did not reach a fixed point in 16 \
             iterations — branch sizes and island positions are oscillating. \
             Refusing to emit a stream whose branch offsets were never stable."
                .to_string(),
        );
    }
    Ok((resolved, islands))
}

/// The pre-#1331 entry point, preserved for callers that only want branch
/// resolution. Delegates with islands OFF so there is ONE implementation of the
/// branch fixed point rather than two that can drift.
fn resolve_label_branches(
    arm_instrs: Vec<ArmInstruction>,
    encoder: &ArmEncoder,
) -> Result<Vec<ArmInstruction>, String> {
    Ok(place_literal_islands_fixedpoint(arm_instrs, encoder, false, &[])?.0)
}

/// SC-5 branch-target boundary gate (#740, #930): every emitted branch target
/// must be a member of the instruction-start set of the final stream.
///
/// "Branch offset calculation shall account for Thumb instruction alignment
/// and variable instruction widths" (`safety/stpa/system-constraints.yaml`
/// SC-5). Thumb-2 mixes 16- and 32-bit encodings, so an off-by-one-halfword
/// target lands on the SECOND halfword of a wide instruction and the CPU
/// executes a halfword that was never an instruction — silent garbage, exit 0
/// (#930: the skipped `movw` left the `br_if` condition register at its reset
/// value). Both known escapes of that sentence were of this class: #740
/// (`B<cond>.W` T3 offset halved) and #930 (inner-block end label never
/// emitted, `b #0` placeholder). The encoder knows where every instruction
/// starts, so a target outside that set is a hard error here rather than
/// silent garbage on target.
///
/// Runs on the FINAL Thumb-2 stream for BOTH codegen paths — the direct
/// (`select_with_stack`, label branches byte-resolved above) and the optimized
/// (`optimizer_bridge`, numeric `BOffset`/`BCondOffset` pre-resolved inline) —
/// since both funnel through this encode pipeline. Two checks, jointly total
/// over local control flow:
///
/// 1. every numeric branch target is in the instruction-start set;
/// 2. no LOCAL (`.L`-prefixed) label branch survives unresolved — the resolver
///    deliberately skips labels it cannot find because an external target
///    (`Trap_Handler`, `func_N`) is legitimately absent and patched by
///    relocation, but a `.L` label is only ever defined in this same stream,
///    so an unresolved one is a dropped label (#930), not an external.
///
/// A32 (Cortex-R5) branches do not flow through this gate: they are resolved
/// in A32 word units by `resolve_a32_branches` and gated by
/// `validate_a32_branch_targets` (#1639).
fn validate_branch_targets(
    instrs: &[ArmInstruction],
    encoder: &ArmEncoder,
    islands_enabled: bool,
    positional: &[bool],
) -> Result<(), String> {
    use std::collections::HashSet;

    // Byte position of each element (`Label` encodes to 0 bytes, so a label's
    // position is exactly the start of the instruction that follows it).
    //
    // RQ-73-ISLANDPASS (#1331): ISLAND-INCLUSIVE, via the same walk the branch
    // offsets were resolved against. This gate previously sized the stream
    // itself, island-free, and that is not a coordinate system the emitted
    // object ever has once a pool is placed inline — it FALSE-REJECTED a
    // correctly-resolved spanning branch ("targets 0x26c2, which is not an
    // instruction start"). A gate and the thing it gates must measure in the
    // same units; sharing `island_walk` is what guarantees they do.
    let (pos_usize, _) = island_walk(instrs, encoder, islands_enabled, positional)?;
    let positions: Vec<i64> = pos_usize.iter().map(|&p| p as i64).collect();
    let starts: HashSet<i64> = positions.iter().copied().collect();

    for (i, instr) in instrs.iter().enumerate() {
        let offset = match &instr.op {
            ArmOp::BOffset { offset } => *offset,
            ArmOp::BCondOffset { offset, .. } => *offset,
            ArmOp::B { label }
            | ArmOp::Bcc { label, .. }
            | ArmOp::Bhs { label }
            | ArmOp::Blo { label }
                if label.starts_with(".L") =>
            {
                return Err(format!(
                    "SC-5 branch-target gate: local branch label '{}' is not \
                     defined anywhere in the emitted stream (branch at byte \
                     offset 0x{:x}). A `.L` label is only ever defined locally, \
                     so this is a dropped label (the #930 class) — the branch \
                     would encode as a `b #0` placeholder and land \
                     mid-instruction. Refusing to emit a miscompiled object.",
                    label, positions[i]
                ));
            }
            _ => continue,
        };
        // Thumb branch semantics: target = branch_pc + 4 + 2*offset.
        let target = positions[i] + 4 + 2 * offset as i64;
        if !starts.contains(&target) {
            return Err(format!(
                "SC-5 branch-target gate: branch at byte offset 0x{:x} targets \
                 0x{:x}, which is not an instruction boundary (instruction-start \
                 set violation — the target lands mid-instruction, the \
                 #740/#930 class). Refusing to emit a miscompiled object.",
                positions[i], target
            ));
        }
    }
    Ok(())
}

/// The shared out-of-bounds trap of the `--safety-bounds software` guards
/// (`OOB_TRAP_LABEL: UDF`, appended by the direct selector) is entered ONLY by
/// a guard's branch: it is a single `UDF` whose predecessor in the FINAL
/// stream — after every post-selection pass — cannot fall through. A pad some
/// later pass made reachable by fall-through would trap a path wasm does not
/// trap, so that stream is refused. A branch to a pad that is not there is
/// refused here by name (the SC-5 gate would refuse it too, as a dropped
/// `.L` label).
fn validate_oob_trap_pad(instrs: &[ArmInstruction]) -> Result<(), String> {
    use synth_synthesis::instruction_selector::{OOB_TRAP_LABEL, ends_without_fall_through};
    let pads: Vec<usize> = instrs
        .iter()
        .enumerate()
        .filter(|(_, i)| matches!(&i.op, ArmOp::Label { name } if name == OOB_TRAP_LABEL))
        .map(|(i, _)| i)
        .collect();
    let branches = instrs.iter().any(|i| {
        matches!(
            &i.op,
            ArmOp::Bcc { label, .. } | ArmOp::B { label } | ArmOp::Bhs { label } | ArmOp::Blo { label }
                if label == OOB_TRAP_LABEL
        )
    });
    let refuse = |why: &str| {
        Err(format!(
            "software bounds guard: {why} — refusing to emit a function whose              out-of-bounds trap is not exactly the guards' branch target"
        ))
    };
    match pads.as_slice() {
        [] if branches => refuse("a guard branches to the shared trap, which is not in the stream"),
        [] => Ok(()),
        [i] => {
            if !matches!(instrs.get(i + 1).map(|x| &x.op), Some(ArmOp::Udf { .. })) {
                return refuse("the shared trap label is not followed by its UDF");
            }
            if *i == 0 || !ends_without_fall_through(&instrs[i - 1].op) {
                return refuse("the instruction before the shared trap can fall through into it");
            }
            Ok(())
        }
        _ => refuse("the shared trap is defined more than once"),
    }
}

/// The Thumb-2 branch tail of `compile_wasm_to_arm`: resolve label branches
/// and literal islands in one fixed point, then gate every branch.
///
/// Extracted (RQ-90-BRLANDING, #1656) so the production sequence is the one a
/// test drives: before, `validate_estimated_branch_landings` was reachable
/// only from inside `compile_wasm_to_arm`, no test exercised it, and deleting
/// its call turned nothing red. `estimator_resolved` is set when `ir_to_arm`
/// produced the stream, i.e. its numeric branches were sized by
/// `estimate_arm_byte_size`.
fn resolve_and_gate_thumb2_branches(
    arm_instrs: Vec<ArmInstruction>,
    estimator_resolved: bool,
    encoder: &ArmEncoder,
    islands_enabled: bool,
) -> Result<
    (
        Vec<ArmInstruction>,
        std::collections::BTreeMap<usize, usize>,
    ),
    String,
> {
    // #1206: snapshot the estimator's layout of the optimized path's numeric
    // branches BEFORE the fixed point, so the landing check below can compare
    // the instruction each branch was resolved to against the instruction it
    // actually reaches in the real-encoder layout.
    let estimated = estimator_resolved.then(|| EstimatedBranches::snapshot(&arm_instrs));
    // #1830: the producers' positional branches, read BEFORE the fixed point
    // rewrites label branches into the same ops. The placement and both gates
    // take this one mask, so all three walk the same island layout.
    let positional = positional_branch_mask(&arm_instrs);
    let (resolved, islands) =
        place_literal_islands_fixedpoint(arm_instrs, encoder, islands_enabled, &positional)?;
    if let Some(estimated) = &estimated {
        validate_estimated_branch_landings(
            estimated,
            &resolved,
            encoder,
            islands_enabled,
            &positional,
        )?;
    }
    // SC-5 (#740/#930): hard-gate every branch target onto the
    // instruction-start set of the final stream — both codegen paths
    // funnel through here. See `validate_branch_targets`.
    validate_branch_targets(&resolved, encoder, islands_enabled, &positional)?;
    Ok((resolved, islands))
}

/// PROTOTYPE (#1856, opt-in via `SYNTH_OUTLINE_TRAPS`): move every inline
/// trap out of the in-range path.
///
/// Every trap guard the producers emit is the positional pair
/// `B<c> +0; UDF #imm`: the branch SKIPS the trap when the check passes, so
/// the common, in-range path takes a branch (1 + P cycles on Cortex-M3/M4,
/// which have no predictor) and the trap sits on the fall-through. This pass
/// rewrites each pair to `B<!c> trap_k` and moves `UDF #imm` to the end of the
/// function, one trap per guard (each keeps its own address and source line),
/// so the in-range path falls through a not-taken branch.
///
/// Semantics are unchanged by construction: the pair executes `UDF` exactly
/// when `!c` holds, and so does the rewrite; nothing else in the stream moves
/// relative to its successors. To do that the pass first turns EVERY
/// positional branch of the stream into a label branch, because removing the
/// `UDF` from the middle would shift their baked byte displacements. Each
/// target is resolved in the island-free layout the producer baked it in
/// (and, for the optimized path, cross-checked against the size estimator it
/// was resolved with, the #1206 check); the label fixed point then re-resolves
/// everything against the final layout.
///
/// Fail-safe: when any positional branch does not resolve to exactly one
/// instruction start, or when anything targets a `UDF` it would move, the
/// stream is returned UNCHANGED (`None`), never partially rewritten.
fn outline_trap_guards(
    instrs: &[ArmInstruction],
    estimator_resolved: bool,
    encoder: &ArmEncoder,
) -> Result<Option<Vec<ArmInstruction>>, String> {
    let n = instrs.len();
    let mut real = Vec::with_capacity(n + 1);
    let mut est = Vec::with_capacity(n + 1);
    let (mut p, mut q) = (0i64, 0i64);
    for ins in instrs {
        real.push(p);
        est.push(q);
        p += encoder
            .encode(&ins.op)
            .map_err(|e| format!("outline-traps size probe failed: {e}"))?
            .len() as i64;
        q += match &ins.op {
            ArmOp::Label { .. } => 0,
            op => synth_synthesis::estimate_arm_byte_size(op) as i64,
        };
    }
    real.push(p);
    est.push(q);

    // Every positional branch -> the index of the instruction it lands on
    // (`n` = the end of the function).
    let mut target_of: Vec<Option<usize>> = vec![None; n];
    let mut any_guard = false;
    for (i, ins) in instrs.iter().enumerate() {
        let offset = match &ins.op {
            ArmOp::BOffset { offset } | ArmOp::BCondOffset { offset, .. } => *offset as i64,
            _ => continue,
        };
        // Thumb branch semantics: target = branch_pc + 4 + 2*offset.
        let real_target = real[i] + 4 + 2 * offset;
        let est_target = est[i] + 4 + 2 * offset;
        let landing: Vec<usize> = (0..=n)
            .filter(|&j| real[j] == real_target && (!estimator_resolved || est[j] == est_target))
            .collect();
        // Several indices share a position only across zero-size labels;
        // the first is the one a label placed before it must precede.
        let Some(&j) = landing.first() else {
            return Ok(None);
        };
        target_of[i] = Some(j);
        if matches!(ins.op, ArmOp::BCondOffset { offset: 0, .. })
            && j == i + 2
            && matches!(instrs.get(i + 1).map(|x| &x.op), Some(ArmOp::Udf { .. }))
        {
            any_guard = true;
        }
    }
    if !any_guard {
        return Ok(None);
    }

    // Which `UDF`s move: those right after an offset-0 skip that lands past them.
    let mut guard_at = vec![false; n];
    for i in 0..n {
        if let ArmOp::BCondOffset { offset: 0, .. } = instrs[i].op
            && target_of[i] == Some(i + 2)
            && matches!(instrs.get(i + 1).map(|x| &x.op), Some(ArmOp::Udf { .. }))
        {
            guard_at[i] = true;
        }
    }
    // A branch landing ON a moved `UDF` would lose its target: refuse the pass.
    for i in 0..n {
        if let Some(j) = target_of[i]
            && j > 0
            && guard_at[j - 1]
            && !guard_at[i]
        {
            return Ok(None);
        }
    }

    let mut wanted = vec![false; n + 1];
    for (i, t) in target_of.iter().enumerate() {
        if let Some(j) = t
            && !guard_at[i]
        {
            wanted[*j] = true;
        }
    }
    let land = |j: usize| format!(".Lsynth_ot_{j}");
    let trap = |i: usize| format!(".Lsynth_trap_{i}");
    let line_at = |j: usize| instrs.get(j).or(instrs.last()).and_then(|x| x.source_line);

    let mut out = Vec::with_capacity(n + 8);
    let mut traps = Vec::new();
    let mut i = 0;
    while i < n {
        if wanted[i] {
            out.push(ArmInstruction {
                op: ArmOp::Label { name: land(i) },
                source_line: line_at(i),
            });
        }
        let ins = &instrs[i];
        if guard_at[i] {
            let ArmOp::BCondOffset { cond, .. } = ins.op else {
                unreachable!("guard_at marks only BCondOffset")
            };
            out.push(ArmInstruction {
                op: ArmOp::Bcc {
                    cond: cond.invert(),
                    label: trap(i),
                },
                source_line: ins.source_line,
            });
            traps.push((trap(i), instrs[i + 1].clone()));
            i += 2;
            continue;
        }
        let op = match (&ins.op, target_of[i]) {
            (ArmOp::BOffset { .. }, Some(j)) => ArmOp::B { label: land(j) },
            (ArmOp::BCondOffset { cond, .. }, Some(j)) => ArmOp::Bcc {
                cond: *cond,
                label: land(j),
            },
            (op, _) => op.clone(),
        };
        out.push(ArmInstruction {
            op,
            source_line: ins.source_line,
        });
        i += 1;
    }
    if wanted[n] {
        out.push(ArmInstruction {
            op: ArmOp::Label { name: land(n) },
            source_line: line_at(n),
        });
    }
    // The out-of-line traps sit after the function's last instruction, which
    // is a return or an unconditional branch, so nothing falls into them.
    for (name, udf) in traps {
        out.push(ArmInstruction {
            op: ArmOp::Label { name },
            source_line: udf.source_line,
        });
        out.push(udf);
    }
    Ok(Some(out))
}

/// #1206: the optimized path's numeric branches, as `ir_to_arm` sized them.
///
/// `ir_to_arm` resolves every branch displacement by summing
/// `synth_synthesis::estimate_arm_byte_size`, a separate hand-written sizing
/// of the Thumb-2 encoder's output (synth-synthesis cannot see the encoder,
/// which lives here).
/// When the mirror under-sizes an instruction inside a branch span, the branch
/// lands on the WRONG INSTRUCTION START — the #1206 back-edge landed 6 bytes
/// short, after the loop's increment, and the loop never terminated. The SC-5
/// gate cannot see that: the wrong target is still an instruction boundary.
struct EstimatedBranches {
    /// Estimated byte position of each instruction, plus the end position.
    est_pos: Vec<i64>,
    /// (instruction index, halfword displacement) of each numeric branch.
    branches: Vec<(usize, i32)>,
}

impl EstimatedBranches {
    fn snapshot(instrs: &[ArmInstruction]) -> Self {
        let mut est_pos = Vec::with_capacity(instrs.len() + 1);
        let mut branches = Vec::new();
        let mut cur = 0i64;
        for (i, ins) in instrs.iter().enumerate() {
            est_pos.push(cur);
            cur += match &ins.op {
                ArmOp::Label { .. } => 0,
                op => synth_synthesis::estimate_arm_byte_size(op) as i64,
            };
            if let ArmOp::BOffset { offset } | ArmOp::BCondOffset { offset, .. } = &ins.op {
                branches.push((i, *offset));
            }
        }
        est_pos.push(cur);
        Self { est_pos, branches }
    }
}

/// #1206: every estimator-resolved branch must reach, in the REAL-ENCODER
/// layout of the stream that is emitted, the instruction it was resolved to.
///
/// This derives the check from the shipped bytes rather than trusting the
/// mirror: positions come from `island_walk`, the walk the emit loop obeys,
/// so a mirror drift on ANY op — including one outside the exhaustive
/// `estimator_encoder_agreement` sweep's domain — refuses the compile instead
/// of shipping a branch to the wrong instruction. Instruction indices are
/// stable across the label/island fixed point (it rewrites ops in place).
fn validate_estimated_branch_landings(
    estimated: &EstimatedBranches,
    resolved: &[ArmInstruction],
    encoder: &ArmEncoder,
    islands_enabled: bool,
    positional: &[bool],
) -> Result<(), String> {
    if estimated.branches.is_empty() {
        return Ok(());
    }
    let n = resolved.len();
    if estimated.est_pos.len() != n + 1 {
        return Err(format!(
            "#1206 branch-landing check: the stream changed length across label \
             resolution ({} -> {n} instructions) — refusing to emit unchecked branches",
            estimated.est_pos.len() - 1
        ));
    }
    let (pos, _) = island_walk(resolved, encoder, islands_enabled, positional)?;
    let mut real: Vec<i64> = pos.iter().map(|&p| p as i64).collect();
    let end = match resolved.last() {
        Some(last) => {
            let len = encoder
                .encode(&last.op)
                .map_err(|e| format!("#1206 branch-landing size probe failed: {e}"))?
                .len();
            real.last().copied().unwrap_or(0) + len as i64
        }
        None => 0,
    };
    real.push(end);
    for &(i, offset) in &estimated.branches {
        // Thumb branch semantics: target = branch_pc + 4 + 2*offset.
        let est_target = estimated.est_pos[i] + 4 + 2 * offset as i64;
        let real_target = real[i] + 4 + 2 * offset as i64;
        let intended: Vec<usize> = (0..=n)
            .filter(|&j| estimated.est_pos[j] == est_target)
            .collect();
        if intended.iter().any(|&j| real[j] == real_target) {
            continue;
        }
        let (lo, hi) = match intended.first() {
            Some(&j) if j > i => (i, j),
            Some(&j) => (j, i),
            None => (i, i),
        };
        let drift: Vec<String> = (lo..hi.min(n))
            .filter_map(|k| {
                let est = estimated.est_pos[k + 1] - estimated.est_pos[k];
                let got = real[k + 1] - real[k];
                (est != got).then(|| format!("{:?} sized {est}, encodes {got}", resolved[k].op))
            })
            .collect();
        return Err(format!(
            "#1206 branch-landing check: the optimized-path branch at byte 0x{:x} was \
             resolved against the size estimator to {} but reaches 0x{real_target:x} in \
             the encoded stream — the estimator mis-sizes an instruction it spans ({}). \
             Refusing to emit a branch to the wrong instruction.",
            real[i],
            match intended.first() {
                Some(&j) => format!("instruction {j} (0x{:x})", real[j]),
                None => format!("estimated byte 0x{est_target:x}, not an instruction start"),
            },
            if drift.is_empty() {
                "no per-instruction drift found inside the span".to_string()
            } else {
                drift.join("; ")
            }
        ));
    }
    Ok(())
}

/// #1639 / #1641: resolve every A32 branch to its A32 word displacement.
///
/// UNITS. The A32 `BOffset`/`BCondOffset` encoder arms read the offset field
/// as `(target - branch) / 4` WORDS and subtract 2 themselves for the PC+8
/// pipeline offset, so `imm24 = (target - (branch + 8)) / 4`. The Thumb-2
/// resolver (`place_literal_islands_fixedpoint`) and every numeric-offset
/// PRODUCER in the selectors (div/rem trap guards, `--safety-bounds software`
/// guards, the optimized path's pre-resolved branches) write the field in
/// THUMB units, `(target - branch - 4) / 2` halfwords, sized against Thumb
/// encodings. Neither may reach the A32 encoder unconverted:
///
/// * a LABEL branch (`B`/`Bcc`/`Bhs`/`Blo`) is resolved against the A32 byte
///   position of its `.L` label. A32 is fixed-width, so no fixed point is
///   needed: a branch is 4 bytes whatever its displacement.
/// * a NUMERIC branch is RETARGETED: its Thumb-unit offset is decoded into a
///   target INSTRUCTION INDEX by walking the span with the real Thumb-2
///   encoder's sizes (the geometry its producer wrote it against, and the one
///   `validate_branch_targets` proves on Thumb), then re-expressed as the A32
///   word distance to that same instruction. A Thumb target that is not an
///   instruction boundary, or a span whose Thumb size is not fixed (it crosses
///   an unresolved label branch, whose Thumb size the Thumb fixed point would
///   decide), is a hard error rather than a guess.
///
/// Thumb geometry is read from the INPUT stream, a frozen snapshot: a numeric
/// branch already rewritten to A32 units would size differently under the
/// Thumb encoder, so no span walk ever sees a rewritten op.
fn resolve_a32_branches(
    instrs: Vec<ArmInstruction>,
    a32: &ArmEncoder,
    thumb: &ArmEncoder,
) -> Result<Vec<ArmInstruction>, String> {
    use std::collections::HashMap;
    use synth_synthesis::Condition;

    let n = instrs.len();
    // A32 byte position of every element, plus the end of the stream.
    let mut apos: Vec<i64> = Vec::with_capacity(n + 1);
    let mut p: i64 = 0;
    for ins in &instrs {
        apos.push(p);
        let len = a32
            .encode(&ins.op)
            .map_err(|e| format!("A32 branch resolution (#1639): size probe failed: {}", e))?
            .len() as i64;
        if len % 4 != 0 {
            return Err(format!(
                "A32 branch resolution (#1639): {:?} encodes to {} bytes, not a \
                 whole number of A32 words",
                ins.op, len
            ));
        }
        p += len;
    }
    apos.push(p);

    let mut labels: HashMap<&str, usize> = HashMap::new();
    for (i, ins) in instrs.iter().enumerate() {
        if let ArmOp::Label { name } = &ins.op
            && labels.insert(name.as_str(), i).is_some()
        {
            return Err(format!(
                "A32 branch resolution (#1639): label '{}' is defined twice; a \
                 branch to it has no single target. Refusing to guess.",
                name
            ));
        }
    }

    let is_label_branch = |op: &ArmOp| {
        matches!(
            op,
            ArmOp::B { .. } | ArmOp::Bcc { .. } | ArmOp::Bhs { .. } | ArmOp::Blo { .. }
        )
    };
    let mut tsize_cache: Vec<Option<i64>> = vec![None; n];
    let mut tsize = |k: usize| -> Result<i64, String> {
        if let Some(s) = tsize_cache[k] {
            return Ok(s);
        }
        if is_label_branch(&instrs[k].op) {
            return Err(format!(
                "A32 branch resolution (#1639): a numeric (Thumb-unit) branch \
                 spans the unresolved label branch {:?}, whose Thumb size is \
                 decided by the Thumb fixed point, not fixed. The span's Thumb \
                 geometry is ambiguous; refusing to retarget it.",
                instrs[k].op
            ));
        }
        let s = thumb
            .encode(&instrs[k].op)
            .map_err(|e| {
                format!(
                    "A32 branch resolution (#1639): {:?} inside a numeric branch \
                     span has no Thumb-2 size ({}), so the producer's Thumb-unit \
                     offset cannot be decoded",
                    instrs[k].op, e
                )
            })?
            .len() as i64;
        tsize_cache[k] = Some(s);
        Ok(s)
    };

    let mut out = instrs.clone();
    for i in 0..n {
        let target_idx = match &instrs[i].op {
            ArmOp::BOffset { offset } | ArmOp::BCondOffset { offset, .. } => {
                // Thumb semantics: target = branch + 4 + 2*offset.
                let own = tsize(i)?;
                let delta = 4 + 2 * (*offset as i64);
                let mut k;
                let mut rel;
                if delta >= own {
                    k = i + 1;
                    rel = own;
                    while rel < delta {
                        if k >= n {
                            return Err(format!(
                                "A32 branch resolution (#1639): numeric branch at \
                                 index {} (Thumb offset {}) targets past the end \
                                 of the function",
                                i, offset
                            ));
                        }
                        rel += tsize(k)?;
                        k += 1;
                    }
                } else if delta == 0 {
                    k = i;
                    rel = 0;
                } else if delta > 0 {
                    return Err(format!(
                        "A32 branch resolution (#1639): numeric branch at index {} \
                         (Thumb offset {}) targets the middle of itself",
                        i, offset
                    ));
                } else {
                    k = i;
                    rel = 0;
                    while rel > delta {
                        if k == 0 {
                            return Err(format!(
                                "A32 branch resolution (#1639): numeric branch at \
                                 index {} (Thumb offset {}) targets before the \
                                 start of the function",
                                i, offset
                            ));
                        }
                        k -= 1;
                        rel -= tsize(k)?;
                    }
                }
                if rel != delta {
                    return Err(format!(
                        "A32 branch resolution (#1639): numeric branch at index {} \
                         (Thumb offset {}) does not land on a Thumb instruction \
                         boundary, so it names no instruction to retarget to",
                        i, offset
                    ));
                }
                k
            }
            ArmOp::B { label }
            | ArmOp::Bcc { label, .. }
            | ArmOp::Bhs { label }
            | ArmOp::Blo { label } => match labels.get(label.as_str()) {
                Some(&j) => j,
                // Not defined here: left for `validate_a32_branch_targets`,
                // which refuses it (A32 records no relocation for a label
                // branch, so it would encode as a silent `b pc+8`).
                None => continue,
            },
            _ => continue,
        };
        let word_offset = ((apos[target_idx] - apos[i]) / 4) as i32;
        out[i].op = match &instrs[i].op {
            ArmOp::BOffset { .. } | ArmOp::B { .. } => ArmOp::BOffset {
                offset: word_offset,
            },
            ArmOp::BCondOffset { cond, .. } | ArmOp::Bcc { cond, .. } => ArmOp::BCondOffset {
                cond: *cond,
                offset: word_offset,
            },
            ArmOp::Bhs { .. } => ArmOp::BCondOffset {
                cond: Condition::HS,
                offset: word_offset,
            },
            ArmOp::Blo { .. } => ArmOp::BCondOffset {
                cond: Condition::LO,
                offset: word_offset,
            },
            _ => unreachable!("only branch ops reach the rewrite"),
        };
    }
    Ok(out)
}

/// #1639: the A32 counterpart of `validate_branch_targets`, run on the FINAL
/// A32 stream (after `resolve_a32_branches`). Total over local control flow:
///
/// 1. NO label branch survives. A32 records no relocation for a `B`/`Bcc`
///    to a label, so a survivor encodes as the placeholder `b pc+8` — the
///    exact #1639 miscompile. `.L` or not, it is refused.
/// 2. every numeric target `branch + 4*offset` is an A32 instruction start
///    (or the end of the function), and the encoded `imm24 = offset - 2`
///    fits the signed 24-bit field the encoder would otherwise silently mask.
fn validate_a32_branch_targets(instrs: &[ArmInstruction], a32: &ArmEncoder) -> Result<(), String> {
    use std::collections::HashSet;

    let mut positions: Vec<i64> = Vec::with_capacity(instrs.len());
    let mut p: i64 = 0;
    for ins in instrs {
        positions.push(p);
        p += a32
            .encode(&ins.op)
            .map_err(|e| format!("A32 branch gate (#1639): size probe failed: {}", e))?
            .len() as i64;
    }
    let mut starts: HashSet<i64> = positions.iter().copied().collect();
    starts.insert(p);

    for (i, ins) in instrs.iter().enumerate() {
        let offset = match &ins.op {
            ArmOp::BOffset { offset } | ArmOp::BCondOffset { offset, .. } => *offset as i64,
            ArmOp::B { label }
            | ArmOp::Bcc { label, .. }
            | ArmOp::Bhs { label }
            | ArmOp::Blo { label } => {
                return Err(format!(
                    "A32 branch gate (#1639): branch label '{}' (byte offset \
                     0x{:x}) is not defined in this function and A32 records no \
                     relocation for a label branch — it would encode as a \
                     zero-displacement `b pc+8` placeholder. Refusing to emit a \
                     miscompiled object.",
                    label, positions[i]
                ));
            }
            _ => continue,
        };
        let imm24 = offset - 2;
        if !(-(1i64 << 23)..(1i64 << 23)).contains(&imm24) {
            return Err(format!(
                "A32 branch gate (#1639): branch at byte offset 0x{:x} needs a \
                 displacement of {} words, outside the signed 24-bit B field",
                positions[i], imm24
            ));
        }
        let target = positions[i] + 4 * offset;
        if !starts.contains(&target) {
            return Err(format!(
                "A32 branch gate (#1639): branch at byte offset 0x{:x} targets \
                 0x{:x}, which is not an A32 instruction start. Refusing to emit \
                 a miscompiled object.",
                positions[i], target
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use synth_synthesis::{Operand2, Reg};

    /// #539: `i32.const 0; memory.grow m` folds to `memory.size m`; other deltas
    /// (const non-zero, runtime) are left as `memory.grow` (→ the sound fixed-
    /// memory -1). Non-grow ops are untouched, so functions without the idiom are
    /// byte-identical.
    #[test]
    fn test_rewrite_memory_grow_zero_539() {
        // the idiom -> memory.size
        assert_eq!(
            rewrite_memory_grow_zero(&[WasmOp::I32Const(0), WasmOp::MemoryGrow(0)]),
            vec![WasmOp::MemorySize(0)]
        );
        // const non-zero delta: NOT folded
        assert_eq!(
            rewrite_memory_grow_zero(&[WasmOp::I32Const(2), WasmOp::MemoryGrow(0)]),
            vec![WasmOp::I32Const(2), WasmOp::MemoryGrow(0)]
        );
        // runtime delta (no preceding const): NOT folded
        assert_eq!(
            rewrite_memory_grow_zero(&[WasmOp::LocalGet(0), WasmOp::MemoryGrow(0)]),
            vec![WasmOp::LocalGet(0), WasmOp::MemoryGrow(0)]
        );
        // a bare const-0 not feeding a grow is untouched
        assert_eq!(
            rewrite_memory_grow_zero(&[WasmOp::I32Const(0), WasmOp::I32Add]),
            vec![WasmOp::I32Const(0), WasmOp::I32Add]
        );
        // fold is local: surrounding ops preserved, indices past the fold intact
        assert_eq!(
            rewrite_memory_grow_zero(&[
                WasmOp::LocalGet(0),
                WasmOp::I32Const(0),
                WasmOp::MemoryGrow(0),
                WasmOp::I32Add,
            ]),
            vec![WasmOp::LocalGet(0), WasmOp::MemorySize(0), WasmOp::I32Add]
        );
    }

    /// RQ-90-BRLANDING (#1656): the #1206 branch-landing check refuses a
    /// branch the size estimator resolved across an instruction it mis-sizes,
    /// on the SAME helper `compile_wasm_to_arm` calls. Red if
    /// `validate_estimated_branch_landings` is neutered OR its call in
    /// `resolve_and_gate_thumb2_branches` is deleted: the mis-landing below is
    /// an instruction start, so SC-5 alone accepts it (the second control).
    #[test]
    fn test_estimated_branch_landing_refuses_mis_sized_span_1656() {
        use synth_synthesis::Condition;
        let enc = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let mov = || {
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            })
        };
        let umull = ArmOp::Umull {
            rdlo: Reg::R2,
            rdhi: Reg::R3,
            rn: Reg::R0,
            rm: Reg::R1,
        };
        // The planted drift is the estimator's own, not a fake: UMULL has no
        // arm in `estimate_arm_byte_size` (`_ => 2`) and always encodes as a
        // 32-bit Thumb-2 instruction. If the estimator learns UMULL, pick
        // another OffPath op it still mis-sizes.
        assert_eq!(synth_synthesis::estimate_arm_byte_size(&umull), 2);
        assert_eq!(enc.encode(&umull).unwrap().len(), 4);
        assert_eq!(enc.encode(&mov().op).unwrap().len(), 2);
        // Estimator layout: 0 mov | 2 umull | 4 mov | 6 bne | 8 mov.
        // The back-edge to instruction 0 resolved against it:
        // (0 - 6 - 4) / 2 = -5. Real layout: the bne sits at 8 and
        // 8 + 4 - 10 = 2 lands on the UMULL, an instruction start.
        let bne = || {
            ins(ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: -5,
            })
        };
        let drift = vec![mov(), ins(umull.clone()), mov(), bne(), mov()];

        let err = resolve_and_gate_thumb2_branches(drift.clone(), true, &enc, true)
            .expect_err("a branch resolved across a mis-sized UMULL must be refused");
        assert!(err.contains("#1206 branch-landing check"), "{err}");
        assert!(err.contains("instruction 0 (0x0)"), "{err}");
        assert!(err.contains("reaches 0x2"), "{err}");
        assert!(err.contains("Umull"), "{err}");

        // Control 1: the landing check is the ONLY gate that sees it — the
        // same stream, not marked estimator-resolved, passes SC-5.
        assert!(resolve_and_gate_thumb2_branches(drift, false, &enc, true).is_ok());
        // Control 2: no drift in the span, same offset — accepted.
        let exact = vec![mov(), mov(), mov(), bne(), mov()];
        assert!(resolve_and_gate_thumb2_branches(exact, true, &enc, true).is_ok());
    }

    /// #1830: a literal island is never flushed inside a bounds guard's
    /// positional skip span (`BHS +0; UDF`), whatever the filler length that
    /// walks the window across the guard. The flush moves before the skip
    /// branch and the SC-5 gate passes, UNCHANGED.
    ///
    /// Control: the same streams walked with no positional mask (the pre-fix
    /// placement) put an island inside the span for some filler length, and
    /// SC-5 refuses that — so the gate still rejects a mid-span target and
    /// the fix is the placement, not a wider gate.
    /// #1856 prototype: `outline_trap_guards` turns `B<c> +0; UDF` into
    /// `B<!c> trap` with the `UDF` after the function, and every OTHER
    /// positional branch still reaches the instruction it reached before.
    /// Checked on the resolved stream's real byte positions, not on the ops.
    /// #1856: `trap_branch_indices` reads the EMITTED layout. A branch
    /// qualifies only when its target is a recorded `UDF` and the halfword
    /// there is a Thumb `UDF` encoding.
    #[test]
    fn trap_branch_indices_reads_emitted_udf_1856() {
        use synth_synthesis::Condition;
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        // 0: BEQ +0 (-> 4)   2: NOP   4: UDF #0   6: BNE -4 (-> 2, the NOP)
        let instrs = vec![
            ins(ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 0,
            }),
            ins(ArmOp::Nop),
            ins(ArmOp::Udf { imm: 0 }),
            ins(ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: -4,
            }),
        ];
        let offsets = [Some(0), Some(2), Some(4), Some(6)];
        let code = [0x00, 0xD0, 0x00, 0xBF, 0x00, 0xDE, 0xFC, 0xD1];
        assert_eq!(trap_branch_indices(&instrs, &offsets, &code), vec![0]);
        // Red: the recorded UDF offset holds something else (e.g. a literal
        // island moved it): nothing qualifies.
        let mut moved = code;
        moved[5] = 0xBF;
        assert!(trap_branch_indices(&instrs, &offsets, &moved).is_empty());
        // Red: the halfword is a UDF encoding but no UDF was recorded there.
        let shifted = [Some(0), Some(2), Some(6), Some(8)];
        assert!(trap_branch_indices(&instrs, &shifted, &code).is_empty());
    }

    #[test]
    fn outline_traps_keeps_every_landing_1856() {
        use synth_synthesis::Condition;
        let enc = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let mov = |rd| {
            ins(ArmOp::Mov {
                rd,
                op2: Operand2::Reg(Reg::R1),
            })
        };
        let cmp = || {
            ins(ArmOp::Cmp {
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R12),
            })
        };
        // 0: loop head (marker R5)   1: cmp   2: B<HS> +0   3: UDF #0
        // 4: wide marker (R6)        5: cmp   6: B<LS> +0   7: UDF #1
        // 8: B<NE> back to 0 (positional)   9: BX LR
        let mut s = vec![
            mov(Reg::R5),
            cmp(),
            ins(ArmOp::BCondOffset {
                cond: Condition::HS,
                offset: 0,
            }),
            ins(ArmOp::Udf { imm: 0 }),
            ins(ArmOp::Movw {
                rd: Reg::R6,
                imm16: 0x1234,
            }),
            cmp(),
            ins(ArmOp::BCondOffset {
                cond: Condition::LS,
                offset: 0,
            }),
            ins(ArmOp::Udf { imm: 1 }),
        ];
        let sizes: Vec<i64> = s
            .iter()
            .map(|i| enc.encode(&i.op).unwrap().len() as i64)
            .collect();
        let at8: i64 = sizes.iter().sum();
        // Back to instruction 0: 0 = at8 + 4 + 2*off.
        s.push(ins(ArmOp::BCondOffset {
            cond: Condition::NE,
            offset: ((0 - at8 - 4) / 2) as i32,
        }));
        s.push(ins(ArmOp::Bx { rm: Reg::LR }));

        let out = outline_trap_guards(&s, false, &enc)
            .unwrap()
            .expect("two guards to outline");
        let (resolved, _) = resolve_and_gate_thumb2_branches(out, false, &enc, false).unwrap();
        let (pos, _) = island_walk(&resolved, &enc, false, &[]).unwrap();
        let land = |i: usize| match resolved[i].op {
            ArmOp::BCondOffset { offset, .. } | ArmOp::BOffset { offset } => {
                pos[i] as i64 + 4 + 2 * offset as i64
            }
            ref op => panic!("not a branch: {op:?}"),
        };
        let index_at = |p: i64| {
            (0..resolved.len())
                .find(|&j| pos[j] as i64 == p && !matches!(resolved[j].op, ArmOp::Label { .. }))
                .expect("lands on an instruction start")
        };
        let conds: Vec<(usize, Condition)> = resolved
            .iter()
            .enumerate()
            .filter_map(|(i, x)| match x.op {
                ArmOp::BCondOffset { cond, .. } => Some((i, cond)),
                _ => None,
            })
            .collect();
        assert_eq!(
            conds.iter().map(|c| c.1).collect::<Vec<_>>(),
            vec![Condition::LO, Condition::HI, Condition::NE],
            "both guards inverted, the loop branch untouched"
        );
        // Each guard reaches its own UDF, and both UDFs sit after the BX.
        let bx = resolved
            .iter()
            .position(|x| matches!(x.op, ArmOp::Bx { .. }))
            .unwrap();
        for (k, (i, _)) in conds[..2].iter().enumerate() {
            let t = index_at(land(*i));
            assert!(t > bx, "trap {k} is out of line");
            assert_eq!(resolved[t].op, ArmOp::Udf { imm: k as u8 });
        }
        // No UDF remains between the loop head and the return.
        assert!(
            !resolved[..bx]
                .iter()
                .any(|x| matches!(x.op, ArmOp::Udf { .. }))
        );
        // The back-edge still reaches the R5 marker at the loop head.
        let head = index_at(land(conds[2].0));
        assert!(matches!(resolved[head].op, ArmOp::Mov { rd: Reg::R5, .. }));
    }

    /// #1856 prototype: a branch that lands ON a guard's `UDF` (here, a
    /// second skip that jumps straight to it) would lose its target when the
    /// `UDF` moves, so the pass leaves the function unchanged.
    #[test]
    fn outline_traps_refuses_a_branch_onto_a_trap_1856() {
        use synth_synthesis::Condition;
        let enc = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let s = vec![
            ins(ArmOp::BCondOffset {
                cond: Condition::EQ,
                offset: 0, // 0 + 4 = byte 4: over the next B<c>, onto the UDF
            }),
            ins(ArmOp::BCondOffset {
                cond: Condition::HS,
                offset: 0,
            }),
            ins(ArmOp::Udf { imm: 0 }),
            ins(ArmOp::Bx { rm: Reg::LR }),
        ];
        assert!(outline_trap_guards(&s, false, &enc).unwrap().is_none());
    }

    #[test]
    fn test_island_never_inside_positional_guard_span_1830() {
        use synth_synthesis::Condition;
        let enc = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let mov = || {
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            })
        };
        let cmp = || {
            ins(ArmOp::Cmp {
                rn: Reg::R0,
                op2: Operand2::Reg(Reg::R12),
            })
        };
        let skip = |cond| ins(ArmOp::BCondOffset { cond, offset: 0 });
        let udf = || ins(ArmOp::Udf { imm: 0 });
        let ldr = || {
            ins(ArmOp::LdrSym {
                rd: Reg::R5,
                symbol: "__synth_mem_size_1".into(),
                addend: 0,
            })
        };
        let mut old_refused = 0;
        let mut moved = 0;
        for fill in 2030..2060 {
            let mut s = vec![ldr()];
            s.extend((0..fill).map(|_| mov()));
            let g = s.len();
            s.extend([
                cmp(),
                skip(Condition::HS),
                udf(),
                cmp(),
                skip(Condition::LS),
                udf(),
                mov(),
            ]);
            s.extend((0..8).map(|_| mov()));

            let (resolved, islands) =
                resolve_and_gate_thumb2_branches(s.clone(), false, &enc, true)
                    .unwrap_or_else(|e| panic!("fill {fill}: {e}"));
            assert_eq!(resolved.len(), s.len());
            // The span of `BHS +0` at g+1 is {g+2, g+3}; of `BLS +0` at g+4,
            // {g+5, g+6}. No island may sit before any of them.
            for k in [g + 2, g + 3, g + 5, g + 6] {
                assert!(
                    !islands.contains_key(&k),
                    "fill {fill}: island before element {k}, inside a guard skip span"
                );
            }
            if islands.contains_key(&(g + 1)) || islands.contains_key(&(g + 4)) {
                moved += 1;
            }

            // Pre-fix placement: no positional mask.
            let (old, _) = place_literal_islands_fixedpoint(s.clone(), &enc, true, &[]).unwrap();
            let (_, old_islands) = island_walk(&old, &enc, true, &[]).unwrap();
            if [g + 2, g + 3, g + 5, g + 6]
                .iter()
                .any(|k| old_islands.contains_key(k))
            {
                let err = validate_branch_targets(&old, &enc, true, &[])
                    .expect_err("an island inside the span must stay refused");
                assert!(err.contains("SC-5 branch-target gate"), "{err}");
                old_refused += 1;
            }
        }
        assert!(
            old_refused > 0,
            "no filler length put the pre-fix island inside the guard — the sweep is vacuous"
        );
        assert!(
            moved > 0,
            "no filler length moved the flush before a skip branch"
        );

        // Where no site before the span can serve, the walk refuses: a
        // positional forward branch over a span that itself issues the first
        // literal and outgrows the window.
        let mut s = vec![ins(ArmOp::BOffset { offset: 2100 }), ldr()];
        s.extend((0..2100).map(|_| mov()));
        s.push(mov());
        let err = resolve_and_gate_thumb2_branches(s, false, &enc, true)
            .expect_err("a window that closes inside a positional span has no legal island");
        assert!(err.contains("#1830"), "{err}");
    }

    /// #1639: A32 label branches resolve in A32 WORD units, forward and
    /// backward, and encode to the right `imm24`. Red on main: the A32 arm of
    /// the emit pipeline never resolved labels, so these encoded as
    /// `1a000000` / `ea000000` (`b pc+8`).
    #[test]
    fn test_resolve_a32_label_branches_word_units_1639() {
        use synth_synthesis::Condition;
        let a32 = ArmEncoder::new_arm32();
        let thumb = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let mov = || {
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            })
        };
        // 0 L0 | 0 mov | 4 bne L0 | 8 mov | 12 b L1 | 16 mov | 20 L1 | 20 mov
        let stream = vec![
            ins(ArmOp::Label {
                name: ".L0".to_string(),
            }),
            mov(),
            ins(ArmOp::Bcc {
                cond: Condition::NE,
                label: ".L0".to_string(),
            }),
            mov(),
            ins(ArmOp::B {
                label: ".L1".to_string(),
            }),
            mov(),
            ins(ArmOp::Label {
                name: ".L1".to_string(),
            }),
            mov(),
        ];
        let out = resolve_a32_branches(stream, &a32, &thumb).unwrap();
        // back-edge from 4 to 0: one word back.
        assert_eq!(
            out[2].op,
            ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: -1
            }
        );
        // forward from 12 to 20: two words.
        assert_eq!(out[4].op, ArmOp::BOffset { offset: 2 });
        validate_a32_branch_targets(&out, &a32).unwrap();
        // imm24 = offset - 2. bne at 4: imm24 = -3, target 4 + 8 - 12 = 0.
        // b at 12: imm24 = 0, target 12 + 8 = 20.
        assert_eq!(
            a32.encode(&out[2].op).unwrap(),
            0x1AFF_FFFDu32.to_le_bytes()
        );
        assert_eq!(
            a32.encode(&out[4].op).unwrap(),
            0xEA00_0000u32.to_le_bytes()
        );
    }

    /// #1641 (and the i32 div/rem guards): a selector-written NUMERIC branch is
    /// in Thumb units. `BNE offset 0` over a `udf` means "skip the udf" on
    /// Thumb (pc+4 past a 2-byte branch and a 2-byte udf); on A32 the same
    /// field read as words was a branch to ITSELF (`1afffffe`). Retargeted, it
    /// becomes 2 words: past the 4-byte udf.
    #[test]
    fn test_resolve_a32_numeric_guard_retarget_1641() {
        use synth_synthesis::Condition;
        let a32 = ArmEncoder::new_arm32();
        let thumb = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let stream = vec![
            ins(ArmOp::Cmp {
                rn: Reg::R1,
                op2: Operand2::Imm(0),
            }),
            ins(ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: 0,
            }),
            ins(ArmOp::Udf { imm: 0 }),
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            }),
        ];
        let out = resolve_a32_branches(stream, &a32, &thumb).unwrap();
        assert_eq!(
            out[1].op,
            ArmOp::BCondOffset {
                cond: Condition::NE,
                offset: 2
            }
        );
        validate_a32_branch_targets(&out, &a32).unwrap();
        assert_eq!(
            a32.encode(&out[1].op).unwrap(),
            0x1A00_0000u32.to_le_bytes()
        );
    }

    /// #1639: the A32 gate refuses what the A32 encoder would silently get
    /// wrong — a surviving label branch (`.L` or external: A32 records no
    /// relocation for it), a target that is not an instruction start, and an
    /// imm24 overflow.
    #[test]
    fn test_validate_a32_branch_targets_refusals_1639() {
        let a32 = ArmEncoder::new_arm32();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };
        let mov = || {
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R1),
            })
        };
        for label in [".Lgone", "Trap_Handler"] {
            let s = vec![
                ins(ArmOp::B {
                    label: label.to_string(),
                }),
                mov(),
            ];
            let e = validate_a32_branch_targets(&s, &a32).unwrap_err();
            assert!(e.contains("#1639") && e.contains(label), "{e}");
            // The resolver leaves an undefined label alone; the gate is what
            // refuses it, so a resolve+validate pipeline is refused too.
            let r = resolve_a32_branches(s, &a32, &ArmEncoder::new_thumb2()).unwrap();
            assert!(validate_a32_branch_targets(&r, &a32).is_err());
        }
        // past the end: 0 b | 4 mov | end 8; offset 3 -> 12.
        let past = vec![ins(ArmOp::BOffset { offset: 3 }), mov()];
        let e = validate_a32_branch_targets(&past, &a32).unwrap_err();
        assert!(e.contains("not an A32 instruction start"), "{e}");
        // end of function is a legal target (offset 2 -> 8).
        let end = vec![ins(ArmOp::BOffset { offset: 2 }), mov()];
        validate_a32_branch_targets(&end, &a32).unwrap();
        // imm24 overflow.
        let far = vec![ins(ArmOp::BOffset { offset: 1 << 24 }), mov()];
        let e = validate_a32_branch_targets(&far, &a32).unwrap_err();
        assert!(e.contains("24-bit"), "{e}");
    }

    /// SC-5 (#740/#930): the branch-target boundary gate. Every emitted branch
    /// target must be a member of the instruction-start set of the final
    /// Thumb-2 stream; a `.L`-local label branch surviving unresolved is a
    /// dropped label. Red-first: both rejection arms were written against the
    /// exact #930 stream shape (a `b #0` placeholder whose pc+4 target falls
    /// on the second halfword of a 32-bit `movw`) and fail without the gate.
    #[test]
    fn test_validate_branch_targets_sc5_930() {
        let enc = ArmEncoder::new_thumb2();
        let ins = |op: ArmOp| ArmInstruction {
            op,
            source_line: None,
        };

        // 1. Boundary-valid stream: b over a wide movw onto the mov — OK.
        //    positions: 0 BOffset(2B), 2 Movw(4B), 6 Mov(2B)
        //    target = 0 + 4 + 2*1 = 6 = start of Mov.
        let good = vec![
            ins(ArmOp::BOffset { offset: 1 }),
            ins(ArmOp::Movw {
                rd: Reg::R3,
                imm16: 1,
            }),
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R3),
            }),
        ];
        assert!(validate_branch_targets(&good, &enc, false, &[]).is_ok());

        // 2. The exact #930 shape: `b #0` (offset 0) -> target = pc+4 = 4,
        //    the SECOND halfword of the 4-byte movw spanning 2..6. Hard error.
        let mid = vec![
            ins(ArmOp::BOffset { offset: 0 }),
            ins(ArmOp::Movw {
                rd: Reg::R3,
                imm16: 1,
            }),
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R3),
            }),
        ];
        let err = validate_branch_targets(&mid, &enc, false, &[]).unwrap_err();
        assert!(err.contains("SC-5"), "boundary violation names SC-5: {err}");
        assert!(err.contains("not an instruction boundary"), "{err}");

        // 3. Conditional form of the same violation.
        let mid_cond = vec![
            ins(ArmOp::BCondOffset {
                cond: synth_synthesis::Condition::NE,
                offset: 0,
            }),
            ins(ArmOp::Movw {
                rd: Reg::R3,
                imm16: 1,
            }),
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R3),
            }),
        ];
        assert!(validate_branch_targets(&mid_cond, &enc, false, &[]).is_err());

        // 4. A `.L`-local label branch that was never resolved (the dropped
        //    end label, #930's mechanism) is a hard error even though it
        //    would encode as a well-formed placeholder.
        let dropped = vec![
            ins(ArmOp::B {
                label: ".Lblock_end_3".to_string(),
            }),
            ins(ArmOp::Movw {
                rd: Reg::R3,
                imm16: 1,
            }),
        ];
        let err = validate_branch_targets(&dropped, &enc, false, &[]).unwrap_err();
        assert!(err.contains(".Lblock_end_3"), "{err}");
        assert!(err.contains("dropped label"), "{err}");

        // 5. An EXTERNAL label branch (no `.L` prefix) is legitimately absent
        //    (patched via relocation / vector table) and must NOT trip the
        //    gate — the carve-out that used to swallow #930 stays for real
        //    externals only.
        let external = vec![
            ins(ArmOp::B {
                label: "Trap_Handler".to_string(),
            }),
            ins(ArmOp::Movw {
                rd: Reg::R3,
                imm16: 1,
            }),
        ];
        assert!(validate_branch_targets(&external, &enc, false, &[]).is_ok());

        // 6. Labels are zero-width: a target on a Label position is the start
        //    of the instruction that follows it — OK.
        let labeled = vec![
            ins(ArmOp::BOffset { offset: 1 }),
            ins(ArmOp::Movw {
                rd: Reg::R3,
                imm16: 1,
            }),
            ins(ArmOp::Label {
                name: ".Lend".to_string(),
            }),
            ins(ArmOp::Mov {
                rd: Reg::R0,
                op2: Operand2::Reg(Reg::R3),
            }),
        ];
        assert!(validate_branch_targets(&labeled, &enc, false, &[]).is_ok());
    }

    /// SC-5 (#930) end-to-end at the backend seam: the labels.wast `br_if2`
    /// shape — a `br_if` exiting an enclosing block from inside an `if`, its
    /// value operand a block-that-branches — must COMPILE (the pre-fix
    /// selector dropped the inner block's end label, which the SC-5 gate now
    /// turns into a hard error, so compile success proves the label was
    /// emitted) and every branch in the emitted bytes must land on an
    /// instruction boundary (re-derived from the encoded halfwords, not from
    /// the resolver's own bookkeeping).
    #[test]
    fn test_930_brif2_shape_compiles_and_targets_boundaries() {
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::Block, // $l0 (result i32)
            WasmOp::I32Const(1),
            WasmOp::If,
            WasmOp::Block, // $l1 (result i32)
            WasmOp::I32Const(1),
            WasmOp::Br(0), // br $l1
            WasmOp::End,
            WasmOp::I32Const(1),
            WasmOp::BrIf(1), // br_if $l0
            WasmOp::Drop,
            WasmOp::End, // end if
            WasmOp::I32Const(0),
            WasmOp::End, // end $l0
            WasmOp::End,
        ];
        // RQ-91-MVDROP: the two `(result i32)` blocks carry their arity, as
        // every decoded function does. Without it both were modelled VOID, the
        // `drop` after the `br_if` popped an empty operand stack, and the
        // selector now refuses that (a model under-count, in reachable code).
        let config = CompileConfig {
            current_func_block_arity: vec![(0, 1), (0, 0), (0, 1)],
            ..CompileConfig::default()
        };
        let func = backend
            .compile_function("t", &ops, &config)
            .expect("#930 shape must compile (SC-5 gate passes)");

        // Walk the encoded halfwords: collect instruction starts, then check
        // every narrow/wide B / B<cond> target is a member.
        let code = &func.code;
        let mut starts = std::collections::HashSet::new();
        let mut widths = Vec::new();
        let mut off = 0usize;
        while off + 2 <= code.len() {
            starts.insert(off as i64);
            let hw = u16::from_le_bytes([code[off], code[off + 1]]);
            let wide = (hw & 0xF800) >= 0xE800; // 0b11101/0b11110/0b11111
            widths.push((off, hw, wide));
            off += if wide { 4 } else { 2 };
        }
        for (off, hw, wide) in widths {
            let target = if !wide && (hw & 0xF800) == 0xE000 {
                // T2 B: imm11, halfwords
                let imm = ((hw & 0x7FF) as i32) << 21 >> 21;
                Some(off as i64 + 4 + 2 * imm as i64)
            } else if !wide && (hw & 0xF000) == 0xD000 && (hw & 0x0F00) < 0x0E00 {
                // T1 B<cond>: imm8, halfwords
                let imm = ((hw & 0xFF) as i32) << 24 >> 24;
                Some(off as i64 + 4 + 2 * imm as i64)
            } else {
                None
            };
            if let Some(t) = target {
                assert!(
                    starts.contains(&t),
                    "branch at 0x{off:x} (hw 0x{hw:04x}) targets 0x{t:x}, \
                     not an instruction boundary — the #930 miscompile shape"
                );
            }
        }
    }

    #[test]
    fn test_arm_backend_name() {
        let backend = ArmBackend::new();
        assert_eq!(backend.name(), "arm");
        assert!(backend.is_available());
    }

    #[test]
    fn test_arm_backend_capabilities() {
        let backend = ArmBackend::new();
        let caps = backend.capabilities();
        assert!(!caps.produces_elf);
        assert!(caps.supports_rule_verification);
        assert!(!caps.is_external);
    }

    #[test]
    fn test_compile_add_function() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add];
        let config = CompileConfig::default();

        let result = backend.compile_function("add", &ops, &config);
        assert!(result.is_ok());

        let func = result.unwrap();
        assert_eq!(func.name, "add");
        assert!(!func.code.is_empty());
        assert_eq!(func.wasm_ops, ops);
    }

    /// VCR-DBG-001: the per-instruction source map must cover the function with
    /// monotonic, in-bounds machine offsets, and must not perturb the emitted
    /// code (it is captured at encode time, never serialized here).
    #[test]
    fn test_line_map_is_wellformed_dbg001() {
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        let config = CompileConfig::default();
        let func = backend.compile_function("add", &ops, &config).unwrap();

        // Non-empty, and the first instruction starts at machine offset 0.
        assert!(
            !func.line_map.is_empty(),
            "a non-trivial function captures a source map"
        );
        assert_eq!(func.line_map[0].0, 0, "first instruction at offset 0");

        // Offsets strictly increase by at least one ARM/Thumb instruction (>= 2
        // bytes) and every mapped offset lies inside the emitted `.text`.
        for w in func.line_map.windows(2) {
            assert!(w[1].0 > w[0].0, "instruction offsets strictly increase");
            assert!(
                w[1].0 - w[0].0 >= 2,
                "each ARM/Thumb instruction is >= 2 bytes"
            );
        }
        let last = func.line_map.last().unwrap().0 as usize;
        assert!(
            last < func.code.len(),
            "every mapped offset lies inside .text"
        );

        // The side-table is additive: recompiling is deterministic and the map is
        // consistent with that exact code (capturing it does not alter output).
        let again = backend.compile_function("add", &ops, &config).unwrap();
        assert_eq!(
            again.code, func.code,
            "compilation deterministic; map is additive"
        );
        assert_eq!(again.line_map, func.line_map);
    }

    #[test]
    fn test_count_params() {
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add];
        assert_eq!(count_params(&ops), 2);

        let no_params = vec![WasmOp::I32Const(5), WasmOp::I32Const(3), WasmOp::I32Add];
        assert_eq!(count_params(&no_params), 0);
    }

    /// #457: the declared param count caps the access-pattern inference. The
    /// repro shape `(param i32)(local i32) → p0 + local1` reads local 1 before
    /// any write, so `count_params` infers 2 — with the declared count (1) the
    /// local is reclassified onto the zero-inited frame path instead of being
    /// read from R1 (caller garbage).
    #[test]
    fn declared_param_count_caps_inference_457() {
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        // The inference alone still says 2 (the misclassification this caps).
        assert_eq!(count_params(&ops), 2);

        let backend = ArmBackend::new();
        let inferred = backend
            .compile_function("rbw", &ops, &CompileConfig::default())
            .unwrap();
        let declared = backend
            .compile_function(
                "rbw",
                &ops,
                &CompileConfig {
                    current_func_param_count: Some(1),
                    ..CompileConfig::default()
                },
            )
            .unwrap();
        // The cap is consumed: the declared-count compile reclassifies local 1
        // and must emit different code than the param-misclassified one.
        assert_ne!(
            inferred.code, declared.code,
            "declared param count must reach the selector"
        );
        // The zero-init is present: a 16-bit Thumb `movs rN, #0`
        // (0x2000 | rd<<8 → LE bytes [0x00, 0x20+rd]) somewhere in the body.
        let has_movs_zero = declared
            .code
            .as_chunks::<2>()
            .0
            .iter()
            .any(|h| h[0] == 0x00 && (0x20..=0x27).contains(&h[1]));
        assert!(
            has_movs_zero,
            "declared-count compile must zero-init the read-before-write local; code: {:02x?}",
            declared.code
        );
        // A declared count that matches (or exceeds) the inference changes
        // nothing — byte-identity for every function without rbw locals.
        let matching = backend
            .compile_function(
                "rbw",
                &ops,
                &CompileConfig {
                    current_func_param_count: Some(2),
                    ..CompileConfig::default()
                },
            )
            .unwrap();
        assert_eq!(
            matching.code, inferred.code,
            "declared >= inferred must stay byte-identical"
        );
    }

    /// #970: a CONDITIONALLY-written param must stay a param.
    ///
    /// The read-first heuristic sees `LocalSet(1)` before any `LocalGet(1)` in
    /// LINEAR op order and demotes index 1 — even though the `if` means the
    /// write may not execute at all. `min(referenced, declared)` keeps it.
    /// The RED symptom this pins is not a wrong constant: the demoted local's
    /// first access is a WRITE, so the #457 zero-init skips it and the
    /// fall-through arm reads an UNINITIALISED frame slot (executed evidence:
    /// `scripts/repro/cond_write_param_970_arm_differential.py`).
    #[test]
    fn conditionally_written_param_stays_a_param_970() {
        // (param i32 i32): if (local.get 0) { local.set 1 = 5 }; local.get 1
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::If,
            WasmOp::I32Const(5),
            WasmOp::LocalSet(1),
            WasmOp::End,
            WasmOp::LocalGet(1),
            WasmOp::End,
        ];
        let declared = CompileConfig {
            current_func_param_count: Some(2),
            ..CompileConfig::default()
        };
        // The old rule: index 1 is written before it is read, so it is not
        // counted — this is the undercount that produced the miscompile.
        assert_eq!(
            count_params(&ops),
            1,
            "the read-first heuristic must still undercount (this is the defect)"
        );
        assert_eq!(
            effective_num_params(&ops, &declared),
            2,
            "a conditionally-written param must be counted as a param"
        );
        // The #457 direction is untouched: a genuine non-param local is still
        // clamped away by the declared count.
        let rbw = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        assert_eq!(
            effective_num_params(
                &rbw,
                &CompileConfig {
                    current_func_param_count: Some(1),
                    ..CompileConfig::default()
                }
            ),
            1,
            "#457: a read-before-write non-param local must NOT become a param"
        );
        // Leniency: a body touching only the first few of many declared params
        // still lowers with the small count (the selector homes at most 4 in
        // registers; `min` is what keeps this from becoming `declared`).
        assert_eq!(
            effective_num_params(
                &rbw,
                &CompileConfig {
                    current_func_param_count: Some(12),
                    ..CompileConfig::default()
                }
            ),
            2,
            "declared >> referenced must stay at the referenced count"
        );
        // No declared count: the legacy inference, unchanged (honest residual).
        assert_eq!(
            effective_num_params(&ops, &CompileConfig::default()),
            count_params(&ops)
        );
    }

    #[test]
    fn test_arm_backend_register() {
        let mut registry = synth_core::BackendRegistry::new();
        registry.register(Box::new(ArmBackend::new()));
        assert!(registry.get("arm").is_some());
        assert_eq!(registry.available().len(), 1);
    }

    /// #1696 / #1755 / #1699: a compile that is NOT host-linked
    /// (`relocatable: false`) cannot call an import, on either path. The
    /// optimized path declines every call (it has no call model) and falls
    /// back to the direct selector, which declines an import call instead of
    /// emitting the Meld dispatch stub (index in R0, no arguments). So the
    /// backend returns an error — never code.
    #[test]
    fn test_compile_import_call_without_relocatable_declines_1699() {
        let backend = ArmBackend::new();
        // Func index 0 is an import taking one i32; the caller passes its param.
        let ops = vec![WasmOp::LocalGet(0), WasmOp::Call(0), WasmOp::LocalGet(0)];
        for no_optimize in [true, false] {
            let config = CompileConfig {
                num_imports: 1,
                func_arg_counts: vec![1, 1],
                func_result_counts: vec![0, 1],
                no_optimize,
                ..CompileConfig::default()
            };
            let err = backend
                .compile_function("caller", &ops, &config)
                .expect_err("an import call must not compile for the self-contained image");
            assert!(
                err.to_string().contains("#1699"),
                "no_optimize={no_optimize}: {err}"
            );
        }
    }

    /// Regression test for #197: in `relocatable` mode, an import call must
    /// relocate against the direct `func_N` symbol (rewritten to the wasm field
    /// name by `build_relocatable_elf`), NOT `__meld_dispatch_import`. This is
    /// the ABI half of the #197 fix — without it, a host linker cannot resolve
    /// the call to the real kernel symbol (e.g. `k_spin_lock`).
    #[test]
    fn test_compile_relocatable_import_uses_direct_func_symbol_197() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::Call(0)]; // func 0 is an import
        let config = CompileConfig {
            num_imports: 1,
            relocatable: true,
            ..CompileConfig::default()
        };

        let func = backend
            .compile_function("caller", &ops, &config)
            .expect("relocatable import call compiles");

        assert_eq!(func.relocations.len(), 1);
        assert_eq!(
            func.relocations[0].symbol, "func_0",
            "#197: relocatable import must relocate against func_0 (→ field name), not Meld dispatch"
        );
    }

    #[test]
    fn test_compile_no_imports_no_relocations() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add];
        let config = CompileConfig::default();

        let func = backend.compile_function("add", &ops, &config).unwrap();
        assert!(func.relocations.is_empty());
    }

    /// Regression test for #167: a call to an INTERNAL function
    /// (index `>= num_imports`) must record a relocation against `func_{index}`.
    /// Before the fix, only `__meld_*` (import) BLs were relocated, so
    /// internal `BL func_N` was emitted as an unpatched `bl #0` branching
    /// to a garbage address — making the object non-linkable. This test
    /// would have caught that regression.
    #[test]
    fn test_compile_internal_call_produces_relocation_167() {
        let backend = ArmBackend::new();
        // num_imports = 1, so Call(2) is an INTERNAL call → `BL func_2`.
        let ops = vec![WasmOp::Call(2)];
        let config = CompileConfig {
            num_imports: 1,
            no_optimize: true,
            ..CompileConfig::default()
        };

        let func = backend
            .compile_function("caller", &ops, &config)
            .expect("internal call compiles");

        assert_eq!(
            func.relocations.len(),
            1,
            "an internal call must emit exactly one relocation (#167)"
        );
        assert_eq!(
            func.relocations[0].symbol, "func_2",
            "internal call must relocate against the callee's func_{{index}} symbol (#167)"
        );
    }

    // ─── Phase 1 safety-bounds plumbing for ARM ──────────────────────────

    #[test]
    fn arm_safety_bounds_mpu_emits_same_code_as_none() {
        // Mpu mode must not introduce any inline check on ARM — the MPU
        // handles faults via hardware. The encoded bytes for an i32.load
        // should be identical between None and Mpu.
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        let cfg_none = CompileConfig {
            no_optimize: true,
            ..Default::default()
        };
        let cfg_mpu = CompileConfig {
            no_optimize: true,
            safety_bounds: SafetyBounds::Mpu,
            ..Default::default()
        };
        let n = backend.compile_function("ld", &ops, &cfg_none).unwrap();
        let m = backend.compile_function("ld", &ops, &cfg_mpu).unwrap();
        assert_eq!(
            n.code, m.code,
            "Mpu and None should produce identical ARM bytes (Mpu relies on hardware)"
        );
    }

    #[test]
    fn arm_legacy_bounds_check_still_emits_software_check() {
        // Legacy CLI users with `--bounds-check` should keep getting the
        // software path even though the new SafetyBounds field defaults to None.
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        let cfg_legacy = CompileConfig {
            no_optimize: true,
            bounds_check: true,
            ..Default::default()
        };
        let cfg_software = CompileConfig {
            no_optimize: true,
            safety_bounds: SafetyBounds::Software,
            ..Default::default()
        };
        let l = backend.compile_function("ld", &ops, &cfg_legacy).unwrap();
        let s = backend.compile_function("ld", &ops, &cfg_software).unwrap();
        assert_eq!(
            l.code, s.code,
            "--bounds-check should produce the same bytes as --safety-bounds=software"
        );
    }

    /// #377: `--safety-bounds software` must be enforced on the OPTIMIZED path
    /// too. Pre-fix, `software` was byte-identical to `none` there (a silent
    /// no-op while the safety manifest claimed enforcement). The compiled
    /// bytes must now (a) differ from `none` and (b) contain the inline
    /// `CMP ip, sl` + `UDF` guard.
    #[test]
    fn arm_safety_bounds_software_enforced_on_optimized_path_377() {
        let backend = ArmBackend::new();
        // Dynamic-address store+load: the optimized path accepts this shape
        // (no calls, no i64 params, ≤4 params).
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Store {
                offset: 4,
                align: 2,
            },
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        // no_optimize NOT set — this exercises the optimized path.
        let cfg_none = CompileConfig::default();
        let cfg_sw = CompileConfig {
            safety_bounds: SafetyBounds::Software,
            ..Default::default()
        };
        let n = backend.compile_function("st", &ops, &cfg_none).unwrap();
        let s = backend.compile_function("st", &ops, &cfg_sw).unwrap();
        assert_ne!(
            n.code, s.code,
            "#377: software bounds must CHANGE optimized-path codegen (was a silent no-op)"
        );
        // Thumb-2 `UDF #0` is 0xDE00 (LE bytes: 00 DE); the guard's bound
        // compare `CMP ip, sl` (16-bit high-reg form) is 0x45D4 (LE: D4 45),
        // behind the carry branch `BCS +1` (0xD201) that keeps it #752
        // wraparound-safe. All must appear — one guard per access, traps
        // inline.
        let has_udf = s.code.windows(2).any(|w| w == [0x00, 0xDE]);
        let has_carry_then_cmp = s.code.windows(4).any(|w| w == [0x01, 0xD2, 0xD4, 0x45]);
        assert!(has_udf, "#377: inline UDF trap missing from optimized path");
        assert!(
            has_carry_then_cmp,
            "#377/#752: `BCS trap; CMP ip, sl` missing from optimized path"
        );
        // And `none` must contain NO UDF (the function has no other trap).
        assert!(
            !n.code.windows(2).any(|w| w == [0x00, 0xDE]),
            "none must not contain a UDF for this function"
        );
    }

    /// #377: `mpu` on the optimized path is codegen-passthrough — identical
    /// bytes to `none` on BOTH paths (hardware enforcement is target-level;
    /// synth does not emit MPU region programming — tracked separately in
    /// #377's fix-direction discussion). This pins path-parity for `mpu`.
    #[test]
    fn arm_safety_bounds_mpu_optimized_path_parity_377() {
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        let cfg_none = CompileConfig::default();
        let cfg_mpu = CompileConfig {
            safety_bounds: SafetyBounds::Mpu,
            ..Default::default()
        };
        let n = backend.compile_function("ld", &ops, &cfg_none).unwrap();
        let m = backend.compile_function("ld", &ops, &cfg_mpu).unwrap();
        assert_eq!(
            n.code, m.code,
            "Mpu and None must produce identical bytes on the optimized path too"
        );
    }

    /// #377: `mask` on the optimized path declines to the direct selector
    /// (honest degradation) — the compiled function must equal the
    /// `--no-optimize` masking bytes, i.e. the flag is honored, never dropped.
    #[test]
    fn arm_safety_bounds_mask_optimized_path_declines_to_direct_377() {
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Store {
                offset: 0,
                align: 2,
            },
        ];
        // RQ-57-SENTINEL: mask now requires a STATED non-zero power-of-two
        // size (0 = zero-byte memory = refused), so the test states one —
        // exactly what the #953 fix required of the rv32 driver test.
        let cfg_mask_opt = CompileConfig {
            safety_bounds: SafetyBounds::Mask,
            linear_memory_bytes: 64 * 1024,
            ..Default::default()
        };
        let cfg_mask_direct = CompileConfig {
            no_optimize: true,
            safety_bounds: SafetyBounds::Mask,
            linear_memory_bytes: 64 * 1024,
            ..Default::default()
        };
        let o = backend.compile_function("st", &ops, &cfg_mask_opt).unwrap();
        let d = backend
            .compile_function("st", &ops, &cfg_mask_direct)
            .unwrap();
        assert_eq!(
            o.code, d.code,
            "#377: mask on the optimized path must fall back to the direct selector's masking"
        );
    }

    /// The shared out-of-bounds trap is one UDF, behind an instruction that
    /// cannot fall into it, and every stream that breaks that is refused.
    #[test]
    fn oob_trap_pad_gate_refuses_every_reachable_or_missing_pad() {
        use synth_synthesis::Condition;
        use synth_synthesis::instruction_selector::OOB_TRAP_LABEL;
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
        let pad = || {
            ins(ArmOp::Label {
                name: OOB_TRAP_LABEL.to_string(),
            })
        };
        let udf = || ins(ArmOp::Udf { imm: 0 });
        let ret = || ins(ArmOp::Bx { rm: Reg::LR });
        let nop = || ins(ArmOp::Nop);

        assert!(
            validate_oob_trap_pad(&[nop(), ret()]).is_ok(),
            "no guard, no pad"
        );
        assert!(validate_oob_trap_pad(&[branch(), ret(), pad(), udf()]).is_ok());
        let pop_pc = ins(ArmOp::Pop {
            regs: vec![Reg::R4, Reg::PC],
        });
        assert!(validate_oob_trap_pad(&[branch(), pop_pc, pad(), udf()]).is_ok());

        // Fall-through into the trap: a plain op, a non-returning POP, another
        // label, or a conditional branch right before it.
        let pop_no_pc = ins(ArmOp::Pop {
            regs: vec![Reg::R4],
        });
        for before in [
            nop(),
            pop_no_pc,
            ins(ArmOp::Label { name: ".Lx".into() }),
            branch(),
        ] {
            let err = validate_oob_trap_pad(&[branch(), ret(), before, pad(), udf()]).unwrap_err();
            assert!(err.contains("fall through"), "{err}");
        }
        assert!(validate_oob_trap_pad(&[pad(), udf()]).is_err(), "pad first");
        // A branch with no pad, a pad with no UDF, two pads.
        assert!(
            validate_oob_trap_pad(&[branch(), ret()])
                .unwrap_err()
                .contains("not in the stream")
        );
        assert!(
            validate_oob_trap_pad(&[branch(), ret(), pad(), nop()])
                .unwrap_err()
                .contains("UDF")
        );
        assert!(
            validate_oob_trap_pad(&[branch(), ret(), pad(), udf(), pad(), udf()])
                .unwrap_err()
                .contains("more than once")
        );
    }

    /// End to end through `compile_function`: a `--relocatable` function's
    /// guards share ONE trailing UDF, the declared-size floor shortens each
    /// guard, and the optimized (non-relocatable) path keeps its trap inline.
    #[test]
    fn arm_software_bounds_guard_shapes_by_path() {
        let backend = ArmBackend::new();
        let ops = vec![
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
        let compile = |relocatable, bounds, bytes: u32| {
            let cfg = CompileConfig {
                relocatable,
                safety_bounds: bounds,
                linear_memory_bytes: bytes,
                ..Default::default()
            };
            backend.compile_function("ld", &ops, &cfg).unwrap().code
        };
        let udfs = |code: &[u8]| {
            code.as_chunks::<2>()
                .0
                .iter()
                .filter(|c| **c == [0x00, 0xDE])
                .count()
        };

        let none = compile(true, SafetyBounds::None, 65536);
        assert_eq!(udfs(&none), 0);
        // Imported / undeclared memory 0: floor 0, the full guard.
        let full = compile(true, SafetyBounds::Software, 0);
        // Declared one page: both accesses (k = 4, 12) are within the floor.
        let floored = compile(true, SafetyBounds::Software, 65536);
        for code in [&full, &floored] {
            assert_eq!(udfs(code), 1, "one shared trap: {code:02x?}");
            assert_eq!(code[code.len() - 2..], [0x00, 0xDE], "the trap is last");
        }
        // Per guard: ADDS.W(4) BCS(2) CMP(2) BHI(2) = 10 B against
        // SUBW(4) CMP(2) BHI(2) = 8 B; the pad is 2 B in both.
        assert_eq!(full.len(), none.len() + 2 * 10 + 2);
        assert_eq!(floored.len(), none.len() + 2 * 8 + 2);
        // k = 12 > a 8-byte memory's floor: only the first guard is short.
        let mixed = compile(true, SafetyBounds::Software, 8);
        assert_eq!(mixed.len(), none.len() + 8 + 10 + 2);

        // The optimized path: full form, trap inline, whatever the size says.
        // (No length equation against `none` here: that build also hoists
        // the linear-memory base, which `software` does not.)
        let opt = compile(false, SafetyBounds::Software, 65536);
        assert_eq!(udfs(&opt), 2, "{opt:02x?}");
        // Per guard `BCS +1 ; CMP ip, sl ; BLS +0 ; UDF #0`, after the ADDS.W.
        let tail = [0x01, 0xD2, 0xD4, 0x45, 0x00, 0xD9, 0x00, 0xDE];
        assert_eq!(
            opt.windows(8).filter(|w| *w == tail).count(),
            2,
            "{opt:02x?}"
        );
    }

    /// RQ-57-SENTINEL (#953 sibling): `--safety-bounds mask` with a ZERO-byte
    /// linear memory must REFUSE at compile time. Before this fix, `bytes == 0`
    /// was exempt from the power-of-two gate ("0 means unknown"), and the
    /// emitted `SUB R12, R10, #1; AND` guard degenerated to an IDENTITY mask
    /// at runtime (R10 = 0 baked by the startup for a `(memory 0)` module):
    /// an unbounded OOB access in the mode whose purpose is bounding.
    /// Red-first: pre-fix this compile SUCCEEDED (verified on the v0.56.1
    /// tree: exit 0, `movw r10, #0x0` in the reset handler, AND-masked body).
    #[test]
    fn arm_safety_bounds_mask_zero_size_refused_rq57() {
        let backend = ArmBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
        ];
        let cfg = CompileConfig {
            safety_bounds: SafetyBounds::Mask,
            linear_memory_bytes: 0,
            ..Default::default()
        };
        let err = backend
            .compile_function("ld", &ops, &cfg)
            .expect_err("mask over a zero-byte memory must refuse, not emit an identity mask");
        let msg = format!("{err}");
        assert!(
            msg.contains("ZERO bytes"),
            "refusal must name the zero-byte cause, got: {msg}"
        );
    }

    // ========================================================================
    // ISA feature gate tests — ensure the compiler never emits unsupported
    // instructions for a given target
    // ========================================================================

    #[test]
    fn test_f32_rejected_on_cortex_m3_no_fpu() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::F32Const(1.0), WasmOp::F32Const(2.0), WasmOp::F32Add];
        let config = CompileConfig {
            target: TargetSpec::cortex_m3(),
            no_optimize: true,
            ..CompileConfig::default()
        };

        let result = backend.compile_function("fadd", &ops, &config);
        assert!(
            result.is_err(),
            "f32 operations should fail on Cortex-M3 (no FPU)"
        );
    }

    #[test]
    fn test_f32_accepted_on_cortex_m4f() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::F32Const(1.0), WasmOp::F32Const(2.0), WasmOp::F32Add];
        let config = CompileConfig {
            target: TargetSpec::cortex_m4f(),
            no_optimize: true,
            ..CompileConfig::default()
        };

        let result = backend.compile_function("fadd", &ops, &config);
        assert!(
            result.is_ok(),
            "f32 operations should succeed on Cortex-M4F, got: {:?}",
            result.unwrap_err()
        );
    }

    #[test]
    fn test_i32_works_on_all_targets() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add];

        // Cortex-M3 (no FPU)
        let config_m3 = CompileConfig {
            target: TargetSpec::cortex_m3(),
            no_optimize: true,
            ..CompileConfig::default()
        };
        assert!(
            backend.compile_function("add", &ops, &config_m3).is_ok(),
            "i32 ops should work on Cortex-M3"
        );

        // Cortex-M4F (single FPU)
        let config_m4f = CompileConfig {
            target: TargetSpec::cortex_m4f(),
            no_optimize: true,
            ..CompileConfig::default()
        };
        assert!(
            backend.compile_function("add", &ops, &config_m4f).is_ok(),
            "i32 ops should work on Cortex-M4F"
        );

        // Cortex-M7DP (double FPU)
        let config_m7dp = CompileConfig {
            target: TargetSpec::cortex_m7dp(),
            no_optimize: true,
            ..CompileConfig::default()
        };
        assert!(
            backend.compile_function("add", &ops, &config_m7dp).is_ok(),
            "i32 ops should work on Cortex-M7DP"
        );
    }

    #[test]
    fn test_f32_rejected_on_cortex_m4_no_fpu() {
        // Cortex-M4 (without F suffix) has no FPU
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::F32Const(1.5), WasmOp::F32Const(2.5), WasmOp::F32Mul];
        let config = CompileConfig {
            target: TargetSpec::cortex_m4(),
            no_optimize: true,
            ..CompileConfig::default()
        };

        let result = backend.compile_function("fmul", &ops, &config);
        assert!(
            result.is_err(),
            "f32 operations should fail on Cortex-M4 (no FPU)"
        );
    }

    // ========================================================================
    // Issue #120 — f32 ops in the optimized lowering path
    //
    // `OptimizerBridge::wasm_to_ir` has no handlers for f32/f64 ops, so a
    // value-producing float op fell through to `Opcode::Nop`, leaving a
    // downstream consumer with an unmapped vreg and tripping the PR #101
    // defensive panic in `ir_to_arm`. Customer reproducer: `compiler_builtins
    // float::div` and `gale_compute_ipi_mask` in the `falcon-rate-component`
    // module.
    //
    // Fix: `optimize_full` declines float modules with a typed `Err`;
    // `compile_wasm_to_arm` falls back to the non-optimized `select_with_stack`
    // path, which handles f32 via VFP/FPU. These tests use the *default*
    // (optimized) config — `no_optimize` is NOT set — which is the exact
    // configuration that panicked pre-fix.
    // ========================================================================

    /// RQ-65-DECLINE (#1208 / #1213 / #1205): a shape the optimized path
    /// used to lower WRONG must now reach the direct selector through the
    /// fallback, so the DEFAULT configuration is byte-identical to
    /// `--no-optimize` on it — the selector-parity property
    /// (`selector_parity_197_differential.py`), asserted at the unit level
    /// for one instance of each declined class.
    #[test]
    fn test_rq65_declined_shapes_default_equals_no_optimize() {
        let backend = ArmBackend::new();
        let cases: Vec<(&str, Vec<WasmOp>)> = vec![
            (
                "ld8u",
                vec![
                    WasmOp::LocalGet(0),
                    WasmOp::I64Load8U {
                        offset: 0,
                        align: 0,
                    },
                ],
            ),
            (
                "st16",
                vec![
                    WasmOp::LocalGet(0),
                    WasmOp::I64Const(7),
                    WasmOp::I64Store16 {
                        offset: 0,
                        align: 1,
                    },
                ],
            ),
            (
                "sel64",
                vec![
                    WasmOp::I64Const(1),
                    WasmOp::I64Const(0),
                    WasmOp::LocalGet(0),
                    WasmOp::Select,
                    WasmOp::I32WrapI64,
                ],
            ),
            (
                "vif",
                vec![
                    WasmOp::LocalGet(0),
                    WasmOp::LocalGet(1),
                    WasmOp::I32GtS,
                    WasmOp::If,
                    WasmOp::I32Const(7),
                    WasmOp::Else,
                    WasmOp::I32Const(9),
                    WasmOp::End,
                ],
            ),
        ];
        for (name, ops) in cases {
            let default = backend
                .compile_function(name, &ops, &CompileConfig::default())
                .unwrap_or_else(|e| {
                    panic!("{name}: default config must compile via the fallback: {e}")
                });
            let direct = backend
                .compile_function(
                    name,
                    &ops,
                    &CompileConfig {
                        no_optimize: true,
                        ..CompileConfig::default()
                    },
                )
                .unwrap_or_else(|e| panic!("{name}: --no-optimize must compile: {e}"));
            assert_eq!(
                default.code, direct.code,
                "{name}: the declined shape must be the direct selector's bytes"
            );
            assert!(default.code.len() > 2, "{name}: not the #1208 empty body");
        }
    }

    /// Pre-fix: this panicked with "vreg vN has no assigned ARM register and
    /// no spill slot" inside `ir_to_arm`. Post-fix: the optimized path declines
    /// the module and the backend falls back to direct selection, producing a
    /// non-empty f32.div lowering on a Cortex-M4F.
    #[test]
    fn test_issue120_f32_div_compiles_via_optimized_default() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::F32Div];
        let config = CompileConfig {
            target: TargetSpec::cortex_m4f(),
            // no_optimize NOT set — this exercises the optimized path that
            // panicked in issue #120, then the fallback to direct selection.
            // GI-FPU-002: the f32 params must be declared so the direct
            // selector homes them in S0/S1 (AAPCS-VFP) rather than declining.
            current_func_params_f32: vec![true, true],
            ..CompileConfig::default()
        };

        let result = backend.compile_function("fdiv", &ops, &config);
        assert!(
            result.is_ok(),
            "f32.div must compile on Cortex-M4F via the optimized->direct \
             fallback (issue #120), got: {:?}",
            result.as_ref().err()
        );
        assert!(
            !result.unwrap().code.is_empty(),
            "f32.div must produce non-empty machine code"
        );
    }

    /// A spread of f32 ops, all through the optimized (default) config, must
    /// compile via the fallback on an FPU target without panicking.
    #[test]
    fn test_issue120_assorted_f32_ops_compile_via_optimized_default() {
        let backend = ArmBackend::new();
        let config = CompileConfig {
            target: TargetSpec::cortex_m4f(),
            // GI-FPU-002: declare the two f32 params for AAPCS-VFP homing.
            current_func_params_f32: vec![true, true],
            ..CompileConfig::default()
        };

        let cases: Vec<(&str, Vec<WasmOp>)> = vec![
            (
                "fadd",
                vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::F32Add],
            ),
            (
                "fmul",
                vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::F32Mul],
            ),
            (
                "fsub",
                vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::F32Sub],
            ),
        ];

        for (name, ops) in cases {
            let result = backend.compile_function(name, &ops, &config);
            assert!(
                result.is_ok(),
                "{name} must compile via the optimized->direct fallback \
                 (issue #120), got: {:?}",
                result.as_ref().err()
            );
            assert!(
                !result.unwrap().code.is_empty(),
                "{name} must produce non-empty machine code"
            );
        }
    }

    /// The fallback must still honor the ISA feature gate: f32 on a no-FPU
    /// target must fail cleanly (not panic) even on the optimized path.
    #[test]
    fn test_issue120_f32_div_rejected_on_no_fpu_via_optimized() {
        let backend = ArmBackend::new();
        let ops = vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::F32Div];
        let config = CompileConfig {
            target: TargetSpec::cortex_m3(),
            ..CompileConfig::default()
        };

        let result = backend.compile_function("fdiv", &ops, &config);
        assert!(
            result.is_err(),
            "f32.div must be rejected on Cortex-M3 (no FPU), not panic"
        );
    }

    /// #507: a `br_table` function compiled via the DEFAULT (optimized) config
    /// must produce the SAME bytes as the direct (`no_optimize`) selector —
    /// i.e. the optimized path declined it to direct, lowering the dispatch as a
    /// real cmp-chain instead of silently dropping it (which left all arms in
    /// fall-through). Pre-fix the two outputs differed (the optimized one had no
    /// selector compare). Execution correctness is gated by
    /// `scripts/repro/br_table_507_differential.py`.
    #[test]
    fn test_507_br_table_declines_to_direct() {
        let backend = ArmBackend::new();
        // dispatch(sel): br_table over 3 blocks, each storing a marker to mem[0].
        let ops = vec![
            WasmOp::Block,
            WasmOp::Block,
            WasmOp::Block,
            WasmOp::LocalGet(0),
            WasmOp::BrTable {
                targets: vec![0, 1, 2],
                default: 2,
            },
            WasmOp::End,
            WasmOp::I32Const(0),
            WasmOp::I32Const(10),
            WasmOp::I32Store {
                offset: 0,
                align: 2,
            },
            WasmOp::Return,
            WasmOp::End,
            WasmOp::I32Const(0),
            WasmOp::I32Const(20),
            WasmOp::I32Store {
                offset: 0,
                align: 2,
            },
            WasmOp::Return,
            WasmOp::End,
            WasmOp::I32Const(0),
            WasmOp::I32Const(30),
            WasmOp::I32Store {
                offset: 0,
                align: 2,
            },
        ];
        let opt = CompileConfig {
            target: TargetSpec::cortex_m4(),
            ..CompileConfig::default()
        };
        let direct = CompileConfig {
            target: TargetSpec::cortex_m4(),
            no_optimize: true,
            ..CompileConfig::default()
        };
        let a = backend
            .compile_function("dispatch", &ops, &opt)
            .expect("optimized-default must compile br_table (via decline)");
        let b = backend
            .compile_function("dispatch", &ops, &direct)
            .expect("direct must compile br_table");
        assert_eq!(
            a.code, b.code,
            "#507: optimized-default br_table output must be byte-identical to the \
             direct selector (i.e. declined to direct), not a dropped dispatch"
        );
    }

    /// Issue #94: end-to-end byte-size check for the canonical u64-packed
    /// FFI-return hi32 extract pattern. Compiles two near-identical
    /// functions — one with the optimized shift-by-32, one with a generic
    /// shift-by-7 — and asserts the optimized form is meaningfully smaller.
    #[test]
    fn test_issue94_hi32_extract_is_smaller_than_generic_shift() {
        let backend = ArmBackend::new();
        let config = CompileConfig {
            target: TargetSpec::cortex_m4f(),
            ..CompileConfig::default()
        };

        // #518: the i64 value must NOT come from an i64 PARAM — the optimized
        // path now declines i64-param functions to the direct selector (it homed
        // an i64 param in R4:R5 instead of R0:R1, a silent miscompile this test's
        // byte-size-only assertion masked). The canonical #94 case is a u64 from
        // an FFI return, not a param, anyway. Source the i64 from a sign-extended
        // i32 param (`extend_i32_s`): a runtime, non-constant-foldable i64 that
        // stays on the optimized path, so the shift-by-32 hi-extract peephole is
        // still exercised on CORRECT code.
        // Optimized path: `(i64.extend_i32_s (local.get 0)) >>> 32; wrap_i64`
        let ops_hi32 = vec![
            WasmOp::LocalGet(0), // i32 param in R0
            WasmOp::I64ExtendI32S,
            WasmOp::I64Const(32),
            WasmOp::I64ShrU,
            WasmOp::I32WrapI64,
        ];
        let func_hi32 = backend
            .compile_function("hi32_extract", &ops_hi32, &config)
            .unwrap();

        // Generic path: `... >>> 7; wrap_i64` — same shape, but the shift amount
        // is not a multiple of 32, so it falls through to the runtime shift.
        let ops_generic = vec![
            WasmOp::LocalGet(0),
            WasmOp::I64ExtendI32S,
            WasmOp::I64Const(7),
            WasmOp::I64ShrU,
            WasmOp::I32WrapI64,
        ];
        let func_generic = backend
            .compile_function("generic_shr", &ops_generic, &config)
            .unwrap();

        let bytes_hi32 = func_hi32.code.len();
        let bytes_generic = func_generic.code.len();
        println!(
            "\n[issue #94] hi32 extract: {} bytes (vs generic shift: {} bytes; saved {})",
            bytes_hi32,
            bytes_generic,
            bytes_generic.saturating_sub(bytes_hi32)
        );
        let hex: String = func_hi32
            .code
            .iter()
            .map(|b| format!("{:02x}", b))
            .collect::<Vec<_>>()
            .join(" ");
        println!("[issue #94] hi32 bytes: {}", hex);
        // We expect the optimized form to be at least 30 bytes smaller than
        // the generic 64-bit shift sequence. (Empirically: 14 vs 50 bytes.)
        assert!(
            bytes_hi32 + 30 <= bytes_generic,
            "issue #94: hi32 extract = {} bytes, generic shift = {} bytes; \
             expected optimized form to be at least 30 bytes smaller",
            bytes_hi32,
            bytes_generic,
        );
    }

    // -----------------------------------------------------------------------
    // #1563: `literal_access_width` — the access width an `LdrSym` address
    // feeds, read off the final stream. Every `None` here is a case where the
    // static-data validator must keep its conservative 8-byte span.
    // -----------------------------------------------------------------------

    fn w1563(ops: Vec<ArmOp>) -> Option<u32> {
        let instrs: Vec<ArmInstruction> = ops
            .into_iter()
            .map(|op| ArmInstruction {
                op,
                source_line: None,
            })
            .collect();
        literal_access_width(&instrs, 0)
    }

    fn lit(rd: Reg) -> ArmOp {
        ArmOp::LdrSym {
            rd,
            symbol: "__synth_wasm_data".into(),
            addend: 0xe0c,
        }
    }

    fn at(base: Reg) -> synth_synthesis::MemAddr {
        synth_synthesis::MemAddr::imm(base, 0)
    }

    fn pop_pc(regs: &[Reg]) -> ArmOp {
        let mut v = regs.to_vec();
        v.push(Reg::PC);
        ArmOp::Pop { regs: v }
    }

    /// The const-address load shape: the load overwrites the address.
    #[test]
    fn width_1563_load_that_kills_its_base_is_exact() {
        let r = Reg::R1;
        let a = at(r);
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrb {
                    rd: r,
                    addr: a.clone()
                }
            ]),
            Some(1)
        );
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrsb {
                    rd: r,
                    addr: a.clone()
                }
            ]),
            Some(1)
        );
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrh {
                    rd: r,
                    addr: a.clone()
                }
            ]),
            Some(2)
        );
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrsh {
                    rd: r,
                    addr: a.clone()
                }
            ]),
            Some(2)
        );
        assert_eq!(w1563(vec![lit(r), ArmOp::Ldr { rd: r, addr: a }]), Some(4));
    }

    /// gale's `store8` shape as the backend really emits it: a callee-saved
    /// address register survives a `BL`, a fall-through label, and is restored
    /// by the epilogue `POP {.., pc}`.
    #[test]
    fn width_1563_store_through_call_label_and_epilogue_is_exact() {
        let ops = vec![
            lit(Reg::R5),
            ArmOp::Strb {
                rd: Reg::R4,
                addr: at(Reg::R5),
            },
            ArmOp::Bl {
                label: "func_0".into(),
            },
            ArmOp::Label { name: "L".into() },
            pop_pc(&[Reg::R4, Reg::R5]),
        ];
        assert_eq!(w1563(ops), Some(1));
        // A caller-saved non-result register is dead at the return.
        let ops = vec![
            lit(Reg::R2),
            ArmOp::Strh {
                rd: Reg::R0,
                addr: at(Reg::R2),
            },
            pop_pc(&[Reg::R4]),
        ];
        assert_eq!(w1563(ops), Some(2));
    }

    /// When later code (whatever pass put it there) reads the SAME address
    /// again, the width is the maximum over every reader — a shared address
    /// is spanned at its widest access, never its first.
    #[test]
    fn width_1563_shared_address_takes_the_widest_reader() {
        let ops = vec![
            lit(Reg::R4),
            ArmOp::Ldrb {
                rd: Reg::R0,
                addr: at(Reg::R4),
            },
            ArmOp::Bl { label: "f".into() },
            ArmOp::Ldr {
                rd: Reg::R1,
                addr: at(Reg::R4),
            },
            ArmOp::Ldr {
                rd: Reg::R4,
                addr: at(Reg::R4),
            },
        ];
        assert_eq!(w1563(ops), Some(4));
    }

    /// Every shape where the address does more than feed a `[rd, #0]` access
    /// stays UNPROVEN.
    #[test]
    fn width_1563_unproven_shapes_stay_none() {
        let r = Reg::R1;
        let kill = ArmOp::Movw { rd: r, imm16: 0 };
        // Dynamic-index add (#359/#739 path).
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Add {
                    rd: Reg::R2,
                    rn: r,
                    op2: Operand2::Reg(Reg::R3),
                },
                ArmOp::Ldrb {
                    rd: Reg::R0,
                    addr: at(Reg::R2),
                },
                kill.clone(),
            ]),
            None
        );
        // Used as an index register (`[r11, rd]`, the escaping-pointer form).
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrb {
                    rd: r,
                    addr: synth_synthesis::MemAddr::reg(Reg::R11, r),
                },
            ]),
            None
        );
        // Non-zero immediate offset.
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrb {
                    rd: r,
                    addr: synth_synthesis::MemAddr::imm(r, 4),
                },
            ]),
            None
        );
        // Storing the pointer itself.
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Str { rd: r, addr: at(r) },
                kill.clone(),
            ]),
            None
        );
        // Copied to another register.
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Mov {
                    rd: Reg::R2,
                    op2: Operand2::Reg(r),
                },
                kill.clone(),
            ]),
            None
        );
        // Pushed (spilled).
        assert_eq!(
            w1563(vec![lit(r), ArmOp::Push { regs: vec![r] }, kill.clone()]),
            None
        );
        // Passed to a call in an argument register.
        assert_eq!(
            w1563(vec![
                lit(Reg::R0),
                ArmOp::Strb {
                    rd: Reg::R4,
                    addr: at(Reg::R0),
                },
                ArmOp::Bl { label: "f".into() },
            ]),
            None
        );
        // A branch before the kill.
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrb {
                    rd: Reg::R0,
                    addr: at(r),
                },
                ArmOp::B { label: "L".into() },
                kill.clone(),
            ]),
            None
        );
        // A return that leaves the address in a result register.
        assert_eq!(
            w1563(vec![
                lit(Reg::R0),
                ArmOp::Strb {
                    rd: Reg::R4,
                    addr: at(Reg::R0),
                },
                pop_pc(&[Reg::R4]),
            ]),
            None
        );
        // The stream ends before a kill.
        assert_eq!(
            w1563(vec![
                lit(r),
                ArmOp::Ldrb {
                    rd: Reg::R0,
                    addr: at(r),
                },
            ]),
            None
        );
        // Killed with no access at all.
        assert_eq!(w1563(vec![lit(r), kill]), None);
        // Not an LdrSym.
        assert_eq!(w1563(vec![ArmOp::Movw { rd: r, imm16: 0 }]), None);
    }
}
