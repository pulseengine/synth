//! `Backend` trait implementation for the AArch64 host-native backend (#538).
//!
//! Milestone-1b: wires the milestone-1a encoder/selector into synth's `Backend`
//! interface — `compile_function` lowers a leaf integer function to A64 machine
//! code, and `compile_module` concatenates the exported functions into an
//! `EM_AARCH64` relocatable ELF object (via [`crate::elf`]). Functions outside
//! the integer subset are loud-skipped by the caller's compile loop (the selector
//! returns an error), never miscompiled.

use synth_core::backend::{
    Backend, BackendCapabilities, BackendError, CodeRelocation, CompilationResult, CompileConfig,
    CompiledFunction, RelocKind,
};
use synth_core::wasm_decoder::DecodedModule;
use synth_core::{TargetSpec, WasmOp};

use crate::elf::{self, ElfFunction};
use crate::selector;

/// The AArch64 (A64) backend. Milestone-1b: leaf integer subset, ELF output.
#[derive(Debug, Default)]
pub struct AArch64Backend;

/// RQ-89-PAGESIZEAPI (#1339): the AArch64 `memory.size` lowering is
/// `mov rd, #(limit_bytes / 65536)` — it does not read the declared page size, so a
/// `(pagesize 1)` memory of 20000 bytes answered 0 where wasmtime answers
/// 20000. Only the ARM direct selector honours `(pagesize 1)` (#1441); here
/// every non-default page size is REFUSED, on the published `Backend` API and
/// therefore under `synth compile` too, rather than silently mis-sized.
/// The decoder still reports the declaration — the refusal lives in the
/// backend that cannot lower it, not in `synth-core` (RQ-81-PAGESIZE3).
fn check_page_log2(idx: u32, log2: u32) -> Result<(), BackendError> {
    // Two single-condition decisions rather than a `match` on `log2`: a match
    // over an integer lowers to a jump table, and the MC/DC instrument scores
    // every table slot as a condition (RQ-57-MCDC) — 15 of them unreachable
    // by any legal or illegal declaration this check distinguishes.
    if log2 == 16 {
        return Ok(());
    }
    let msg = if log2 == 0 {
        format!(
            "memory {idx} declares a custom page size of 1 byte (`(pagesize 1)`), \
             which the AArch64 backend does not honour: its `memory.size` \
             lowering divides the byte extent by 65536, so it would return 0 \
             for any memory under 64 KiB. Only the ARM backend with \
             --relocatable honours `(pagesize 1)` (#1441). Refusing (#1339)."
        )
    } else {
        format!(
            "memory {idx} declares a page size of 2^{log2} bytes; the \
             custom-page-sizes proposal permits exactly 1 and 65536, so this is \
             not valid wasm. Refusing rather than choosing an interpretation \
             (#1339)."
        )
    };
    Err(BackendError::CompilationFailed(msg))
}

/// RQ-89-IMPSIZE (#1584): this backend BAKES memory 0's size into the code
/// (`memory.size` is a constant, every access is bounded by a compile-time
/// limit), while the host may supply an IMPORTED memory of any size its
/// declared limits allow. A baked size is sound only when the import PINS it
/// (maximum == minimum, the #642 imported-table rule), so any other imported
/// memory 0 is refused on the published API as under `synth compile`.
fn check_imported_memory0(module: &DecodedModule) -> Result<(), BackendError> {
    match module.imported_memories.first() {
        Some(m) if m.max_pages != Some(m.initial_pages) => {
            Err(BackendError::CompilationFailed(format!(
                "memory 0 is imported with limits min {} / max {:?} pages; the \
                 AArch64 backend bakes memory 0's size into the code, which is \
                 sound for an imported memory only when its maximum equals its \
                 minimum. Refusing (#1584).",
                m.initial_pages, m.max_pages
            )))
        }
        _ => Ok(()),
    }
}

fn check_page_sizes(memories: &[synth_core::wasm_decoder::WasmMemory]) -> Result<(), BackendError> {
    for mem in memories {
        if let Some(log2) = mem.page_size_log2 {
            check_page_log2(mem.index, log2)?;
        }
    }
    Ok(())
}

/// v0.92 plan B step 2 (#851): plan memory 0's data initializer for a whole
/// module, or refuse. Shared by [`AArch64Backend::compile_module`]; the CLI
/// drivers call [`crate::data_init::plan`] with the same inputs.
///
/// Refused here, before `data_init::plan`: an offset expression that is not a
/// single `i32.const` (its decoded offset would be wrong), a data segment on a
/// memory other than 0 (multi-memory is not lowered on this backend), and an
/// export or called import spelled `__synth_init_memory` (it would bind to,
/// or collide with, the initializer).
fn plan_data_init(module: &DecodedModule) -> Result<Option<crate::elf::ElfFunction>, BackendError> {
    use crate::data_init::INIT_MEMORY_SYMBOL;
    if module.data_segments.is_empty() {
        return Ok(None);
    }
    if let Some(reason) = &module.default_memory_data_offset_unverified {
        return Err(BackendError::CompilationFailed(format!(
            "aarch64: {reason} — refusing to place the segment at a wrong \
             offset (#851)"
        )));
    }
    if !module.extra_memory_data_segments.is_empty() {
        return Err(BackendError::CompilationFailed(
            "aarch64: the module carries data segments on a memory other than \
             memory 0; multi-memory is not lowered on this backend (#851)"
                .into(),
        ));
    }
    let clash = module
        .functions
        .iter()
        .flat_map(|f| f.export_name.iter().chain(&f.export_aliases))
        .map(String::as_str)
        .chain(
            module
                .imports
                .iter()
                .filter(|i| matches!(i.kind, synth_core::ImportKind::Function(_)))
                .map(|i| i.name.as_str()),
        )
        .any(|n| n == INIT_MEMORY_SYMBOL);
    if clash {
        return Err(BackendError::CompilationFailed(format!(
            "aarch64: the module exports or imports a name spelled \
             `{INIT_MEMORY_SYMBOL}`, the symbol synth emits for the \
             data-segment initializer (#851)"
        )));
    }
    let memory0_bytes = module
        .memory_index_space()
        .first()
        .map_or(0, |m| u64::from(m.initial_pages) * 65536);
    crate::data_init::plan(&module.data_segments, memory0_bytes)
        .map_err(|e| BackendError::CompilationFailed(format!("aarch64: {e}")))
}

impl AArch64Backend {
    pub fn new() -> Self {
        Self
    }

    /// Lower one function body, threading the module-wide call metadata needed to
    /// lower direct `call` (#851): `num_imports`, `func_arg_counts`, and
    /// `func_result_counts` come from the decoded module (all indexed by full
    /// function index). Each lowered `bl` becomes an `R_AARCH64_CALL26`
    /// relocation against the callee's `func_N` symbol, which
    /// [`Self::compile_module`] emits for every local function. Call-free
    /// functions produce byte-identical code and no relocations.
    fn compile_function_with_results(
        &self,
        name: &str,
        ops: &[WasmOp],
        config: &CompileConfig,
        func_result_counts: &[u32],
        func_ret_float: &[bool],
    ) -> Result<CompiledFunction, BackendError> {
        check_page_log2(0, config.memory0_page_log2)?;
        // #457: cap the access-pattern inference with the declared count when
        // the driver supplied one — a read-before-write non-param local (wasm
        // zero-init) is otherwise indistinguishable from a param and would be
        // read from an argument register (caller garbage).
        //
        // RQ-57-A64PARAM (#851): with a declared count in hand the bound is
        // `min(highest REFERENCED index + 1, declared)`, not the read-first
        // heuristic. The old `min(count_params(ops), declared)` silently
        // demoted a CONDITIONALLY-written param to a zero-init non-param local
        // and emitted wrong code (see `synth_core::referenced_locals`); the exact bound
        // makes it a param again, so it is homed from its argument register.
        // The `min` keeps the >8-declared-params leniency intact.
        let num_params = match config.current_func_param_count {
            Some(declared) => referenced_locals(ops).min(declared),
            None => count_params(ops),
        };
        // m3: thread the per-param float masks so float params resolve to their
        // AAPCS64 V registers (an independent counter from the GP arg registers).
        // #538 cf: also thread the decoder's blocktype-arity side-table, which
        // is the ONLY channel carrying a frame's block type. VCR-A64-CF-001
        // reads it to reserve a reconciliation register for a value-carrying
        // `(0,1)` frame — and to distinguish a loop's PARAMETER count (what a
        // back-edge carries) from its RESULT count (what its `end` produces).
        // Block params and multi-value results still loud-decline from it.
        // #851: thread the call metadata so direct `call` lowers to `bl func_N`
        // + an R_AARCH64_CALL26 relocation (call-free bodies are unaffected).
        // #865: resolve `--safety-bounds` into the selector's explicit
        // `MemBounds` — `software` emits per-access OOB-trap checks against the
        // module's declared memory limit, `none` is the explicit unchecked
        // opt-out, and anything else (mask/mpu) HARD-ERRORS here too (defense
        // in depth behind the CLI's early rejection): accepting a mode and
        // emitting unchecked accesses is the #865 silent-no-op miscompile.
        //
        // RQ-92-EMBEDPROT (#1811): `--embedder-protects` arrives as
        // `safety_bounds = none` + `embedder_protects`; it maps to
        // `EmbedderProtected` (no per-access check, the limit still threaded
        // for memory.size/grow and the bulk-op range checks). Under any other
        // mode the flag is refused here as well as in the CLI: it would claim
        // an obligation the emitted guards contradict.
        if config.embedder_protects
            && config.effective_safety_bounds() != synth_core::backend::SafetyBounds::None
        {
            return Err(BackendError::CompilationFailed(format!(
                "--embedder-protects hands the bounds obligation to the embedder and \
                 selects its own (unguarded) lowering; it cannot be combined with \
                 --safety-bounds {} (#1811)",
                config.effective_safety_bounds().as_str()
            )));
        }
        let limit_bytes = memory0_limit_bytes(config);
        let bounds = match config.effective_safety_bounds() {
            synth_core::backend::SafetyBounds::Software => {
                selector::MemBounds::Software { limit_bytes }
            }
            synth_core::backend::SafetyBounds::None if config.embedder_protects => {
                selector::MemBounds::EmbedderProtected { limit_bytes }
            }
            synth_core::backend::SafetyBounds::None => selector::MemBounds::Unchecked,
            other => {
                return Err(BackendError::CompilationFailed(format!(
                    "--safety-bounds {} is not implemented on the aarch64 backend — \
                     refusing to silently emit UNCHECKED memory accesses (#865). \
                     Use --safety-bounds software (the default: per-access bounds \
                     checks that trap out-of-bounds) or --safety-bounds none \
                     (explicit unchecked opt-out).",
                    other.as_str()
                )));
            }
        };
        // #851 lane L3: the module-level context for globals + call_indirect.
        // Its `substrate_emitted` flag is FAIL-SAFE — false unless the driver
        // has actually placed `__synth_globals` / `__synth_func_table`.
        let ctx = module_ctx(config);
        // VCR-MEM-004 (#901): the proven-safe bounds-guard elision marks.
        // This backend selects the driver's stream as it is (no rewrite
        // precedes selection), so the index-shift gate has nothing to catch
        // today; it still refuses every mark if one does not name an i32
        // access of `ops`. Only `Software` emits a per-access check.
        let guard_elide = if matches!(bounds, selector::MemBounds::Software { .. }) {
            synth_core::proven_safe::marks_for_selection(
                ops,
                ops,
                &config.proven_safe_mem_elide,
                "aarch64",
            )
        } else {
            Vec::new()
        };
        let (words, call_sites, sym_relocs) = selector::select_with_declared_locals(
            ops,
            num_params,
            &config.current_func_params_f32,
            &config.current_func_params_f64,
            &config.current_func_block_arity,
            &config.func_arg_counts,
            func_result_counts,
            func_ret_float,
            bounds,
            &ctx,
            // #1763: a float local lives in the FP register file.
            &config.current_func_declared_float_locals,
            &guard_elide,
        )
        .map_err(|e| BackendError::CompilationFailed(e.to_string()))?;
        let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        // Each direct call site → an R_AARCH64_CALL26 against the callee's
        // `func_N` symbol (emitted for every local function by compile_module);
        // #851 lane L3 adds the `adrp`+`add :lo12:` pairs that reach the
        // emitted globals region / funcref table.
        let relocations: Vec<CodeRelocation> = call_sites
            .iter()
            .map(|cs| {
                CodeRelocation::site(
                    cs.offset,
                    format!("func_{}", cs.callee),
                    RelocKind::AArch64Call26,
                    0,
                )
            })
            .chain(sym_relocs)
            .collect();
        Ok(CompiledFunction {
            name: name.to_string(),
            code,
            wasm_ops: ops.to_vec(),
            relocations,
            // AArch64 DWARF `.debug_line` is a later milestone (pairs with #394).
            line_map: Vec::new(),
            // VCR-DEC-003 (#396): provenance is ARM(Thumb)-only in v1.
            branch_map: Vec::new(),
            // #778: WCET cycle model is ARM(Thumb-2)-only in v1.
            wcet: None,
            wcet_intermediate: None,
            // No ArmInstruction stream on this backend -> no stack profile.
            // The CLI reports this as an explicit decline, never as 0 bytes.
            stack_frame: None,
            // #1831: read only by the ARM (AAELF32) writers. AArch64's own
            // `$x`/`$d` (AAELF64) are a separate follow-up.
            data_ranges: Vec::new(),
        })
    }
}

/// #1826: memory 0's size in bytes as this backend bakes it — the
/// `memory.size`/`memory.grow` page count, the per-access bound and the
/// bulk-op range checks. The exact 64-bit figure when the driver supplied
/// one; otherwise the u32 `linear_memory_bytes`, which saturates a 65536-page
/// memory to 4294967295 (one byte, and after `/ 65536` one page, short).
fn memory0_limit_bytes(config: &CompileConfig) -> u64 {
    config
        .memory0_bytes
        .unwrap_or(u64::from(config.linear_memory_bytes))
}

/// #1826: the exact memory-0 size for [`AArch64Backend::compile_module`]. A
/// caller that supplied `memory0_bytes` is taken at its word. Otherwise the
/// caller's u32 is kept, except where it is the SATURATED reading of this
/// module's own memory 0 (`initial_bytes()` of a 4 GiB memory is
/// `u32::MAX`): no u32 can say 4294967296, so the module's exact size is the
/// only reading of that number that is the memory's. Any other caller
/// figure, including a deliberately smaller one, is left as it was.
fn module_memory0_bytes(module: &DecodedModule, config: &CompileConfig) -> Option<u64> {
    if config.memory0_bytes.is_some() {
        return config.memory0_bytes;
    }
    let exact = module.memory_index_space().first()?.initial_bytes_u64();
    (exact > u64::from(u32::MAX) && config.linear_memory_bytes == u32::MAX).then_some(exact)
}

/// RQ-92-A64REGLOCAL: set (to anything) to keep every local in a frame slot,
/// the model before register homes. The object is then byte-identical to the
/// one emitted before register homes existed.
pub const FRAME_LOCALS_ENV: &str = "SYNTH_A64_FRAME_LOCALS";

/// #851 lane L3 — build the selector's module context from the driver-supplied
/// [`CompileConfig`]. `substrate_emitted` is threaded verbatim: it is `false`
/// unless the driver ran [`crate::substrate::plan`] AND placed its output, so a
/// context built here can never authorize code that addresses a region the
/// object lacks.
fn module_ctx(config: &CompileConfig) -> selector::ModuleCtx {
    let guards = &config.call_indirect_guards;
    // Per table: (slot count, base SLOT index). `base_byte_offset` counts the
    // 4-byte pointer slots of the ARM region contract, so /4 recovers the slot
    // index — the aarch64 table uses the same SLOT ORDER with 8-byte records.
    // Stop at the first table without a compile-time size/base: every later
    // table's base is then not a constant, and an index past the end
    // LOUD-DECLINES at the lowering (matching `funcref_region_slots`).
    let mut tables: Vec<(u32, u32)> = Vec::new();
    for t in &guards.tables {
        match (t.table_size, t.base_byte_offset) {
            (Some(size), Some(base_bytes)) => tables.push((size, base_bytes / 4)),
            _ => break,
        }
    }
    let n_types = config
        .type_arg_counts
        .len()
        .max(config.type_class_ids.len())
        .max(config.type_result_counts.len());
    selector::ModuleCtx {
        substrate_emitted: config.a64_substrate_emitted,
        // #643 slot widths: 8 ⇒ an i64/f64 global (the `x` view).
        global_is64: config.global_widths.iter().map(|w| *w == 8).collect(),
        tables,
        // RQ-92-A64REGLOCAL: register homes for integer locals, unless the
        // opt-out lever asks for the frame-slot model.
        reg_locals: std::env::var_os(FRAME_LOCALS_ENV).is_none(),
        type_class_ids: config.type_class_ids.clone(),
        type_arg_counts: config.type_arg_counts.clone(),
        type_result_counts: config.type_result_counts.clone(),
        type_ret_float: (0..n_types)
            .map(|i| {
                config.type_ret_f32.get(i).copied().unwrap_or(false)
                    || config.type_ret_f64.get(i).copied().unwrap_or(false)
            })
            .collect(),
    }
}

/// The highest local index the body references, +1 (0 when it touches none).
///
/// RQ-57-A64PARAM (#851) landed this as a private copy here; #970 found the
/// identical defect in the ARM and RISC-V backends and moved the ONE
/// implementation to [`synth_core::referenced_locals`], where its doc comment
/// lives. Re-exported under the local name so this file's call site and the
/// #851 references to it keep reading the same — but there is now exactly one
/// definition for the three backends to agree on, which is the point.
use synth_core::referenced_locals;

/// Count register parameters from the op stream (a local index read before it is
/// written is a parameter). Mirrors the ARM/RISC-V backends' heuristic.
///
/// HONEST RESIDUAL (#851): only reachable when the driver supplied NO declared
/// param count — with a declared count [`synth_core::referenced_locals`] is exact and this
/// heuristic is not consulted. Without one, a write-first index is genuinely
/// AMBIGUOUS (param whose incoming value is dead, or non-param local), and both
/// readings can be wrong; the read-first rule keeps the #457 behaviour rather
/// than reading caller garbage for a zero-init local. The CLI always supplies a
/// declared count, so this path is effectively direct-`compile_function` only.
/// RQ-58-MIRRORS (#242): was a private copy of the read-before-write param
/// heuristic, byte-equivalent to the other two backends'. Now the ONE shared
/// definition in `synth-core`, so a correction reaches every backend.
fn count_params(wasm_ops: &[WasmOp]) -> u32 {
    synth_core::count_params_heuristic(wasm_ops)
}

impl Backend for AArch64Backend {
    fn name(&self) -> &str {
        "aarch64"
    }

    fn capabilities(&self) -> BackendCapabilities {
        BackendCapabilities {
            produces_elf: true,
            supports_rule_verification: false,
            supports_binary_verification: true,
            is_external: false,
        }
    }

    fn supported_targets(&self) -> Vec<TargetSpec> {
        vec![TargetSpec::cortex_a53()]
    }

    fn compile_function(
        &self,
        name: &str,
        ops: &[WasmOp],
        config: &CompileConfig,
    ) -> Result<CompiledFunction, BackendError> {
        // #851: the CLI's per-function compile path threads the module-wide
        // result-count + float-return tables via the config so direct `call`
        // lowers here too (a float-returning callee is loud-declined — v0/d0).
        let result_counts = config.func_result_counts.clone();
        let n = config.func_ret_f32.len().max(config.func_ret_f64.len());
        let ret_float: Vec<bool> = (0..n)
            .map(|i| {
                config.func_ret_f32.get(i).copied().unwrap_or(false)
                    || config.func_ret_f64.get(i).copied().unwrap_or(false)
            })
            .collect();
        self.compile_function_with_results(name, ops, config, &result_counts, &ret_float)
    }

    fn compile_module(
        &self,
        module: &DecodedModule,
        config: &CompileConfig,
    ) -> Result<CompilationResult, BackendError> {
        // RQ-89-IMPSIZE (#1584, #1339): an imported memory is in the index
        // space too — an imported `(pagesize 1)` was invisible to this check.
        check_page_sizes(&module.memory_index_space())?;
        check_imported_memory0(module)?;
        // #851: to lower direct `call`, EVERY locally-defined function must be
        // placed in `.text` with a `func_N` symbol — a callee is often a
        // non-exported helper, and an R_AARCH64_CALL26 needs a symbol to resolve
        // against. (Pre-#851 only exported functions were emitted; a module with
        // no local functions still errors.) Side effect, noted honestly: a
        // non-exported helper containing an unsupported op now FAILS the compile
        // instead of being silently ignored — the loud-skip contract, applied to
        // the whole reachable local set.
        // v0.92 plan B step 2 (#851): memory 0's active data segments SHIP —
        // `crate::data_init` plans the `__synth_init_memory` entry the
        // embedder calls once before any export (base in x0), refusing a
        // segment that would write past memory 0's initial size and
        // read-back-validating the emitted records (VCR-VER-003). Planned
        // here, before any body is compiled, so a refusal costs no work.
        //
        // A memory-0 segment with a NON-CONST offset is legacy-dropped at
        // decode (absent from data_segments) — the recorded reason is the only
        // trace. Shipping without it would leave its region reading ZEROS
        // where wasm guarantees segment bytes (#757/#758/#798): refuse.
        if let Some(reason) = &module.default_memory_nonconst_data {
            return Err(BackendError::CompilationFailed(format!(
                "aarch64: {reason} — refusing to ship the region uninitialized \
                 (#851)"
            )));
        }
        let data_init = plan_data_init(module)?;
        let locals: Vec<&_> = module
            .functions
            .iter()
            .filter(|f| f.index >= module.num_imported_funcs)
            .collect();
        if locals.is_empty() {
            return Err(BackendError::CompilationFailed(
                "no locally-defined functions found".into(),
            ));
        }
        if !module.functions.iter().any(|f| f.export_name.is_some()) {
            return Err(BackendError::CompilationFailed(
                "no exported functions found".into(),
            ));
        }

        // #851 lane L3 — plan the MODULE-LEVEL substrate (globals `.data` image
        // + `.text` funcref table) BEFORE compiling any body, so an
        // unrepresentable shape declines the whole compile rather than being
        // discovered after code that addresses it was emitted. `plan` is the
        // single producer of both regions, so what the code addresses and what
        // the object ships cannot disagree.
        let uses_globals = locals.iter().any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::GlobalGet(_) | WasmOp::GlobalSet(_)))
        });
        let uses_call_indirect = locals.iter().any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::CallIndirect { .. }))
        });
        let substrate = crate::substrate::plan(
            &crate::substrate::PlanInputs::from_module(module)
                .with_usage(uses_globals, uses_call_indirect),
        )
        .map_err(|e| BackendError::CompilationFailed(format!("aarch64: {e}")))?;

        // #851: per-function "returns a float" mask (v0/d0 result) — a
        // float-returning callee is loud-declined by the call lowering.
        let nrf = module.func_ret_f32.len().max(module.func_ret_f64.len());
        let func_ret_float: Vec<bool> = (0..nrf)
            .map(|i| {
                module.func_ret_f32.get(i).copied().unwrap_or(false)
                    || module.func_ret_f64.get(i).copied().unwrap_or(false)
            })
            .collect();

        // #1826: memory 0's exact size, once for the module.
        let memory0_bytes = module_memory0_bytes(module, config);

        let mut functions = Vec::new();
        let mut elf_funcs = Vec::new();
        for func in &locals {
            // The `.text` symbol is the export name when exported, else `func_N`
            // (the full function index). The relocation-target symbol is ALWAYS
            // `func_N` (added as an alias below) so a call by index resolves
            // regardless of export status.
            let func_sym = format!("func_{}", func.index);
            let name = func.export_name.clone().unwrap_or_else(|| func_sym.clone());
            // #554: honor the decoder's loud-skip marker. An op dropped at decode
            // (`_ => None`, e.g. scalar `f32.*`) is absent from `func.ops`, so it
            // never reaches the selector's unsupported-op guard — lowering the
            // remaining stream would be a silent miscompile. Reject honestly,
            // matching the milestone-1 "unsupported wasm op" contract.
            if let Some(reason) = &func.unsupported {
                return Err(BackendError::CompilationFailed(format!(
                    "function '{name}' contains an unsupported operator ({reason}) \
                     dropped at decode — refusing to emit a silent miscompile \
                     (#369, #554)"
                )));
            }
            // THIS function's facts, from the MODULE (#1745): the declared
            // param count (#457) caps the param-count inference, the f32/f64
            // param masks home float params in V registers, and the
            // blocktype arity is the only channel carrying a frame's block
            // type. None of the three was threaded from the module: the count
            // was read from the CALLER's config, and with a default config a
            // value-carrying block lowered as void (returning the caller's
            // x0), a zero-initialised local was read from x1, and a float
            // param did not compile.
            // #851: thread num_imports + func_arg_counts (call metadata) so the
            // call lowering can classify import vs local and marshal args.
            let func_config = CompileConfig {
                num_imports: module.num_imported_funcs,
                func_arg_counts: module.func_arg_counts.clone(),
                // #851 lane L3: the substrate metadata + the fail-safe gate.
                // `emitted` is true only when `plan` produced a region that the
                // ELF build below actually places.
                a64_substrate_emitted: substrate.emitted,
                call_indirect_guards: module.call_indirect_guards(),
                // #1643: 0 (loud decline) for an expected type with a strict
                // declared subtype in the region — equality would false-trap.
                type_class_ids: module.dispatch_type_class_ids(),
                type_arg_counts: module.type_arg_counts.clone(),
                type_result_counts: module.type_result_counts.clone(),
                type_ret_f32: module.type_ret_f32.clone(),
                type_ret_f64: module.type_ret_f64.clone(),
                global_widths: module.globals.iter().map(|g| g.slot_bytes).collect(),
                memory0_bytes,
                ..config.for_function(module, func)
            };
            let compiled = self.compile_function_with_results(
                &name,
                &func.ops,
                &func_config,
                &module.func_result_counts,
                &func_ret_float,
            )?;
            // Symbol aliases at this function's `.text` offset: always `func_N`;
            // plus the export name when it differs (so both `run` and `func_1`
            // resolve to the same body).
            let mut aliases = vec![func_sym.clone()];
            if let Some(exp) = &func.export_name
                && *exp != func_sym
            {
                aliases.push(exp.clone());
            }
            elf_funcs.push(ElfFunction::code(
                aliases,
                compiled.code.clone(),
                compiled.relocations.clone(),
            ));
            functions.push(compiled);
        }

        // #851 lane L3: the funcref table goes LAST in `.text`, so every real
        // function keeps the offset it had before the table existed.
        if let Some(table) = substrate.table {
            elf_funcs.push(table);
        }
        // v0.92: the data initializer after it, for the same reason — a
        // data-free module emits none and stays byte-identical.
        if let Some(init) = data_init {
            elf_funcs.push(init);
        }
        // #1017 (VCR-REACH-002): rewrite each import call's `func_N` relocation
        // to the import's wasm FIELD name (ARM's `build_relocatable_elf` #173
        // rewrite, ported) and hand the field names to the ELF builder as the
        // undefined-external ALLOWLIST — a `bl fd_write` site becomes an
        // `SHN_UNDEF` symbol the host linker resolves. An import the module
        // does not name keeps its `func_N` symbol, which the builder's #1013
        // guard refuses (never a fabricated external, never a dropped reloc).
        // The table's import trampolines already carry field names (see
        // `substrate::plan_table`); the allowlist covers them too. A module
        // with no function imports passes an empty list — byte-identical.
        let import_syms = crate::substrate::import_func_symbols(module);
        for f in &mut elf_funcs {
            for r in &mut f.relocations {
                if let Some(rest) = r.symbol.strip_prefix("func_")
                    && let Ok(i) = rest.parse::<u32>()
                    && i < module.num_imported_funcs
                    && let Some(name) = import_syms.get(i as usize).filter(|n| !n.is_empty())
                {
                    r.symbol = name.clone();
                }
            }
        }
        let elf = elf::build_relocatable_object_full(&elf_funcs, &substrate.globals, &import_syms)?;
        Ok(CompilationResult {
            functions,
            elf: Some(elf),
            backend_name: self.name().to_string(),
        })
    }

    fn is_available(&self) -> bool {
        true
    }
}
