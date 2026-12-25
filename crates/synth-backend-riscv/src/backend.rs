//! RISC-V `Backend` trait implementation — plumbs the selector + encoder + ELF
//! builder behind the same interface as `synth_backend::ArmBackend`.
//!
//! The skeleton supports a narrow subset of WASM (i32 arithmetic, params,
//! `local.get`/`local.set`). Full feature parity with the ARM backend is the
//! Track B2/B3/B4 deliverable.

use crate::elf_builder::{RiscVElfBuilder, RiscVElfFunction};
use crate::selector::{RvBoundsMode, RvGlobalsCtx, SelectorOptions, select_with_declared_locals};
use synth_core::backend::{
    Backend, BackendCapabilities, BackendError, CompilationResult, CompileConfig, CompiledFunction,
    SafetyBounds,
};
use synth_core::target::{ArchFamily, IsaVariant, TargetSpec};
use synth_core::wasm_decoder::DecodedModule;
use synth_core::wasm_op::WasmOp;

pub struct RiscVBackend;

/// RQ-89-PAGESIZEAPI (#1339): the RV32 `memory.size` lowering is
/// `li rd, bytes / 65536` — it does not read the declared page size, so a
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
             which the RV32 backend does not honour: its `memory.size` \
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
                 RV32 backend bakes memory 0's size into the code, which is \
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

impl RiscVBackend {
    pub fn new() -> Self {
        Self
    }
}

impl Default for RiscVBackend {
    fn default() -> Self {
        Self::new()
    }
}

impl Backend for RiscVBackend {
    fn name(&self) -> &str {
        "riscv"
    }

    fn capabilities(&self) -> BackendCapabilities {
        BackendCapabilities {
            produces_elf: true,
            supports_rule_verification: false, // not yet — coming with B2 selector port
            supports_binary_verification: true,
            is_external: false,
        }
    }

    fn supported_targets(&self) -> Vec<TargetSpec> {
        vec![TargetSpec::riscv32imac()]
    }

    fn compile_module(
        &self,
        module: &DecodedModule,
        config: &CompileConfig,
    ) -> Result<CompilationResult, BackendError> {
        ensure_supported_target(&config.target)?;
        // RQ-89-IMPSIZE (#1584, #1339): an imported memory is in the index
        // space too — an imported `(pagesize 1)` was invisible to this check.
        check_page_sizes(&module.memory_index_space())?;
        check_imported_memory0(module)?;
        // Only `data_segments` reaches the object below.
        if let Some(reason) = &module.default_memory_nonconst_data {
            return Err(BackendError::CompilationFailed(format!(
                "riscv: {reason} — refusing to ship the region uninitialized"
            )));
        }
        if let Some((memory, _, _)) = module.extra_memory_data_segments.first() {
            return Err(BackendError::CompilationFailed(format!(
                "riscv: a data segment initializes memory {memory}, and this backend \
                 places data in memory 0 only. Refusing: no object is written"
            )));
        }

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

        // Resolve the bounds-check mode once, using the module's first memory
        // (if any) to populate the size for Software/Mask modes.
        //
        // RQ-89-IMPSIZE (#1584): memory 0 is the IMPORTED memory when there is
        // one (its limits are pinned — `check_imported_memory0` above). This
        // read the DEFINED list only, sizing an imported-only module as 0.
        let mem_size = module.memory0().map(|m| m.initial_bytes()).unwrap_or(0);
        let opts = build_options(config, mem_size)?;

        // RQ-63-RVGLOBAL (#242): plan the globals region BEFORE compiling any
        // body, so an unrepresentable initializer declines the whole compile
        // rather than being discovered after code addressing it was emitted.
        // `plan_image` is the single producer of the region, and the selector
        // prices slot offsets with the same layout function, so what the code
        // addresses and what the object ships cannot disagree. A module whose
        // compiled functions never touch a global plans NOTHING (no region,
        // no symbol) and stays byte-identical.
        let uses_globals = exports.iter().any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::GlobalGet(_) | WasmOp::GlobalSet(_)))
        });
        let globals_image = if uses_globals {
            crate::globals::plan_image(&module.globals)
                .map_err(|e| BackendError::CompilationFailed(format!("riscv: {e}")))?
        } else {
            Vec::new()
        };
        let module_cfg = CompileConfig {
            num_imported_globals: module
                .imports
                .iter()
                .filter(|i| matches!(i.kind, synth_core::wasm_decoder::ImportKind::Global))
                .count() as u32,
            global_widths: {
                let mut w = Vec::new();
                for g in &module.globals {
                    let i = g.index as usize;
                    if w.len() <= i {
                        w.resize(i + 1, 4);
                    }
                    w[i] = g.slot_bytes;
                }
                w
            },
            global_mutable: {
                let mut m = Vec::new();
                for g in &module.globals {
                    let i = g.index as usize;
                    if m.len() <= i {
                        m.resize(i + 1, true);
                    }
                    m[i] = g.mutable;
                }
                m
            },
            // FAIL-SAFE: true only because the ELF build below places it.
            rv32_globals_emitted: !globals_image.is_empty(),
            ..config.clone()
        };
        let config = &module_cfg;

        let mut functions = Vec::new();
        let mut elf_funcs = Vec::new();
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
            // THIS function's facts, from the MODULE (#1745): the declared
            // param count (#457) caps the access-pattern param inference, so
            // a read-before-write local gets a zero-inited frame slot instead
            // of an argument-register home; the i64-param mask places each
            // param in its a-register (pair); the blocktype arity (#1093,
            // #1739) drives the value-carrying branches and the
            // parameter-taking-block decline. The count was read from the
            // CALLER's config and the i64 mask was never set here, so a
            // library caller with a default config got wrong code.
            let func_config = config.for_function(module, func);
            let cfg = &func_config;
            let compiled = compile_function_with_opts(&name, &func.ops, cfg, opts)?;
            elf_funcs.push(RiscVElfFunction {
                name: compiled.name.clone(),
                aliases: Vec::new(),
                ops: compile_to_riscv_ops(&func.ops, cfg, opts, &compiled)?,
            });
            functions.push(compiled);
        }

        // #871: rewrite external-call labels to real symbol names before the
        // ELF build. The selector emits `Call { label: "synth_func_N" }` (N =
        // full wasm index, imports first); map an IMPORT index to its wasm
        // field name (undefined symbol, host linker resolves — the ARM #197
        // contract) and a LOCAL index to that function's defined symbol. An
        // unmapped label (a call to an uncompiled local function) stays as-is
        // and becomes an undefined `synth_func_N` — loud at link time, never
        // a silent hole.
        let mut label_to_symbol: std::collections::HashMap<String, String> =
            std::collections::HashMap::new();
        for imp in &module.imports {
            if matches!(imp.kind, synth_core::wasm_decoder::ImportKind::Function(_)) {
                label_to_symbol.insert(format!("synth_func_{}", imp.index), imp.name.clone());
            }
        }
        for (func, compiled) in exports.iter().zip(functions.iter()) {
            label_to_symbol.insert(format!("synth_func_{}", func.index), compiled.name.clone());
        }
        for f in &mut elf_funcs {
            for op in &mut f.ops {
                if let crate::riscv_op::RiscVOp::Call { label } = op
                    && let Some(sym) = label_to_symbol.get(label)
                {
                    *label = sym.clone();
                }
            }
        }

        // #798: ship the module's active data segments as `.wasm_data` records
        // (declaration order — the startup's record-order copy preserves
        // later-wins), then READ BACK the emitted blob and validate the image
        // it serves against the declared segments. Empty segments ⇒ empty blob
        // ⇒ byte-identical object.
        let segments: Vec<synth_core::static_data_addr::DataSegment> = module
            .data_segments
            .iter()
            .map(|(off, d)| synth_core::static_data_addr::DataSegment {
                linmem_off: *off,
                bytes: d.clone(),
            })
            .collect();
        let wasm_data = synth_core::static_data_addr::pack_segment_records(&segments);
        let served = synth_core::static_data_addr::served_image_from_records(&wasm_data)
            .ok_or_else(|| {
                BackendError::CompilationFailed(
                    "VCR-VER-003 (#798): emitted .wasm_data records failed to parse back \
                     — this is a compiler bug in the record packing"
                        .into(),
                )
            })?;
        if let synth_core::static_data_addr::ImageVerdict::Mismatch(m) =
            synth_core::static_data_addr::validate_served_image(&segments, &served)
        {
            return Err(BackendError::CompilationFailed(format!(
                "VCR-VER-003 (#798): the shipped .wasm_data records serve {} byte(s) that \
                 disagree with the runtime linear-memory image (first: {}) — compiler bug \
                 in the record packing",
                m.len(),
                m[0].describe()
            )));
        }

        // RQ-91-RV32ISA (#1744): the header's RVC bit follows the profile.
        let builder =
            RiscVElfBuilder::new_relocatable().with_profile(target_profile(&config.target)?);
        // RQ-63-RVGLOBAL: the planned globals image ships as `.data` +
        // `__synth_globals`; empty ⇒ byte-identical to `build_with_data`.
        let elf = builder
            .build_object_with_globals(&elf_funcs, &wasm_data, &globals_image, &[])
            .map_err(|e| BackendError::CompilationFailed(format!("RISC-V ELF emit: {e}")))?;

        Ok(CompilationResult {
            functions,
            elf: Some(elf),
            backend_name: self.name().to_string(),
        })
    }

    fn compile_function(
        &self,
        name: &str,
        ops: &[WasmOp],
        config: &CompileConfig,
    ) -> Result<CompiledFunction, BackendError> {
        ensure_supported_target(&config.target)?;
        // #953 (SECURITY): `linear_memory_bytes` is the memory size, FULL STOP.
        // Zero means zero bytes — it is NOT a sentinel for "unset".
        //
        // This used to fall back to 1 wasm page when the value was 0, for "a
        // hand-built driver with no module context". But 0 is also exactly what
        // a module legitimately declaring `(memory 0)` produces, and the two
        // were indistinguishable — so the fallback INVENTED a 65532-byte bound
        // for a module that declared none, and every address in 0..=65532
        // passed the `--safety-bounds software` guard for a memory with no
        // bytes. Reads and writes both.
        //
        // That is the #932 disease running the other way, one release later:
        // there `unwrap_or(0)` turned "no floor establishable" into "the floor
        // is 0 bytes" and STRIPPED guards; here 0 meant "unset" and INVENTED
        // one. A number that means both a value and its own absence will keep
        // producing this.
        //
        // The other two backends already do it this way and are correct:
        // aarch64 reads `config.linear_memory_bytes` raw (and folds to an
        // unconditional `brk` at size 0, since with zero pages every access is
        // statically out of bounds), and ARM derives its bound from a runtime
        // register with an underflow check. rv32 was the anomaly.
        //
        // CONTRACT for callers with no module context: state the size. Leaving
        // it 0 now means "zero-byte memory" and every access traps — which
        // fails CLOSED. Exactly one in-tree caller relied on the old fallback
        // (`compile_with_software_bounds_emits_bgeu_in_function_bytes`); it now
        // sets the size explicitly, which is what a real driver would do.
        let mem_size = config.linear_memory_bytes;
        let opts = build_options(config, mem_size)?;
        compile_function_with_opts(name, ops, config, opts)
    }

    fn is_available(&self) -> bool {
        true
    }
}

/// Build `SelectorOptions` from the `CompileConfig`'s safety knobs.
///
/// Errors out (compile-time) when the user picks `SafetyBounds::Mask` with a
/// non-power-of-two memory size, per the design doc §3.1 path C.
fn build_options(config: &CompileConfig, mem_size: u32) -> Result<SelectorOptions, BackendError> {
    let bounds = match config.effective_safety_bounds() {
        SafetyBounds::None => RvBoundsMode::None,
        SafetyBounds::Mpu => RvBoundsMode::Pmp,
        SafetyBounds::Software => RvBoundsMode::Software { mem_size },
        SafetyBounds::Mask => {
            if mem_size == 0 || !mem_size.is_power_of_two() {
                return Err(BackendError::UnsupportedConfig(format!(
                    "--safety-bounds mask requires a power-of-two linear-memory size, got {} bytes — switch to --safety-bounds software for the deterministic check",
                    mem_size
                )));
            }
            RvBoundsMode::Mask { mask: mem_size - 1 }
        }
    };
    Ok(SelectorOptions {
        bounds,
        signed_div_overflow_trap: true,
        // #223/#242 (VCR-SEL-005): `memory.size` materializes the current page
        // count from the module's FIXED linear-memory size. `mem_size` is the
        // module's first-memory `initial_bytes()` (or the 64 KiB default on the
        // no-module `compile_function` path), matching the linker-reserved
        // region — so `memory.size` == the declared pages, byte-stable.
        linear_memory_bytes: mem_size,
    })
}

fn compile_function_with_opts(
    name: &str,
    ops: &[WasmOp],
    config: &CompileConfig,
    opts: SelectorOptions,
) -> Result<CompiledFunction, BackendError> {
    ensure_supported_target(&config.target)?;
    check_page_log2(0, config.memory0_page_log2)?;

    // #1093: a PARAMETER-taking block type (`if`/`block`/`loop (param ..)`,
    // wasm multi-value) declines LOUDLY before selection. The RV32 selector's
    // control frames record `stack_height_at_entry` and reconcile if/else arms
    // and branch edges against it; block params sit BELOW that checkpoint, so
    // `lower_else`'s `split_off(entry)` panics ("`at` split index ... should
    // be <= len ...") and the else-less / branch-edge shapes silently produce
    // the wrong join value (see `find_param_block_type` for the measured
    // matrix). This is the aarch64 VCR-A64-CF-001 frame-open refusal ported,
    // NOT multi-value support. Checked on the driver's ORIGINAL stream — the
    // one the decoder's ordinal side-table was built against (the
    // `memory.grow(0)` fold below never touches Block/Loop/If, but the
    // original stream is the honest key regardless). Empty side-table
    // (hand-built op streams) ⇒ never fires ⇒ byte-identical.
    if let Some((what, ord, arity)) =
        synth_core::find_param_block_type(ops, &config.current_func_block_arity)
    {
        return Err(BackendError::CompilationFailed(
            synth_core::param_block_decline_msg("the RV32 selector", what, ord, arity),
        ));
    }

    let num_params = effective_num_params(ops, config);
    // #539/#242 (VCR-SEL-005): fold `i32.const 0; memory.grow` → `memory.size`
    // BEFORE selection (shared with ARM), so the legal `memory.grow(0)` "return
    // current size" idiom isn't miscompiled to the fixed-memory `-1` sentinel.
    // `num_params` is unaffected (the fold only touches the memory-op body).
    let folded = synth_core::rewrite_memory_grow_zero(ops);
    // VCR-MEM-004 (#901): the proven-safe marks index the DRIVER's stream;
    // the fold above is the only rewrite between it and selection, and if it
    // fired (or a mark names anything but an i32 access) every mark is
    // dropped, loudly, and every guard is emitted. Guards exist only under
    // `Software`, so no other mode reads a mark.
    let guard_elide = guard_elision_marks(ops, &folded, config, opts);
    let ops = folded.as_slice();
    // #312: pass the decoder's "returns i64" tables down so call-fed i64
    // locals get 8-byte frame slots and i64 call results the a0:a1 pair.
    // RQ-63-RVGLOBAL: and the module-level globals context (fail-safe —
    // declines unless the driver placed the region).
    let selection = select_with_declared_locals(
        ops,
        num_params,
        opts,
        &config.func_ret_i64,
        &config.type_ret_i64,
        &config.func_arg_counts,
        &config.func_result_counts,
        &globals_ctx(config),
        &config.current_func_params_i64,
        // #1739: a branch carries its target's declared arity.
        &config.current_func_block_arity,
        // #1762: a never-written i64/f64 local is wide by declaration only.
        &declared_wide_locals(config),
        &guard_elide,
    )
    .map_err(|e| BackendError::CompilationFailed(format!("RISC-V selector: {e}")))?;
    // PROTOTYPE (#1856): opt-in out-of-line traps, before every check below
    // so they see the stream that is encoded. `compile_to_riscv_ops` applies
    // the same pass, so the two selection runs still agree op for op.
    let mut selection = selection;
    if crate::trap_layout::enabled() {
        selection.ops = crate::trap_layout::outline_traps(selection.ops);
    }

    // VCR-RA-003 for RISC-V (#815, epic #242): UNCONDITIONAL per-compilation
    // register-allocation validation, the RV32 analogue of the ARM-only
    // `synth_synthesis::liveness::validate_final_allocation`. It proves — by
    // construction, on the EXACT emitted stream — that the allocation preserves
    // the two STRAIGHT-LINE invariants whose reference lives in the stream: (1)
    // callee-saved preservation (a written `s`-register saved+restored by the
    // prologue/epilogue) and (2) spill-slot non-aliasing (no live frame slot
    // overwritten before its reload). Runs on every RV32 compile in the DEFAULT
    // `--features riscv` build (NOT behind `--features verify`; a verify-gated
    // check would be dormant in the build that ships — the #757 / VCR-VER-003
    // lesson) and hard-errors on a VIOLATION. A `NotAttempted` verdict (a `Call`
    // — the ARM phase-2 across-call/across-join frontier, which has no RV CFG
    // machinery yet) is NON-FATAL: the two straight-line invariants still ran and
    // held; only the past-straight-line reasoning is declined (decline > guess).
    // Frozen-safe: it emits nothing, so RV32 `.text` is byte-identical.
    match crate::alloc_validator::validate_final_allocation_rv32_with_homes(
        &selection.ops,
        &selection.local_homes,
    ) {
        crate::alloc_validator::RaFinalVerdict::Violation(v) => {
            return Err(BackendError::CompilationFailed(format!(
                "VCR-RA-003 (RV32): register-allocation validation FAILED — {v:?}. \
                 The emitted stream violates a register-allocation invariant \
                 (callee-saved preservation / spill-slot non-aliasing); this is a \
                 compiler bug, not a program error. Refusing to emit a miscompiled \
                 object."
            )));
        }
        crate::alloc_validator::RaFinalVerdict::NotAttempted { reason } => {
            if std::env::var_os("SYNTH_RA003_VERBOSE").is_some() {
                eprintln!(
                    "VCR-RA-003 (RV32): past-straight-line validation NOT ATTEMPTED \
                     ({reason}) — callee-saved / spill-slot invariants held; \
                     across-call/across-join reasoning declined on this shape."
                );
            }
        }
        crate::alloc_validator::RaFinalVerdict::Consistent => {}
    }

    // RQ-91-RV32ISA (#1744): every emitted instruction must lie inside the
    // declared profile. Checked on the EMITTED stream, so a lowering that
    // reaches an M op indirectly (`i64.popcnt`'s byte-sum multiply,
    // `i64.mul`'s limb product) cannot slip past a per-wasm-op list. A
    // profile without M refuses the function; RV32IMAC accepts every op
    // the selector has, so its output is unchanged.
    let profile = target_profile(&config.target)?;
    if let Some((ext, op)) = profile.first_violation(&selection.ops) {
        return Err(BackendError::CompilationFailed(format!(
            "RV32 target `{}` has no `{}` extension, but function '{name}' lowers \
             to {op:?}, which needs it. Refusing rather than emitting an \
             instruction the core cannot execute (#1744). Compile for a profile \
             that includes `{}` (e.g. rv32im, rv32imc/esp32c3, rv32imac).",
            profile.name(),
            ext.letter(),
            ext.letter(),
        )));
    }

    // Encode the function via the ELF builder's per-function pipeline so
    // we benefit from label resolution. We keep the raw bytes plus the
    // external-call relocations (#871) — that's what `CompiledFunction`
    // carries.
    let elf_func = RiscVElfFunction {
        name: name.to_string(),
        aliases: Vec::new(),
        ops: selection.ops,
    };
    let (bytes, call_relocs) = encode_function_bytes(&elf_func)?;

    // #871: an external `Call` (an import, or another function in the module)
    // becomes an 8-byte `auipc ra, 0 ; jalr ra, 0(ra)` placeholder plus an
    // `R_RISCV_CALL_PLT` relocation against the selector's `synth_func_N`
    // label. The CLI maps `synth_func_{import_index}` to the wasm field name
    // (undefined symbol, host-resolved) and `synth_func_{local_index}` to the
    // defined function symbol — the ARM `--relocatable` contract mirrored.
    // RQ-63-RVGLOBAL: the globals `la` pair adds HI20 + LO12_I records
    // against `__synth_globals` — the kind was fixed by the assembler at the
    // site that knows the instruction shape (`RiscVRelocKind`), and maps to
    // the arch-neutral kind through that enum's own `core_kind` — no
    // decision here, so this MC/DC-scored function's branch population is
    // unchanged.
    let relocations = call_relocs
        .into_iter()
        .map(|r| synth_core::backend::CodeRelocation {
            offset: r.offset,
            symbol: r.symbol,
            kind: r.kind.core_kind(),
            access_width: None,
            addend: 0,
        })
        .collect();

    Ok(CompiledFunction {
        name: name.to_string(),
        code: bytes,
        wasm_ops: ops.to_vec(),
        relocations,
        // RISC-V DWARF `.debug_line` emission is a VCR-DBG-001 follow-up; no
        // source map produced yet (empty ⇒ the emitter skips this backend).
        line_map: Vec::new(),
        // VCR-DEC-003 (#396): provenance is ARM-only in v1 (empty ⇒ skipped).
        branch_map: Vec::new(),
        // #778: WCET cycle model is ARM(Thumb-2)-only in v1 (RISC-V has no
        // per-op cycle table yet) — no bound emitted for this backend.
        wcet: None,
        wcet_intermediate: None,
        // No ArmInstruction stream on this backend -> no stack profile.
        // The CLI reports this as an explicit decline, never as 0 bytes.
        stack_frame: None,
        // #1831: mapping symbols are an ARM (AAELF32) feature; unused here.
        data_ranges: Vec::new(),
    })
}

/// RQ-91-RV32ISA (#1744): the target's declared extension set.
fn target_profile(target: &TargetSpec) -> Result<crate::isa::Rv32Profile, BackendError> {
    crate::isa::Rv32Profile::from_target(target).map_err(BackendError::UnsupportedConfig)
}

fn ensure_supported_target(target: &TargetSpec) -> Result<(), BackendError> {
    if !matches!(target.family, ArchFamily::RiscV) {
        return Err(BackendError::UnsupportedConfig(format!(
            "RISC-V backend cannot compile for {:?}",
            target.family
        )));
    }
    if !matches!(
        target.isa,
        IsaVariant::RiscV32 { .. } | IsaVariant::RiscV64 { .. }
    ) {
        return Err(BackendError::UnsupportedConfig(format!(
            "RISC-V backend requires RiscV32/RiscV64 ISA, got {:?}",
            target.isa
        )));
    }
    Ok(())
}

/// Mirrors the ARM backend's parameter inference: walk the wasm and find
/// the highest LocalGet index that is read before being assigned.
/// RQ-58-MIRRORS (#242): was a private copy of the read-before-write param
/// heuristic, byte-equivalent to the other two backends'. Now the ONE shared
/// definition in `synth-core`, so a correction reaches every backend.
fn count_params(wasm_ops: &[WasmOp]) -> u32 {
    synth_core::count_params_heuristic(wasm_ops)
}

/// #457: settle the param count with the DECLARED count when the driver
/// supplied one. A read-before-write non-param local (which WASM
/// zero-initializes) is indistinguishable from a param to `count_params` — it
/// was homed in an argument register and read caller garbage instead of 0. The
/// selector zero-inits the reclassified locals' frame slots.
///
/// #970 (RQ-57-CONDPARAM): the declared-count bound is
/// `min(highest REFERENCED index + 1, declared)`, NOT `min(count_params(ops),
/// declared)`. The old rule demoted a CONDITIONALLY-written param to a
/// non-param local, and because that local's first access is a WRITE the #457
/// zero-init skipped it too — so the branch that does not write it read an
/// UNINITIALISED frame slot (`lw t0, 0(sp)` over a slot no path had stored).
/// Measured under unicorn with the sub-SP stack poisoned, `cond_write_param(0,
/// 42)` returned the poison word: previous-frame bytes, an information-
/// disclosure shape rather than merely a wrong value. See
/// [`synth_core::referenced_locals`]. `min` (not a plain override) keeps the
/// leniency for a body that only touches the first few of many declared params.
fn effective_num_params(ops: &[WasmOp], config: &CompileConfig) -> u32 {
    match config.current_func_param_count {
        Some(declared) => synth_core::referenced_locals(ops).min(declared),
        None => count_params(ops),
    }
}

/// Re-encode the selector's output to flat bytes + external-call relocations
/// (#871) — the same per-function assembly `build_object` uses (identical
/// bytes by construction), exposed for `compile_function` (which doesn't
/// return ELF). Relocation offsets are function-relative.
fn encode_function_bytes(
    f: &RiscVElfFunction,
) -> Result<(Vec<u8>, Vec<crate::elf_builder::RiscVCallReloc>), BackendError> {
    let builder = RiscVElfBuilder::new_relocatable();
    builder
        .assemble_single_function(f)
        .map_err(|e| BackendError::CompilationFailed(format!("RISC-V function emit: {e}")))
}

/// Re-run the selector for a function whose `CompiledFunction` we already have.
/// We don't store the `RiscVOp` sequence in `CompiledFunction` to keep it
/// arch-neutral, so this re-derives it on demand for ELF emission.
fn compile_to_riscv_ops(
    ops: &[WasmOp],
    config: &CompileConfig,
    opts: SelectorOptions,
    _compiled: &CompiledFunction,
) -> Result<Vec<crate::riscv_op::RiscVOp>, BackendError> {
    let num_params = effective_num_params(ops, config);
    // Same `memory.grow(0)` fold as `compile_function_with_opts` — this path
    // re-runs selection to produce the ELF bytes and MUST match it op-for-op
    // (#539/#242), or the two selections would disagree.
    let folded = synth_core::rewrite_memory_grow_zero(ops);
    // #901: the same marks as the first selection run.
    let guard_elide = guard_elision_marks(ops, &folded, config, opts);
    let ops = folded.as_slice();
    let selection = select_with_declared_locals(
        ops,
        num_params,
        opts,
        &config.func_ret_i64,
        &config.type_ret_i64,
        &config.func_arg_counts,
        &config.func_result_counts,
        &globals_ctx(config),
        &config.current_func_params_i64,
        // #1739: a branch carries its target's declared arity.
        &config.current_func_block_arity,
        // #1762: a never-written i64/f64 local is wide by declaration only.
        &declared_wide_locals(config),
        &guard_elide,
    )
    .map_err(|e| BackendError::CompilationFailed(format!("RISC-V selector: {e}")))?;
    // PROTOTYPE (#1856): the same opt-in pass as `compile_function_with_opts`.
    if crate::trap_layout::enabled() {
        return Ok(crate::trap_layout::outline_traps(selection.ops));
    }
    Ok(selection.ops)
}

/// VCR-MEM-004 (#901): the bounds-guard elision marks the selector may
/// consume for `folded`, the stream it is handed. Both selection runs of a
/// function (`compile_function_with_opts` and `compile_to_riscv_ops`) take
/// them from here, so they cannot disagree.
fn guard_elision_marks(
    driver_ops: &[WasmOp],
    folded: &[WasmOp],
    config: &CompileConfig,
    opts: SelectorOptions,
) -> Vec<usize> {
    if !matches!(opts.bounds, RvBoundsMode::Software { .. }) {
        return Vec::new();
    }
    synth_core::proven_safe::marks_for_selection(
        driver_ops,
        folded,
        &config.proven_safe_mem_elide,
        "riscv",
    )
}

/// #1762: which non-param locals of the current function are DECLARED with
/// an 8-byte type (i64 or f64), by declaration order. Both tables come from
/// the decoder (`FunctionOps::declared_i64_locals` / `declared_float_locals`,
/// where 8 marks an f64) and are empty for a hand-built op stream.
fn declared_wide_locals(config: &CompileConfig) -> Vec<bool> {
    let i64s = &config.current_func_declared_i64_locals;
    let floats = &config.current_func_declared_float_locals;
    (0..i64s.len().max(floats.len()))
        .map(|k| i64s.get(k).copied().unwrap_or(false) || floats.get(k).copied().unwrap_or(0) == 8)
        .collect()
}

/// RQ-63-RVGLOBAL (#242): the selector's module-level globals context, from
/// the arch-neutral `CompileConfig` fields the driver filled in. With
/// `rv32_globals_emitted` false (the default) every global access declines.
fn globals_ctx(config: &CompileConfig) -> RvGlobalsCtx {
    RvGlobalsCtx {
        emitted: config.rv32_globals_emitted,
        num_imported: config.num_imported_globals,
        widths: config.global_widths.clone(),
        mutable: config.global_mutable.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::register::Reg;
    use crate::riscv_op::RiscVOp;

    #[test]
    fn backend_name_and_caps() {
        let b = RiscVBackend::new();
        assert_eq!(b.name(), "riscv");
        let caps = b.capabilities();
        assert!(caps.produces_elf);
        assert!(!caps.is_external);
    }

    #[test]
    fn supported_targets_include_riscv32imac() {
        let b = RiscVBackend::new();
        let targets = b.supported_targets();
        assert!(
            targets
                .iter()
                .any(|t| matches!(t.family, ArchFamily::RiscV))
        );
    }

    #[test]
    fn rejects_arm_target() {
        let b = RiscVBackend::new();
        let cfg = CompileConfig {
            target: TargetSpec::cortex_m4f(),
            ..Default::default()
        };
        let r = b.compile_function("test", &[], &cfg);
        assert!(matches!(r, Err(BackendError::UnsupportedConfig(_))));
    }

    #[test]
    fn compiles_simple_add_to_bytes() {
        let b = RiscVBackend::new();
        let cfg = CompileConfig {
            target: TargetSpec::riscv32imac(),
            ..Default::default()
        };
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        let f = b.compile_function("add", &ops, &cfg).unwrap();
        assert_eq!(f.name, "add");
        // Should have at least 5 instructions × 4 bytes = 20 bytes
        // (mv t0,a0; mv t1,a1; add t0,t0,t1; mv a0,t0; ret)
        assert!(f.code.len() >= 20, "code was {} bytes", f.code.len());
        // Last 4 bytes are the `jalr zero, 0(ra)` ret = 0x00008067
        let last = &f.code[f.code.len() - 4..];
        assert_eq!(
            u32::from_le_bytes([last[0], last[1], last[2], last[3]]),
            0x00008067
        );
    }

    /// RQ-91-RV32ISA (#1744): a profile without M refuses an M lowering;
    /// with M the same function compiles, and RV32IMAC's bytes are the ones
    /// rv32im produces (the profile changes refusal and e_flags, never code).
    #[test]
    fn profile_without_m_refuses_mul_1744() {
        let b = RiscVBackend::new();
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Mul,
            WasmOp::End,
        ];
        let cfg = |t: &str| CompileConfig {
            target: TargetSpec::from_triple(t).unwrap(),
            ..Default::default()
        };
        let err = b.compile_function("f", &ops, &cfg("rv32i")).unwrap_err();
        let msg = format!("{err}");
        assert!(
            msg.contains("has no `m` extension") && msg.contains("#1744"),
            "{msg}"
        );
        let im = b.compile_function("f", &ops, &cfg("rv32im")).unwrap();
        let imac = b.compile_function("f", &ops, &cfg("rv32imac")).unwrap();
        assert_eq!(im.code, imac.code);
        // The base-ISA control compiles under rv32i.
        let add = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        assert!(b.compile_function("f", &add, &cfg("rv32i")).is_ok());
    }

    #[test]
    fn count_params_basic() {
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::LocalGet(2),
            WasmOp::I32Add,
            WasmOp::I32Add,
        ];
        assert_eq!(count_params(&ops), 3);
    }

    #[test]
    fn count_params_local_set_first_excludes() {
        let ops = vec![
            WasmOp::LocalGet(0), // param
            WasmOp::LocalSet(1), // local var (set first)
            WasmOp::LocalGet(1), // re-read
        ];
        assert_eq!(count_params(&ops), 1);
    }

    /// #457: the declared param count caps the inference — a read-before-write
    /// local (inference: param) is reclassified onto the zero-inited frame
    /// path. `min`, not override: declared >= inferred changes nothing.
    #[test]
    fn effective_num_params_caps_inference_457() {
        let ops = vec![
            WasmOp::LocalGet(0), // param
            WasmOp::LocalGet(1), // read-before-write local → inference says param
            WasmOp::I32Add,
            WasmOp::End,
        ];
        assert_eq!(count_params(&ops), 2);
        let unknown = CompileConfig {
            target: TargetSpec::riscv32imac(),
            ..Default::default()
        };
        assert_eq!(effective_num_params(&ops, &unknown), 2);
        let declared = CompileConfig {
            current_func_param_count: Some(1),
            ..unknown.clone()
        };
        assert_eq!(effective_num_params(&ops, &declared), 1);
        let over_declared = CompileConfig {
            current_func_param_count: Some(4),
            ..unknown.clone()
        };
        assert_eq!(
            effective_num_params(&ops, &over_declared),
            2,
            "declared >> referenced stays at the referenced count (byte-identity)"
        );
    }

    /// #970: a CONDITIONALLY-written param must stay a param.
    ///
    /// The read-first heuristic sees `LocalSet(1)` before any `LocalGet(1)` in
    /// LINEAR op order and demotes index 1 — even though the `if` means the
    /// write may not execute. The demoted local's first access is a WRITE, so
    /// the #457 zero-init skipped it too and the fall-through arm executed
    /// `lw t0, 0(sp)` over a slot no path had stored: previous-frame bytes,
    /// not the incoming argument (executed evidence:
    /// `scripts/repro/cond_write_param_970_riscv_differential.py`).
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
        let base = CompileConfig {
            target: TargetSpec::riscv32imac(),
            ..Default::default()
        };
        assert_eq!(
            count_params(&ops),
            1,
            "the read-first heuristic must still undercount (this is the defect)"
        );
        let declared = CompileConfig {
            current_func_param_count: Some(2),
            ..base.clone()
        };
        assert_eq!(
            effective_num_params(&ops, &declared),
            2,
            "a conditionally-written param must be counted as a param"
        );
        // No declared count: the legacy inference, unchanged (honest residual).
        assert_eq!(effective_num_params(&ops, &base), count_params(&ops));
    }

    #[test]
    fn manual_riscv_op_round_trip() {
        // Exercise compile_to_riscv_ops directly.
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::LocalGet(1),
            WasmOp::I32Add,
            WasmOp::End,
        ];
        let dummy = CompiledFunction {
            name: "x".into(),
            code: Vec::new(),
            wasm_ops: ops.clone(),
            relocations: Vec::new(),
            line_map: Vec::new(),
            branch_map: Vec::new(),
            wcet: None,
            wcet_intermediate: None,
            // No ArmInstruction stream on this backend -> no stack profile.
            // The CLI reports this as an explicit decline, never as 0 bytes.
            stack_frame: None,
            // #1831: mapping symbols are an ARM (AAELF32) feature; unused here.
            data_ranges: Vec::new(),
        };
        let cfg = CompileConfig {
            target: TargetSpec::riscv32imac(),
            ..Default::default()
        };
        let rv =
            compile_to_riscv_ops(&ops, &cfg, SelectorOptions::wasm_compliant(), &dummy).unwrap();
        // First two ops should move param regs into temporaries (immediate 0).
        assert!(matches!(
            rv[0],
            RiscVOp::Addi {
                rs1: Reg::A0,
                imm: 0,
                ..
            }
        ));
        assert!(matches!(
            rv[1],
            RiscVOp::Addi {
                rs1: Reg::A1,
                imm: 0,
                ..
            }
        ));
        // Third op is the actual ADD (registers vary with allocator policy).
        assert!(matches!(rv[2], RiscVOp::Add { .. }));
        // Final op is the function return.
        assert!(matches!(
            rv.last().unwrap(),
            RiscVOp::Jalr {
                rd: Reg::ZERO,
                rs1: Reg::RA,
                imm: 0,
            }
        ));
    }

    // ─── Phase 1 safety-bounds plumbing ────────────────────────────────

    #[test]
    fn build_options_default_is_none() {
        let cfg = CompileConfig::default();
        let opts = build_options(&cfg, 65536).unwrap();
        assert!(matches!(opts.bounds, RvBoundsMode::None));
        assert!(opts.signed_div_overflow_trap);
    }

    #[test]
    fn build_options_legacy_bounds_check_promotes_to_software() {
        let cfg = CompileConfig {
            bounds_check: true,
            ..Default::default()
        };
        let opts = build_options(&cfg, 65536).unwrap();
        assert!(matches!(
            opts.bounds,
            RvBoundsMode::Software { mem_size: 65536 }
        ));
    }

    #[test]
    fn build_options_safety_bounds_mpu_maps_to_pmp() {
        let cfg = CompileConfig {
            safety_bounds: SafetyBounds::Mpu,
            ..Default::default()
        };
        let opts = build_options(&cfg, 65536).unwrap();
        assert!(matches!(opts.bounds, RvBoundsMode::Pmp));
    }

    #[test]
    fn build_options_mask_requires_power_of_two() {
        let cfg = CompileConfig {
            safety_bounds: SafetyBounds::Mask,
            ..Default::default()
        };
        // 3000 bytes is not a power of two — should error.
        let err = build_options(&cfg, 3000).unwrap_err();
        assert!(matches!(err, BackendError::UnsupportedConfig(_)));

        // 65536 bytes is a power of two — should succeed.
        let opts = build_options(&cfg, 65536).unwrap();
        assert!(matches!(opts.bounds, RvBoundsMode::Mask { mask: 0xFFFF }));
    }

    #[test]
    fn compile_with_software_bounds_emits_bgeu_in_function_bytes() {
        // i32.load + safety-bounds software should produce a 32-bit instruction
        // whose lowest 7 bits == 0b1100011 (BRANCH opcode).
        //
        // #953: this is the ONE in-tree caller that relied on
        // `linear_memory_bytes == 0` meaning "unset, assume a page". It now
        // states the size, which is what a real hand-built driver would do.
        // Left at 0 it would (correctly) emit an unconditional trap instead of
        // a conditional guard, because 0 now means a zero-byte memory.
        let b = RiscVBackend::new();
        let cfg = CompileConfig {
            target: TargetSpec::riscv32imac(),
            safety_bounds: SafetyBounds::Software,
            linear_memory_bytes: 64 * 1024,
            ..Default::default()
        };
        let ops = vec![
            WasmOp::LocalGet(0),
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            },
            WasmOp::End,
        ];
        let f = b.compile_function("ldsafe", &ops, &cfg).unwrap();
        // Look for at least one branch-opcode (0x63) instruction in the bytes.
        let has_branch_opcode = f
            .code
            .as_chunks::<4>()
            .0
            .iter()
            .any(|w| (w[0] & 0x7F) == 0x63);
        assert!(
            has_branch_opcode,
            "expected at least one BRANCH-opcode (0x63) word in: {:?}",
            f.code
        );
    }
}
