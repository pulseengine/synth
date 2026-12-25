//! Backend trait and registry for multi-backend compilation
//!
//! Every compiler backend (ARM, aWsm, wasker, w2c2) implements the `Backend`
//! trait, allowing the CLI and verification framework to treat them uniformly.

use crate::target::TargetSpec;
use crate::wasm_decoder::DecodedModule;
use crate::wasm_op::WasmOp;
use crate::wsc_facts::WscFact;
use std::collections::HashMap;
use thiserror::Error;

/// Errors from backend compilation
#[derive(Debug, Error)]
pub enum BackendError {
    #[error("compilation failed: {0}")]
    CompilationFailed(String),

    #[error("backend not available: {0}")]
    NotAvailable(String),

    #[error("unsupported configuration: {0}")]
    UnsupportedConfig(String),

    #[error("external tool error: {0}")]
    ExternalToolError(String),
}

/// Memory-bounds safety strategy. Phase 1 of `docs/binary-safety-design.md` §3.1.
///
/// - `Mpu`/PMP: rely on hardware (ARM MPU or RV32 PMP) — no inline check.
/// - `Software`: emit a `CMP/BHS Trap_Handler` (ARM) or `bgeu addr, mem_size, ebreak` (RV32)
///   before every load/store.
/// - `Mask`: emit `AND addr, addr, #(mem_size - 1)` — only valid when memory size
///   is a power of two. Wraps on OOB rather than trapping (fuzz-profile semantics).
/// - `None`: no bounds enforcement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SafetyBounds {
    /// No bounds check (caller assumes the WASM module is trusted)
    #[default]
    None,
    /// ARM MPU / RV32 PMP — hardware enforcement, no inline guard
    Mpu,
    /// Software CMP/BHS (ARM) or BGEU+EBREAK (RV32) per access
    Software,
    /// AND-mask, requires power-of-two memory size
    Mask,
}

impl SafetyBounds {
    /// Parse the `--safety-bounds` argument value.
    pub fn parse(s: &str) -> std::result::Result<Self, String> {
        match s {
            "none" => Ok(SafetyBounds::None),
            "mpu" => Ok(SafetyBounds::Mpu),
            // RQ-69-PMPLIB (#1317): `pmp` was a SILENT ALIAS for `mpu` here.
            // v0.68 (#1284) made the CLI refuse it on every backend, but this
            // is `synth-core`, a PUBLISHED crate — a library caller still got
            // the alias the CLI rejects, and a unit test PINNED that. synth
            // emits no RV32 PMP programming, so accepting the spelling and
            // meaning something else is the accepted-and-dropped shape #1284
            // closed at the outer layer and left open here.
            //
            // The WORDING is #1284's, verbatim. Those tests pin what the user
            // sees; that contract did not change — only the LAYER enforcing it
            // did. Keeping the phrasing means #1284's tests pass UNEDITED,
            // which is the evidence that this moved the check without
            // weakening it.
            "pmp" => Err(
                "--safety-bounds pmp is refused on every backend: synth emits no RV32 PMP \
                 programming, and `pmp` is never a silent alias for `mpu`. The \
                 only accepted MPU mode is --safety-bounds mpu --embedder-mpu on an \
                 ARM relocatable object, where YOUR startup programs the MPU \
                 from the region table (#1145, #1284, #1317)"
                    .to_string(),
            ),
            "software" | "soft" => Ok(SafetyBounds::Software),
            "mask" | "masking" => Ok(SafetyBounds::Mask),
            other => Err(format!(
                "unknown --safety-bounds value '{}'; expected one of: none, mpu, software, mask",
                other
            )),
        }
    }

    /// String form used in the safety manifest.
    pub fn as_str(self) -> &'static str {
        match self {
            SafetyBounds::None => "none",
            SafetyBounds::Mpu => "mpu",
            SafetyBounds::Software => "software",
            SafetyBounds::Mask => "mask",
        }
    }
}

/// The absolute SRAM address the OPTIMIZED (non-relocatable) ARM path
/// materializes as its linear-memory base (`MOVW/MOVT R12, #base` before each
/// const-address access, and the #468 base-CSE R11 hoist). Historical value:
/// 256 bytes above the SRAM start — the differential-harness contract for
/// optimized-path fixtures maps linmem here. `CompileConfig::linmem_base`
/// defaults to this; `--stack-layout=low` (#687) shifts it up by the reserved
/// stack size so the moved layout reaches user code, not just the startup.
pub const OPTIMIZED_LINMEM_BASE: u32 = 0x2000_0100;

/// Configuration for a compilation run
#[derive(Debug, Clone)]
pub struct CompileConfig {
    /// Optimization level (0 = none, 1 = fast, 2 = default, 3 = aggressive)
    pub opt_level: u8,
    /// Target specification
    pub target: TargetSpec,
    /// Legacy: enable software bounds checking for memory operations.
    /// Deprecated in favor of `safety_bounds`. When set, equivalent to
    /// `SafetyBounds::Software`. Kept for backwards compatibility with
    /// callers that haven't migrated yet.
    pub bounds_check: bool,
    /// Phase-1 unified safety-bounds knob. If `bounds_check` is `true` and
    /// this is `None`, the legacy field wins (back-compat). If both are set,
    /// `safety_bounds` wins.
    pub safety_bounds: SafetyBounds,
    /// RQ-92-EMBEDPROT (#1811): `--embedder-protects` — the EMBEDDER protects
    /// linear memory with host page protection over the backend's documented
    /// address window, so no per-access bounds check is emitted. Read by the
    /// AArch64 backend only, and only with `safety_bounds == None` (it refuses
    /// any other combination); the CLI refuses the flag on every other backend.
    /// `false` (the default) changes nothing.
    pub embedder_protects: bool,
    /// Hardware profile name (e.g. "nrf52840", "stm32f407")
    pub hardware: String,
    /// Skip optimization passes (direct instruction selection). `true` by
    /// default: the optimizing path is not trusted yet (RQ-93-OPTOFF).
    pub no_optimize: bool,
    /// Use Loom-compatible optimization preset
    pub loom_compat: bool,
    /// Number of imported functions (calls to indices below this use Meld dispatch)
    pub num_imports: u32,
    /// AAPCS integer-argument count per function, indexed by full WASM function
    /// index (imports first, then locals). Lets `Call` marshal the right number
    /// of operand-stack values into R0–R3 (issue #195). Empty = pass no args
    /// (pre-#195 behaviour).
    pub func_arg_counts: Vec<u32>,
    /// #851: result (return-value) count per function, indexed by full WASM
    /// function index (imports first). `0` = void, `1` = one value. The AArch64
    /// direct-`call` lowering needs the 0-vs-1 distinction to decide whether to
    /// push the `x0` result — `func_ret_i64/f32/f64` carry the result TYPE but
    /// conflate void and i32. Empty on backends/paths that do not lower calls
    /// this way (byte-invisible there).
    pub func_result_counts: Vec<u32>,
    /// AAPCS integer-argument count per function type, indexed by type index.
    /// Used by `call_indirect` (issue #195).
    pub type_arg_counts: Vec<u32>,
    /// Produce relocatable (ET_REL) host-link output. When set, the backend
    /// uses the direct instruction selector (`select_with_stack`) rather than
    /// the optimized path: the optimizer materializes an *absolute* linear-
    /// memory base (0x20000100) and does not preserve caller-saved registers
    /// across calls, both wrong for a host-linked object where the linmem base
    /// is supplied via `fp` at runtime and callees follow AAPCS. Imports are
    /// emitted as direct `func_N` BLs (resolved to the wasm field name).
    /// (#197 — follow-up to #188/#171.)
    ///
    /// It is the ONLY configuration in which the ARM backend calls an import
    /// (#1699: with it off, an import call is a loud decline — the Meld
    /// dispatch fallback is gone). The CLI therefore sets it for every module
    /// that calls a function import, not only under `--relocatable` (#1696,
    /// #1758).
    pub relocatable: bool,

    /// #275: the SELF-CONTAINED Thumb-2 `--cortex-m` image path lowers
    /// `call_indirect` through a flash-resident funcref table addressed
    /// PC-RELATIVE (an `LdrSym` literal-pool pointer to
    /// [`FUNC_TABLE_SYMBOL`]) — NEVER through R11, which is the linear-memory
    /// base (the v0.42 #717 collision). Set by the CLI ONLY when the image
    /// builder that emits and patches that table
    /// (`build_multi_func_cortex_m_elf`) will run: Cortex-M family, not
    /// `--relocatable`, no imported functions. Every other self-contained
    /// configuration keeps the loud #275 decline. Default `false`.
    pub self_contained_funcref_table: bool,

    /// #687 (`--stack-layout=low`): the absolute linear-memory base the
    /// OPTIMIZED ARM path materializes into user code. Defaults to
    /// [`OPTIMIZED_LINMEM_BASE`] (`0x2000_0100`, byte-identical to every
    /// pre-#687 compile). Under the low stack layout the CLI shifts it up by
    /// the reserved stack size so const-address loads/stores land in the moved
    /// linear memory instead of the stack region. Only the optimized
    /// (non-relocatable) path consumes it — the direct selector is R11/fp
    /// - relative and follows the startup's R11 init instead.
    pub linmem_base: u32,

    /// #237: emit wasm function-static data as a base-independent `.data`
    /// section (`__synth_wasm_data`) addressed via MOVW/MOVT symbol relocations,
    /// so a host-pointer drop-in (linmem base = 0 for native `*ptr` derefs)
    /// doesn't mis-resolve the statics. Off by default — only the leaves'
    /// base-relative `[R11+const]` path is used unless explicitly requested.
    pub native_pointer_abi: bool,

    /// #237: wasm linear-memory minimum size in bytes — the full static-data
    /// extent (initialized `(data)` segments plus the zero-init/BSS region).
    /// Under `native_pointer_abi`, a const memory address below this is a wasm
    /// static → symbol-relative; any address beyond it is a runtime host pointer
    /// → `[R11=0 + addr]`.
    pub linear_memory_bytes: u32,

    /// #1826: memory 0's initial size in bytes, EXACT, for a backend that
    /// bakes it into the code. `linear_memory_bytes` is a u32 and saturates a
    /// 65536-page (4 GiB) memory to 4294967295, one byte short. Read ONLY by
    /// the AArch64 backend (its `memory.size`/`memory.grow` constant, the
    /// per-access bound and the bulk-op range checks); every other backend
    /// ignores it. `None` (the default) means "not supplied": the AArch64
    /// backend then uses `linear_memory_bytes`, as before.
    pub memory0_bytes: Option<u64>,

    /// #1580: memory 0's active data segments as `(offset, length)`, in
    /// declaration order — the regions the mixed split gives their own
    /// `__synth_wasm_seg_K` symbol. Under `native_pointer_abi` the selector
    /// refuses a relocated constant reached through a local whose memarg
    /// offset moves the access into a different region (the reloc would be
    /// retargeted by the constant alone). Empty (the default) means no
    /// segments: every address is the one zero reservation, which the mixed
    /// split never retargets.
    pub npa_data_regions: Vec<(u32, u32)>,

    /// VCR-MEM-002 phase 1 (#406): initial size in 64 KiB pages of EACH linear
    /// memory, indexed by memory index. Consulted only by the multi-memory
    /// lowering arms (loads/stores wrapped in `WasmOp::MultiMemory`,
    /// `memory.size`/`grow` with a non-zero index) — memory-0 lowering never
    /// reads it, so single-memory output is byte-identical whether it is set
    /// or empty. Empty (the default) means "no multi-memory context": any
    /// multi-memory op then declines loudly.
    pub memory_pages: Vec<u32>,

    /// #1441: log2 of memory 0's DECLARED page size — 16 for the default
    /// 64 KiB page, 0 for `(pagesize 1)` (the custom-page-sizes proposal
    /// permits exactly those two). R10 holds memory 0's size in BYTES while
    /// `memory.size` must answer in DECLARED pages, so this is the shift the
    /// ARM lowering applies. Memory k > 0 needs no equivalent: its
    /// `memory.size` materializes the declared PAGE COUNT as a constant, which
    /// is page-size-independent.
    pub memory0_page_log2: u32,

    /// #237: the wasm stack-pointer global as `(index, init_value)`, if the
    /// module has one. Under `native_pointer_abi` the backend register-promotes
    /// it: `global.get` materializes `__synth_wasm_data + init` (the real stack
    /// top) and the init value doubles as the static-data base that separates
    /// pointer consts (`>= init`) from frame-size scalars (`< init`).
    pub stack_pointer_global: Option<(u32, i32)>,
    /// #311: per-function (full index) / per-type "returns i64" — the call
    /// lowering must tag i64 results as a register pair or the hi half is
    /// invisible to liveness.
    pub func_ret_i64: Vec<bool>,
    pub type_ret_i64: Vec<bool>,
    /// #643: byte width of each defined global's storage slot, indexed by
    /// global index — 4 for i32/f32, 8 for i64/f64, 16 for v128 (from the
    /// module's global section). The globals table is laid out by SUMMING
    /// these widths: an i64 global needs a register-PAIR store/load at
    /// `[R9, off]`/`[R9, off+4]`, and every later global's offset shifts.
    /// Empty ⇒ every global assumed 4 bytes (the legacy `idx * 4` layout;
    /// hand-built op streams and i32-only modules are byte-identical).
    pub global_widths: Vec<u32>,
    /// #359: declared parameter widths per *function* (full index, imports
    /// first): `func_params_i64[f][k]` is true when param `k` of function `f` is
    /// i64/f64. The AAPCS stack-argument path needs the *declared* widths
    /// (op-stream inference can't see an unused i64 param that still shifts the
    /// incoming-stack layout). The source of truth — a per-function driver loop
    /// (`compile_module` / the CLI loop) indexes it by `func.index` and copies
    /// the slice into [`current_func_params_i64`] before each `compile_function`.
    /// Empty → every param assumed i32 (the legacy path; keeps every function
    /// with <=4 params, or all-i32 params, byte-identical).
    pub func_params_i64: Vec<Vec<bool>>,
    /// #359: declared parameter widths of the function CURRENTLY being compiled
    /// — `current_func_params_i64[k]` is true when param `k` is i64/f64. Set per
    /// function (a cheap clone of the config) from [`func_params_i64`] by the
    /// driver loop, because `compile_function` is shared across backends and
    /// carries no function index. Empty → assume i32.
    pub current_func_params_i64: Vec<bool>,
    /// GI-FPU-002 (#619/#369): per-function declared f32-param mask (full index,
    /// imports first). The driver copies `func_params_f32[f]` into
    /// [`current_func_params_f32`] before each `compile_function`. Empty ⇒
    /// all-non-f32 (byte-identical to before).
    pub func_params_f32: Vec<Vec<bool>>,
    /// GI-FPU-002: declared f32-param mask of the function CURRENTLY being
    /// compiled — `current_func_params_f32[k]` is true when param `k` is f32.
    /// Set per function from [`func_params_f32`], mirroring
    /// [`current_func_params_i64`]. Empty ⇒ no f32 params.
    pub current_func_params_f32: Vec<bool>,
    /// GI-FPU-002 phase 2 (#369): per-function declared f64-param mask (full
    /// index, imports first) and the CURRENT function's slice. Hard-float
    /// targets decline f64-param functions loudly — the legacy width
    /// inference treats an f64 param as an i64 CORE-register pair, which
    /// reads the wrong registers under AAPCS-VFP (the caller put it in a
    /// D-register). Empty ⇒ no f64 params (byte-identical legacy path).
    pub func_params_f64: Vec<Vec<bool>>,
    /// See [`func_params_f64`](Self::func_params_f64).
    pub current_func_params_f64: Vec<bool>,
    /// GI-FPU-002 phase 2 (#719/#369): whether the function CURRENTLY being
    /// compiled returns f32. Set per function from the decoder's `func_ret_f32`.
    /// The direct selector's epilogue uses it to loudly decline a result that
    /// reaches the return in a core register instead of an S-register (a call
    /// that returned f32 as integer-tagged R0 would otherwise be a silent
    /// miscompile — the AAPCS-VFP caller reads S0). `false` for hand-built op
    /// streams / non-f32 returns (byte-identical to before).
    pub current_func_ret_f32: bool,
    /// GI-FPU-002 phase 2 (#719/#369): whether the function CURRENTLY being
    /// compiled returns f64 (D0 under AAPCS-VFP). Same epilogue-soundness role.
    pub current_func_ret_f64: bool,
    /// GI-FPU-002 phase 2 (#719/#369): per-function (full index, imports first)
    /// "returns f32/f64" tables. The direct selector declines a `call` to an
    /// f32/f64-returning callee LOUDLY at the call site — the result arrives in
    /// S0/D0 (AAPCS-VFP), which this increment does not marshal into the operand
    /// stack; tagging it as an integer R0 would be a silent miscompile. Also the
    /// source for [`current_func_ret_f32`]/[`current_func_ret_f64`] in the
    /// per-function driver loops. Empty ⇒ callees assumed non-float-returning
    /// (hand-built op streams; byte-identical legacy behaviour).
    pub func_ret_f32: Vec<bool>,
    /// See [`func_ret_f32`](Self::func_ret_f32).
    pub func_ret_f64: Vec<bool>,
    /// GI-FPU-002 phase 2 (#719/#369): per-type "returns f32/f64" — the
    /// `call_indirect` analogue of [`func_ret_f32`](Self::func_ret_f32).
    pub type_ret_f32: Vec<bool>,
    /// See [`type_ret_f32`](Self::type_ret_f32).
    pub type_ret_f64: Vec<bool>,
    /// #1785: per-TYPE declared param widths (type index) — the
    /// `call_indirect` analogue of [`func_params_i64`](Self::func_params_i64),
    /// lumped the same way (`true` = i64/f64). The ARM direct selector lays a
    /// `call_indirect`'s core arguments out with `aapcs_param_layout` over
    /// this mask, the walk the callee reached through the table homes its
    /// params with. Empty ⇒ every indirect-call argument declared narrow, so
    /// a 64-bit operand is refused (#929) — the behaviour before #1785's
    /// indirect half.
    pub type_params_i64: Vec<Vec<bool>>,
    /// #1785: per-type declared f32-param mask (type index). A
    /// `call_indirect` whose type has any f32/f64 param keeps every argument
    /// declared narrow (indirect AAPCS-VFP marshalling is not implemented),
    /// so its float operands are refused by name as before.
    pub type_params_f32: Vec<Vec<bool>>,
    /// #1785: per-type declared f64-param mask (type index); see
    /// [`type_params_f32`](Self::type_params_f32).
    pub type_params_f64: Vec<Vec<bool>>,
    /// #457: DECLARED parameter count of the function CURRENTLY being compiled,
    /// from the module's type section (`func_arg_counts[func.index]`). Set per
    /// function by the driver loops like [`current_func_params_i64`].
    ///
    /// The backends otherwise INFER the param count from local-access patterns
    /// (`count_params`: a local whose first access is a read is assumed to be a
    /// param) — which cannot distinguish a param from a read-before-write
    /// non-param local. WASM zero-initializes non-param locals, so such a local
    /// must read 0; the inference instead homed it in a parameter register and
    /// read caller garbage (#457).
    ///
    /// When this is `Some(declared)`, every backend uses
    /// `min(`[`referenced_locals`](crate::referenced_locals)`(ops), declared)`
    /// — the highest index the body touches, clamped by the signature. That is
    /// EXACT in both directions: a genuine non-param local can never be
    /// mistaken for a param (the clamp), and a param can never be demoted to a
    /// local (the max over ALL accesses, reads and writes alike). The earlier
    /// rule capped the READ-FIRST inference instead, which demoted a
    /// conditionally-written param and produced an uninitialised-frame-slot
    /// read on ARM and RISC-V and a zero-init local on AArch64 (#970/#851).
    ///
    /// `None` → declared signature unknown (hand-built op streams, direct
    /// `compile_function` callers) → pure inference, the legacy behaviour.
    /// HONEST RESIDUAL (#970, unchanged from #851): on that path a write-first
    /// index is genuinely AMBIGUOUS — a param whose incoming value is dead, or
    /// a non-param local — and both readings can be wrong. The read-first rule
    /// keeps the #457 behaviour rather than reading caller garbage for a
    /// zero-init local. The CLI always supplies a declared count.
    pub current_func_param_count: Option<u32>,
    /// (#778 phase 4 / #49) The WASM index of the function CURRENTLY being compiled,
    /// so the WCET pass can identify this function's OWN `func_<idx>` self-call label
    /// (a self-recursive `BL func_N` where N == this index) and prove/decline the
    /// self-recursion depth. Set per function by the driver loop (like
    /// [`current_func_params_i64`]). `None` → unknown (hand-built op streams, direct
    /// `compile_function` callers) → no self-recursion certificate is attempted.
    pub current_func_index: Option<u32>,
    /// #509: blocktype-arity side-table of the function CURRENTLY being compiled
    /// — `(param_count, result_count)` of the k-th `Block`/`Loop`/`If` in its op
    /// stream (ordinal-keyed; see [`FunctionOps::block_arity`]). Set per function
    /// by the driver loop (like [`current_func_params_i64`]). The direct selector
    /// uses it to land a value carried by `br`/`br_if`/`br_table` in the target
    /// block's designated result register instead of dropping it. Empty → every
    /// block treated as void (the legacy lowering; hand-built op streams).
    ///
    /// [`FunctionOps::block_arity`]: crate::wasm_decoder::FunctionOps::block_arity
    pub current_func_block_arity: Vec<(u8, u8)>,

    /// #1214: THIS function's declared-i64-local side-table — see
    /// [`FunctionOps::declared_i64_locals`]. Set per function by the driver
    /// loop (like [`current_func_block_arity`]). Empty ⇒ no declared-width
    /// correction (hand-built op streams / unit tests): behavior is exactly
    /// the prior dataflow-only inference in `infer_i64_locals`.
    ///
    /// [`FunctionOps::declared_i64_locals`]: crate::wasm_decoder::FunctionOps::declared_i64_locals
    pub current_func_declared_i64_locals: Vec<bool>,

    /// #1594: THIS function's declared-f32/f64-local side-table — see
    /// [`FunctionOps::declared_float_locals`]. Set per function by the driver
    /// loop (like [`current_func_declared_i64_locals`]). Empty ⇒ no entry
    /// zero-init of float local homes (hand-built op streams / unit tests).
    ///
    /// [`FunctionOps::declared_float_locals`]: crate::wasm_decoder::FunctionOps::declared_float_locals
    /// [`current_func_declared_i64_locals`]: Self::current_func_declared_i64_locals
    pub current_func_declared_float_locals: Vec<u8>,

    /// #1145 (RQ-89-MEMLAYER6): THIS function's `i32.const` op indices (into
    /// the stream the driver hands the backend) that sit inside memory 0's
    /// `--native-pointer-abi` static window but are memory-k OFFSETS — the
    /// module-level provenance pass (`crate::npa_multi_memory`) proved they
    /// may reach a memory-k address and never a memory-0 one, so they stay
    /// raw instead of becoming `__synth_wasm_data + C`. Set per function by
    /// the CLI loop for a multi-memory `--native-pointer-abi` module only;
    /// empty everywhere else ⇒ byte-identical.
    pub current_func_npa_raw_consts: Vec<usize>,

    /// RQ-91-NPAMODEL: THIS function's `i32.const` op indices (into the
    /// stream the driver hands the backend) that the module-level memory-0
    /// decision (`crate::npa_multi_memory::Provenance::memory0_plan`) proved
    /// to be wasm static addresses BELOW the stack-pointer window, emitted as
    /// `__synth_wasm_data + C`. Empty everywhere else ⇒ byte-identical.
    pub current_func_npa_reloc_consts: Vec<usize>,

    /// #543 Phase 1 — integrator-marked volatile linear-memory segments (the DMA
    /// transfer window). Each range `[base, base+len)` names a region of the fused
    /// linear memory that an EXTERNAL agent (the DMA engine, modelled by gale as a
    /// Component-Model `own<buffer>` handoff — gale decision `DD-DMA-REGION-001`,
    /// gale#124) rewrites out-of-band. Loads and stores whose address falls inside
    /// a marked range must eventually be treated as VOLATILE: not cached, hoisted,
    /// or reordered across the transfer boundary.
    ///
    /// PHASE-2 CONTRACT (implemented — issue #543): the optimizer's
    /// address-caching passes HONOR these ranges. Consumption points:
    ///  - the #468 base-CSE / const-address-fold
    ///    (`optimizer_bridge::plan_base_cse`, DEFAULT-ON, opt-out
    ///    `SYNTH_BASE_CSE=0`): a const-address access whose 4-byte window
    ///    intersects a marked range is EXCLUDED from the fold set — it keeps
    ///    its verbatim per-access materialize-and-access codegen, while
    ///    accesses outside the range still fold;
    ///  - const-CSE (`liveness::apply_const_cse` wired in `arm_backend.rs`,
    ///    DEFAULT-ON, opt-out `SYNTH_CONST_CSE=0`; the former bridge-level
    ///    inline cache is retired, #242): declines WHOLESALE while any range is
    ///    marked — a cached constant cannot be classified address-vs-data at
    ///    that level, so the conservative stance for statically-unknown
    ///    addressing is to re-materialize every constant at each occurrence.
    ///
    /// Passes that only touch SP-relative frame slots (stack-reload forwarding,
    /// frame-slot DCE, spill re-choice) are unaffected by design: these ranges
    /// are LINEAR-MEMORY addresses, and frame slots are never linmem. Nothing on
    /// the pipeline deletes, forwards, or reorders a linear-memory access (IR CSE
    /// deliberately never CSEs `MemLoad`s; DCE removes only unreachable blocks),
    /// so every marked access is issued verbatim, in program order.
    ///
    /// Empty (the default): zero behavior change by construction — every gate
    /// reduces to the pre-#543 path, so the emitted `.text` is byte-identical
    /// with or without this code (the frozen-codegen gate holds). See rivet
    /// `VCR-DMA-001`.
    pub volatile_segments: Vec<VolatileRange>,

    /// #778 phase 2 — the parsed `--wcet-hints` file (UNTRUSTED per-function
    /// loop-bound hints, the scry seam). Consulted ONLY by the WCET sidecar
    /// computation over the final instruction stream; NEVER by codegen — the
    /// emitted bytes are byte-identical with or without hints. Every hint is
    /// soundly verified before use and rejected with a machine reason
    /// otherwise.
    pub wcet_hints: Option<crate::wcet::WcetHints>,

    /// VCR-PERF-002 Phase 1 (#494) — proven invariants forwarded by loom in
    /// the `wsc.facts` custom section (encoding:
    /// `docs/design/wsc-facts-encoding.md`; program:
    /// `docs/design/proof-carrying-specialization.md`), whole-module table
    /// keyed by `(func_index, value_id)`. The compile driver copies the
    /// current function's slice into [`current_func_facts`] (the
    /// `func_params_i64` → `current_func_params_i64` pattern), because
    /// `compile_function` carries no function index.
    ///
    /// PHASE-1 CONTRACT: threaded but NOT consumed — no codegen path reads
    /// facts, so emitted bytes are unchanged whether or not the module
    /// carries the section (locked by `wsc_facts_ingestion_494.rs`). Phase 2
    /// turns each fact into a premise for a flag-gated (`SYNTH_FACT_SPEC`),
    /// per-elision ordeal-validated specialization; the facts-absent compile
    /// stays byte-identical by construction (empty ⇒ every gate vacuous).
    ///
    /// [`current_func_facts`]: CompileConfig::current_func_facts
    pub wsc_facts: Vec<WscFact>,
    /// VCR-PERF-002 Phase 1 (#494): the `wsc.facts` invariants of the function
    /// CURRENTLY being compiled (`fact.func_index == func.index`), set per
    /// function by the driver loops like [`current_func_params_i64`]. This is
    /// the field a Phase-2 selector pass will read its premises from. Empty →
    /// no facts → no specialization may ever fire (the fail-safe default).
    ///
    /// [`current_func_params_i64`]: CompileConfig::current_func_params_i64
    pub current_func_facts: Vec<WscFact>,
    /// VCR-PERF-002 Phase 2b (#494, divisor-nonzero): op indices (into the op
    /// stream passed to `compile_function`) of `div`/`rem` ops whose
    /// DIVIDE-BY-ZERO trap guard is proven dead — the fact-spec pass
    /// discharged `UNSAT(P ∧ divisor == 0)` per site through the
    /// certificate-checked ordeal solver BEFORE the driver set this field.
    /// Consumed by the ARM direct selector (`select_with_stack`); every other
    /// path ignores it (guards stay — sound). Empty (the default) ⇒ every
    /// guard is emitted, byte-identical to today.
    pub fact_div_zero_elide: Vec<usize>,
    /// VCR-PERF-002 Phase 2b (#494): op indices of `div_s` ops whose
    /// `INT_MIN / -1` OVERFLOW trap guard is proven dead — a SEPARATE
    /// obligation (`UNSAT(P ∧ dividend == INT_MIN ∧ divisor == -1)`). A
    /// divisor-nonzero fact alone NEVER lands here: divisor ≠ 0 does not
    /// exclude -1 (#633/#634 two-guard distinction). Empty ⇒ guard emitted.
    pub fact_div_ovf_elide: Vec<usize>,
    /// #494 bounds-elision (#390 `guard_bool`): op indices of i32 memory
    /// accesses whose `--safety-bounds software` inline guard is proven dead
    /// — the fact-spec pass discharged
    /// `UNSAT(P ∧ trap_mem_oob(zext64(index) + offset, size,
    /// min_memory_bytes))` per site through the certificate-checked ordeal
    /// solver BEFORE the driver set this field (ordeal 0.9.1 `trap_mem_oob`
    /// shape, wraparound-safe 64-bit extension). Consumed by the ARM direct
    /// selector (`select_with_stack`); every other path ignores it (guards
    /// stay — sound). Empty (the default) ⇒ every guard is emitted,
    /// byte-identical to today.
    pub fact_mem_bounds_elide: Vec<usize>,
    /// VCR-MEM-004 (#901): op indices of linear-memory accesses whose
    /// `--safety-bounds software` inline guard is elided on an EXTERNAL proof
    /// — scry's sound abstract interpretation proved the access in-bounds
    /// against the memory's guaranteed minimum size, and the verdict file
    /// cleared every fail-closed gate ([`crate::proven_safe::ingest`]:
    /// `module_sha256` bound to the exact bytes being compiled,
    /// `memory_min_bytes` equal to this module's declared floor, and each
    /// entry's `(func, pc)` key validated against the decoded operator at
    /// that index).
    ///
    /// Kept SEPARATE from [`CompileConfig::fact_mem_bounds_elide`] on purpose:
    /// the two strip the same guard at the same consumption point, but on
    /// different AUTHORITIES (a per-site ordeal certificate vs a whole-module
    /// external AI), and the `synth-proven-safe-elisions-v1` attestation
    /// records which one covered each site. The ARM backend unions them;
    /// the RV32 and AArch64 backends consume this list alone, through
    /// [`crate::proven_safe::marks_for_selection`]. The driver narrows it to
    /// the accesses a backend strips
    /// ([`crate::proven_safe::strippable_marks`]).
    /// Empty (the default) ⇒ every guard is emitted, byte-identical to today.
    pub proven_safe_mem_elide: Vec<usize>,
    /// #642: `call_indirect` guard inputs — the compile-time table size for
    /// the runtime bounds check and the per-expected-type closed-world type
    /// verdicts — computed from the decoded module by
    /// [`crate::wasm_decoder::DecodedModule::call_indirect_guards`] and set by
    /// the driver loops. The default (`table_size: None`, empty verdicts)
    /// DECLINES every `call_indirect` lowering: an unchecked indirect branch
    /// is never emitted (WASM Core §4.4.8 requires OOB/type-mismatch traps).
    pub call_indirect_guards: crate::wasm_decoder::CallIndirectGuards,
    /// #851 lane L3: result count per FUNCTION TYPE (see
    /// [`crate::wasm_decoder::DecodedModule::type_result_counts`]). The aarch64
    /// `call_indirect` lowering needs the 0-vs-1 result distinction for a callee
    /// it knows only by its static type.
    pub type_result_counts: Vec<u32>,
    /// #851 lane L3: the STRUCTURAL signature class id per function type (see
    /// [`crate::wasm_decoder::DecodedModule::structural_type_class_ids`]). The
    /// aarch64 `call_indirect` type check compares this, not the raw type index
    /// — WASM type equality is structural. Distinct from
    /// `call_indirect_guards.type_class_ids`, which the ARM path populates only
    /// when its heterogeneous-table sidecar exists.
    pub type_class_ids: Vec<u32>,
    /// #851 lane L3, aarch64 only — the driver has EMITTED the module-level
    /// substrate the globals and `call_indirect` lowerings address: the `.data`
    /// globals image (`__synth_globals`) and the `.text` funcref table
    /// (`__synth_func_table`), both produced by
    /// `synth_backend_aarch64::substrate::plan`.
    ///
    /// FAIL-SAFE BY DEFAULT (`false`): the aarch64 selector LOUD-DECLINES
    /// `global.get`/`global.set`/`call_indirect` unless this is set, so a driver
    /// that compiles function bodies but never emits the regions cannot ship
    /// code addressing a symbol that does not exist. Set only on the two paths
    /// that call `plan()` and place its output in the object.
    pub a64_substrate_emitted: bool,
    /// RQ-63-RVGLOBAL (#242): how many globals the module IMPORTS. The op
    /// stream's `global.get`/`global.set` index space is imports-FIRST, while
    /// [`CompileConfig::global_widths`] / [`CompileConfig::global_mutable`]
    /// are indexed by DEFINED global (the decoder's `WasmGlobal::index`), so a
    /// backend maps an op index `i` to defined global `i - num_imported_globals`
    /// and must decline `i < num_imported_globals` (an imported global's value
    /// arrives at instantiation, which a synth-emitted region cannot bind).
    pub num_imported_globals: u32,
    /// RQ-63-RVGLOBAL (#242): per DEFINED global, its declared mutability.
    /// Indexed like [`CompileConfig::global_widths`]. A validated module never
    /// `global.set`s an immutable global, but the RV32 lowering declines it
    /// anyway rather than write through a `const` — defence in depth, since
    /// the decoder does not run the wasm validator. Empty ⇒ every global is
    /// treated as mutable (hand-built op streams).
    pub global_mutable: Vec<bool>,
    /// RQ-63-RVGLOBAL (#242): whether the driver WILL place the RV32 globals
    /// region (`__synth_globals`, a synth-emitted `.data` image carrying every
    /// defined global's decoded initializer — `synth_backend_riscv::globals`)
    /// in the object it assembles. FAIL-SAFE BY DEFAULT (`false`): the RV32
    /// selector LOUD-DECLINES `global.get`/`global.set` unless this is set,
    /// so a driver that compiles function bodies but never emits the region
    /// cannot ship code relocating against a symbol nothing defines (the
    /// #1102 dangling-reference class). The aarch64 `a64_substrate_emitted`
    /// contract, ported.
    pub rv32_globals_emitted: bool,
}

/// #543 — an integrator-marked volatile linear-memory segment (the DMA transfer
/// window): the half-open byte range `[base, base + len)` of the fused linear
/// memory that an external agent rewrites out-of-band. Parsed from the CLI
/// `--volatile-segment <base>:<len>` flag. See [`CompileConfig::volatile_segments`]
/// for the Phase-1/Phase-2 split.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VolatileRange {
    /// Start address of the volatile region, in linear-memory bytes.
    pub base: u32,
    /// Length of the volatile region, in bytes. The region is `[base, base+len)`.
    pub len: u32,
}

impl CompileConfig {
    /// Resolve the effective safety-bounds setting, honouring the legacy
    /// `bounds_check` field as a fallback. Used by backends to pick the
    /// inline-check shape.
    pub fn effective_safety_bounds(&self) -> SafetyBounds {
        match (self.safety_bounds, self.bounds_check) {
            (SafetyBounds::None, true) => SafetyBounds::Software,
            (s, _) => s,
        }
    }

    /// The lower bound an ARM compile ASSUMES for R10, memory 0's size in
    /// bytes, when it emits `--safety-bounds software` guards: the guard for
    /// an access of `k <= floor` bytes omits the "memory smaller than k" arm.
    ///
    /// Non-zero only for an ARM `--relocatable` object without
    /// `--native-pointer-abi`, where it is memory 0's DECLARED initial size
    /// and `R10 >= declared initial size` is an EMBEDDER OBLIGATION
    /// (docs/embedder-abi-relocatable-arm.md, recorded in the safety manifest
    /// as `embedder_r10_min_bytes`, checked by `synth verify-embedder`).
    /// Everywhere else it is 0 — no assumption, the full guard: a
    /// self-contained image's R10 is set by synth's own startup, an imported
    /// memory 0 leaves `linear_memory_bytes` at 0 on ARM, and under the
    /// native-pointer ABI R10 does not bound the pointers an access uses.
    ///
    /// SINGLE SOURCE: the ARM backend hands this to the selector and the CLI
    /// writes it into the manifest, so the assumption the code was compiled
    /// under and the obligation the embedder is told are one number.
    pub fn arm_memory0_size_floor(&self) -> u32 {
        if self.relocatable
            && !self.native_pointer_abi
            && self.effective_safety_bounds() == SafetyBounds::Software
        {
            self.linear_memory_bytes
        } else {
            0
        }
    }

    /// The config for compiling `func` of `module`: this config with every
    /// PER-FUNCTION field set for that function (#1745).
    ///
    /// `compile_function` carries no function index, so the function's own
    /// index, the declared param count, the i64/f32/f64 param masks, the
    /// float-return flags, the blocktype arity and the declared local widths
    /// travel in the `current_func_*` fields. The CLI's compile loops fill them per
    /// function; every `Backend::compile_module` goes through here, so a
    /// library caller with a default config compiles each function against
    /// its own signature too. The MODULE wins over whatever the caller's
    /// config holds, because a config table for another module (or none) is
    /// how a zero-initialised local came to be read from an argument
    /// register, an i64 param from the wrong register pair, and a
    /// value-carrying block as void.
    ///
    /// A module that carries no entry for the function (a hand-built
    /// `DecodedModule` with empty signature tables) keeps the caller's
    /// indexed table entry and then the caller's `current_func_*` value, the
    /// behaviour before #1745.
    ///
    /// The per-function fields the module does NOT describe are never passed
    /// through from the caller, because each is keyed to ONE function and
    /// `compile_module` would hand the same value to every function:
    /// - `current_func_facts` is this function's slice of the caller's
    ///   module-level `wsc_facts` (they carry a function index), as the CLI
    ///   derives it;
    /// - the op-index lists (`fact_div_zero_elide`, `fact_div_ovf_elide`,
    ///   `fact_mem_bounds_elide`, `proven_safe_mem_elide`,
    ///   `current_func_npa_raw_consts`, `current_func_npa_reloc_consts`) are
    ///   EMPTIED. The CLI computes them per function from analyses this
    ///   function does not run. Empty means no trap guard is elided and no
    ///   constant is treated as a native pointer, so a caller's list for one
    ///   function can no longer drop a guard in another.
    pub fn for_function(
        &self,
        module: &DecodedModule,
        func: &crate::wasm_decoder::FunctionOps,
    ) -> CompileConfig {
        let i = func.index as usize;
        fn mask(module: &[Vec<bool>], caller: &[Vec<bool>], cur: &[bool], i: usize) -> Vec<bool> {
            match module.get(i).or_else(|| caller.get(i)) {
                Some(m) => m.clone(),
                None => cur.to_vec(),
            }
        }
        fn flag(module: &[bool], caller: &[bool], cur: bool, i: usize) -> bool {
            module
                .get(i)
                .or_else(|| caller.get(i))
                .copied()
                .unwrap_or(cur)
        }
        CompileConfig {
            current_func_param_count: module
                .func_arg_counts
                .get(i)
                .or_else(|| self.func_arg_counts.get(i))
                .copied()
                .or(self.current_func_param_count),
            current_func_params_i64: mask(
                &module.func_params_i64,
                &self.func_params_i64,
                &self.current_func_params_i64,
                i,
            ),
            current_func_params_f32: mask(
                &module.func_params_f32,
                &self.func_params_f32,
                &self.current_func_params_f32,
                i,
            ),
            current_func_params_f64: mask(
                &module.func_params_f64,
                &self.func_params_f64,
                &self.current_func_params_f64,
                i,
            ),
            current_func_ret_f32: flag(
                &module.func_ret_f32,
                &self.func_ret_f32,
                self.current_func_ret_f32,
                i,
            ),
            current_func_ret_f64: flag(
                &module.func_ret_f64,
                &self.func_ret_f64,
                self.current_func_ret_f64,
                i,
            ),
            current_func_block_arity: func.block_arity.clone(),
            current_func_declared_i64_locals: func.declared_i64_locals.clone(),
            current_func_declared_float_locals: func.declared_float_locals.clone(),
            current_func_index: Some(func.index),
            current_func_facts: self
                .wsc_facts
                .iter()
                .filter(|f| f.func_index == func.index)
                .cloned()
                .collect(),
            fact_div_zero_elide: Vec::new(),
            fact_div_ovf_elide: Vec::new(),
            fact_mem_bounds_elide: Vec::new(),
            proven_safe_mem_elide: Vec::new(),
            current_func_npa_raw_consts: Vec::new(),
            current_func_npa_reloc_consts: Vec::new(),
            ..self.clone()
        }
    }
}

impl Default for CompileConfig {
    fn default() -> Self {
        Self {
            opt_level: 2,
            target: TargetSpec::cortex_m4(),
            bounds_check: false,
            safety_bounds: SafetyBounds::None,
            embedder_protects: false,
            hardware: String::new(),
            no_optimize: true,
            loom_compat: false,
            num_imports: 0,
            func_arg_counts: Vec::new(),
            func_result_counts: Vec::new(),
            type_arg_counts: Vec::new(),
            relocatable: false,
            // #275: self-contained funcref-table dispatch is opt-in by the
            // CLI's cortex-m image path; everything else keeps the decline.
            self_contained_funcref_table: false,
            // #687: the historical optimized-path absolute base — every
            // default compile stays byte-identical.
            linmem_base: OPTIMIZED_LINMEM_BASE,
            native_pointer_abi: false,
            linear_memory_bytes: 0,
            // #1826: not supplied ⇒ the AArch64 backend reads
            // `linear_memory_bytes`; every other backend never reads it.
            memory0_bytes: None,
            npa_data_regions: Vec::new(),
            // #406: empty ⇒ no multi-memory context ⇒ multi-memory ops decline
            // loudly; memory-0 lowering never reads it.
            memory_pages: Vec::new(),
            // #1441: 16 = the default 64 KiB page, correct for every module
            // that declares no page size and for every legacy caller.
            memory0_page_log2: 16,
            stack_pointer_global: None,
            func_ret_i64: Vec::new(),
            type_ret_i64: Vec::new(),
            // #643: empty ⇒ legacy all-4-byte global slots (i32-only modules).
            global_widths: Vec::new(),
            func_params_i64: Vec::new(),
            current_func_params_i64: Vec::new(),
            func_params_f32: Vec::new(),
            current_func_params_f32: Vec::new(),
            // GI-FPU-002 phase 2 (#719/#369): false ⇒ non-float return (or a
            // hand-built op stream); driver loops set it per function.
            current_func_ret_f32: false,
            current_func_ret_f64: false,
            // GI-FPU-002 phase 2 (#719/#369): empty ⇒ callees assumed
            // non-float-returning (hand-built op streams).
            func_params_f64: Vec::new(),
            current_func_params_f64: Vec::new(),
            func_ret_f32: Vec::new(),
            func_ret_f64: Vec::new(),
            type_ret_f32: Vec::new(),
            type_ret_f64: Vec::new(),
            type_params_i64: Vec::new(),
            type_params_f32: Vec::new(),
            type_params_f64: Vec::new(),
            // #457: None ⇒ declared signature unknown ⇒ param-count inference
            // only (unit tests / hand-built op streams); driver loops fill it.
            current_func_param_count: None,
            current_func_index: None,
            // #509: empty ⇒ legacy void-block lowering (unit tests / hand-built
            // op streams); the driver loops fill it per function.
            current_func_block_arity: Vec::new(),
            // #1214: empty ⇒ no declared-width correction (unit tests /
            // hand-built op streams); the driver loops fill it per function.
            current_func_declared_i64_locals: Vec::new(),
            // #1594: empty ⇒ no float-home entry zero-init (unit tests /
            // hand-built op streams); the driver loops fill it per function.
            current_func_declared_float_locals: Vec::new(),
            // #1145: empty ⇒ every static-window constant keeps the #237 rule.
            current_func_npa_raw_consts: Vec::new(),
            current_func_npa_reloc_consts: Vec::new(),
            // #543 Phase 1: no volatile segments unless the CLI flag names them.
            // Empty ⇒ inert ⇒ emitted bytes unchanged.
            volatile_segments: Vec::new(),
            // VCR-PERF-002 Phase 1 (#494): no facts unless the module carries
            // a parseable `wsc.facts` section. Empty ⇒ inert (and Phase 1 has
            // no consumer anyway) ⇒ emitted bytes unchanged.
            wsc_facts: Vec::new(),
            current_func_facts: Vec::new(),
            // VCR-PERF-002 Phase 2b (#494): no guard-elision marks unless the
            // fact-spec pass discharged the per-site obligations. Empty ⇒
            // every div/rem trap guard is emitted, byte-identical.
            fact_div_zero_elide: Vec::new(),
            fact_div_ovf_elide: Vec::new(),
            fact_mem_bounds_elide: Vec::new(),
            proven_safe_mem_elide: Vec::new(),
            // #642: no guard inputs ⇒ every call_indirect lowering declines
            // loudly (never an unchecked indirect branch). Driver loops fill
            // this from the decoded module.
            call_indirect_guards: crate::wasm_decoder::CallIndirectGuards::default(),
            type_result_counts: Vec::new(),
            type_class_ids: Vec::new(),
            a64_substrate_emitted: false,
            // RQ-63-RVGLOBAL: no imports, every global mutable, and — fail-safe
            // — NO globals region placed, so the RV32 selector declines.
            num_imported_globals: 0,
            global_mutable: Vec::new(),
            rv32_globals_emitted: false,
            // #778 phase 2: no --wcet-hints file ⇒ no hints. Consulted ONLY by
            // the WCET sidecar computation — never by codegen (the emitted
            // bytes are byte-identical with or without hints).
            wcet_hints: None,
        }
    }
}

/// #275: the base symbol of the SELF-CONTAINED funcref table — the
/// flash-resident region `build_multi_func_cortex_m_elf` appends after the
/// function code: one 4-byte code pointer per table slot across ALL tables in
/// declaration order (the same contiguous layout the `--relocatable` R11
/// contract uses — `TableGuards::base_byte_offset` stays valid verbatim),
/// null slots as ZERO words (#664), followed by the #676 type-id sidecar at
/// `type_ids_byte_offset` when a heterogeneous table needs it. The dispatch
/// reaches it through an `LdrSym` literal-pool word (an `Abs32` reloc against
/// this symbol) that the image builder patches post-layout — never through
/// R11, which is the linear-memory base (the #717 collision).
pub const FUNC_TABLE_SYMBOL: &str = "__synth_func_table";

/// A relocation entry produced during compilation
///
/// Records that a BL instruction at `offset` bytes into the function's code
/// targets an external symbol (e.g., `__meld_dispatch_import`). The linker
/// resolves these when combining the Synth object with the Kiln bridge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocKind {
    /// R_ARM_THM_CALL (ELF type 10) — a THUMB BL call site (#167). Correct
    /// only for a Thumb-state `bl`, whose 32-bit placeholder is `f7ff fffe`
    /// (branch-to-self, addend -4 for the +4 pipeline bias).
    ThmCall,
    /// R_ARM_CALL (ELF type 28) — an ARM-STATE (A32) BL call site (#1040).
    /// The A32 analogue of [`RelocKind::ThmCall`], exactly as
    /// [`RelocKind::AArch64Call26`] and [`RelocKind::RiscvCallPlt`] are the
    /// analogues for their ISAs — the ISA is fixed at the site that KNOWS it,
    /// never re-derived at the ELF emitter where the information is gone.
    ///
    /// Emitting `ThmCall` for an A32 `bl` was #1040: a consumer that trusts
    /// the declared type patches Thumb halfwords into an ARM-state word (or
    /// emits an interwork veneer), producing an invalid instruction. The
    /// matching A32 placeholder is `ebfffffe` (branch-to-self, addend -8 for
    /// the +8 pipeline bias) — `gas` emits exactly that for `bl <extern>` in
    /// ARM mode, and `eb000000` (addend 0) lands two instructions past the
    /// callee entry, the A32 twin of #174.
    ArmCall,
    /// R_ARM_MOVW_ABS_NC — the MOVW half of a symbol-relative address (#237).
    MovwAbs,
    /// R_ARM_MOVT_ABS — the MOVT half of a symbol-relative address (#237).
    MovtAbs,
    /// R_ARM_ABS32 — a 32-bit absolute address held in a `.text` literal-pool
    /// word, loaded via `LDR rX, [pc, #off]` (#345). The link-survivable
    /// replacement for the inline-immediate MOVW/MOVT-ABS pair: `ld`/bfd patches
    /// the data word at link time (`S + A`, the addend living in the word, REL
    /// semantics), which survives placement into a large multi-object image —
    /// whereas an inline-instruction MOVW_ABS immediate can be mangled.
    Abs32,
    /// R_AARCH64_CALL26 (ELF type 283) — an AArch64 `BL` call site (#851). The
    /// AArch64 analogue of [`RelocKind::ThmCall`]: the linker patches the 26-bit
    /// word-offset immediate of the `bl` at `offset` to reach the target symbol.
    /// Emitted only by the `EM_AARCH64` backend's `.rela.text`.
    AArch64Call26,
    /// R_AARCH64_JUMP26 (ELF type 282) — an AArch64 `B` (tail-branch) site
    /// (#851 lane L3). Same 26-bit word-offset immediate as
    /// [`RelocKind::AArch64Call26`], but for a branch that does NOT set `x30`:
    /// the aarch64 `call_indirect` funcref table is a `.text`-resident array of
    /// `b func_N` trampolines, so the dispatch's `blr` sets the return address
    /// and the trampoline tail-branches into the callee (which returns straight
    /// to the dispatcher).
    AArch64Jump26,
    /// R_AARCH64_ADR_PREL_PG_HI21 (ELF type 275) — the `adrp` half of a
    /// PC-relative symbol address (#851 lane L3). Patches the 21-bit page delta
    /// (`immlo`[30:29] + `immhi`[23:5]) so `adrp xd, sym` reaches the 4 KiB page
    /// containing `sym`. Always paired with an
    /// [`RelocKind::AArch64AddAbsLo12Nc`] on the next instruction. This pair is
    /// how aarch64 reaches a synth-EMITTED region (the globals `.data` image,
    /// the funcref table) with NO dedicated base register — so neither feature
    /// adds an embedder precondition alongside `x28`.
    AArch64AdrPrelPgHi21,
    /// R_AARCH64_ADD_ABS_LO12_NC (ELF type 277) — the `add xd, xd, :lo12:sym`
    /// half of a PC-relative symbol address (#851 lane L3). Patches the 12-bit
    /// immediate field [21:10] with `(S + A) & 0xFFF`.
    AArch64AddAbsLo12Nc,
    /// R_RISCV_CALL_PLT (ELF type 19) — a RISC-V `auipc`+`jalr` call pair
    /// (#871). The RV32 analogue of [`RelocKind::ThmCall`]: `offset` points at
    /// the `auipc` of an 8-byte `auipc ra, 0 ; jalr ra, 0(ra)` placeholder and
    /// the linker patches BOTH instructions' immediates to reach the target
    /// symbol (the modern form; `R_RISCV_CALL` is deprecated). Emitted only by
    /// the `EM_RISCV` backend's `.rela.text`.
    RiscvCallPlt,
    /// R_RISCV_HI20 (ELF type 26) — the `lui` half of an ABSOLUTE symbol
    /// address (RQ-63-RVGLOBAL, #242). `offset` points at a `lui rd, 0`
    /// placeholder whose 20-bit immediate the linker patches to
    /// `((S + A) + 0x800) >> 12`. Always paired with an
    /// [`RelocKind::RiscvLo12I`] on the next instruction. This pair is how
    /// RV32 reaches a synth-EMITTED region (the globals `.data` image,
    /// `__synth_globals`) with NO dedicated base register — the RV32 twin of
    /// the aarch64 `adrp`+`add :lo12:` pair, so globals add no embedder
    /// precondition beside `s11`. Absolute rather than PC-relative because the
    /// RV32 object is always statically host-linked into a fixed-address
    /// bare-metal image (the `medlow` code model), which needs no per-site
    /// local symbol.
    RiscvHi20,
    /// R_RISCV_LO12_I (ELF type 27) — the `addi rd, rd, 0` half of an absolute
    /// symbol address (RQ-63-RVGLOBAL). The linker patches the 12-bit I-type
    /// immediate with the low bits of `S + A`.
    RiscvLo12I,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeRelocation {
    /// Byte offset within the function's machine code where the reloc applies
    pub offset: u32,
    /// Target symbol name (e.g., "__meld_dispatch_import", "__synth_wasm_data")
    pub symbol: String,
    /// Which ARM relocation type to emit for this site.
    pub kind: RelocKind,
    /// #1563 (VCR-VER-003): the PROVEN width, in bytes, of every linear-memory
    /// access the relocated address feeds — or `None` when it is not proven.
    ///
    /// Only an `Abs32` literal-pool word (`LdrSym`) can carry `Some`, and only
    /// when the ARM backend derived it from the FINAL instruction stream
    /// (`literal_access_width` in `synth-backend`): every reader of the loaded
    /// register, up to the instruction that kills it, is a plain
    /// `[rd, #0]` load or store of that width that does not store the pointer
    /// itself. Any other use (an `Add` of a dynamic index, a copy, a call
    /// argument, a spill, a branch or label before the kill) leaves it `None`.
    /// The static-data addressing validator spans exactly `Some(w)` bytes and
    /// falls back to its conservative maximum on `None`. Metadata only — never
    /// serialized into the object, so emitted bytes are unchanged.
    pub access_width: Option<u32>,
    /// RQ-91-X86OBJPLAN (#1741): the `RELA` addend THIS instruction site needs,
    /// stated where the instruction is encoded — never derived from `kind`
    /// (x86-64 `R_X86_64_PC32` measures -4, -5 or -8 by the trailing immediate).
    /// The shared object plan (`crate::object_plan`) writes it to `r_addend`.
    /// The REL-container writers (ARM ELF32, which keeps the addend in the
    /// instruction word) and the RV32 builder cannot carry it: their sites set
    /// 0 and they refuse anything else ([`Self::assert_no_addend`]).
    pub addend: i64,
}

impl CodeRelocation {
    /// A relocation site with no proven access width and an explicit addend.
    pub fn site(offset: u32, symbol: impl Into<String>, kind: RelocKind, addend: i64) -> Self {
        Self {
            offset,
            symbol: symbol.into(),
            kind,
            access_width: None,
            addend,
        }
    }

    /// RQ-91-X86OBJPLAN: a writer whose records cannot carry an addend (ARM
    /// ELF32 REL, the RV32 builder) refuses a nonzero one rather than drop it.
    pub fn assert_no_addend(&self, writer: &str) {
        assert!(
            self.addend == 0,
            "{writer}: relocation at +{} against '{}' has addend {}, which this \
             writer cannot emit",
            self.offset,
            self.symbol,
            self.addend
        );
    }
}

/// Symbol BINDING — whether a symbol takes part in cross-object resolution
/// (#656 ARM, #1180 / RQ-65-FUNCN aarch64).
///
/// This is a CONTAINER-INDEPENDENT concept, which is why it lives here and
/// not in a writer: ELF spells it `STB_LOCAL` / `STB_GLOBAL` / `STB_WEAK` in
/// `st_info`'s high nibble (the discriminants below are exactly those
/// values), Mach-O spells `Local` as `N_EXT` CLEAR and `Global` as `N_EXT`
/// SET on the `nlist_64`. The decision that a synth-invented name — a
/// `func_N` call label, `__synth_globals`, `__synth_func_table` — is
/// `Local` while a wasm export or import is `Global` is made ONCE, at the
/// object PLAN, and every container reads it from there. Two independently
/// compiled synth objects both define `func_1`; a `Global` binding made
/// linking them into one program a `duplicate symbol` refusal, in every
/// container (measured on ELF `ld.lld` and Mach-O Apple `ld`, #1180).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolBinding {
    /// File-local: resolves relocations within its own object (they bind by
    /// symbol INDEX, not by name) and is invisible to every other object.
    Local = 0,
    /// Visible to the link: the name an embedder calls, or the import it
    /// defines.
    Global = 1,
    /// Weak (ELF `STB_WEAK`); no synth writer emits it today.
    Weak = 2,
}

/// The locals-first symbol order, computed ONCE for every container that
/// needs it (#656, #1180).
///
/// ELF requires every `STB_LOCAL` symbol to precede every non-local one in
/// `.symtab`, with the section's `sh_info` = index of the first non-local.
/// Mach-O's `LC_DYSYMTAB` requires the same partition (locals, then external
/// defined, then undefined). The ARM ELF32 builder (`synth-backend`,
/// `ElfBuilder::build`) and the aarch64 object plan (`synth-backend-aarch64`,
/// `plan_object`) both apply THIS permutation, so the rule is written once —
/// a second hand-written copy in a second writer is the mirror the North
/// Star forbids, and the way the two backends diverged in the first place.
///
/// The permutation is a STABLE sort on `binding != Local`: with zero locals
/// it is the identity, which is what keeps every pre-#656 / pre-#1180 object
/// byte-identical.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalsFirst {
    /// `order[new] = old`: the symbol emitted at position `new` is the caller's
    /// symbol `old`.
    pub order: Vec<usize>,
    /// `old_to_new[old] = new`: where the caller's symbol `old` landed. Every
    /// relocation that names a symbol by index is rewritten through this.
    pub old_to_new: Vec<usize>,
    /// The number of `Local` symbols — the length of the local prefix. ELF's
    /// `sh_info` is `local_count + 1` (the null symbol at index 0 counts as
    /// local); Mach-O's `nlocalsym` is `local_count`.
    pub local_count: usize,
}

/// Compute the [`LocalsFirst`] permutation for `bindings` (in the caller's
/// current order).
pub fn locals_first(bindings: impl IntoIterator<Item = SymbolBinding>) -> LocalsFirst {
    let bindings: Vec<SymbolBinding> = bindings.into_iter().collect();
    let mut order: Vec<usize> = (0..bindings.len()).collect();
    // Stable: locals keep their relative order, and so do non-locals.
    order.sort_by_key(|&i| bindings[i] != SymbolBinding::Local);
    let mut old_to_new = vec![0usize; bindings.len()];
    for (new, &old) in order.iter().enumerate() {
        old_to_new[old] = new;
    }
    let local_count = bindings
        .iter()
        .filter(|b| **b == SymbolBinding::Local)
        .count();
    LocalsFirst {
        order,
        old_to_new,
        local_count,
    }
}

/// VCR-DBG-001: a per-instruction source map — `(machine_offset_within_code,
/// wasm_op_index)` pairs, one per emitted machine instruction. A `None` op-index
/// marks an instruction with no originating wasm op (prologue/epilogue, literal
/// pool). Consumed by the DWARF `.debug_line` emitter; empty when no source map
/// was produced.
pub type LineMap = Vec<(u32, Option<usize>)>;

/// VCR-DEC-003 (#396, witness#130): the object-level control-flow class of one
/// emitted machine instruction, captured at encode time alongside [`LineMap`].
/// It is the piece post-hoc CLI derivation cannot recover — `line_map` records
/// which wasm op an instruction came from, but not whether that instruction IS a
/// conditional branch, an unconditional branch, or a predicated (IT-block) move.
/// The `synth-provenance-v1` emitter needs it to enumerate the ACTUAL object
/// conditional branches (so it can prove "every object branch resolves to a
/// source condition", not just "every source branch has an object PC").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchClass {
    /// A conditional branch (`Bcc`/`Blo`/`Bhs`/`BCondOffset`) — an object-level
    /// decision point MC/DC must account for.
    CondBranch,
    /// An unconditional branch (`B`/`BOffset`) — control flow, not a decision.
    UncondBranch,
    /// A predicated conditional move (`SelectMove`, the IT-block form the
    /// cmp→select fuse produces) — a folded decision with no branch.
    Predicated,
    /// Anything else (data-processing, load/store, call, prologue/epilogue).
    Other,
}

/// VCR-DEC-003: per-instruction object-branch class, parallel to [`LineMap`]
/// (same length, same order — one entry per emitted machine instruction).
/// `(machine_offset_within_code, class)`. Empty when provenance is not being
/// produced (never serialized into `.text`; frozen-safe additive metadata).
pub type BranchMap = Vec<(u32, BranchClass)>;

/// A single compiled function
#[derive(Debug, Clone)]
pub struct CompiledFunction {
    /// Function name (from WASM export or generated)
    pub name: String,
    /// Raw machine code bytes
    pub code: Vec<u8>,
    /// Original WASM ops (retained for verification)
    pub wasm_ops: Vec<WasmOp>,
    /// Relocations for external symbol references (BL to bridge functions)
    pub relocations: Vec<CodeRelocation>,
    /// VCR-DBG-001: per-instruction source map for DWARF `.debug_line` emission —
    /// `(machine_offset_within_code, wasm_op_index)` captured at encode time, one
    /// entry per emitted machine instruction. A `None` op-index marks an
    /// instruction with no originating wasm op (prologue/epilogue, literal-pool
    /// word). This is purely additive metadata: it is never serialized unless
    /// `.debug_line` emission is requested, so the emitted `.text` is
    /// byte-identical with or without it. Empty for backends/paths that do not
    /// yet produce a source map (RISC-V, the optimized ARM path).
    pub line_map: LineMap,
    /// VCR-DEC-003 (#396): per-instruction object-branch class, parallel to
    /// `line_map`. Lets the `synth-provenance-v1` emitter enumerate the real
    /// object conditional branches (not just re-walk the wasm branch ops).
    /// Purely additive metadata: never serialized into `.text`, so emitted bytes
    /// are byte-identical with or without it. Empty for backends/paths that do
    /// not produce it (RISC-V, the optimized ARM path).
    pub branch_map: BranchMap,
    /// #778 (v0.46): the SOUND static worst-case-cycle bound for this function,
    /// or a loud decline, computed over the final Thumb-2 instruction stream (see
    /// [`crate::wcet`]). `Some` only when the ARM backend produced it (the RISC-V
    /// and AArch64 backends carry no cycle model yet → `None`). Purely additive
    /// metadata: derived from the already-decided instruction list, never
    /// serialized into `.text`, so emitted bytes are byte-identical with or
    /// without it (frozen-safe). Emitted as the `<output>.wcet.json` sidecar only
    /// under `--emit-wcet`.
    pub wcet: Option<crate::wcet::WcetFunction>,
    /// #778 phase 3: the per-function WCET INTERMEDIATE (own-body cycles + direct
    /// call sites, or a composition-independent decline) BEFORE inter-procedural
    /// composition. The module driver composes these across the direct call graph
    /// into the final per-function bounds (a caller's bound = its own body + each
    /// direct callee's bound × the call site's proven execution count). `Some` only
    /// on the Thumb-2 path that produced `wcet`. Purely additive, `.text`-invisible
    /// (frozen-safe) — derived from the already-decided instruction list.
    pub wcet_intermediate: Option<crate::wcet::WcetIntermediate>,
    /// RQ-71-STACKDEPTH (#1341): this function's own native-stack profile,
    /// read off the SAME final stream `wcet_intermediate` is read from.
    /// `None` on backends that emit no ArmInstruction stream.
    pub stack_frame: Option<crate::stack_depth::StackFrame>,
    /// #1831 (AAELF32 "Mapping symbols"): the byte ranges `[start, end)` of
    /// `code` that are DATA, not instructions — the pooled words of every
    /// literal pool and literal island, recorded by the encode loop at the
    /// moment it writes them (never re-derived from the bytes). Every byte
    /// outside these ranges is in the function's own ISA state, including the
    /// never-executed alignment halfword before a pool (as GNU `as` places it). The ARM ELF writers turn this into `$d` /
    /// `$t` / `$a` mapping symbols so a disassembler separates code from data;
    /// it is never serialized into `.text`, so the emitted bytes are
    /// unchanged. Sorted, non-overlapping. Empty for a function with no
    /// inline data and on backends that emit none (RISC-V, AArch64).
    pub data_ranges: Vec<std::ops::Range<u32>>,
}

/// Result of compiling a full module
#[derive(Debug)]
pub struct CompilationResult {
    /// Compiled functions
    pub functions: Vec<CompiledFunction>,
    /// Complete ELF binary (if backend produces one directly)
    pub elf: Option<Vec<u8>>,
    /// Name of the backend that produced this result
    pub backend_name: String,
}

/// What a backend can and cannot do
#[derive(Debug, Clone)]
pub struct BackendCapabilities {
    /// Backend produces complete ELF files (external backends like aWsm)
    pub produces_elf: bool,
    /// Backend supports per-rule verification (only our custom ARM backend)
    pub supports_rule_verification: bool,
    /// Backend supports binary-level verification (all backends via disassembly)
    pub supports_binary_verification: bool,
    /// Backend is an external tool (not a library)
    pub is_external: bool,
}

/// Trait that every compilation backend implements
pub trait Backend: Send + Sync {
    /// Human-readable backend name
    fn name(&self) -> &str;

    /// What this backend can do
    fn capabilities(&self) -> BackendCapabilities;

    /// Which targets this backend supports
    fn supported_targets(&self) -> Vec<TargetSpec>;

    /// Compile an entire decoded WASM module
    fn compile_module(
        &self,
        module: &DecodedModule,
        config: &CompileConfig,
    ) -> std::result::Result<CompilationResult, BackendError>;

    /// Compile a single function from WASM ops to machine code
    fn compile_function(
        &self,
        name: &str,
        ops: &[WasmOp],
        config: &CompileConfig,
    ) -> std::result::Result<CompiledFunction, BackendError>;

    /// Check if this backend is available (external tools installed, etc.)
    fn is_available(&self) -> bool;
}

/// Registry of available backends
pub struct BackendRegistry {
    backends: HashMap<String, Box<dyn Backend>>,
}

impl BackendRegistry {
    pub fn new() -> Self {
        Self {
            backends: HashMap::new(),
        }
    }

    /// Register a backend under its name
    pub fn register(&mut self, backend: Box<dyn Backend>) {
        let name = backend.name().to_string();
        self.backends.insert(name, backend);
    }

    /// Get a backend by name
    pub fn get(&self, name: &str) -> Option<&dyn Backend> {
        self.backends.get(name).map(|b| b.as_ref())
    }

    /// List all registered backends
    pub fn list(&self) -> Vec<&dyn Backend> {
        self.backends.values().map(|b| b.as_ref()).collect()
    }

    /// List backends that are actually available (installed and working)
    pub fn available(&self) -> Vec<&dyn Backend> {
        self.backends
            .values()
            .filter(|b| b.is_available())
            .map(|b| b.as_ref())
            .collect()
    }
}

impl Default for BackendRegistry {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #1745: `for_function` takes every per-function fact from the module,
    /// over whatever the caller's config holds; a module with no entry for
    /// the function keeps the caller's.
    #[test]
    fn for_function_takes_the_modules_facts_1745() {
        let wasm = wat::parse_str(
            r#"(module
                 (func (export "a") (param i32 i64) (result f32) (local i64 f64)
                   (block (result f32) (f32.const 1)))
                 (func (export "b") (param f32 f64) (result f64) local.get 1))"#,
        )
        .unwrap();
        let module = crate::wasm_decoder::decode_wasm_module(&wasm).unwrap();
        // A caller config that is wrong for both functions in every field.
        let stale = CompileConfig {
            func_arg_counts: vec![9, 9],
            func_params_i64: vec![vec![true; 9]; 2],
            func_params_f32: vec![vec![true; 9]; 2],
            func_params_f64: vec![vec![true; 9]; 2],
            func_ret_f32: vec![false, true],
            func_ret_f64: vec![true, false],
            current_func_param_count: Some(7),
            current_func_params_i64: vec![true; 7],
            current_func_block_arity: vec![(3, 3)],
            current_func_declared_i64_locals: vec![false; 5],
            current_func_declared_float_locals: vec![9; 5],
            ..CompileConfig::default()
        };
        for base in [CompileConfig::default(), stale.clone()] {
            let a = base.for_function(&module, &module.functions[0]);
            assert_eq!(a.current_func_param_count, Some(2));
            assert_eq!(a.current_func_params_i64, vec![false, true]);
            assert_eq!(a.current_func_params_f32, vec![false, false]);
            assert_eq!(a.current_func_params_f64, vec![false, false]);
            assert!(a.current_func_ret_f32 && !a.current_func_ret_f64);
            assert_eq!(a.current_func_block_arity, vec![(0, 1)]);
            assert_eq!(a.current_func_declared_i64_locals, vec![true, false]);
            assert_eq!(
                a.current_func_declared_float_locals,
                module.functions[0].declared_float_locals
            );
            assert!(a.current_func_declared_float_locals.iter().any(|&w| w != 0));
            let b = base.for_function(&module, &module.functions[1]);
            assert_eq!(b.current_func_param_count, Some(2));
            assert_eq!(b.current_func_params_f32, vec![true, false]);
            assert_eq!(b.current_func_params_f64, vec![false, true]);
            assert!(!b.current_func_ret_f32 && b.current_func_ret_f64);
            assert!(b.current_func_block_arity.is_empty());
        }
        // No entry in the module (signature tables emptied, as in a
        // hand-built module): the caller's indexed entry, then its
        // `current_func_*` value.
        let mut bare = module.clone();
        bare.func_arg_counts.clear();
        bare.func_params_i64.clear();
        bare.func_ret_f64.clear();
        let c = stale.for_function(&bare, &bare.functions[0]);
        assert_eq!(c.current_func_param_count, Some(9));
        assert_eq!(c.current_func_params_i64, vec![true; 9]);
        assert!(c.current_func_ret_f64);
        let only_current = CompileConfig {
            current_func_param_count: Some(7),
            current_func_params_i64: vec![true; 7],
            ..CompileConfig::default()
        };
        let d = only_current.for_function(&bare, &bare.functions[0]);
        assert_eq!(d.current_func_param_count, Some(7));
        assert_eq!(d.current_func_params_i64, vec![true; 7]);
    }

    /// #1745: the per-function fields the module does not describe are set
    /// for THIS function or emptied, never handed on from the caller.
    #[test]
    fn for_function_does_not_pass_on_another_functions_lists_1745() {
        use crate::wsc_facts::{FactKind, WscFact};
        let wasm = wat::parse_str(
            r#"(module
                 (func (export "a") (param i32 i32) (result i32)
                   local.get 0 local.get 1 i32.div_u)
                 (func (export "b") (param i32 i32) (result i32)
                   local.get 0 local.get 1 i32.rem_u))"#,
        )
        .unwrap();
        let module = crate::wasm_decoder::decode_wasm_module(&wasm).unwrap();
        let fact = |func_index, value_id| WscFact {
            func_index,
            value_id,
            kind: FactKind::DivisorNonZero,
        };
        // A config built for function 0, as the CLI's loop would leave it.
        let for_a = CompileConfig {
            current_func_index: Some(0),
            wsc_facts: vec![fact(0, 1), fact(1, 1), fact(1, 0)],
            current_func_facts: vec![fact(0, 1)],
            fact_div_zero_elide: vec![2],
            fact_div_ovf_elide: vec![2],
            fact_mem_bounds_elide: vec![1],
            proven_safe_mem_elide: vec![1],
            current_func_npa_raw_consts: vec![0],
            current_func_npa_reloc_consts: vec![0],
            ..CompileConfig::default()
        };
        for (k, func) in module.functions.iter().enumerate() {
            let c = for_a.for_function(&module, func);
            assert_eq!(c.current_func_index, Some(k as u32));
            assert!(c.fact_div_zero_elide.is_empty());
            assert!(c.fact_div_ovf_elide.is_empty());
            assert!(c.fact_mem_bounds_elide.is_empty());
            assert!(c.proven_safe_mem_elide.is_empty());
            assert!(c.current_func_npa_raw_consts.is_empty());
            assert!(c.current_func_npa_reloc_consts.is_empty());
            // The module-level facts stay; the slice is this function's.
            assert_eq!(c.wsc_facts, for_a.wsc_facts);
            assert!(
                c.current_func_facts
                    .iter()
                    .all(|f| f.func_index == k as u32)
            );
        }
        let b = for_a.for_function(&module, &module.functions[1]);
        assert_eq!(b.current_func_facts, vec![fact(1, 1), fact(1, 0)]);
        // No caller index and no facts: still this function's index.
        let d = CompileConfig::default().for_function(&module, &module.functions[1]);
        assert_eq!(d.current_func_index, Some(1));
        assert!(d.current_func_facts.is_empty());
    }

    #[test]
    fn test_registry_empty() {
        let reg = BackendRegistry::new();
        assert!(reg.list().is_empty());
        assert!(reg.available().is_empty());
        assert!(reg.get("arm").is_none());
    }

    #[test]
    fn test_compile_config_default() {
        let config = CompileConfig::default();
        assert_eq!(config.opt_level, 2);
        assert!(!config.bounds_check);
        assert_eq!(config.safety_bounds, SafetyBounds::None);
        // rivet: verifies RQ-93-OPTOFF
        assert!(config.no_optimize);
    }

    #[test]
    fn safety_bounds_parse_round_trip() {
        for s in ["none", "mpu", "software", "mask"] {
            let sb = SafetyBounds::parse(s).unwrap();
            assert_eq!(sb.as_str(), s);
        }
        // RQ-69-PMPLIB (#1317): this line PINNED the silent alias. Flipped —
        // the library refuses `pmp` exactly as the CLI has since v0.68, and
        // the message names the issue so a caller can find out why.
        let pmp = SafetyBounds::parse("pmp").expect_err("pmp must be refused (#1317)");
        assert!(pmp.contains("#1317"), "refusal must name the issue: {pmp}");
        assert!(
            pmp.contains("never a silent alias"),
            "refusal must say what it is not: {pmp}"
        );
        assert_eq!(SafetyBounds::parse("soft").unwrap(), SafetyBounds::Software);
        assert!(SafetyBounds::parse("nonsense").is_err());
    }

    #[test]
    fn effective_safety_bounds_legacy_promotes_to_software() {
        let cfg = CompileConfig {
            bounds_check: true,
            ..Default::default()
        };
        assert_eq!(cfg.effective_safety_bounds(), SafetyBounds::Software);
    }

    #[test]
    fn effective_safety_bounds_new_field_wins() {
        let cfg = CompileConfig {
            bounds_check: true,
            safety_bounds: SafetyBounds::Mpu,
            ..Default::default()
        };
        assert_eq!(cfg.effective_safety_bounds(), SafetyBounds::Mpu);
    }
}
