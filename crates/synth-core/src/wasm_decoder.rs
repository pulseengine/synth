//! WASM Binary Decoder - Converts wasmparser operators to WasmOp sequences
//!
//! This module bridges the gap between parsed WASM binaries and any backend.
//! It extracts function bodies and converts wasmparser operators to our internal WasmOp format.

use crate::wasm_op::WasmOp;
use anyhow::{Context, Result};
use std::collections::HashMap;
use wasmparser::{ExternalKind, Parser, Payload};

/// Kind of a WASM import
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportKind {
    /// Imported function with type index
    Function(u32),
    /// Imported memory
    Memory,
    /// Imported table
    Table,
    /// Imported global
    Global,
}

/// A WASM import entry with full metadata
#[derive(Debug, Clone)]
pub struct ImportEntry {
    /// Module name (e.g., "wasi:cli/stdout" or "env")
    pub module: String,
    /// Field name (e.g., "write" or "memory")
    pub name: String,
    /// Import kind and associated data
    pub kind: ImportKind,
    /// Index of this import within its kind (e.g., function import index)
    pub index: u32,
}

/// WASM linear memory specification
#[derive(Debug, Clone)]
pub struct WasmMemory {
    /// Memory index
    pub index: u32,
    /// Initial size in pages (64KB each)
    pub initial_pages: u32,
    /// Maximum size in pages (if specified)
    pub max_pages: Option<u32>,
    /// Whether memory is shared (requires threads proposal)
    pub shared: bool,
    /// #1209: whether this memory is 64-bit-INDEXED (the memory64 proposal,
    /// `(memory i64 ...)`) rather than the default 32-bit index type. No
    /// codegen path in this crate handles an i64 memory index — data-segment
    /// offsets are decoded `i32.const`-only (silently DROPPING an
    /// `i64.const`-offset segment) and every address-materialization path
    /// assumes a 32-bit address, so a memory64 module compiled today produces
    /// EXECUTABLE, WRONG code rather than failing to compile. This flag is
    /// consumed by `refuse_memory64_module` in `synth-cli` to turn that into a
    /// loud decline at decode time, the #1046 pattern.
    pub memory64: bool,
    /// #1315: the log2 of this memory's DECLARED page size (the
    /// custom-page-sizes proposal, `(memory 1 1 (pagesize N))`), or `None` for
    /// the default 64 KiB page. wasmparser decodes it; nothing in this
    /// workspace read it, so a memory declared one byte long was reported and
    /// reserved as 65536 — and `__synth_mem_size_N`, which the embedder
    /// programs one MPU region from (#1145), inherited the over-grant by the
    /// page-size ratio. Consumed by `refuse_custom_page_size` in `synth-cli`,
    /// the `refuse_memory64_module` (#1209) pattern: decode the declaration,
    /// then decline loudly rather than silently ignore it.
    pub page_size_log2: Option<u32>,
}

/// A captured constant global initializer (#649). Only INTEGER `t.const` init
/// exprs are captured: `f32.const`/`f64.const` inits deliberately decode to
/// `None` — float-typed global ACCESS is the GI-FPU-001 (#369) loud-skip lane,
/// and fabricating a bit-pattern here must not quietly unskip it. Non-const
/// init exprs (e.g. `global.get` of an import) are not statically known and
/// also decode to `None`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GlobalInit {
    /// An i32 constant expression's value.
    I32(i32),
    /// An i64 constant expression's value — BOTH words must reach the emitted
    /// global slot (#649: `init_i32`-shaped capture silently zeroed these).
    I64(i64),
}

/// A WASM global's declaration — its initial value and mutability (#237).
/// Needed so the native-pointer ABI can recognize a global whose initializer is
/// a linear-memory address (e.g. `$__stack_pointer = 65536`) and make it
/// `__synth_wasm_data`-relative, rather than reading it from an R9 globals table
/// the self-contained drop-in object can't rely on.
#[derive(Debug, Clone)]
pub struct WasmGlobal {
    /// Global index (defined globals; imported globals are not counted here).
    pub index: u32,
    /// The captured constant initializer (#237/#649): `i32.const` or
    /// `i64.const`. Float/non-const init exprs decode to `None` — see
    /// [`GlobalInit`].
    pub init: Option<GlobalInit>,
    /// Whether the global is mutable.
    pub mutable: bool,
    /// #643: byte width of the global's storage slot, from its declared value
    /// type — 4 for i32/f32, 8 for i64/f64, 16 for v128. The globals table is
    /// laid out by SUMMING these widths (not `index * 4`): an i64 global needs
    /// room for both words, and every later global's offset shifts with it.
    pub slot_bytes: u32,
    /// RQ-59-GLOBALINIT (#1052): declared content type is f32/f64/v128.
    /// Those globals' initializers are deliberately uncaptured (`init: None`)
    /// AND their access is the GI-FPU-001 (#369) / #680 loud-skip lane, so a
    /// dropped initializer is unobservable through generated code. An
    /// INTEGER global with `init: None` (a non-const init expr) has no such
    /// cover — the relocatable-path init-materialization guard needs to tell
    /// the two apart, and `slot_bytes` alone cannot (4 = i32 OR f32).
    pub float_or_v128: bool,
}

impl WasmMemory {
    /// #1441: this memory's DECLARED page size in bytes.
    ///
    /// The custom-page-sizes proposal permits EXACTLY two values — the vendored
    /// `custom-page-sizes-invalid.wast` asserts `(pagesize 32)` invalid BY NAME
    /// under its own "Power-of-two page sizes that are not 1 or 64KiB" heading —
    /// so on any module that validates `page_size_log2` is 0 or 16.
    ///
    /// `checked_shl` rather than `<<`, and this is deliberate rather than
    /// defensive habit: `synth-core` is a PUBLISHED library and gale asked on
    /// #1145 that the refusal NOT be relocated into it ("refusing in the library
    /// closes a door gale wants open"; v0.81 built that relocation anyway and
    /// reverted it). So a library caller can hand this a malformed `log2` that
    /// no CLI refusal has seen, and `1u32 << 40` is a debug panic and a release
    /// wrap. A getter must be TOTAL.
    pub fn page_bytes(&self) -> u32 {
        match self.page_size_log2 {
            Some(l) => 1u32.checked_shl(l).unwrap_or(u32::MAX),
            None => 65536,
        }
    }

    /// Get initial size in bytes.
    ///
    /// TWIN with [`Self::max_bytes`] (#1441): both read `page_bytes()` and both
    /// saturate. They are listed together because fixing one and not the other
    /// is this repo's recorded twin shape — v0.70 narrowed the integer allocator
    /// check and v0.71 found its VFP twin still wrong — and because a memory
    /// whose INITIAL honours the declaration while its MAX does not reserves the
    /// over-granted extent anyway, which is #1315's silent over-grant wearing
    /// the fix's clothes.
    pub fn initial_bytes(&self) -> u32 {
        self.initial_pages.saturating_mul(self.page_bytes())
    }

    /// #1826: the initial size in bytes, EXACT. [`Self::initial_bytes`]
    /// saturates, so a 65536-page (4 GiB) memory reads as 4294967295 — one
    /// byte short, and one page short once divided back into pages. A backend
    /// that bakes memory 0's size into its code (AArch64) reads this instead.
    /// The product of two u32 values cannot overflow a u64.
    pub fn initial_bytes_u64(&self) -> u64 {
        u64::from(self.initial_pages) * u64::from(self.page_bytes())
    }

    /// Get maximum size in bytes (or initial if not specified).
    ///
    /// TWIN with [`Self::initial_bytes`] — see the note there.
    pub fn max_bytes(&self) -> u32 {
        self.max_pages
            .unwrap_or(self.initial_pages)
            .saturating_mul(self.page_bytes())
    }
}

/// RQ-89-IMPSIZE (#1584, #1339): every memory in the wasm memory INDEX SPACE —
/// imported memories first, then defined ones — with `index` set to the TRUE
/// memory index. [`WasmMemory::index`] counts each of the two lists from 0 on
/// its own, so a per-memory check that walks only `memories` never sees an
/// imported declaration (an imported `(pagesize 1)` slipped past every
/// custom-page-size refusal), and one that walks both lists separately names a
/// defined memory after an import as "memory 0".
pub fn memory_index_space(imported: &[WasmMemory], defined: &[WasmMemory]) -> Vec<WasmMemory> {
    let n = imported.len() as u32;
    imported
        .iter()
        .cloned()
        .chain(defined.iter().map(|m| WasmMemory {
            index: m.index + n,
            ..m.clone()
        }))
        .collect()
}

/// #642: one element segment's statically-decoded shape — see
/// [`DecodedModule::elem_segments`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElemSegmentInfo {
    /// #650: the table this ACTIVE segment initializes (0 for the pre-#650
    /// single-table form). Meaningless when `offset` is `None`.
    pub table_index: u32,
    /// Const i32 offset of an ACTIVE segment into its table; `None` =
    /// placement not statically verifiable (passive/declared segment or a
    /// non-const offset expression).
    pub offset: Option<u32>,
    /// The segment's function indices in slot order; `None` = contents not
    /// statically verifiable (an entry was not a plain `ref.func`).
    pub funcs: Option<Vec<u32>>,
}

/// #642/#650: one table's `call_indirect` guard inputs — see
/// [`CallIndirectGuards`] for the layout contract and soundness argument.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TableGuards {
    /// Compile-time size of this table (entries); `None` = no sound bound
    /// known (an imported table with growable limits).
    pub table_size: Option<u32>,
    /// #650: byte offset of this table's base within the contiguous R11
    /// region — `sum(size(0..N)) * 4`, a compile-time constant. `None` when
    /// any PRECEDING table's size is unknown (the base is then not a
    /// compile-time constant and the lowering declines).
    pub base_byte_offset: Option<u32>,
    /// Per expected-type index: `None` = closed-world type property VERIFIED
    /// against THIS table; `Some(reason)` = not verifiable (the lowering
    /// declines).
    pub type_reject: Vec<Option<String>>,
    /// #664: whether this table's image contains at least one uninitialized
    /// (null funcref) slot. WASM Core §4.4.8 requires a `call_indirect`
    /// reaching a null slot to TRAP — the closed-world type check verifies
    /// the INITIALIZED slots only, and the lowering must emit a runtime
    /// null check (pointer == 0 → trap) before the indirect branch when
    /// this is set. `false` for a fully-initialized table keeps today's
    /// exact dispatch bytes (no null check) BY CONSTRUCTION. Only
    /// meaningful when the type verdict is `None` (verified); reject paths
    /// decline before it is consulted.
    pub has_null_slots: bool,
    /// #676: this table's image is statically known but HETEROGENEOUS — its
    /// initialized slots span at least two distinct STRUCTURAL signature
    /// classes, so no expected type's closed world can hold
    /// (`type_reject[t]` is `Some` for every `t`) — yet the mismatch trap
    /// (WASM Core §4.4.8) IS dischargeable at runtime: the type-id sidecar
    /// (see [`CallIndirectGuards`]) carries each slot's structural class id,
    /// and the dispatch compares the indexed slot's id against the expected
    /// type's class id (a compile-time immediate), trapping on inequality.
    /// When set (and [`CallIndirectGuards::type_ids_byte_offset`] is known),
    /// the lowering emits that runtime check INSTEAD of declining. `false`
    /// keeps the pre-#676 behavior: verified tables dispatch unchecked
    /// (byte-identical), unverifiable tables decline.
    pub runtime_type_check: bool,
}

/// #642/#650: everything the `call_indirect` lowering needs to emit its
/// guards — computed once per module by
/// [`DecodedModule::call_indirect_guards`] and threaded to the instruction
/// selector via `CompileConfig`.
///
/// ## The R11 multi-table layout contract (#650)
///
/// The runtime/harness links every funcref table as ONE contiguous region of
/// raw 4-byte code pointers based at R11, in declaration order (imported
/// tables first): table 0 at `R11 + 0`, table N at
/// `R11 + sum(size(0..N)) * 4`. The offsets are compile-time constants
/// because tables are provably fixed-size (`table.grow`/`table.set` are
/// unsupported ops whose functions loud-skip at decode — #642). A
/// single-table module degenerates to the pre-#650 contract (table 0 at
/// R11, offset 0) BY CONSTRUCTION, keeping its emitted bytes identical.
///
/// WASM Core §4.4.8 requires `call_indirect` to trap when `index >=
/// table.size` and when the callee's type does not match the instruction's
/// expected type. The region stores no size fields and no type ids, so, per
/// table:
///  - the BOUNDS check is emitted at runtime against THAT table's
///    compile-time `table_size` immediate (sound: fixed-size, see above), and
///  - the TYPE check is discharged at COMPILE time: for expected type `t`,
///    `tables[n].type_reject[t]` is `None` only when every INITIALIZED slot
///    of table `n` verifiably holds a function whose signature structurally
///    equals type `t` (the closed-world property — no runtime mismatch is
///    then possible). Otherwise it holds the reason, and the lowering
///    declines LOUDLY rather than emit an unchecked indirect branch, and
///  - a NULL (uninitialized) slot traps at RUNTIME (#664): the layout
///    contract requires the runtime/harness to link every uninitialized
///    slot as a ZERO word (null funcref has no code address; 0 is never a
///    valid function pointer in the region), and when `has_null_slots` is
///    set the dispatch emits a null check on the loaded pointer
///    (`CMP #0` → trap) between the bounds guard and the indirect branch.
///    A fully-initialized table (`has_null_slots == false`) keeps the
///    pre-#664 dispatch bytes identical BY CONSTRUCTION, and
///  - a HETEROGENEOUS table (mixed signatures — the closed-world property
///    cannot hold for ANY expected type) is dispatched through a runtime
///    type check against the **type-id sidecar** (#676): a parallel `u32`
///    array the layout contract places at `R11 + type_ids_byte_offset`
///    (immediately after the LAST table's pointer words, i.e. at
///    `sum(size(0..num_tables)) * 4`), mirroring the pointer region slot
///    for slot — table N's type-ids start at
///    `R11 + type_ids_byte_offset + base_byte_offset(N)`. Each word is the
///    slot's STRUCTURAL signature class id: structurally-equal function
///    types share one dense id (1-based, first-occurrence order over the
///    type section); id **0 is reserved for null slots**, so the type
///    compare (expected ids are always >= 1) subsumes the #664 null trap
///    in the same `CMP`. The dispatch loads `type_id[idx]`, compares it
///    against the expected type's class id (compile-time immediate) and
///    traps (`UDF`) on mismatch — WASM Core §4.4.8's runtime type check —
///    before the pointer load and `BLX`. The sidecar words are emitted
///    into the relocatable object as the `.synth.table_type_ids` section
///    (non-ALLOC metadata, like `.meld_import_table`): the runtime/harness
///    that links the pointer region copies them to
///    `R11 + type_ids_byte_offset` verbatim — it never re-derives ids. A
///    module with NO heterogeneous table emits no sidecar and no runtime
///    type check anywhere: homogeneous dispatch bytes stay identical BY
///    CONSTRUCTION (the #650 offset-0 / #664 `null_check: false` trick).
///
///    pre-#664 dispatch bytes identical BY CONSTRUCTION.
///
/// ## Companion: the self-contained SRAM layout contract (#687)
///
/// The R11 register above is ALSO the linear-memory base register, whose
/// placement inside SRAM is governed by the self-contained image's stack
/// layout: `--stack-layout=high` (default) keeps linmem at the SRAM start
/// with the stack growing down from the top; `--stack-layout=low` reserves
/// the stack at the SRAM BOTTOM and shifts linmem/globals (and the optimized
/// path's absolute `0x2000_0100` base) up by the stack size, so an overflow
/// BusFaults below SRAM instead of silently corrupting them. The full layout
/// tables live on `build_multi_func_cortex_m_elf` in `synth-cli` (the builder
/// that owns the addresses). Relocatable/host-linked objects are NOT covered
/// — their linker script owns the layout, and the flag is refused there.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CallIndirectGuards {
    /// Per-table guard inputs, indexed by table index (imports first). The
    /// default (empty — no module context) DECLINES every `call_indirect`.
    pub tables: Vec<TableGuards>,
    /// #676: byte offset of the type-id sidecar within the R11 region — the
    /// total pointer-region size, `sum(size(0..num_tables)) * 4`. `Some`
    /// only when a sidecar exists: at least one table is heterogeneous
    /// (see [`TableGuards::runtime_type_check`]) AND every table's size is
    /// compile-time known (otherwise the sidecar base is not a constant and
    /// heterogeneous dispatches keep declining). `None` = no sidecar.
    pub type_ids_byte_offset: Option<u32>,
    /// #676: the sidecar image — one `u32` structural class id per slot
    /// across ALL tables in region order (0 = null slot). Emitted into the
    /// object as `.synth.table_type_ids`; empty exactly when
    /// `type_ids_byte_offset` is `None`. A table whose image is not
    /// statically known contributes ZERO words (it declines at the
    /// lowering, and 0 never equals an expected class id, so even a rogue
    /// dispatch would trap, not branch).
    pub type_ids_image: Vec<u32>,
    /// #676: per module type index, that type's structural class id
    /// (1-based, dense; structurally-equal duplicate types share an id).
    /// The expected-type immediate the dispatch compares against. Empty
    /// when `type_ids_byte_offset` is `None` (no sidecar — never consulted).
    pub type_class_ids: Vec<u32>,
    /// #1643: per expected type index, `Some(reason)` when the runtime
    /// type check (an EQUALITY compare of class ids — the #676 sidecar CMP
    /// on ARM, every aarch64 dispatch) would be UNSOUND for that type: some
    /// initialized slot of the funcref region holds a function whose type
    /// is a STRICT declared subtype of it (GC `sub`), which the call must
    /// REACH (WASM 3.0 §4.4.8 checks `<:`, not `=`), but whose class id
    /// differs. Such a dispatch declines loudly instead of false-trapping.
    /// `None` / an out-of-range index = equality is exact for that type
    /// (always the case in a module that declares no supertypes).
    pub runtime_check_reject: Vec<Option<String>>,
}

impl CallIndirectGuards {
    /// Single-table (table 0 at R11 offset 0) guards — the pre-#650 shape,
    /// used by tests and single-table call sites.
    pub fn single_table(table_size: Option<u32>, type_reject: Vec<Option<String>>) -> Self {
        Self {
            tables: vec![TableGuards {
                table_size,
                base_byte_offset: Some(0),
                type_reject,
                has_null_slots: false,
                runtime_type_check: false,
            }],
            ..Self::default()
        }
    }
}

/// Decoded WASM module with functions and memory
#[derive(Debug, Clone)]
pub struct DecodedModule {
    /// Decoded functions
    pub functions: Vec<FunctionOps>,
    /// Linear memories
    pub memories: Vec<WasmMemory>,
    /// Data segments (offset, data) for memory initialization.
    ///
    /// MEMORY 0 ONLY — the legacy single-memory field every existing consumer
    /// reads; its shape and contents are unchanged by multi-memory (#406).
    /// Segments targeting memory > 0 live in
    /// [`Self::extra_memory_data_segments`].
    pub data_segments: Vec<(u32, Vec<u8>)>,
    /// VCR-MEM-002 phase 1 (#406): active const-offset data segments on
    /// NON-DEFAULT memories, as `(memory_index, offset, bytes)` with
    /// `memory_index > 0`. Previously these were silently dropped (memory k
    /// shipped uninitialized while its loads compiled). Declaration order.
    pub extra_memory_data_segments: Vec<(u32, u32, Vec<u8>)>,
    /// VCR-MEM-002 phase 1 (#406): `Some(reason)` when the module contains a
    /// multi-memory shape decode cannot lower (e.g. an active data segment on
    /// memory > 0 with a non-constant offset). The multi-memory compile path
    /// must decline LOUDLY with this reason; single-memory modules never set
    /// it.
    pub multi_memory_decline: Option<String>,
    /// #851 — `Some(reason)` when an active data segment on MEMORY 0 has a
    /// NON-CONSTANT offset expression: such a segment cannot be placed at
    /// compile time and is absent from [`Self::data_segments`]. Recording it lets
    /// every output path decline LOUDLY instead of
    /// shipping the region uninitialized — the segment would otherwise be
    /// INVISIBLE to any post-decode honesty check.
    pub default_memory_nonconst_data: Option<String>,
    /// Always `None`: every offset in [`Self::data_segments`] is the value of the
    /// whole expression. Kept because 0.92.x crates of one install may mix.
    pub default_memory_data_offset_unverified: Option<String>,
    /// RQ-89-MEM64 (#1209): every IMPORTED memory's declared type, in import
    /// order, with `index` set to its position in the memory index space
    /// (imports come first, so the k-th imported memory is memory k).
    ///
    /// Kept SEPARATE from [`Self::memories`] on purpose: `memories` drives
    /// data placement and the `__synth_mem_base_N`/`__synth_mem_size_N`
    /// region table, so folding imports into it would move emitted bytes for
    /// every module importing an ordinary 32-bit memory. This field exists
    /// only so the module-shape refusals can SEE an imported declaration —
    /// until v0.89 the import arm discarded the memory type entirely, so
    /// `(import "env" "mem" (memory i64 1))` slipped past
    /// `refuse_memory64_module`: its `i64.const`-offset data segment was
    /// silently dropped (a booted Cortex-M image read 0 where wasmtime reads
    /// the segment's 42) and a high-word out-of-bounds store under
    /// `--safety-bounds software` landed at the low word instead of trapping.
    pub imported_memories: Vec<WasmMemory>,
    /// Import entries (module name, field name, kind)
    pub imports: Vec<ImportEntry>,
    /// Number of imported functions (for distinguishing import calls from local calls)
    pub num_imported_funcs: u32,
    /// AAPCS integer-argument count per function, indexed by the *full* WASM
    /// function index (imported functions first, then locally-defined ones).
    /// Used by the backend to marshal call arguments into R0–R3 (issue #195).
    /// Counts every parameter as one slot (i64/f64 over-counted — see the
    /// backend's `set_func_arg_counts` scope note).
    pub func_arg_counts: Vec<u32>,
    /// AAPCS integer-argument count per *function type*, indexed by type index.
    /// Used by `call_indirect`, whose callee arg count comes from the static
    /// type index (issue #195).
    pub type_arg_counts: Vec<u32>,
    /// #311: whether each *function* (full index, imports first) returns i64 —
    /// the call lowering must tag the result as a register PAIR (r0:r1) or the
    /// hi half is invisible to liveness and the next constant clobbers it.
    pub func_ret_i64: Vec<bool>,
    /// #311: whether each *function type* returns i64 (for `call_indirect`).
    pub type_ret_i64: Vec<bool>,
    /// #359: declared parameter widths per *function* (full index, imports
    /// first): `func_params_i64[f][k]` is true when param `k` is i64/f64. The
    /// AAPCS stack-argument path needs the declared widths — op-stream inference
    /// can't see an unused i64 param that still shifts the incoming-stack layout.
    pub func_params_i64: Vec<Vec<bool>>,
    /// GI-FPU-002 (#619/#369): declared f32-param mask per *function* (full
    /// index, imports first): `func_params_f32[f][k]` is true when param `k` is
    /// f32. The direct selector homes hard-float f32 args in S0..S15 (AAPCS-VFP),
    /// which op-stream inference cannot recover for a pure-passthrough f32 param.
    pub func_params_f32: Vec<Vec<bool>>,
    /// GI-FPU-002 phase 2 (#369): declared f64-param mask per *function*
    /// (full index, imports first): `func_params_f64[f][k]` is true when param
    /// `k` is f64. Hard-float targets decline such functions loudly (the
    /// legacy width inference treats the param as an i64 CORE pair — wrong
    /// registers under AAPCS-VFP). Distinct from `func_params_i64`, which
    /// deliberately lumps i64 and f64 for frame-layout purposes.
    pub func_params_f64: Vec<Vec<bool>>,
    /// #1785: declared parameter widths per *function type* (type index):
    /// `type_params_i64[t][k]` is true when param `k` of type `t` is i64/f64
    /// (lumped exactly like [`func_params_i64`](Self::func_params_i64)). A
    /// `call_indirect` knows only its static type index, so its i64 arguments
    /// are laid out from this table — the per-type twin of the per-function
    /// table a direct call reads.
    pub type_params_i64: Vec<Vec<bool>>,
    /// #1785: declared f32-param mask per *function type* (the per-type twin
    /// of [`func_params_f32`](Self::func_params_f32)).
    pub type_params_f32: Vec<Vec<bool>>,
    /// #1785: declared f64-param mask per *function type* (the per-type twin
    /// of [`func_params_f64`](Self::func_params_f64)).
    pub type_params_f64: Vec<Vec<bool>>,
    /// GI-FPU-002 phase 2 (#719/#369): whether each *function* (full index,
    /// imports first) returns f32. The direct selector's epilogue homes an f32
    /// result in S0 (AAPCS-VFP); when the result value transited a core register
    /// (e.g. it came from a call that returned f32 as an integer-tagged R0), the
    /// epilogue must loudly decline rather than emit the integer R0 return (a
    /// silent miscompile — the caller reads S0). Op-stream inference cannot see a
    /// pure-passthrough f32 return, so it is carried from the declared signature.
    pub func_ret_f32: Vec<bool>,
    /// GI-FPU-002 phase 2 (#719/#369): whether each *function* returns f64 (D0
    /// under AAPCS-VFP). Same epilogue-soundness role as `func_ret_f32`.
    pub func_ret_f64: Vec<bool>,
    /// GI-FPU-002 phase 2 (#719/#369): whether each *function type* returns
    /// f32 / f64 — the `call_indirect` analogue of `func_ret_f32`/`func_ret_f64`
    /// (the selector loudly declines an indirect call whose static type returns
    /// a float this increment does not marshal, rather than tag S0/D0 as R0).
    pub type_ret_f32: Vec<bool>,
    /// See [`Self::type_ret_f32`].
    pub type_ret_f64: Vec<bool>,
    /// Defined globals with their initializers (#237). Empty if the module has
    /// no global section. Used by the native-pointer ABI to make a global whose
    /// initializer is a linear-memory address (e.g. `$__stack_pointer`)
    /// self-contained rather than table-relative.
    pub globals: Vec<WasmGlobal>,
    /// RQ-91-IMPGLOBAL: the slot width (4 = i32/f32, 8 = i64/f64, 16 = v128,
    /// the [`WasmGlobal::slot_bytes`] rule) of every IMPORTED global, in
    /// declaration order. Imported globals take the LEADING global indices,
    /// so a globals table laid out in the full wasm index space (the ARM R9
    /// table, `__synth_globals`) needs their widths to place the defined
    /// globals after them. [`WasmGlobal::index`] stays the DEFINED index.
    pub imported_global_slot_bytes: Vec<u32>,
    /// Function indices that populate any table via an element segment (#275).
    /// These are the possible `call_indirect` targets — a function reached only
    /// through the table is invisible to direct-`call` reachability, so the
    /// whole-graph closure must treat every table entry as reachable once any
    /// reachable function performs a `call_indirect`. Empty for modules with no
    /// element section (every leaf/direct-call module), keeping output identical.
    pub elem_func_indices: Vec<u32>,
    /// #642: compile-time size (in entries) of table 0 — `table_sizes[0]`,
    /// kept as a convenience accessor. See [`Self::table_sizes`].
    pub table_size: Option<u32>,
    /// #650: compile-time size (in entries) per table, indexed by table index
    /// (imported tables first, then the table section, in declaration order).
    /// A DEFINED table's size is exact: `table.grow`/`table.set` are
    /// unsupported ops (their functions loud-skip at decode), so nothing
    /// synth compiles can resize or retype a table. An imported table only
    /// yields a sound bound when its limits pin the size (`max == initial`);
    /// otherwise its entry is `None` and the `call_indirect` lowering
    /// declines (for that table AND for any later table, whose base offset
    /// within the contiguous R11 region is then unknown).
    pub table_sizes: Vec<Option<u32>>,
    /// #642: per element segment, everything the closed-world `call_indirect`
    /// type check needs. `offset` is the const i32 placement of an ACTIVE
    /// segment into table `table_index` (`None` = passive/declared/non-const
    /// offset — statically unverifiable placement); `funcs` are the segment's
    /// function indices in slot order (`None` = an entry was not a plain
    /// `ref.func`, e.g. `ref.null` — statically unverifiable contents).
    pub elem_segments: Vec<ElemSegmentInfo>,
    /// #642: type index per function, indexed by the FULL function index
    /// (imports first, then locally-defined ones).
    pub func_type_indices: Vec<u32>,
    /// #851: result (return-value) count per function, indexed by the FULL
    /// function index (imports first). `0` = void, `1` = single result, etc.
    /// (saturated at 255 for pathological signatures). The aarch64 direct-`call`
    /// lowering needs the 0-vs-1 distinction — `func_ret_i64/f32/f64` carry the
    /// result TYPE but conflate void and i32 (both all-false), so they cannot say
    /// whether a value is pushed back after the call.
    pub func_result_counts: Vec<u32>,
    /// #642: canonical structural signature per type index (params/results
    /// rendered as a string) — used for the closed-world `call_indirect` type
    /// check, which must compare SIGNATURES, not raw type indices (a module
    /// may carry structurally-identical duplicate types).
    pub type_signatures: Vec<String>,
    /// #1643: per type index, the dense canonical class ids (the same ids
    /// [`Self::structural_type_class_ids`] yields) of its STRICT declared
    /// supertypes, nearest first — the GC proposal's `sub $t` chain, as
    /// canonicalised by wasmparser's validator. Empty for a type with no
    /// declared supertype (every pre-GC type).
    pub type_strict_supers: Vec<Vec<u32>>,
    /// #1643: why the type section could not be canonicalised (iso-recursive
    /// type equivalence needs a VALID type section) — `Some` makes every
    /// `call_indirect` decline loudly: without canonical ids no type check,
    /// compile-time or runtime, is sound for rec groups / declared subtypes.
    pub type_canon_error: Option<String>,
    /// #851 lane L3: result (return-value) count per FUNCTION TYPE, indexed by
    /// type index — the `call_indirect` analogue of [`Self::func_result_counts`].
    /// An indirect call's callee is known only by its static type, so the
    /// 0-vs-1 result distinction (does a value get pushed back?) has to come
    /// from here; `type_ret_i64/f32/f64` carry the result TYPE but conflate
    /// void with i32 (both all-false).
    pub type_result_counts: Vec<u32>,
    /// VCR-PERF-002 Phase 1 (#494): proven invariants from loom's `wsc.facts`
    /// custom section, keyed by `(function index, value id)` — see
    /// `docs/design/wsc-facts-encoding.md` (schema v1) and
    /// [`crate::wsc_facts::parse_wsc_facts`]. FAIL-SAFE by contract (loom#231
    /// Q4): a missing/unparseable section or unknown version yields the empty
    /// vec, unknown fact kinds are skipped — never a decode error. Phase 1 is
    /// ingestion only: NO codegen path consumes these yet, so emitted bytes
    /// are unchanged whether or not a module carries the section.
    pub wsc_facts: Vec<crate::wsc_facts::WscFact>,
    /// RQ-59-STARTFN (#1046): the module's `(start ...)` function index
    /// (FULL index space — imports first), when a start section is present.
    ///
    /// The decoder previously had NO `Payload::StartSection` arm at all: the
    /// section fell through the catch-all and was discarded outright, so no
    /// backend, path, or warning ever mentioned it — the module compiled,
    /// exited 0, and its instantiation-time initialization (WASM Core §4.5.5:
    /// the start function runs before any export is callable) silently never
    /// ran. Recording it lets the compile paths refuse LOUDLY (#851/#1041
    /// shape) until a backend actually invokes it; invocation is a capability
    /// follow-on, not part of the #1046 fix.
    pub start_function: Option<u32>,
}

impl DecodedModule {
    /// RQ-89-IMPSIZE (#1584): the declaration of MEMORY 0 in the wasm memory
    /// index space — the first IMPORTED memory if there is one (imports take
    /// the leading indices), otherwise the first DEFINED memory.
    ///
    /// `memories.first()` is NOT memory 0 when the module imports one, and
    /// reading it as memory 0 is the #1584 defect: an imported-only module
    /// has no defined memory, so RV32 and AArch64 sized memory 0 as zero bytes
    /// (`memory.size` 0 where wasmtime says 1; AArch64 trapped in-bounds
    /// loads), and the self-contained ARM image fell back to one page whatever
    /// the import declared. Whether a given path may SIZE an imported memory
    /// from its declaration is the caller's decision — the host chooses an
    /// imported memory's size within its limits, so a baked compile-time size
    /// is sound only where the limits pin it or synth is the instantiator.
    pub fn memory0(&self) -> Option<&WasmMemory> {
        self.imported_memories.first().or(self.memories.first())
    }

    /// RQ-89-IMPSIZE (#1584, #1339): every memory in the wasm memory INDEX
    /// SPACE — see [`memory_index_space`].
    pub fn memory_index_space(&self) -> Vec<WasmMemory> {
        memory_index_space(&self.imported_memories, &self.memories)
    }

    /// #676/#851: the STRUCTURAL signature class of every function type —
    /// structurally-equal types share one dense 1-based id (first-occurrence
    /// order over the type section); id 0 is reserved for "null slot / not
    /// statically classifiable" and therefore never equals a real class.
    ///
    /// This is the id a `call_indirect` type check must compare, NOT the raw
    /// type index: WASM type equality is STRUCTURAL, so a module carrying two
    /// identical `(param i32) (result i32)` entries must let `call_indirect
    /// (type 1)` reach a function declared with type 0 (§4.4.8). Comparing
    /// indices would trap where wasmtime calls.
    ///
    /// [`CallIndirectGuards::type_class_ids`] exposes this only when the ARM
    /// heterogeneous-table sidecar exists; the aarch64 dispatch type-checks
    /// UNCONDITIONALLY, so it reads the ids from here.
    ///
    /// #1643: the class is the type's CANONICAL identity under the WASM 3.0
    /// (GC proposal) iso-recursive type equivalence — `type_signatures`
    /// holds wasmparser's canonical type id for every type when the type
    /// section validates, so two `(func)` types in different `rec` groups,
    /// or a `sub` (non-final) and a `final` `(func)`, are DIFFERENT classes,
    /// while equivalent rec groups share one. For a pre-GC type section
    /// (singleton groups, final, no supertypes) this partition is exactly
    /// the structural one. When canonicalisation failed every id is 0, which
    /// no dispatch accepts as an expected class (both lowerings decline).
    pub fn structural_type_class_ids(&self) -> Vec<u32> {
        if self.type_canon_error.is_some() {
            return vec![0; self.type_signatures.len()];
        }
        let mut class_of_sig: std::collections::HashMap<&str, u32> =
            std::collections::HashMap::new();
        let mut ids: Vec<u32> = Vec::with_capacity(self.type_signatures.len());
        for sig in &self.type_signatures {
            let next = class_of_sig.len() as u32 + 1;
            ids.push(*class_of_sig.entry(sig.as_str()).or_insert(next));
        }
        ids
    }

    /// #1643: `sub <: sup` for two type indices — the WASM 3.0 `call_indirect`
    /// type check (§4.4.8 checks the callee's type is a SUBTYPE of the
    /// expected one, reflexively). Equal canonical classes, or `sup`'s class
    /// on `sub`'s declared supertype chain. `false` for an unknown index.
    pub fn type_is_subtype(&self, sub: u32, sup: u32, class: &[u32]) -> bool {
        let (Some(&cs), Some(&cp)) = (class.get(sub as usize), class.get(sup as usize)) else {
            return false;
        };
        if cs == 0 || cp == 0 {
            return false;
        }
        cs == cp
            || self
                .type_strict_supers
                .get(sub as usize)
                .is_some_and(|s| s.contains(&cp))
    }

    /// #1643: see [`CallIndirectGuards::runtime_check_reject`] — per expected
    /// type, `Some(reason)` when an initialized funcref-region slot holds a
    /// STRICT subtype of it (an equality compare would false-trap a call the
    /// spec must make). Over-approximates across ALL tables (sound: it only
    /// adds declines, and only in modules that declare supertypes).
    pub fn runtime_check_reject(&self) -> Vec<Option<String>> {
        let class = self.structural_type_class_ids();
        let slot_types: Vec<u32> = self
            .funcref_region_slots()
            .iter()
            .flatten()
            .filter_map(|&f| self.func_type_indices.get(f as usize).copied())
            .collect();
        (0..self.type_signatures.len() as u32)
            .map(|t| {
                slot_types
                    .iter()
                    .find(|&&s| class.get(s as usize) != class.get(t as usize)
                        && self.type_is_subtype(s, t, &class))
                    .map(|&s| {
                        format!(
                            "a table slot holds a function of type {s}, a strict                              declared subtype of expected type {t}: the call must                              reach it (§4.4.8 checks `<:`), but the runtime type                              check compares one class id for equality (#1643)"
                        )
                    })
            })
            .collect()
    }

    /// #1643: the EXPECTED-type class id for a dispatch that type-checks by an
    /// EQUALITY compare (every aarch64 `call_indirect`): the canonical class,
    /// or 0 — which the lowering declines loudly — for a type with a strict
    /// declared subtype in the funcref region (see
    /// [`Self::runtime_check_reject`]). Identical to
    /// [`Self::structural_type_class_ids`] in any module declaring no
    /// supertypes.
    pub fn dispatch_type_class_ids(&self) -> Vec<u32> {
        let reject = self.runtime_check_reject();
        self.structural_type_class_ids()
            .into_iter()
            .enumerate()
            .map(|(t, c)| {
                if reject.get(t).is_some_and(|r| r.is_some()) {
                    0
                } else {
                    c
                }
            })
            .collect()
    }

    /// #851 lane L3: the structural class id of every funcref-region slot, in
    /// the SAME contiguous order as [`Self::funcref_region_slots`] — 0 for a
    /// null slot, for a slot whose function has no known type, and for a table
    /// whose image is not statically verifiable (all of which
    /// `funcref_region_slots` already reports as `None`).
    ///
    /// The aarch64 funcref table stores this id beside each slot's branch
    /// trampoline, so the dispatch's `cmp` against the expected class id is
    /// simultaneously the §4.4.8 TYPE check and the NULL check (id 0 matches
    /// no expected class, which is >= 1).
    pub fn funcref_region_class_ids(&self) -> Vec<u32> {
        let class = self.structural_type_class_ids();
        self.funcref_region_slots()
            .iter()
            .map(|slot| match slot {
                None => 0,
                Some(f) => self
                    .func_type_indices
                    .get(*f as usize)
                    .and_then(|&t| class.get(t as usize).copied())
                    .unwrap_or(0),
            })
            .collect()
    }

    /// #642/#650: compute the `call_indirect` guard inputs — per table, the
    /// compile-time size for the runtime bounds check, the base byte offset
    /// within the contiguous R11 region, and the per-expected-type
    /// closed-world verdict that discharges the type check at compile time.
    /// See [`CallIndirectGuards`] for the layout contract and soundness
    /// argument.
    pub fn call_indirect_guards(&self) -> CallIndirectGuards {
        let n_types = self.type_signatures.len();

        // A segment whose PLACEMENT is not statically attributable
        // (passive/declared segment, non-const offset, or a table index the
        // module does not declare) poisons EVERY table: `table.init` (itself
        // an unsupported op) or a computed offset could land its entries
        // anywhere, so no table's image is verifiable.
        let canon_poison: Option<String> = self.type_canon_error.as_ref().map(|e| {
            format!(
                "the type section could not be canonicalised (iso-recursive type \
                 equivalence, #1643): {e}"
            )
        });
        let global_poison: Option<String> = canon_poison.or_else(|| {
            self.elem_segments
                .iter()
                .any(|seg| {
                    seg.offset.is_none() || seg.table_index as usize >= self.table_sizes.len()
                })
                .then(|| {
                    "element segment is not statically verifiable (passive/declared \
                     segment, non-const offset, out-of-range table, or non-`ref.func` \
                     entry)"
                        .to_string()
                })
        });

        // #676: structural signature classes — see
        // [`Self::structural_type_class_ids`]. These feed the type-id sidecar
        // and the expected-type compare immediate of the runtime type check.
        let type_class_ids = self.structural_type_class_ids();

        let mut tables = Vec::with_capacity(self.table_sizes.len());
        // #676: per table, the slot class ids (None = image not statically
        // known) — concatenated into the sidecar image below.
        let mut per_table_slot_ids: Vec<Option<Vec<u32>>> =
            Vec::with_capacity(self.table_sizes.len());
        // Running word offset of the next table's base within the R11 region;
        // `None` once a table of unknown size is passed (every later base is
        // then not a compile-time constant).
        let mut base_words: Option<u32> = Some(0);
        for (n, &size) in self.table_sizes.iter().enumerate() {
            let base_byte_offset = base_words.and_then(|w| w.checked_mul(4));
            let (type_reject, has_null_slots, slot_class_ids) = self.table_type_reject(
                n as u32,
                size,
                global_poison.as_deref(),
                n_types,
                &type_class_ids,
            );
            // #676: heterogeneous = the image is statically known and its
            // INITIALIZED slots span >= 2 distinct structural classes (null
            // slots — id 0 — don't count; a sparse homogeneous table stays
            // on the #664 verified-plus-null-check path, bytes identical).
            let runtime_type_check = slot_class_ids.as_ref().is_some_and(|ids| {
                let mut distinct: Vec<u32> = ids.iter().copied().filter(|&c| c != 0).collect();
                distinct.sort_unstable();
                distinct.dedup();
                distinct.len() >= 2
            });
            per_table_slot_ids.push(slot_class_ids);
            tables.push(TableGuards {
                table_size: size,
                base_byte_offset,
                type_reject,
                has_null_slots,
                runtime_type_check,
            });
            base_words = match (base_words, size) {
                (Some(w), Some(s)) => w.checked_add(s),
                _ => None,
            };
        }

        // #676: the sidecar exists only when some table actually needs the
        // runtime check AND the whole pointer region's size is compile-time
        // known (`base_words` survived every table) — otherwise the sidecar
        // base is not a constant and heterogeneous dispatches keep declining
        // (their `runtime_type_check` flag is cleared so the lowering sees a
        // plain reject).
        let any_hetero = tables.iter().any(|t| t.runtime_type_check);
        let type_ids_byte_offset = base_words
            .filter(|_| any_hetero)
            .and_then(|w| w.checked_mul(4));
        let type_ids_image = if type_ids_byte_offset.is_some() {
            self.table_sizes
                .iter()
                .zip(&per_table_slot_ids)
                .flat_map(|(&size, ids)| match ids {
                    Some(ids) => ids.clone(),
                    // Image not statically known: zero words (id 0 never
                    // matches an expected class id >= 1 — trap, not branch).
                    None => vec![0u32; size.unwrap_or(0) as usize],
                })
                .collect()
        } else {
            for t in &mut tables {
                t.runtime_type_check = false;
            }
            Vec::new()
        };
        CallIndirectGuards {
            tables,
            type_ids_byte_offset,
            type_ids_image,
            type_class_ids: if type_ids_byte_offset.is_some() {
                type_class_ids
            } else {
                Vec::new()
            },
            runtime_check_reject: if type_ids_byte_offset.is_some() {
                self.runtime_check_reject()
            } else {
                Vec::new()
            },
        }
    }

    /// #275: the STATIC image of the contiguous funcref region — one slot per
    /// table entry across ALL tables in declaration order (the exact layout
    /// [`CallIndirectGuards`]' `base_byte_offset` contract describes), each
    /// `Some(full_function_index)` for a statically-known initialized slot
    /// and `None` for a null (or not statically attributable) slot. The
    /// self-contained image builder resolves each `Some` to the laid-out
    /// function address (Thumb bit set) and links every `None` as a ZERO
    /// word, which the dispatch's #664 null check / #676 id-0 compare traps.
    ///
    /// Mirrors the reconstruction in [`Self::call_indirect_guards`]:
    ///  - stops at the first table with no compile-time size (later tables
    ///    have no constant base offset, so no dispatch can reach them);
    ///  - a table whose segments are not statically verifiable (non-const
    ///    offset, non-`ref.func` entry, out-of-range write) contributes
    ///    all-`None` slots — every dispatch into it declines at the lowering
    ///    anyway, and a rogue read traps on the zero word rather than branch.
    pub fn funcref_region_slots(&self) -> Vec<Option<u32>> {
        let mut region: Vec<Option<u32>> = Vec::new();
        for (n, &size) in self.table_sizes.iter().enumerate() {
            let Some(size) = size else { break };
            let mut slots: Vec<Option<u32>> = vec![None; size as usize];
            let mut verifiable = true;
            for seg in self
                .elem_segments
                .iter()
                .filter(|s| s.table_index == n as u32)
            {
                let (Some(off), Some(funcs)) = (seg.offset, seg.funcs.as_ref()) else {
                    verifiable = false;
                    break;
                };
                for (k, &f) in funcs.iter().enumerate() {
                    match slots.get_mut(off as usize + k) {
                        Some(slot) => *slot = Some(f),
                        None => {
                            // Writes past the declared size: the guards
                            // reject this table; ship all-null slots.
                            verifiable = false;
                            break;
                        }
                    }
                }
                if !verifiable {
                    break;
                }
            }
            if !verifiable {
                slots = vec![None; size as usize];
            }
            region.extend(slots);
        }
        region
    }

    /// #642/#650: the closed-world type verdicts for ONE table — `None` per
    /// expected type when every INITIALIZED slot of table `n` verifiably
    /// holds a function of that exact structural signature; `Some(reason)`
    /// otherwise. The second component is `has_null_slots` (#664): whether
    /// the table image left any slot uninitialized — a `call_indirect`
    /// reaching one must TRAP at runtime (null check on the loaded pointer),
    /// which the lowering emits only when this is set. Reject paths return
    /// `false` (the verdict declines before the flag is consulted). The
    /// third component (#676) is the table's slot class ids — per slot, the
    /// structural signature class of the initializing function (0 for a
    /// null slot) — `Some` exactly when the table image is statically
    /// known; it feeds the type-id sidecar and the heterogeneity verdict.
    fn table_type_reject(
        &self,
        n: u32,
        size: Option<u32>,
        global_poison: Option<&str>,
        n_types: usize,
        type_class_ids: &[u32],
    ) -> (Vec<Option<String>>, bool, Option<Vec<u32>>) {
        let reject_all = |reason: String| (vec![Some(reason); n_types], false, None);

        if let Some(reason) = global_poison {
            return reject_all(reason.to_string());
        }
        let Some(size) = size else {
            return reject_all(format!(
                "table {n} has no compile-time-fixed size (imported table with \
                 growable limits)"
            ));
        };

        // Reconstruct the table image: slot -> initializing function index.
        let mut slots: Vec<Option<u32>> = vec![None; size as usize];
        for seg in self.elem_segments.iter().filter(|s| s.table_index == n) {
            let (Some(off), Some(funcs)) = (seg.offset, seg.funcs.as_ref()) else {
                // Placement is known (global_poison ruled `offset: None` out),
                // so this is an unverifiable CONTENTS case — it poisons only
                // the table it targets.
                return reject_all(format!(
                    "element segment targeting table {n} is not statically \
                     verifiable (non-`ref.func` entry)"
                ));
            };
            for (k, &f) in funcs.iter().enumerate() {
                let Some(slot) = slots.get_mut(off as usize + k) else {
                    return reject_all(format!(
                        "element segment (offset {off}, {} entries) writes past \
                         table {n}'s declared size {size}",
                        funcs.len()
                    ));
                };
                *slot = Some(f);
            }
        }
        // #664: an uninitialized slot is a null funcref — calling it must
        // trap (WASM Core §4.4.8). It no longer poisons the closed world
        // (pre-#664 it rejected EVERY type): the layout contract requires
        // null slots to be linked as ZERO words, so the lowering discharges
        // the trap at RUNTIME with a null check on the loaded pointer. The
        // type check below therefore covers the INITIALIZED slots only —
        // a null slot can never produce a live callee of the wrong type,
        // because the null check traps before the branch.
        let has_null_slots = slots.iter().any(|s| s.is_none());

        let rejects = (0..n_types)
            .map(|t| {
                for f in slots.iter().flatten() {
                    let Some(&fty) = self.func_type_indices.get(*f as usize) else {
                        return Some(format!(
                            "table {n} entry references function {f} with no known type"
                        ));
                    };
                    // #1643: §4.4.8 (WASM 3.0) — the callee's type must be a
                    // SUBTYPE of the expected type (reflexive): canonical
                    // class equality, or a declared supertype chain.
                    if !self.type_is_subtype(fty, t as u32, type_class_ids) {
                        return Some(format!(
                            "table {n} entry (function {f}, type {fty}) is not a \
                             subtype of expected type {t}"
                        ));
                    }
                }
                None
            })
            .collect();
        // #676: per-slot structural class ids (0 = null). `None` as soon as
        // any initializing function's type is unknown — the image is then
        // not statically classifiable and the table can neither verify nor
        // carry the runtime check (the rejects above already name it).
        let slot_class_ids: Option<Vec<u32>> = slots
            .iter()
            .map(|s| match s {
                None => Some(0u32),
                Some(f) => self
                    .func_type_indices
                    .get(*f as usize)
                    .and_then(|&fty| type_class_ids.get(fty as usize).copied()),
            })
            .collect();
        (rejects, has_null_slots, slot_class_ids)
    }
}

/// #1643: canonicalise a type section's contents under the WASM 3.0 (GC
/// proposal) iso-recursive type equivalence — wasmparser's validator, the
/// same canonicalisation wasmtime's type check rests on, never a hand
/// mirror. The section is validated ALONE (a module of just this type
/// section), so the rest of the module's validity cannot move the verdict.
///
/// Returns, per type index, a dense 1-based canonical class id
/// (first-occurrence order: equivalent types — e.g. structurally identical
/// rec groups — share one) and the dense ids of its strict declared
/// supertypes, nearest first. `Err` = the section does not validate; the
/// caller then declines every `call_indirect` (no type check is sound).
pub fn canonicalize_types(
    section: &[u8],
) -> std::result::Result<(Vec<u32>, Vec<Vec<u32>>), String> {
    let mut module = Vec::with_capacity(section.len() + 16);
    module.extend_from_slice(b"\0asm\x01\0\0\0");
    module.push(1); // type section id
    let mut len = u32::try_from(section.len()).map_err(|_| "type section too large".to_string())?;
    loop {
        let byte = (len & 0x7f) as u8;
        len >>= 7;
        if len == 0 {
            module.push(byte);
            break;
        }
        module.push(byte | 0x80);
    }
    module.extend_from_slice(section);
    let types = wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&module)
        .map_err(|e| e.to_string())?;
    let types = types.as_ref();
    let n = types.core_type_count_in_module();
    let mut dense: HashMap<wasmparser::types::CoreTypeId, u32> = HashMap::new();
    let mut intern = |id| {
        let next = dense.len() as u32 + 1;
        *dense.entry(id).or_insert(next)
    };
    let ids_raw: Vec<_> = (0..n).map(|i| types.core_type_at_in_module(i)).collect();
    let ids: Vec<u32> = ids_raw.iter().map(|&id| intern(id)).collect();
    let supers = ids_raw
        .iter()
        .map(|&id| {
            let mut chain = Vec::new();
            let mut cur = types.supertype_of(id);
            while let Some(s) = cur {
                chain.push(intern(s));
                cur = types.supertype_of(s);
            }
            chain
        })
        .collect();
    Ok((ids, supers))
}

/// Decode a WASM binary and extract functions, memory, and data segments
/// RQ-91-COMPEXPORTS (#1191): refuse a WebAssembly COMPONENT (binary
/// layer one) loudly. synth lowers core modules only, and both decode functions walk
/// the input with `Parser::parse_all`, which descends into every nested core
/// module of a component and concatenates them into ONE function/import/
/// export index space. The result was accepted with exit 0 on every backend
/// and mode: an object exporting a component's INTERNAL interfaces, omitting
/// the ones it declares, leaving internal wiring as undefined symbols, and —
/// once two modules' indices collide — binding an export name to the WRONG
/// function body (measured: `g` returns 2 where wasmtime's component runtime
/// returns 101). Canonical-ABI options (string encoding, realloc,
/// post-return) are never honoured either, so no component is refused
/// selectively: the supported route is to fuse it into a core module first.
pub fn refuse_component_encoding(wasm_bytes: &[u8]) -> Result<()> {
    if Parser::is_component(wasm_bytes) {
        anyhow::bail!(
            "input is a WebAssembly COMPONENT (component-model binary, layer 1), \
             not a core module: synth lowers core modules only. Decoding a \
             component as one module merges its nested core modules' index \
             spaces — the object would export the component's internal \
             interfaces instead of the ones it declares, leave internal wiring \
             as undefined symbols, and can bind an export to the wrong function \
             body; refusing (#1191). Fuse the component into a single core \
             module first (`meld fuse <component.wasm> -o fused.wasm`) and \
             compile that."
        );
    }
    Ok(())
}

/// #1207: the feature set a module is VALIDATED under before it is decoded.
///
/// An allow-list, not `WasmFeatures::all()` minus exceptions: `all()` grows
/// with every wasmparser release, and a proposal that relaxes a typing rule
/// makes a module the standard calls invalid validate. Measured on the pinned
/// spec suite with the decode parser's set (`all()` minus two): 8 of its
/// 2700 `assert_invalid` modules VALIDATE (six `br_on_cast`/`br_on_cast_fail`
/// type mismatches the custom-descriptors proposal relaxes, two
/// "non-empty tag result type" the stack-switching proposal permits). Under
/// this set none does, and none of the suite's 2211 top-level modules is
/// rejected.
///
/// `WASM3` is the WebAssembly 3.0 standard. `CUSTOM_PAGE_SIZES` is the one
/// post-3.0 proposal synth accepts on purpose (#1315/#1441: `(pagesize 1)`
/// and `(pagesize 65536)`). A module that is valid here can still be DECLINED
/// later by name (memory64, GC, exceptions, atomics...): validity is about
/// the input having a meaning, not about synth lowering it.
pub fn validation_features() -> wasmparser::WasmFeatures {
    wasmparser::WasmFeatures::WASM3 | wasmparser::WasmFeatures::CUSTOM_PAGE_SIZES
}

/// The phrase every #1207 refusal starts with (tests and oracles match it).
pub const INVALID_MODULE_NEEDLE: &str = "invalid WebAssembly module";

/// #1207: refuse a core module that does not VALIDATE.
///
/// Before this, nothing validated the input: the decoder read operators and
/// the selectors lowered them against a simulated stack that was never
/// checked for height or type. A module the specification rejects (the
/// issue's `loop (result i32)` whose only value a `br_if` pops) compiled with
/// exit 0 on ARM and RV32, and so did 12 of 13 fixtures on AArch64. An
/// invalid module has no semantics, so no object can be right for it.
///
/// The check is `wasmparser`'s validator (never a hand-written one) under
/// [`validation_features`]. It runs inside both decode entry points, so every
/// route to a `DecodedModule` or a `FunctionOps` list passes it — the CLI's
/// whole-module, single-function and `.wast` paths, and a library caller of
/// `Backend::compile_module`, whose only source of a `DecodedModule` is
/// [`decode_wasm_module`].
pub fn validate_core_module(wasm_bytes: &[u8]) -> Result<()> {
    wasmparser::Validator::new_with_features(validation_features())
        .validate_all(wasm_bytes)
        .map(|_| ())
        .map_err(|e| {
            anyhow::anyhow!(
                "{INVALID_MODULE_NEEDLE}: {e}. The module does not pass \
                 WebAssembly validation, so it has no defined behaviour and \
                 nothing is compiled; refusing (#1207)"
            )
        })
}

pub fn decode_wasm_module(wasm_bytes: &[u8]) -> Result<DecodedModule> {
    refuse_component_encoding(wasm_bytes)?;
    validate_core_module(wasm_bytes)?;
    let mut functions = Vec::new();
    let mut memories = Vec::new();
    let mut imported_memories: Vec<WasmMemory> = Vec::new();
    let mut data_segments = Vec::new();
    // VCR-MEM-002 phase 1 (#406): (memory_index, offset, bytes) for active
    // const-offset data segments on memory > 0, and the first decode-level
    // reason multi-memory lowering must be declined (if any).
    let mut extra_memory_data_segments: Vec<(u32, u32, Vec<u8>)> = Vec::new();
    let mut multi_memory_decline: Option<String> = None;
    // #851: memory-0 active segment with a non-const offset (legacy-dropped).
    let mut default_memory_nonconst_data: Option<String> = None;
    let mut globals: Vec<WasmGlobal> = Vec::new();
    let mut imports = Vec::new();
    let mut func_index = 0u32;
    let mut num_imported_funcs = 0u32;
    let mut export_names: HashMap<u32, String> = HashMap::new();
    // #1746: EVERY export name of each function index, declaration order.
    let mut export_names_all: HashMap<u32, Vec<String>> = HashMap::new();
    // #195: per-type AAPCS arg count (indexed by type index) and per-function
    // arg count (indexed by full function index: imports first, then locals).
    let mut type_arg_counts: Vec<u32> = Vec::new();
    let mut func_arg_counts: Vec<u32> = Vec::new();
    let mut type_ret_i64: Vec<bool> = Vec::new();
    let mut func_ret_i64: Vec<bool> = Vec::new();
    // GI-FPU-002 phase 2 (#719/#369): per-type / per-function f32/f64 return
    // flags, so the direct selector's epilogue can loudly decline an f32/f64
    // result that reaches it in a core register (never a silent R0 return).
    let mut type_ret_f32: Vec<bool> = Vec::new();
    let mut func_ret_f32: Vec<bool> = Vec::new();
    let mut type_ret_f64: Vec<bool> = Vec::new();
    let mut func_ret_f64: Vec<bool> = Vec::new();
    // #359: declared param widths per type / per function (full index).
    let mut type_params_i64: Vec<Vec<bool>> = Vec::new();
    let mut func_params_i64: Vec<Vec<bool>> = Vec::new();
    // GI-FPU-002 (#619/#369): per-type / per-function declared f32-param mask,
    // so the direct selector can home hard-float (AAPCS-VFP) f32 args in S0..S15
    // instead of the core-register (R0..R3) integer path. Independent of
    // `params_i64` (which lumps f64 with i64): an f32 param is neither.
    let mut type_params_f32: Vec<Vec<bool>> = Vec::new();
    let mut func_params_f32: Vec<Vec<bool>> = Vec::new();
    // GI-FPU-002 phase 2 (#369): per-type / per-function f64-param mask —
    // hard-float targets decline f64 params loudly (D-register homing is a
    // later increment; the legacy i64-pair treatment reads wrong registers).
    let mut type_params_f64: Vec<Vec<bool>> = Vec::new();
    let mut func_params_f64: Vec<Vec<bool>> = Vec::new();
    // #509: (param_count, result_count) per type index, for FuncType blocktypes.
    let mut type_block_arity: Vec<(u8, u8)> = Vec::new();
    let mut elem_func_indices: Vec<u32> = Vec::new();
    // #642/#650: call_indirect guard inputs — per-table fixed sizes (imports
    // first, then the table section, in declaration order), per-segment
    // static shapes, per-function type index, per-type canonical signature.
    let mut table_sizes: Vec<Option<u32>> = Vec::new();
    let mut elem_segments: Vec<ElemSegmentInfo> = Vec::new();
    let mut func_type_indices: Vec<u32> = Vec::new();
    let mut type_signatures: Vec<String> = Vec::new();
    // #1643: canonical (iso-recursive) type identity — see `canonicalize_types`.
    let mut type_strict_supers: Vec<Vec<u32>> = Vec::new();
    let mut type_canon_error: Option<String> = None;
    let mut type_canon: Option<(Vec<u32>, Vec<Vec<u32>>)> = None;
    // #394 Tier-1.x: function index → developer-facing name from the wasm
    // `name` custom section (function-names subsection). Applied to
    // `FunctionOps.debug_name` after the parse loop — the custom section
    // conventionally trails the code section, so the entries are not yet
    // available when each `CodeSectionEntry` is decoded.
    let mut name_section_names: HashMap<u32, String> = HashMap::new();
    // VCR-PERF-002 Phase 1 (#494): facts from loom's `wsc.facts` custom
    // section. `None` until (and unless) the first such section is seen —
    // duplicates are ignored (one prover, one section; encoding doc rule).
    let mut wsc_facts: Option<Vec<crate::wsc_facts::WscFact>> = None;
    // GI-FPU-001 (#369): f32/f64-typed globals in the FULL global index space
    // (imports first, then defined). `global.get`/`global.set` decode fine
    // (they are type-agnostic ops), but there is no float lowering: the
    // f32.const/f64.const initializer is silently dropped (`init_i32: None`
    // → slot zeroed), so a read returns 0.0 instead of the init — a silent
    // wrong value. Functions touching a float global loud-skip instead.
    let mut num_imported_globals = 0u32;
    let mut imported_global_slot_bytes: Vec<u32> = Vec::new();
    let mut float_globals: std::collections::HashSet<u32> = std::collections::HashSet::new();
    // #680: v128-typed globals (same index space) — a SIMD access has no
    // lowering on any target, so touching one must loud-skip the function.
    let mut v128_globals: std::collections::HashSet<u32> = std::collections::HashSet::new();
    // #680: per-type "params/results contain v128" and its per-defined-function
    // projection — a v128 param/result is expressible with ZERO SIMD-proposal
    // operators in the body (`local.get 0` passthrough), so the operator-level
    // catch alone would miss it.
    let mut type_has_v128: Vec<bool> = Vec::new();
    let mut func_sig_has_v128: Vec<bool> = Vec::new();
    // RQ-59-STARTFN (#1046): the `(start ...)` function index — previously
    // there was no StartSection arm and the section was silently discarded.
    let mut start_function: Option<u32> = None;

    for payload in decode_parser().parse_all(wasm_bytes) {
        let payload = payload.context("Failed to parse WASM payload")?;

        match payload {
            Payload::TypeSection(reader) => {
                // #1643: canonicalise the whole section first (iso-recursive
                // equivalence needs every rec group at once).
                match canonicalize_types(
                    wasm_bytes
                        .get(reader.range().start as usize..reader.range().end as usize)
                        .unwrap_or_default(),
                ) {
                    Ok(c) => type_canon = Some(c),
                    Err(e) => type_canon_error = Some(e),
                }
                // Record the parameter count of each function type so calls can
                // marshal the right number of arguments (issue #195).
                for rec_group in reader {
                    let rec_group = rec_group.context("Failed to parse type")?;
                    for sub_ty in rec_group.types() {
                        // #509: blocktype arity per type index (saturated u8 —
                        // >255 params/results is far beyond anything the
                        // selector supports anyway, and the selector declines
                        // rather than trusting a saturated count).
                        type_block_arity.push(match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(f) => (
                                u8::try_from(f.params().len()).unwrap_or(u8::MAX),
                                u8::try_from(f.results().len()).unwrap_or(u8::MAX),
                            ),
                            _ => (u8::MAX, u8::MAX),
                        });
                        let (count, ret_i64, params_i64) = match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(func_ty) => (
                                func_ty.params().len() as u32,
                                func_ty
                                    .results()
                                    .first()
                                    .is_some_and(|t| *t == wasmparser::ValType::I64),
                                // #359: i64/f64 params occupy 8 bytes / a register
                                // pair under AAPCS. f32/f64 are not in scope for the
                                // stack-arg path (refused), but mark both 64-bit
                                // float and i64 so the guard catches them.
                                func_ty
                                    .params()
                                    .iter()
                                    .map(|t| {
                                        matches!(
                                            t,
                                            wasmparser::ValType::I64 | wasmparser::ValType::F64
                                        )
                                    })
                                    .collect::<Vec<bool>>(),
                            ),
                            _ => (0, false, Vec::new()),
                        };
                        // GI-FPU-002: declared f32-param mask for this type.
                        let params_f32 = match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(func_ty) => func_ty
                                .params()
                                .iter()
                                .map(|t| matches!(t, wasmparser::ValType::F32))
                                .collect::<Vec<bool>>(),
                            _ => Vec::new(),
                        };
                        // GI-FPU-002 phase 2: declared f64-param mask.
                        let params_f64 = match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(func_ty) => func_ty
                                .params()
                                .iter()
                                .map(|t| matches!(t, wasmparser::ValType::F64))
                                .collect::<Vec<bool>>(),
                            _ => Vec::new(),
                        };
                        // GI-FPU-002 phase 2: f32/f64 return flags for this type.
                        let (ret_f32, ret_f64) = match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(func_ty) => (
                                func_ty
                                    .results()
                                    .first()
                                    .is_some_and(|t| *t == wasmparser::ValType::F32),
                                func_ty
                                    .results()
                                    .first()
                                    .is_some_and(|t| *t == wasmparser::ValType::F64),
                            ),
                            _ => (false, false),
                        };
                        type_arg_counts.push(count);
                        type_ret_i64.push(ret_i64);
                        type_ret_f32.push(ret_f32);
                        type_ret_f64.push(ret_f64);
                        type_params_i64.push(params_i64);
                        type_params_f32.push(params_f32);
                        type_params_f64.push(params_f64);
                        // #680: v128 anywhere in the signature.
                        type_has_v128.push(match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(f) => f
                                .params()
                                .iter()
                                .chain(f.results())
                                .any(|t| *t == wasmparser::ValType::V128),
                            _ => false,
                        });
                        // #642: canonical structural signature for the
                        // closed-world call_indirect type check (compares
                        // SIGNATURES so duplicate types stay interchangeable).
                        //
                        // #1643: when the type section canonicalises, the
                        // signature IS the canonical class (WASM 3.0 type
                        // equality is iso-recursive, not structural: a
                        // `(func)` in a different rec group, or a `sub`
                        // non-final one, is a DIFFERENT type).
                        let k = type_signatures.len();
                        type_signatures.push(match (&type_canon, &sub_ty.composite_type.inner) {
                            (Some((ids, _)), _) if k < ids.len() => format!("canon:{}", ids[k]),
                            (_, wasmparser::CompositeInnerType::Func(f)) => {
                                format!("{:?}->{:?}", f.params(), f.results())
                            }
                            (_, other) => format!("non-func:{other:?}"),
                        });
                        type_strict_supers.push(
                            type_canon
                                .as_ref()
                                .and_then(|(_, s)| s.get(k).cloned())
                                .unwrap_or_default(),
                        );
                    }
                }
                // #1643: the canonical table must cover EXACTLY the types the
                // reader yielded — otherwise some signature fell back to the
                // structural string, which is not sound for GC types.
                if let Some((ids, _)) = &type_canon
                    && ids.len() != type_signatures.len()
                {
                    type_canon_error = Some(format!(
                        "canonicalised {} types but the section holds {}",
                        ids.len(),
                        type_signatures.len()
                    ));
                }
            }
            Payload::ImportSection(reader) => {
                // wasmparser 0.221+ groups imports (the "compact imports"
                // proposal): the section reader yields `Imports` groups, each of
                // which may expand to several `Import`s. `into_imports()`
                // flattens groups back to individual `Import`s (preserving the
                // module/name/ty fields), keeping the per-import loop intact.
                for import in reader.into_imports() {
                    let import = import.context("Failed to parse import")?;
                    let (kind, idx) = match import.ty {
                        wasmparser::TypeRef::Func(type_idx) => {
                            let idx = num_imported_funcs;
                            num_imported_funcs += 1;
                            // Record the imported function's arg count at its
                            // full function index (imports come first).
                            func_type_indices.push(type_idx); // #642
                            func_arg_counts
                                .push(type_arg_counts.get(type_idx as usize).copied().unwrap_or(0));
                            func_ret_i64.push(
                                type_ret_i64
                                    .get(type_idx as usize)
                                    .copied()
                                    .unwrap_or(false),
                            );
                            func_ret_f32.push(
                                type_ret_f32
                                    .get(type_idx as usize)
                                    .copied()
                                    .unwrap_or(false),
                            );
                            func_ret_f64.push(
                                type_ret_f64
                                    .get(type_idx as usize)
                                    .copied()
                                    .unwrap_or(false),
                            );
                            func_params_i64.push(
                                type_params_i64
                                    .get(type_idx as usize)
                                    .cloned()
                                    .unwrap_or_default(),
                            );
                            func_params_f32.push(
                                type_params_f32
                                    .get(type_idx as usize)
                                    .cloned()
                                    .unwrap_or_default(),
                            );
                            func_params_f64.push(
                                type_params_f64
                                    .get(type_idx as usize)
                                    .cloned()
                                    .unwrap_or_default(),
                            );
                            (ImportKind::Function(type_idx), idx)
                        }
                        wasmparser::TypeRef::Memory(mem) => {
                            // RQ-89-MEM64 (#1209): record the imported memory's
                            // declared type so `refuse_memory64_module` sees an
                            // imported `(memory i64 ...)` (it used to be
                            // discarded here, and the refusal never fired).
                            imported_memories.push(WasmMemory {
                                index: imported_memories.len() as u32,
                                initial_pages: mem.initial as u32,
                                max_pages: mem.maximum.map(|m| m as u32),
                                shared: mem.shared,
                                memory64: mem.memory64,
                                page_size_log2: mem.page_size_log2,
                            });
                            (ImportKind::Memory, 0)
                        }
                        wasmparser::TypeRef::Table(t) => {
                            // #642: an imported table only yields a SOUND
                            // compile-time bound when its limits pin the size
                            // exactly (max == initial) — a growable import
                            // could be larger at runtime, and a bounds guard
                            // against `initial` would trap spec-valid calls.
                            // #650: imported tables take the leading table
                            // indices, in declaration order.
                            table_sizes.push(match (u32::try_from(t.initial), t.maximum) {
                                (Ok(init), Some(max)) if u64::from(init) == max => Some(init),
                                _ => None,
                            });
                            (ImportKind::Table, 0)
                        }
                        wasmparser::TypeRef::Global(g) => {
                            // GI-FPU-001 (#369): imported globals come first in
                            // the global index space — record float-typed ones
                            // so accesses loud-skip their function.
                            if matches!(
                                g.content_type,
                                wasmparser::ValType::F32 | wasmparser::ValType::F64
                            ) {
                                float_globals.insert(num_imported_globals);
                            }
                            // #680: v128-typed imported globals — same lane.
                            if g.content_type == wasmparser::ValType::V128 {
                                v128_globals.insert(num_imported_globals);
                            }
                            imported_global_slot_bytes.push(match g.content_type {
                                wasmparser::ValType::I64 | wasmparser::ValType::F64 => 8,
                                wasmparser::ValType::V128 => 16,
                                _ => 4,
                            });
                            num_imported_globals += 1;
                            (ImportKind::Global, 0)
                        }
                        _ => continue,
                    };
                    imports.push(ImportEntry {
                        module: import.module.to_string(),
                        name: import.name.to_string(),
                        kind,
                        index: idx,
                    });
                }
            }
            Payload::FunctionSection(reader) => {
                // Each entry gives the type index of a locally-defined function,
                // in order. Their full function indices follow the imports, so
                // appending to `func_arg_counts` keeps it indexed by full index
                // (issue #195).
                for ty in reader {
                    let type_idx = ty.context("Failed to parse function type index")?;
                    func_type_indices.push(type_idx); // #642
                    func_arg_counts
                        .push(type_arg_counts.get(type_idx as usize).copied().unwrap_or(0));
                    func_ret_i64.push(
                        type_ret_i64
                            .get(type_idx as usize)
                            .copied()
                            .unwrap_or(false),
                    );
                    func_ret_f32.push(
                        type_ret_f32
                            .get(type_idx as usize)
                            .copied()
                            .unwrap_or(false),
                    );
                    func_ret_f64.push(
                        type_ret_f64
                            .get(type_idx as usize)
                            .copied()
                            .unwrap_or(false),
                    );
                    func_params_i64.push(
                        type_params_i64
                            .get(type_idx as usize)
                            .cloned()
                            .unwrap_or_default(),
                    );
                    func_params_f32.push(
                        type_params_f32
                            .get(type_idx as usize)
                            .cloned()
                            .unwrap_or_default(),
                    );
                    func_params_f64.push(
                        type_params_f64
                            .get(type_idx as usize)
                            .cloned()
                            .unwrap_or_default(),
                    );
                    // #680: defined-function order matches code-entry order.
                    func_sig_has_v128.push(
                        type_has_v128
                            .get(type_idx as usize)
                            .copied()
                            .unwrap_or(false),
                    );
                }
            }
            Payload::TableSection(reader) => {
                // #642: a DEFINED table's compile-time size is exact — its
                // initial size is its permanent size, because nothing synth
                // compiles can resize it (`table.grow` is an unsupported op
                // whose function loud-skips at decode). #650: EVERY table is
                // recorded — the contiguous R11 region places table N at
                // byte offset `sum(size(0..N)) * 4`.
                for table in reader {
                    let table = table.context("Failed to parse table")?;
                    // A start value fills every slot; nothing here places it,
                    // so the slots would stay null.
                    if let wasmparser::TableInit::Expr(init) = &table.init
                        && !matches!(
                            init.get_operators_reader().read(),
                            Ok(wasmparser::Operator::RefNull { .. })
                        )
                    {
                        return Err(UnplaceableTable(format!(
                            "table {} has a start value for all its entries, which synth does \
                             not support. The module is refused. Fill the table with an element \
                             segment instead.",
                            table_sizes.len()
                        ))
                        .into());
                    }
                    table_sizes.push(u32::try_from(table.ty.initial).ok());
                }
            }
            Payload::MemorySection(reader) => {
                for (idx, memory) in reader.into_iter().enumerate() {
                    let mem = memory.context("Failed to parse memory")?;
                    memories.push(WasmMemory {
                        index: idx as u32,
                        initial_pages: mem.initial as u32,
                        max_pages: mem.maximum.map(|m| m as u32),
                        shared: mem.shared,
                        memory64: mem.memory64,
                        page_size_log2: mem.page_size_log2,
                    });
                }
            }
            Payload::GlobalSection(reader) => {
                // #237/#649: capture each defined global's constant initializer
                // + mutability: the value of the whole integer const expr (#649:
                // capturing only i32 silently ZEROED every nonzero i64 init).
                // f32/f64 inits stay `None` on purpose —
                // float global access is the GI-FPU-001 (#369) loud-skip lane —
                // as does an expr that reads an imported global.
                for (idx, global) in reader.into_iter().enumerate() {
                    let global = global.context("Failed to parse global")?;
                    let init = eval_const_expr(global.init_expr.get_operators_reader(), |i| {
                        defined_global_init(&globals, num_imported_globals, i)
                    });
                    // #643: record the slot width from the DECLARED value type.
                    // i64/f64 globals occupy 8 bytes (a register pair on the
                    // 32-bit targets), v128 sixteen; laying every global out at
                    // `index * 4` silently dropped the high word of every i64.
                    let slot_bytes = match global.ty.content_type {
                        wasmparser::ValType::I64 | wasmparser::ValType::F64 => 8,
                        wasmparser::ValType::V128 => 16,
                        _ => 4,
                    };
                    // GI-FPU-001 (#369): a float-typed global's initializer is
                    // NOT captured (`init_i32` only decodes `i32.const`), so
                    // its slot would be silently zeroed — record it so any
                    // function accessing it loud-skips instead of reading a
                    // silently-wrong 0.0.
                    if matches!(
                        global.ty.content_type,
                        wasmparser::ValType::F32 | wasmparser::ValType::F64
                    ) {
                        float_globals.insert(num_imported_globals + idx as u32);
                    }
                    // #680: a v128-typed global's `v128.const` initializer is
                    // not captured either (slot zeroed) and an access moves 4
                    // of the 16 bytes — record it so accesses loud-skip.
                    if global.ty.content_type == wasmparser::ValType::V128 {
                        v128_globals.insert(num_imported_globals + idx as u32);
                    }
                    globals.push(WasmGlobal {
                        index: idx as u32,
                        init,
                        mutable: global.ty.mutable,
                        slot_bytes,
                        // RQ-59-GLOBALINIT (#1052): see the field doc — lets
                        // the relocatable guard distinguish a float/v128
                        // `None` (loud-skip lane) from an integer `None`
                        // (non-const init expr, silently-dropped value).
                        float_or_v128: matches!(
                            global.ty.content_type,
                            wasmparser::ValType::F32
                                | wasmparser::ValType::F64
                                | wasmparser::ValType::V128
                        ),
                    });
                }
            }
            Payload::DataSection(reader) => {
                for data in reader {
                    let data = data.context("Failed to parse data segment")?;
                    if let wasmparser::DataKind::Active {
                        memory_index,
                        offset_expr,
                    } = data.kind
                    {
                        // The value of the WHOLE expression; `None` only when it
                        // reads an imported global.
                        let const_off = eval_i32_offset(offset_expr.get_operators_reader(), |i| {
                            defined_global_init(&globals, num_imported_globals, i)
                        });
                        if memory_index == 0 {
                            // A segment without a known offset is not in
                            // `data_segments`. #851 records that, so that every
                            // output path can refuse instead of shipping the
                            // region uninitialized.
                            if let Some(off) = const_off {
                                data_segments.push((off, data.data.to_vec()));
                            } else {
                                default_memory_nonconst_data.get_or_insert(
                                    "active data segment on memory 0 has a \
                                     non-constant offset expression — it cannot \
                                     be placed at compile time and is NOT in \
                                     data_segments (#851)"
                                        .to_string(),
                                );
                            }
                        } else if let Some(off) = const_off {
                            // VCR-MEM-002 phase 1 (#406): capture non-default-
                            // memory segments — previously they were silently
                            // DROPPED (memory k's init data never shipped).
                            extra_memory_data_segments.push((
                                memory_index,
                                off,
                                data.data.to_vec(),
                            ));
                        } else {
                            // A non-const offset on a non-default memory cannot
                            // be placed at compile time — record it so the
                            // multi-memory compile path declines LOUDLY instead
                            // of shipping memory k uninitialized.
                            multi_memory_decline.get_or_insert(format!(
                                "active data segment on memory {memory_index} has a \
                                 non-constant offset expression — cannot be placed \
                                 at compile time (multi-memory phase 1, #406)"
                            ));
                        }
                    }
                }
            }
            Payload::ElementSection(reader) => {
                // #275: collect every function index that initializes a table.
                // These are the `call_indirect` targets the direct-call closure
                // cannot see; `reachable_from_exports` unions them in when a
                // reachable function does a `call_indirect`. Both element forms
                // are handled: a flat function-index list, and the const-expr
                // form whose `ref.func` entries name the functions.
                for (segment, elem) in reader.into_iter().enumerate() {
                    let elem = elem.context("Failed to parse element segment")?;
                    // #642/#650: the segment's static placement — a const i32
                    // offset of an ACTIVE segment into its target table (any
                    // table index: the R11 region is contiguous, #650);
                    // anything else is unverifiable and poisons the
                    // closed-world type check. #1211: the offset expression
                    // may be more than a bare `i32.const` — see
                    // `eval_const_expr`.
                    let (seg_table, seg_offset): (u32, Option<u32>) = match &elem.kind {
                        wasmparser::ElementKind::Active {
                            table_index,
                            offset_expr,
                        } => {
                            let table = table_index.unwrap_or(0);
                            let value = eval_const_expr(offset_expr.get_operators_reader(), |i| {
                                defined_global_init(&globals, num_imported_globals, i)
                            });
                            // An i64 offset belongs to a 64-bit table: its limit
                            // is checked here, its placement stays unverifiable.
                            let (off, at) = match value {
                                Some(GlobalInit::I32(v)) => (Some(v as u32), Some(v as u32 as u64)),
                                Some(GlobalInit::I64(v)) => (None, Some(v as u64)),
                                None => (None, None),
                            };
                            let entries = match &elem.items {
                                wasmparser::ElementItems::Functions(f) => f.count(),
                                wasmparser::ElementItems::Expressions(_, e) => e.count(),
                            };
                            let size = table_sizes.get(table as usize).copied().flatten();
                            if let (Some(at), Some(size)) = (at, size)
                                && at.saturating_add(u64::from(entries)) > u64::from(size)
                            {
                                return Err(UnplaceableTable(format!(
                                    "element segment {segment} writes {entries} entries at index \
                                     {at} of table {table}, which has {size}: wasm traps when \
                                     this module is instantiated. The module is refused."
                                ))
                                .into());
                            }
                            (table, off)
                        }
                        _ => (0, None),
                    };
                    let mut seg_funcs: Option<Vec<u32>> = Some(Vec::new());
                    match elem.items {
                        wasmparser::ElementItems::Functions(funcs) => {
                            for f in funcs {
                                let f = f.context("Failed to parse element func index")?;
                                elem_func_indices.push(f);
                                if let Some(v) = seg_funcs.as_mut() {
                                    v.push(f);
                                }
                            }
                        }
                        wasmparser::ElementItems::Expressions(_, exprs) => {
                            for expr in exprs {
                                let expr = expr.context("Failed to parse element expr")?;
                                // #642: an entry is verifiable only when it is
                                // a single plain `ref.func` (reader yields the
                                // op + the implicit `end`). `ref.null` or any
                                // computed entry poisons the segment.
                                let mut entry_func: Option<u32> = None;
                                let mut plain = true;
                                for (k, op) in expr.get_operators_reader().into_iter().enumerate() {
                                    match (k, op.context("Failed to parse element op")?) {
                                        (0, wasmparser::Operator::RefFunc { function_index }) => {
                                            elem_func_indices.push(function_index);
                                            entry_func = Some(function_index);
                                        }
                                        (_, wasmparser::Operator::End) => {}
                                        (_, wasmparser::Operator::RefFunc { function_index }) => {
                                            // Keep the pre-#642 reachability
                                            // behaviour: every ref.func seen
                                            // anywhere is a possible target.
                                            elem_func_indices.push(function_index);
                                            plain = false;
                                        }
                                        _ => plain = false,
                                    }
                                }
                                match (plain, entry_func, seg_funcs.as_mut()) {
                                    (true, Some(f), Some(v)) => v.push(f),
                                    _ => seg_funcs = None,
                                }
                            }
                        }
                    }
                    elem_segments.push(ElemSegmentInfo {
                        table_index: seg_table,
                        offset: seg_offset,
                        funcs: seg_funcs,
                    });
                }
            }
            Payload::ExportSection(exports) => {
                for export in exports {
                    let export = export.context("Failed to parse export")?;
                    if export.kind == ExternalKind::Func {
                        export_names.insert(export.index, export.name.to_string());
                        export_names_all
                            .entry(export.index)
                            .or_default()
                            .push(export.name.to_string());
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                let (
                    ops,
                    op_offsets,
                    op_raw_index,
                    block_arity,
                    mut unsupported,
                    declared_i64_locals,
                    declared_float_locals,
                ) = decode_function_body(&body, &type_block_arity, &float_globals, &v128_globals)?;
                // #680: a v128 param/result reaches the body only through
                // type-agnostic ops (a `local.get 0` passthrough compiles to
                // a 4-byte `mov`), so flag the SIGNATURE even when the body
                // contains no SIMD-proposal operator.
                if unsupported.is_none()
                    && func_sig_has_v128
                        .get(func_index as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    unsupported = Some(
                        "signature has a v128 param/result — no SIMD lowering \
                         for this target (#680)"
                            .to_string(),
                    );
                }
                let actual_index = num_imported_funcs + func_index;
                let export_name = export_names.get(&actual_index).cloned();
                let export_aliases =
                    export_aliases_of(&export_names_all, actual_index, export_name.as_deref());

                functions.push(FunctionOps {
                    index: actual_index,
                    export_name,
                    export_aliases,
                    debug_name: None, // filled from the `name` section after the loop
                    ops,
                    op_offsets,
                    op_raw_index,
                    unsupported,
                    block_arity,
                    declared_i64_locals,
                    declared_float_locals,
                });
                func_index += 1;
            }
            // RQ-59-STARTFN (#1046): record the `(start ...)` function. This
            // arm previously did not exist — the section fell through the
            // `_ => {}` catch-all and every backend compiled the module as if
            // its instantiation-time initialization did not exist (exit 0, no
            // warning, the start function absent from the object). The compile
            // paths refuse loudly on `Some` until a backend invokes it.
            Payload::StartSection { func, range: _ } => {
                start_function = Some(func);
            }
            Payload::CustomSection(c) => {
                // #394 Tier-1.x: the wasm `name` custom section.
                if let wasmparser::KnownCustom::Name(reader) = c.as_known() {
                    parse_name_section_func_names(reader, &mut name_section_names);
                }
                // VCR-PERF-002 Phase 1 (#494): loom's `wsc.facts` section.
                // `parse_wsc_facts` is TOTAL (fail-safe skew, loom#231 Q4):
                // any malformed payload decodes to the empty fact list WITH a
                // stderr diagnostic, never an error — facts are optional
                // accelerators and must not be able to change a compilation
                // outcome. First section wins.
                if c.name() == crate::wsc_facts::WSC_FACTS_SECTION_NAME && wsc_facts.is_none() {
                    let parsed = crate::wsc_facts::parse_wsc_facts(c.data());
                    if let Some(reason) = &parsed.section_ignored {
                        eprintln!(
                            "warning: ignoring unparseable `wsc.facts` custom section \
                             ({reason}) — facts are optional accelerators, compilation \
                             is unaffected (#494 fail-safe skew rule)"
                        );
                    } else if parsed.records_skipped > 0 {
                        eprintln!(
                            "warning: skipped {} unknown/undecodable `wsc.facts` \
                             record(s) (likely a newer loom emitter); {} known fact(s) \
                             kept, compilation is unaffected (#494 fail-safe skew rule)",
                            parsed.records_skipped,
                            parsed.facts.len()
                        );
                    }
                    wsc_facts = Some(parsed.facts);
                }
            }
            _ => {}
        }
    }

    apply_name_section(&mut functions, &name_section_names);

    // #1450: a function with more than one result that is an ENTRY POINT —
    // exported, or address-taken through an element segment — is flagged for
    // the loud-skip every compile path already honours. Done after the loop
    // so it never depends on the element or export section's position. A
    // multi-result function that is neither stays unflagged: an in-module
    // call to it is refused at the call site, and uncalled it is not emitted.
    for f in &mut functions {
        if f.unsupported.is_some() {
            continue;
        }
        let results = func_type_indices
            .get(f.index as usize)
            .and_then(|&ti| type_block_arity.get(ti as usize))
            .map_or(0, |&(_p, r)| u32::from(r));
        let how = if f.export_name.is_some() {
            "exported"
        } else if elem_func_indices.contains(&f.index) {
            "in a table (address-taken)"
        } else {
            continue;
        };
        f.unsupported = crate::wasm_op::multi_result_function_decline(results, how);
    }

    Ok(DecodedModule {
        functions,
        memories,
        data_segments,
        extra_memory_data_segments,
        multi_memory_decline,
        default_memory_nonconst_data,
        default_memory_data_offset_unverified: None,
        imported_memories,
        imports,
        num_imported_funcs,
        func_arg_counts,
        type_arg_counts,
        func_ret_i64,
        type_ret_i64,
        func_params_i64,
        func_params_f32,
        func_params_f64,
        type_params_i64,
        type_params_f32,
        type_params_f64,
        func_ret_f32,
        func_ret_f64,
        type_ret_f32,
        type_ret_f64,
        globals,
        imported_global_slot_bytes,
        elem_func_indices,
        table_size: table_sizes.first().copied().flatten(),
        table_sizes,
        elem_segments,
        func_result_counts: func_type_indices
            .iter()
            .map(|&ti| {
                type_block_arity
                    .get(ti as usize)
                    .map(|&(_p, r)| r as u32)
                    .unwrap_or(0)
            })
            .collect(),
        func_type_indices,
        type_result_counts: type_block_arity.iter().map(|&(_p, r)| r as u32).collect(),
        type_signatures,
        type_strict_supers,
        type_canon_error,
        wsc_facts: wsc_facts.unwrap_or_default(),
        start_function,
    })
}

/// Parse the function-names subsection of a wasm `name` custom section into
/// `out` (function index → developer-facing name, e.g.
/// `core::panicking::panic_fmt::h...`). Best-effort by design: the section is
/// DEBUG METADATA only, so a malformed entry is skipped rather than failing the
/// compile — no codegen path depends on it (#394 Tier-1.x).
fn parse_name_section_func_names(
    reader: wasmparser::NameSectionReader<'_>,
    out: &mut HashMap<u32, String>,
) {
    for subsection in reader.into_iter().flatten() {
        if let wasmparser::Name::Function(map) = subsection {
            for naming in map.into_iter().flatten() {
                out.insert(naming.index, naming.name.to_string());
            }
        }
    }
}

/// Fill each function's `debug_name` from the `name`-section map (keyed by the
/// FULL function index, imports first — the same index space `FunctionOps.index`
/// uses). A function without an entry keeps `None` (⇒ `func_N` downstream).
fn apply_name_section(functions: &mut [FunctionOps], names: &HashMap<u32, String>) {
    if names.is_empty() {
        return;
    }
    for f in functions {
        f.debug_name = names.get(&f.index).cloned();
    }
}

/// Decode a WASM binary and extract all function bodies as WasmOp sequences
pub fn decode_wasm_functions(wasm_bytes: &[u8]) -> Result<Vec<FunctionOps>> {
    refuse_component_encoding(wasm_bytes)?;
    validate_core_module(wasm_bytes)?; // #1207
    let mut functions = Vec::new();
    let mut func_index = 0u32;
    let mut num_imported_funcs = 0u32;
    let mut export_names: HashMap<u32, String> = HashMap::new();
    // #1746: EVERY export name of each function index, declaration order.
    let mut export_names_all: HashMap<u32, Vec<String>> = HashMap::new();
    let mut name_section_names: HashMap<u32, String> = HashMap::new();
    // #509: (param_count, result_count) per type index, for FuncType blocktypes.
    let mut type_block_arity: Vec<(u8, u8)> = Vec::new();
    // GI-FPU-001 (#369): float-typed globals (full index space, imports first)
    // whose accesses must loud-skip — see `decode_wasm_module`.
    let mut num_imported_globals = 0u32;
    let mut float_globals: std::collections::HashSet<u32> = std::collections::HashSet::new();
    // #680: v128-typed globals + v128 params/results — see `decode_wasm_module`.
    let mut v128_globals: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let mut type_has_v128: Vec<bool> = Vec::new();
    let mut func_sig_has_v128: Vec<bool> = Vec::new();

    for payload in decode_parser().parse_all(wasm_bytes) {
        let payload = payload.context("Failed to parse WASM payload")?;

        match payload {
            Payload::TypeSection(reader) => {
                // #509: the blocktype-arity side-table needs the type section
                // for `BlockType::FuncType(i)` lookups (the wasm binary format
                // places types before code, so the table is complete before any
                // `CodeSectionEntry` is decoded).
                for rec_group in reader {
                    let rec_group = rec_group.context("Failed to parse type")?;
                    for sub_ty in rec_group.types() {
                        type_block_arity.push(match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(f) => (
                                u8::try_from(f.params().len()).unwrap_or(u8::MAX),
                                u8::try_from(f.results().len()).unwrap_or(u8::MAX),
                            ),
                            _ => (u8::MAX, u8::MAX),
                        });
                        // #680: v128 anywhere in the signature.
                        type_has_v128.push(match &sub_ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(f) => f
                                .params()
                                .iter()
                                .chain(f.results())
                                .any(|t| *t == wasmparser::ValType::V128),
                            _ => false,
                        });
                    }
                }
            }
            Payload::ImportSection(imports) => {
                // wasmparser 0.221+ compact-imports grouping — flatten groups
                // to individual imports (see the ImportSection handler above).
                for import in imports.into_imports() {
                    let import = import.context("Failed to parse import")?;
                    match import.ty {
                        wasmparser::TypeRef::Func(_) => num_imported_funcs += 1,
                        wasmparser::TypeRef::Global(g) => {
                            // GI-FPU-001 (#369): see `decode_wasm_module` —
                            // float-typed global accesses must loud-skip.
                            if matches!(
                                g.content_type,
                                wasmparser::ValType::F32 | wasmparser::ValType::F64
                            ) {
                                float_globals.insert(num_imported_globals);
                            }
                            // #680: v128-typed imported globals — same lane.
                            if g.content_type == wasmparser::ValType::V128 {
                                v128_globals.insert(num_imported_globals);
                            }
                            num_imported_globals += 1;
                        }
                        _ => {}
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                // #680: defined-function type indices, in order — the per-
                // function v128-signature flag (`decode_wasm_module` gets this
                // from its existing FunctionSection handling).
                for ty in reader {
                    let type_idx = ty.context("Failed to parse function type index")?;
                    func_sig_has_v128.push(
                        type_has_v128
                            .get(type_idx as usize)
                            .copied()
                            .unwrap_or(false),
                    );
                }
            }
            Payload::GlobalSection(reader) => {
                // GI-FPU-001 (#369): record f32/f64-typed defined globals so
                // `decode_function_body` flags accesses (their initializer is
                // dropped on this path too — same silent-zero hazard).
                for (idx, global) in reader.into_iter().enumerate() {
                    let global = global.context("Failed to parse global")?;
                    if matches!(
                        global.ty.content_type,
                        wasmparser::ValType::F32 | wasmparser::ValType::F64
                    ) {
                        float_globals.insert(num_imported_globals + idx as u32);
                    }
                    // #680: v128-typed defined globals — same lane.
                    if global.ty.content_type == wasmparser::ValType::V128 {
                        v128_globals.insert(num_imported_globals + idx as u32);
                    }
                }
            }
            Payload::ExportSection(exports) => {
                for export in exports {
                    let export = export.context("Failed to parse export")?;
                    if export.kind == ExternalKind::Func {
                        export_names.insert(export.index, export.name.to_string());
                        export_names_all
                            .entry(export.index)
                            .or_default()
                            .push(export.name.to_string());
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                let (
                    ops,
                    op_offsets,
                    op_raw_index,
                    block_arity,
                    mut unsupported,
                    declared_i64_locals,
                    declared_float_locals,
                ) = decode_function_body(&body, &type_block_arity, &float_globals, &v128_globals)?;
                // #680: v128 param/result — see `decode_wasm_module`.
                if unsupported.is_none()
                    && func_sig_has_v128
                        .get(func_index as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    unsupported = Some(
                        "signature has a v128 param/result — no SIMD lowering \
                         for this target (#680)"
                            .to_string(),
                    );
                }
                let actual_index = num_imported_funcs + func_index;
                let export_name = export_names.get(&actual_index).cloned();
                let export_aliases =
                    export_aliases_of(&export_names_all, actual_index, export_name.as_deref());

                functions.push(FunctionOps {
                    index: actual_index,
                    export_name,
                    export_aliases,
                    debug_name: None, // filled from the `name` section after the loop
                    ops,
                    op_offsets,
                    op_raw_index,
                    unsupported,
                    block_arity,
                    declared_i64_locals,
                    declared_float_locals,
                });
                func_index += 1;
            }
            Payload::CustomSection(c) => {
                // #394 Tier-1.x: the wasm `name` custom section.
                if let wasmparser::KnownCustom::Name(reader) = c.as_known() {
                    parse_name_section_func_names(reader, &mut name_section_names);
                }
            }
            _ => {}
        }
    }

    apply_name_section(&mut functions, &name_section_names);

    Ok(functions)
}

/// #1746: the export names of function `index` other than `primary`, in
/// declaration order.
fn export_aliases_of(
    all: &HashMap<u32, Vec<String>>,
    index: u32,
    primary: Option<&str>,
) -> Vec<String> {
    all.get(&index)
        .map(|names| {
            names
                .iter()
                .filter(|n| Some(n.as_str()) != primary)
                .cloned()
                .collect()
        })
        .unwrap_or_default()
}

/// Where a RAW wasmparser operator index lands in a decoded
/// [`FunctionOps::ops`] stream — see [`decoded_index_of_raw`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RawOpIndex {
    /// The raw operator decoded to `ops[i]`.
    Decoded(usize),
    /// The raw operator exists but the decoder dropped it (`nop`): it names
    /// no decoded operator and no value.
    DroppedByDecoder,
    /// Past the end of the body; `raw_len` is the body's raw operator count
    /// as far as the table knows (the final `end` is decoded, so it is
    /// `last + 1`).
    PastEnd { raw_len: u32 },
    /// `op_raw_index` is not parallel to `ops` (a hand-built `FunctionOps`),
    /// so no raw index can be translated.
    NoTable,
}

/// Translate a RAW wasmparser operator index — the space external producers
/// key operators in (scry's `safe-accesses.json` `pc`, loom's `wsc.facts`
/// `value_id`) — into an index into the decoded `ops` stream, through the
/// decoder's [`FunctionOps::op_raw_index`] table (strictly increasing, so a
/// binary search). The ONE translation both consumers share: anything but
/// [`RawOpIndex::Decoded`] must be dropped by the caller, never applied.
pub fn decoded_index_of_raw(ops_len: usize, op_raw_index: &[u32], raw: u32) -> RawOpIndex {
    if op_raw_index.len() != ops_len {
        return RawOpIndex::NoTable;
    }
    match op_raw_index.binary_search(&raw) {
        Ok(i) => RawOpIndex::Decoded(i),
        Err(_) => match op_raw_index.last() {
            Some(&last) if raw < last => RawOpIndex::DroppedByDecoder,
            last => RawOpIndex::PastEnd {
                raw_len: last.map_or(0, |l| l + 1),
            },
        },
    }
}

/// Decoded function with its WasmOp sequence
#[derive(Debug, Clone)]
pub struct FunctionOps {
    /// Function index in the module (includes imported functions)
    pub index: u32,
    /// Export name if this function is exported. When one index is exported
    /// under several names this is the LAST one declared (the pre-#1746
    /// choice, kept so every symbol, diagnostic and sidecar that names the
    /// function is unchanged); the others are in `export_aliases`.
    pub export_name: Option<String>,
    /// #1746: every OTHER export name of this function index, in declaration
    /// order (never contains `export_name`). Before #1746 the decoder kept one
    /// name per index and the relocatable writers defined only that one, so a
    /// consumer linking by any other export name got an undefined symbol with
    /// no diagnostic. Empty for a function exported at most once.
    pub export_aliases: Vec<String>,
    /// #394 Tier-1.x: the function's developer-facing name from the wasm `name`
    /// custom section (function-names subsection), e.g.
    /// `core::panicking::panic_fmt::h6651313c3e2c6c2f` — present for INTERNAL
    /// (non-exported) functions too, unlike `export_name`. DEBUG METADATA only:
    /// consumed by the `--debug-line` `DW_TAG_subprogram` emit (name priority:
    /// name-section > export name > `func_N`); no codegen or symbol-table path
    /// reads it, so emitted `.text`/`.symtab` are unchanged (frozen-safe).
    /// `None` when the module has no `name` section or no entry for this index.
    pub debug_name: Option<String>,
    /// The WASM operations in this function body
    pub ops: Vec<WasmOp>,
    /// VCR-DBG-001 step 1 (#394): module-relative wasm byte offset of each op in
    /// `ops` (same index → same op). This is the address space DWARF-for-wasm
    /// `.debug_line` keys on, so it is the bridge from synth's op-index
    /// `source_line` to the input wasm's DWARF (wasm-offset → source). PURELY
    /// ADDITIVE metadata: no codegen path reads it, so emitted `.text` is
    /// unchanged and the frozen fixtures stay bit-identical. Empty until consumed
    /// by the DWARF emitter (Tier 1).
    pub op_offsets: Vec<u32>,
    /// #901 follow-up: the RAW wasmparser operator index of each op in `ops`
    /// (same index → same op): the 0-based position of that operator among
    /// ALL operators the body's `OperatorsReader` yields, `nop` and the final
    /// `end` included. `ops` drops `nop` (`is_intentionally_ignored`), so after
    /// a `nop` the decoded index and the raw index differ; external producers
    /// (scry's `safe-accesses.json`) key sites in the RAW space, and
    /// [`crate::proven_safe::ProvenSafeIngest::validate_function`] translates
    /// through this table. Strictly increasing. Metadata only: no codegen path
    /// reads it, so emitted bytes are unchanged. Empty when a `FunctionOps` is
    /// built by hand (tests) — the proven-safe ingest then elides nothing.
    pub op_raw_index: Vec<u32>,
    /// `Some(reason)` when the body contained a value-affecting operator the
    /// decoder cannot lower (e.g. scalar f32/f64 — #369, bulk-memory
    /// memory.copy/fill). Such an op would otherwise be silently *dropped*
    /// (`convert_operator` → `None`), leaving the operand stack wrong and the
    /// function a silent miscompile. The compile path LOUD-SKIPS a flagged
    /// function (diagnostic + symbol absent → link error names it) instead —
    /// the #180/#185 "unsupported op must Err, never silently continue"
    /// contract. `None` once every op decoded or was intentionally ignorable
    /// (Nop).
    pub unsupported: Option<String>,
    /// #509: blocktype arity side-table — `(param_count, result_count)` of the
    /// k-th `Block`/`Loop`/`If` op in `ops`, in order of appearance.
    /// ORDINAL-keyed, not op-index-keyed, on purpose: the backend may rewrite
    /// the op stream before selection (e.g. the #539 `i32.const 0; memory.grow`
    /// → `memory.size` fold), which shifts op indices but never adds/removes
    /// control ops, so the ordinal stays aligned. `BlockType::Empty → (0,0)`,
    /// `ValType → (0,1)`, `FuncType(i) →` counts from the type section
    /// (saturated to u8; an unresolvable type index records `(u8::MAX,
    /// u8::MAX)` so the selector declines loudly instead of miscompiling).
    /// This is what lets the direct selector land a value carried by
    /// `br`/`br_if`/`br_table` in the target block's designated result
    /// register instead of dropping it — `WasmOp::Block/Loop/If` stay bare
    /// unit variants (zero ripple through the backends' match sites), and an
    /// empty table (hand-built op streams in unit tests) keeps the legacy
    /// void-block lowering.
    pub block_arity: Vec<(u8, u8)>,
    /// #1214: which of this function's DECLARED non-parameter locals are i64
    /// (8-byte), by declaration order (index 0 = the first local after the
    /// signature's parameters) — independent of how, or whether, the op
    /// stream ever WRITES it. `infer_i64_locals` (the dataflow pass every
    /// selector otherwise relies on for local width) can only learn a
    /// local's width from a `local.set`/`local.tee` that stores a known-i64
    /// value; a local that is read before ANY write and never written at
    /// all — the exact #1214 shape, `(local i64) (local.get 0)` with no
    /// `local.set` anywhere in the function — never gets a dataflow-inferred
    /// width and silently defaults to i32, leaving its upper word un-zeroed.
    /// This is the one place the WASM binary format states a local's width
    /// outright; `compute_local_layout` ORs it into the dataflow-inferred
    /// set, so every OTHER function (where inference and declaration
    /// necessarily agree, or the module would not validate) is unaffected
    /// byte-for-byte. Empty on the lighter `decode_wasm_functions` callers
    /// that build the same vector — never hand-omitted.
    pub declared_i64_locals: Vec<bool>,
    /// #1594: which NON-PARAM locals are DECLARED f32 / f64, by declaration
    /// order (the [`declared_i64_locals`](Self::declared_i64_locals) layout):
    /// `4` = f32, `8` = f64, `0` = any other type. The ARM selector births a
    /// float local's VFP home (register or frame slot) at its first
    /// `local.set`, so a float local that may be read before it is written on
    /// SOME path needs its home reserved and zeroed at entry — and that needs
    /// the local's type before the first write, which only the declaration
    /// states. Empty on hand-built op streams (no entry zero-init: the
    /// pre-#1594 behaviour).
    pub declared_float_locals: Vec<u8>,
}

/// #509: `(param_count, result_count)` of a wasm blocktype, for the
/// [`FunctionOps::block_arity`] side-table. `type_block_arity` is the type
/// section's per-type-index counts (needed for the `FuncType` form); a missing
/// entry saturates to `(u8::MAX, u8::MAX)` so downstream declines loudly.
fn blocktype_arity(bt: &wasmparser::BlockType, type_block_arity: &[(u8, u8)]) -> (u8, u8) {
    match bt {
        wasmparser::BlockType::Empty => (0, 0),
        wasmparser::BlockType::Type(_) => (0, 1),
        wasmparser::BlockType::FuncType(i) => type_block_arity
            .get(*i as usize)
            .copied()
            .unwrap_or((u8::MAX, u8::MAX)),
    }
}

/// A valid module whose table contents synth cannot place, or whose element
/// segment traps when wasm instantiates it. An error of its own type, so that a
/// caller which passes over modules it cannot decode still refuses this one.
#[derive(Debug, thiserror::Error)]
#[error("{0}")]
pub struct UnplaceableTable(String);

/// The i32 offset of an active segment, as an unsigned address or index: the
/// value of the whole expression, `None` when the module alone does not decide
/// it. Reading only the first operator placed segments wrong (#1211).
fn eval_i32_offset(
    ops: wasmparser::OperatorsReader<'_>,
    global: impl Fn(u32) -> Option<GlobalInit>,
) -> Option<u32> {
    match eval_const_expr(ops, global)? {
        GlobalInit::I32(v) => Some(v as u32),
        GlobalInit::I64(_) => None,
    }
}

/// The start value of global `index` when the module defines it; an imported
/// global has no value here.
fn defined_global_init(globals: &[WasmGlobal], imported: u32, index: u32) -> Option<GlobalInit> {
    globals.get(index.checked_sub(imported)? as usize)?.init
}

/// The exported globals: name and index, counted from the imported ones.
pub fn exported_globals(wasm: &[u8]) -> Result<Vec<(String, u32)>> {
    use wasmparser::{ExternalKind, Parser, Payload};
    let mut out = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        if let Payload::ExportSection(reader) = payload.context("Failed to parse WASM payload")? {
            for export in reader {
                let export = export.context("Failed to parse export")?;
                if export.kind == ExternalKind::Global {
                    out.push((export.name.to_string(), export.index));
                }
            }
        }
    }
    Ok(out)
}

/// The defined globals that start at `ref.null`, by index without the imported
/// ones, as in [`WasmGlobal::index`]. Null is what a cleared slot holds.
pub fn null_reference_globals(wasm: &[u8]) -> Result<Vec<u32>> {
    use wasmparser::{Operator, Parser, Payload};
    let mut out = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        if let Payload::GlobalSection(reader) = payload.context("Failed to parse WASM payload")? {
            for (index, global) in reader.into_iter().enumerate() {
                let init = global.context("Failed to parse global")?.init_expr;
                let mut ops = init.get_operators_reader();
                if matches!(
                    (ops.read(), ops.read()),
                    (Ok(Operator::RefNull { .. }), Ok(Operator::End))
                ) {
                    out.push(index as u32);
                }
            }
        }
    }
    Ok(out)
}

/// Every active data segment whose offset is not a single `i32.const`:
/// (segment index, memory index, the offset when the module alone decides it).
pub fn computed_data_offsets(wasm: &[u8]) -> Result<Vec<(usize, u32, Option<u32>)>> {
    use wasmparser::{DataKind, Operator, Parser, Payload, TypeRef};
    let (mut imported, mut globals, mut out) = (0, Vec::<Option<GlobalInit>>::new(), Vec::new());
    let known = |imported: u32, globals: &[Option<GlobalInit>], i: u32| {
        *globals.get(i.checked_sub(imported)? as usize)?
    };
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.context("Failed to parse WASM payload")? {
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import.context("Failed to parse import")?;
                    imported += u32::from(matches!(import.ty, TypeRef::Global(_)));
                }
            }
            Payload::GlobalSection(reader) => {
                for global in reader {
                    let ops = global.context("Failed to parse global")?.init_expr;
                    let init = eval_const_expr(ops.get_operators_reader(), |i| {
                        known(imported, &globals, i)
                    });
                    globals.push(init);
                }
            }
            Payload::DataSection(reader) => {
                for (k, data) in reader.into_iter().enumerate() {
                    let data = data.context("Failed to parse data segment")?;
                    let DataKind::Active {
                        memory_index,
                        offset_expr,
                    } = data.kind
                    else {
                        continue;
                    };
                    let mut ops = offset_expr.get_operators_reader();
                    if matches!(
                        (ops.read(), ops.read()),
                        (Ok(Operator::I32Const { .. }), Ok(Operator::End))
                    ) {
                        continue;
                    }
                    let offset = eval_i32_offset(offset_expr.get_operators_reader(), |i| {
                        known(imported, &globals, i)
                    });
                    out.push((k, memory_index, offset));
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

/// The first mutable i32 global, by full index, that does not start with a lone
/// `i32.const` (RQ-93-MULTISP). `--native-pointer-abi` treats constants from the
/// stack pointer's start value upward as addresses, so it refuses such a module
/// rather than derive that limit from a computed value.
pub fn computed_mutable_i32_global(wasm: &[u8]) -> Result<Option<u32>> {
    use wasmparser::{Operator, Parser, Payload, TypeRef, ValType};
    let mut index = 0;
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.context("Failed to parse WASM payload")? {
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import.context("Failed to parse import")?;
                    index += u32::from(matches!(import.ty, TypeRef::Global(_)));
                }
            }
            Payload::GlobalSection(reader) => {
                for global in reader {
                    let global = global.context("Failed to parse global")?;
                    let mut ops = global.init_expr.get_operators_reader();
                    let lone = matches!(
                        (ops.read(), ops.read()),
                        (Ok(Operator::I32Const { .. }), Ok(Operator::End))
                    );
                    if global.ty.mutable && global.ty.content_type == ValType::I32 && !lone {
                        return Ok(Some(index));
                    }
                    index += 1;
                }
            }
            _ => {}
        }
    }
    Ok(None)
}

/// Evaluate a WHOLE constant expression: integer constants, the extended-const
/// add/sub/mul over them, and `global.get` of a global whose value `global`
/// knows. `None` for anything else. Reading only the first operator gave
/// `(i32.add (i32.const 0) (i32.const 8192))` the value 0 (RQ-93-MULTISP).
pub(crate) fn eval_const_expr(
    ops: wasmparser::OperatorsReader<'_>,
    global: impl Fn(u32) -> Option<GlobalInit>,
) -> Option<GlobalInit> {
    use GlobalInit::{I32, I64};
    use wasmparser::Operator as O;
    let mut stack: Vec<GlobalInit> = Vec::new();
    for op in ops {
        let op = op.ok()?;
        let value = match op {
            O::I32Const { value } => I32(value),
            O::I64Const { value } => I64(value),
            O::GlobalGet { global_index } => global(global_index)?,
            O::I32Add | O::I32Sub | O::I32Mul | O::I64Add | O::I64Sub | O::I64Mul => {
                let (b, a) = (stack.pop()?, stack.pop()?);
                match (op, a, b) {
                    (O::I32Add, I32(a), I32(b)) => I32(a.wrapping_add(b)),
                    (O::I32Sub, I32(a), I32(b)) => I32(a.wrapping_sub(b)),
                    (O::I32Mul, I32(a), I32(b)) => I32(a.wrapping_mul(b)),
                    (O::I64Add, I64(a), I64(b)) => I64(a.wrapping_add(b)),
                    (O::I64Sub, I64(a), I64(b)) => I64(a.wrapping_sub(b)),
                    (O::I64Mul, I64(a), I64(b)) => I64(a.wrapping_mul(b)),
                    _ => return None,
                }
            }
            O::End => break,
            _ => return None,
        };
        stack.push(value);
    }
    match stack.as_slice() {
        [v] => Some(*v),
        _ => None,
    }
}

/// The per-function payload [`decode_function_body`] extracts: `(ops,
/// op_offsets, op_raw_index, block_arity, unsupported, declared_i64_locals,
/// declared_float_locals)` — see the
/// matching [`FunctionOps`] fields for each component's contract.
type DecodedBody = (
    Vec<WasmOp>,
    Vec<u32>,
    Vec<u32>,
    Vec<(u8, u8)>,
    Option<String>,
    Vec<bool>,
    Vec<u8>,
);

/// Decode a single function body to WasmOp sequence.
///
/// Returns the ops plus `Some(reason)` if any operator was a value-affecting
/// op the decoder cannot lower (so the function must be loud-skipped, #369 —
/// not silently miscompiled by dropping the op).
fn decode_function_body(
    body: &wasmparser::FunctionBody,
    type_block_arity: &[(u8, u8)],
    float_globals: &std::collections::HashSet<u32>,
    v128_globals: &std::collections::HashSet<u32>,
) -> Result<DecodedBody> {
    let mut ops = Vec::new();
    // VCR-DBG-001 step 1: parallel to `ops` — the module-relative wasm byte
    // offset of each emitted op (the DWARF-for-wasm address space). Captured via
    // the offset-aware reader; pushed only when an op is pushed, so indices stay
    // aligned with `ops`. Additive metadata, no codegen consumer ⇒ frozen-safe.
    let mut op_offsets = Vec::new();
    // Parallel to `ops`: the RAW wasmparser operator index of each emitted op
    // (see `FunctionOps::op_raw_index`). `raw_pc` counts EVERY operator the
    // reader yields — `nop` and the final `end` included — so it is exactly
    // the index wasmparser (and scry/loom) assign; `ops` skips `nop`.
    let mut op_raw_index = Vec::new();
    let mut raw_pc: u32 = 0;
    // #509: ordinal blocktype-arity side-table — one entry per Block/Loop/If in
    // `ops` order (see `FunctionOps::block_arity`).
    let mut block_arity: Vec<(u8, u8)> = Vec::new();
    let mut unsupported: Option<String> = None;

    // #680: a v128-typed LOCAL is expressible with zero SIMD-proposal
    // operators (`local.get`/`local.set`/`local.tee` are type-agnostic), but
    // every selector lowers those as 4-byte (or 8-byte i64) register moves —
    // silently truncating the 16-byte value. Flag the declaration up front.
    // #1214: same pass also records which locals are DECLARED i64, by
    // declaration order — see `FunctionOps::declared_i64_locals`.
    let mut declared_i64_locals: Vec<bool> = Vec::new();
    // #1594: same pass, declared f32/f64 locals — see
    // `FunctionOps::declared_float_locals`.
    let mut declared_float_locals: Vec<u8> = Vec::new();
    for local in body.get_locals_reader()? {
        let (count, ty) = local.context("Failed to read local declaration")?;
        if unsupported.is_none() && count > 0 && ty == wasmparser::ValType::V128 {
            unsupported = Some(
                "declares a v128-typed local — no SIMD lowering for this \
                 target, accesses would silently truncate the 16-byte value \
                 (#680)"
                    .to_string(),
            );
        }
        declared_i64_locals.extend(std::iter::repeat_n(
            ty == wasmparser::ValType::I64,
            count as usize,
        ));
        declared_float_locals.extend(std::iter::repeat_n(
            match ty {
                wasmparser::ValType::F32 => 4u8,
                wasmparser::ValType::F64 => 8u8,
                _ => 0u8,
            },
            count as usize,
        ));
    }

    let ops_reader = body.get_operators_reader()?;
    for item in ops_reader.into_iter_with_offsets() {
        let (op, offset) = item.context("Failed to read operator")?;
        let this_raw_pc = raw_pc;
        raw_pc += 1;

        // #680: SIMD (v128) category-level honesty guard. Some SIMD ops decode
        // into `WasmOp` v128 variants that only a dead, never-wired Helium/MVE
        // prototype can select (`has_helium` is set by tests alone), so on
        // every real target they were silently dropped at selection —
        // `i32x4.add` compiled to an operand passthrough and `v128.store`
        // left memory unwritten. Catch the ENTIRE SIMD + relaxed-SIMD
        // proposal space here (macro-generated from wasmparser's operator
        // table — no hand-kept list to fall out of date) and route the
        // function through the same loud-skip/honest-bail lane as scalar
        // floats (GI-FPU-001). Targets with real SIMD hardware (Helium/MVE on
        // cortex-m55) can lift this once a lowering is actually wired.
        if unsupported.is_none() && is_simd_operator(&op) {
            unsupported = Some(format!(
                "{op:?}: no SIMD lowering for this target — the op would be \
                 silently dropped to a no-op (WASM SIMD proposal, #680)"
            ));
        }

        if let Some(wasm_op) = convert_operator(&op) {
            // #509: capture the blocktype arity BEFORE the enum flattens it away
            // (`WasmOp::Block/Loop/If` are unit variants by design).
            if let wasmparser::Operator::Block { blockty }
            | wasmparser::Operator::Loop { blockty }
            | wasmparser::Operator::If { blockty } = &op
            {
                block_arity.push(blocktype_arity(blockty, type_block_arity));
            }
            // GI-FPU-001 (#369): `global.get`/`global.set` decode fine (the
            // ops are type-agnostic), but an f32/f64-typed global has no
            // float lowering — its const initializer is dropped (slot zeroed),
            // so a read returns a silently-wrong 0.0. Flag the function for
            // the same loud-skip the scalar float ops get.
            if unsupported.is_none()
                && let WasmOp::GlobalGet(i) | WasmOp::GlobalSet(i) = &wasm_op
                && float_globals.contains(i)
            {
                unsupported = Some(format!(
                    "{wasm_op:?} on an f32/f64-typed global — float globals \
                     have no lowering, the initializer would be silently \
                     zeroed (GI-FPU-001)"
                ));
            }
            // #680: same hazard for v128-typed globals — `global.get`/
            // `global.set` decode fine, but there is no SIMD lowering: the
            // access would move 4 of the 16 bytes and the `v128.const`
            // initializer is never captured (slot zeroed).
            if unsupported.is_none()
                && let WasmOp::GlobalGet(i) | WasmOp::GlobalSet(i) = &wasm_op
                && v128_globals.contains(i)
            {
                unsupported = Some(format!(
                    "{wasm_op:?} on a v128-typed global — no SIMD lowering \
                     for this target (#680)"
                ));
            }
            // VCR-MEM-002 phase 1 (#406): a load/store whose memarg targets a
            // NON-DEFAULT memory must carry its index — dropping it silently
            // aliased every memory onto the one R11 base (a store to memory
            // `$b` clobbered memory `$a`). memidx 0 stays the bare variant, so
            // single-memory streams are bit-identical by construction.
            let wasm_op = match memarg_target(&op) {
                Some(wasmparser::MemArgTarget::Memory(mem)) if mem > 0 => WasmOp::MultiMemory {
                    memory: mem,
                    op: Box::new(wasm_op),
                },
                // wasmparser 0.263 (#1649): a memarg may target a GC ARRAY
                // payload (multibyte-array-access proposal), not a linear
                // memory. `decode_parser` leaves that proposal off, so this
                // arm is unreachable today; were it ever enabled, lowering
                // the access as a linear-memory one would be a silent
                // miscompile, so the function is loud-skipped instead.
                Some(wasmparser::MemArgTarget::Array(ty)) => {
                    if unsupported.is_none() {
                        unsupported = Some(format!(
                            "{op:?} targets the payload of GC array type {ty} \
                             (multibyte-array-access) — no lowering"
                        ));
                    }
                    wasm_op
                }
                _ => wasm_op,
            };
            ops.push(wasm_op);
            op_offsets.push(offset as u32);
            op_raw_index.push(this_raw_pc);
        } else if unsupported.is_none() && !is_intentionally_ignored(&op) {
            // The op was DROPPED by `convert_operator` (`_ => None`) and is
            // not an intentional no-op (Nop) — record it so the function is
            // loud-skipped rather than silently miscompiled (#369). (The
            // multi-memory bulk forms decode since #1145.)
            unsupported = Some(format!("{op:?}"));
        }
    }

    Ok((
        ops,
        op_offsets,
        op_raw_index,
        block_arity,
        unsupported,
        declared_i64_locals,
        declared_float_locals,
    ))
}

/// Operators that `convert_operator` returns `None` for *on purpose* — they
/// carry no value-affecting semantics for our backend, so dropping them is
/// correct (NOT a silent miscompile). Everything else that decodes to `None`
/// is an unsupported op that must loud-skip its function (#369).
///
/// #665: `Unreachable` is NOT on this list — it traps (WASM §4.4.5), so it
/// decodes to `WasmOp::Unreachable` and every backend lowers it to a trap
/// instruction (or loud-declines). Only `Nop` is genuinely ignorable.
fn is_intentionally_ignored(op: &wasmparser::Operator) -> bool {
    use wasmparser::Operator::*;
    matches!(op, Nop)
}

/// #680: is `op` from the WASM SIMD or relaxed-SIMD proposal?
///
/// CATEGORY-LEVEL by construction: the match is macro-generated from
/// `wasmparser::for_each_operator!`'s own proposal markers (`@simd` /
/// `@relaxed_simd`), so it covers the entire SIMD operator space of the
/// pinned wasmparser — there is no hand-kept op list that a new lane op,
/// load/store variant, or relaxed-SIMD instruction can silently fall out of.
/// Used to loud-skip functions with SIMD ops: no target has a SIMD lowering
/// wired today (the Helium/MVE selector arms are gated on a `has_helium`
/// flag only tests set), so a decoded v128 `WasmOp` was silently dropped at
/// selection — the #554-class miscompile this predicate closes.
fn is_simd_operator(op: &wasmparser::Operator) -> bool {
    macro_rules! define_match_operator {
        ($( @$proposal:ident $op:ident $({ $($arg:ident: $argty:ty),* })? => $visit:ident ($($ann:tt)*))*) => {
            match op {
                $(
                    wasmparser::Operator::$op { .. } => {
                        define_match_operator!(impl_one @$proposal)
                    }
                )*
                // `Operator` is non-exhaustive; an operator outside the
                // pinned wasmparser's own table cannot be produced by it.
                _ => false,
            }
        };
        (impl_one @simd) => { true };
        (impl_one @relaxed_simd) => { true };
        (impl_one @$proposal:ident) => { false };
    }
    wasmparser::for_each_operator!(define_match_operator)
}

/// VCR-MEM-002 phase 1 (#406): the memarg target (memory index, or — since
/// wasmparser 0.263 — a GC array type) of a load/store operator that
/// [`convert_operator`] lowers, `None` for every other op.
///
/// MIRROR PIN: this list must cover exactly the memarg-carrying arms of
/// `convert_operator` (every `{ memarg }` load/store it returns `Some` for).
/// A memarg op missing HERE but lowered THERE would silently drop a non-zero
/// memory index again — the pre-#406 aliasing bug. Ops `convert_operator`
/// drops (`_ => None`) loud-skip their function regardless, so they need no
/// entry. `memory.size`/`grow`/`copy`/`fill` carry their indices in their own
/// `WasmOp` variants / decode-time declines, not via this helper.
fn memarg_target(op: &wasmparser::Operator) -> Option<wasmparser::MemArgTarget> {
    use wasmparser::Operator::*;
    match op {
        I32Load { memarg }
        | I32Store { memarg }
        | I64Load { memarg }
        | I64Store { memarg }
        | I32Load8S { memarg }
        | I32Load8U { memarg }
        | I32Load16S { memarg }
        | I32Load16U { memarg }
        | I32Store8 { memarg }
        | I32Store16 { memarg }
        | I64Load8S { memarg }
        | I64Load8U { memarg }
        | I64Load16S { memarg }
        | I64Load16U { memarg }
        | I64Load32S { memarg }
        | I64Load32U { memarg }
        | I64Store8 { memarg }
        | I64Store16 { memarg }
        | I64Store32 { memarg }
        | F32Load { memarg }
        | F32Store { memarg }
        | F64Load { memarg }
        | F64Store { memarg }
        | V128Load { memarg }
        | V128Store { memarg } => Some(memarg.target),
        _ => None,
    }
}

/// #1649: the parser every module DECODE goes through.
///
/// `Parser::new` enables `WasmFeatures::all()`. wasmparser 0.263 added two
/// in-flight proposals to that set — acquire-release-atomics and
/// multibyte-array-access — and both reassign memarg flag bits that every
/// earlier release read as alignment: bit 4 becomes "an ordering immediate
/// follows" (a plain load/store carrying it is now a parse error) and bit 5
/// becomes "a GC array type index follows" (an extra LEB is consumed before
/// the offset). Under the standard encoding those bits are part of the
/// alignment exponent, so a wasm 3.0 decoder must read them that way. Synth
/// lowers neither proposal, so both stay off and the decode is the 0.262 one.
fn decode_parser() -> Parser {
    let mut parser = Parser::new(0);
    parser.set_features(
        wasmparser::WasmFeatures::all()
            .difference(wasmparser::WasmFeatures::ACQUIRE_RELEASE_ATOMICS)
            .difference(wasmparser::WasmFeatures::MULTIBYTE_ARRAY_ACCESS),
    );
    parser
}

/// Convert a wasmparser Operator to our WasmOp enum
fn convert_operator(op: &wasmparser::Operator) -> Option<WasmOp> {
    use wasmparser::Operator::*;

    match op {
        // Constants
        I32Const { value } => Some(WasmOp::I32Const(*value)),

        // i32 Arithmetic
        I32Add => Some(WasmOp::I32Add),
        I32Sub => Some(WasmOp::I32Sub),
        I32Mul => Some(WasmOp::I32Mul),
        I32DivS => Some(WasmOp::I32DivS),
        I32DivU => Some(WasmOp::I32DivU),
        I32RemS => Some(WasmOp::I32RemS),
        I32RemU => Some(WasmOp::I32RemU),

        // i64 Constants
        I64Const { value } => Some(WasmOp::I64Const(*value)),

        // i64 Arithmetic
        I64Add => Some(WasmOp::I64Add),
        I64Sub => Some(WasmOp::I64Sub),
        I64Mul => Some(WasmOp::I64Mul),
        I64DivS => Some(WasmOp::I64DivS),
        I64DivU => Some(WasmOp::I64DivU),
        I64RemS => Some(WasmOp::I64RemS),
        I64RemU => Some(WasmOp::I64RemU),

        // i64 Bitwise
        I64And => Some(WasmOp::I64And),
        I64Or => Some(WasmOp::I64Or),
        I64Xor => Some(WasmOp::I64Xor),
        I64Shl => Some(WasmOp::I64Shl),
        I64ShrS => Some(WasmOp::I64ShrS),
        I64ShrU => Some(WasmOp::I64ShrU),
        I64Rotl => Some(WasmOp::I64Rotl),
        I64Rotr => Some(WasmOp::I64Rotr),
        I64Clz => Some(WasmOp::I64Clz),
        I64Ctz => Some(WasmOp::I64Ctz),
        I64Popcnt => Some(WasmOp::I64Popcnt),
        I64Extend8S => Some(WasmOp::I64Extend8S),
        I64Extend16S => Some(WasmOp::I64Extend16S),
        I64Extend32S => Some(WasmOp::I64Extend32S),
        // i32<->i64 width conversions. Previously UNMAPPED → silently dropped,
        // which left an i32 value as a 64-bit operand with a garbage high half
        // (harmless when a following `i64.shl 32` discards it, but a latent
        // miscompile for extend-then-arithmetic, and it breaks width-correct
        // register allocation). (#204)
        I64ExtendI32U => Some(WasmOp::I64ExtendI32U),
        I64ExtendI32S => Some(WasmOp::I64ExtendI32S),
        I32WrapI64 => Some(WasmOp::I32WrapI64),

        // i64 Comparison
        I64Eqz => Some(WasmOp::I64Eqz),
        I64Eq => Some(WasmOp::I64Eq),
        I64Ne => Some(WasmOp::I64Ne),
        I64LtS => Some(WasmOp::I64LtS),
        I64LtU => Some(WasmOp::I64LtU),
        I64LeS => Some(WasmOp::I64LeS),
        I64LeU => Some(WasmOp::I64LeU),
        I64GtS => Some(WasmOp::I64GtS),
        I64GtU => Some(WasmOp::I64GtU),
        I64GeS => Some(WasmOp::I64GeS),
        I64GeU => Some(WasmOp::I64GeU),

        // Bitwise
        I32And => Some(WasmOp::I32And),
        I32Or => Some(WasmOp::I32Or),
        I32Xor => Some(WasmOp::I32Xor),
        I32Shl => Some(WasmOp::I32Shl),
        I32ShrS => Some(WasmOp::I32ShrS),
        I32ShrU => Some(WasmOp::I32ShrU),
        I32Rotl => Some(WasmOp::I32Rotl),
        I32Rotr => Some(WasmOp::I32Rotr),
        I32Clz => Some(WasmOp::I32Clz),
        I32Ctz => Some(WasmOp::I32Ctz),
        I32Popcnt => Some(WasmOp::I32Popcnt),
        I32Extend8S => Some(WasmOp::I32Extend8S),
        I32Extend16S => Some(WasmOp::I32Extend16S),

        // Comparison
        I32Eqz => Some(WasmOp::I32Eqz),
        I32Eq => Some(WasmOp::I32Eq),
        I32Ne => Some(WasmOp::I32Ne),
        I32LtS => Some(WasmOp::I32LtS),
        I32LtU => Some(WasmOp::I32LtU),
        I32LeS => Some(WasmOp::I32LeS),
        I32LeU => Some(WasmOp::I32LeU),
        I32GtS => Some(WasmOp::I32GtS),
        I32GtU => Some(WasmOp::I32GtU),
        I32GeS => Some(WasmOp::I32GeS),
        I32GeU => Some(WasmOp::I32GeU),

        // Memory
        I32Load { memarg } => Some(WasmOp::I32Load {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I32Store { memarg } => Some(WasmOp::I32Store {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        // #372: full-width i64 load/store. The selector already lowers these to
        // a lo/hi i32 register-pair access (`generate_i64_load/store_with_bounds_check`,
        // reusing the #171 pair regalloc) — only the decoder arm was missing, so
        // `i64.load`/`i64.store` fell through `_ => None` and (since v0.11.46)
        // loud-skipped their function. The narrow forms (I64Load8.. / I64Store32)
        // were already decoded below.
        I64Load { memarg } => Some(WasmOp::I64Load {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Store { memarg } => Some(WasmOp::I64Store {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),

        // Sub-word loads (i32)
        I32Load8S { memarg } => Some(WasmOp::I32Load8S {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I32Load8U { memarg } => Some(WasmOp::I32Load8U {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I32Load16S { memarg } => Some(WasmOp::I32Load16S {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I32Load16U { memarg } => Some(WasmOp::I32Load16U {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),

        // Sub-word stores (i32)
        I32Store8 { memarg } => Some(WasmOp::I32Store8 {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I32Store16 { memarg } => Some(WasmOp::I32Store16 {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),

        // Local/Global
        LocalGet { local_index } => Some(WasmOp::LocalGet(*local_index)),
        LocalSet { local_index } => Some(WasmOp::LocalSet(*local_index)),
        LocalTee { local_index } => Some(WasmOp::LocalTee(*local_index)),
        GlobalGet { global_index } => Some(WasmOp::GlobalGet(*global_index)),
        GlobalSet { global_index } => Some(WasmOp::GlobalSet(*global_index)),

        // Control flow
        Block { .. } => Some(WasmOp::Block),
        Loop { .. } => Some(WasmOp::Loop),
        Br { relative_depth } => Some(WasmOp::Br(*relative_depth)),
        BrIf { relative_depth } => Some(WasmOp::BrIf(*relative_depth)),
        // br_table: indexed multi-way branch. Previously UNMAPPED → silently
        // dropped, so the selector never emitted the index dispatch and control
        // fell straight into the first table arm — every br_table behaved as if
        // it always took target 0 (gale's binary-sem WAKE path never fired). The
        // jump-table relative depths + default depth are preserved in order.
        BrTable { targets } => {
            let default = targets.default();
            let tgts: Vec<u32> = targets.targets().filter_map(Result::ok).collect();
            Some(WasmOp::BrTable {
                targets: tgts,
                default,
            })
        }
        Return => Some(WasmOp::Return),
        Call { function_index } => Some(WasmOp::Call(*function_index)),
        CallIndirect {
            type_index,
            table_index,
            ..
        } => Some(WasmOp::CallIndirect {
            type_index: *type_index,
            table_index: *table_index,
        }),

        // End is needed for control flow pattern matching
        End => Some(WasmOp::End),

        // #665: `unreachable` MUST reach the backends — WASM Core §4.4.5
        // requires it to trap unconditionally. It was previously dropped here
        // (treated like Nop), so every backend compiled it to a no-op and
        // control FELL THROUGH panic!/abort/unreachable-default guards with
        // undefined register state. The selector arms (ARM: UDF #0, RV32:
        // ebreak) already existed; they just never received the op.
        Unreachable => Some(WasmOp::Unreachable),

        // Nop - skip (genuinely no semantics)
        Nop => None,

        // Drop is needed for br_if pattern matching
        Drop => Some(WasmOp::Drop),

        // Select
        Select => Some(WasmOp::Select),

        // If/Else - simplified handling
        If { .. } => Some(WasmOp::If),
        Else => Some(WasmOp::Else),

        // i64 sub-word loads
        I64Load8S { memarg } => Some(WasmOp::I64Load8S {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Load8U { memarg } => Some(WasmOp::I64Load8U {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Load16S { memarg } => Some(WasmOp::I64Load16S {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Load16U { memarg } => Some(WasmOp::I64Load16U {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Load32S { memarg } => Some(WasmOp::I64Load32S {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Load32U { memarg } => Some(WasmOp::I64Load32U {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),

        // i64 sub-word stores
        I64Store8 { memarg } => Some(WasmOp::I64Store8 {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Store16 { memarg } => Some(WasmOp::I64Store16 {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        I64Store32 { memarg } => Some(WasmOp::I64Store32 {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),

        // Memory management
        MemorySize { mem, .. } => Some(WasmOp::MemorySize(*mem)),
        MemoryGrow { mem, .. } => Some(WasmOp::MemoryGrow(*mem)),

        // Bulk memory (#374). The backend supports a single linear memory
        // (memory 0); any non-zero memory index falls through to `_ => None` and
        // loud-skips the function (GI-FPU-001 honesty contract) rather than
        // miscompiling a multi-memory copy. memory.copy reads dst/src memories;
        // memory.fill one. The selector lowers these to a bounds-checked byte
        // loop (see select_with_stack).
        MemoryCopy {
            dst_mem: 0,
            src_mem: 0,
        } => Some(WasmOp::MemoryCopy),
        MemoryFill { mem: 0 } => Some(WasmOp::MemoryFill),
        // #1145 (RQ-89-MEMLAYER6): the multi-memory bulk forms, wrapped so
        // every path without a multi-memory lowering declines them loudly.
        MemoryCopy { dst_mem, src_mem } => Some(WasmOp::MultiMemory {
            memory: if *dst_mem != 0 { *dst_mem } else { *src_mem },
            op: Box::new(WasmOp::MemoryCopyBetween {
                dst_mem: *dst_mem,
                src_mem: *src_mem,
            }),
        }),
        MemoryFill { mem } => Some(WasmOp::MultiMemory {
            memory: *mem,
            op: Box::new(WasmOp::MemoryFill),
        }),

        // ========================================================================
        // v128 SIMD operations (WASM SIMD proposal, 0xFD prefix)
        // ========================================================================
        V128Const { value } => {
            let mut bytes = [0u8; 16];
            bytes.copy_from_slice(value.bytes());
            Some(WasmOp::V128Const(bytes))
        }
        V128Load { memarg } => Some(WasmOp::V128Load {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        V128Store { memarg } => Some(WasmOp::V128Store {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),

        // v128 bitwise
        V128And => Some(WasmOp::V128And),
        V128Or => Some(WasmOp::V128Or),
        V128Xor => Some(WasmOp::V128Xor),
        V128Not => Some(WasmOp::V128Not),
        V128AndNot => Some(WasmOp::V128AndNot),

        // i8x16
        I8x16Add => Some(WasmOp::I8x16Add),
        I8x16Sub => Some(WasmOp::I8x16Sub),
        I8x16Neg => Some(WasmOp::I8x16Neg),
        I8x16Eq => Some(WasmOp::I8x16Eq),
        I8x16Ne => Some(WasmOp::I8x16Ne),
        I8x16LtS => Some(WasmOp::I8x16LtS),
        I8x16LtU => Some(WasmOp::I8x16LtU),
        I8x16GtS => Some(WasmOp::I8x16GtS),
        I8x16GtU => Some(WasmOp::I8x16GtU),
        I8x16LeS => Some(WasmOp::I8x16LeS),
        I8x16LeU => Some(WasmOp::I8x16LeU),
        I8x16GeS => Some(WasmOp::I8x16GeS),
        I8x16GeU => Some(WasmOp::I8x16GeU),
        I8x16Splat => Some(WasmOp::I8x16Splat),
        I8x16ExtractLaneS { lane } => Some(WasmOp::I8x16ExtractLaneS(*lane)),
        I8x16ExtractLaneU { lane } => Some(WasmOp::I8x16ExtractLaneU(*lane)),
        I8x16ReplaceLane { lane } => Some(WasmOp::I8x16ReplaceLane(*lane)),
        I8x16Shuffle { lanes } => Some(WasmOp::I8x16Shuffle(*lanes)),
        I8x16Swizzle => Some(WasmOp::I8x16Swizzle),

        // i16x8
        I16x8Add => Some(WasmOp::I16x8Add),
        I16x8Sub => Some(WasmOp::I16x8Sub),
        I16x8Mul => Some(WasmOp::I16x8Mul),
        I16x8Neg => Some(WasmOp::I16x8Neg),
        I16x8Eq => Some(WasmOp::I16x8Eq),
        I16x8Ne => Some(WasmOp::I16x8Ne),
        I16x8LtS => Some(WasmOp::I16x8LtS),
        I16x8LtU => Some(WasmOp::I16x8LtU),
        I16x8GtS => Some(WasmOp::I16x8GtS),
        I16x8GtU => Some(WasmOp::I16x8GtU),
        I16x8LeS => Some(WasmOp::I16x8LeS),
        I16x8LeU => Some(WasmOp::I16x8LeU),
        I16x8GeS => Some(WasmOp::I16x8GeS),
        I16x8GeU => Some(WasmOp::I16x8GeU),
        I16x8Splat => Some(WasmOp::I16x8Splat),
        I16x8ExtractLaneS { lane } => Some(WasmOp::I16x8ExtractLaneS(*lane)),
        I16x8ExtractLaneU { lane } => Some(WasmOp::I16x8ExtractLaneU(*lane)),
        I16x8ReplaceLane { lane } => Some(WasmOp::I16x8ReplaceLane(*lane)),

        // i32x4
        I32x4Add => Some(WasmOp::I32x4Add),
        I32x4Sub => Some(WasmOp::I32x4Sub),
        I32x4Mul => Some(WasmOp::I32x4Mul),
        I32x4Neg => Some(WasmOp::I32x4Neg),
        I32x4Eq => Some(WasmOp::I32x4Eq),
        I32x4Ne => Some(WasmOp::I32x4Ne),
        I32x4LtS => Some(WasmOp::I32x4LtS),
        I32x4LtU => Some(WasmOp::I32x4LtU),
        I32x4GtS => Some(WasmOp::I32x4GtS),
        I32x4GtU => Some(WasmOp::I32x4GtU),
        I32x4LeS => Some(WasmOp::I32x4LeS),
        I32x4LeU => Some(WasmOp::I32x4LeU),
        I32x4GeS => Some(WasmOp::I32x4GeS),
        I32x4GeU => Some(WasmOp::I32x4GeU),
        I32x4Splat => Some(WasmOp::I32x4Splat),
        I32x4ExtractLane { lane } => Some(WasmOp::I32x4ExtractLane(*lane)),
        I32x4ReplaceLane { lane } => Some(WasmOp::I32x4ReplaceLane(*lane)),

        // i64x2
        I64x2Add => Some(WasmOp::I64x2Add),
        I64x2Sub => Some(WasmOp::I64x2Sub),
        I64x2Mul => Some(WasmOp::I64x2Mul),
        I64x2Neg => Some(WasmOp::I64x2Neg),
        I64x2Eq => Some(WasmOp::I64x2Eq),
        I64x2Ne => Some(WasmOp::I64x2Ne),
        I64x2LtS => Some(WasmOp::I64x2LtS),
        I64x2GtS => Some(WasmOp::I64x2GtS),
        I64x2LeS => Some(WasmOp::I64x2LeS),
        I64x2GeS => Some(WasmOp::I64x2GeS),
        I64x2Splat => Some(WasmOp::I64x2Splat),
        I64x2ExtractLane { lane } => Some(WasmOp::I64x2ExtractLane(*lane)),
        I64x2ReplaceLane { lane } => Some(WasmOp::I64x2ReplaceLane(*lane)),

        // === Scalar f32 (GI-FPU-002 phase 1, #619/#369) ===
        // Un-dropped so the FPU targets (cortex-m4f/m7/m7dp) can route these to
        // the VFP selector arms in `select_with_stack`. The FPU gate lives at
        // the selector/validate layer (`requires_fpu()` + `set_target`): on a
        // non-FPU target (m0/m3/r5) these still honest-reject. f64 stays dropped
        // (phase 2 — M7DP D-registers). Only the wired scope is un-dropped; the
        // rest of the scalar f32 surface (abs/neg/sqrt/min/max/…) still falls to
        // `_ => None` and loud-skips its function until phase 1b wires it.
        F32Add => Some(WasmOp::F32Add),
        F32Sub => Some(WasmOp::F32Sub),
        F32Mul => Some(WasmOp::F32Mul),
        F32Div => Some(WasmOp::F32Div),
        F32Eq => Some(WasmOp::F32Eq),
        F32Ne => Some(WasmOp::F32Ne),
        F32Lt => Some(WasmOp::F32Lt),
        F32Le => Some(WasmOp::F32Le),
        F32Gt => Some(WasmOp::F32Gt),
        F32Ge => Some(WasmOp::F32Ge),
        F32Const { value } => Some(WasmOp::F32Const(f32::from_bits(value.bits()))),
        // #708 (phase 1b): `f32.load` un-dropped. The selector lowers it as the
        // proven `i32.load` address sequence (`[R11,idx]`→absolute-base rewrite +
        // bounds guard) into a core register, then a bit-exact `VMOV Sd,Rd`
        // (reinterpret) — a VLDR loads the same 4 bytes, so the bit pattern is
        // identical.
        F32Load { memarg } => Some(WasmOp::F32Load {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        // #719 (phase 1b): `f32.store` — the VFP-store twin of `f32.load`. The
        // selector moves the S-register value into a core register (`VMOV Rn,Sn`,
        // a reinterpret) and reuses the PROVEN `i32.store` address path; a VSTR
        // would write the same 4 bytes, so the stored word is bit-exact. (falcon
        // has 10 f32.store functions, #719.)
        F32Store { memarg } => Some(WasmOp::F32Store {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        // #719 (phase 1b): scalar f32 sign-family math — `VABS.F32` / `VNEG.F32`
        // and the `copysign` sign-bit splice. Pure single-precision VFP, no
        // numeric approximation; bit-exact across ±0.0 / NaN-sign / ±inf.
        F32Abs => Some(WasmOp::F32Abs),
        F32Neg => Some(WasmOp::F32Neg),
        F32Copysign => Some(WasmOp::F32Copysign),
        // #538 m4: f32.sqrt / f32.min / f32.max un-dropped. sqrt is a single
        // IEEE-754 VSQRT/FSQRT everywhere (sqrt of a negative ⇒ quiet NaN,
        // never traps — exactly WASM). min/max lower on aarch64 (A64 FMIN/FMAX
        // = IEEE 754-2019 minimum/maximum ≡ WASM NaN-propagation + -0<+0);
        // ARM32 LOUD-declines them (its legacy compare-select pseudo-op is
        // NaN/±0-wrong — see the selector's F32Min/F32Max reject arm) and
        // RV32 loud-declines all floats.
        F32Sqrt => Some(WasmOp::F32Sqrt),
        F32Min => Some(WasmOp::F32Min),
        F32Max => Some(WasmOp::F32Max),
        // v0.54 L2 (#851): the f32 rounding family un-dropped, exactly like
        // min/max above and for the same reason — aarch64 lowers each as ONE
        // mode-pinned `FRINT{P,M,Z,N}` (`nearest` = FRINTN = ties-to-EVEN, WASM
        // §4.3.3), so keeping them at `_ => None` would loud-SKIP whole
        // functions the A64 backend compiles correctly.
        //
        // ARM32 LOUD-DECLINES all four: its legacy `ArmOp::F32{Ceil,Floor,
        // Trunc,Nearest}` pseudo-op is an FPSCR-RMode + `VCVT.S32.F32` +
        // `VCVT.F32.S32` ROUND-TRIP THROUGH A 32-BIT INTEGER, which is not
        // WASM-correct outside i32 range: VCVT saturates, so `ceil(1e30)` would
        // yield 2147483648.0, `ceil(±inf)` a finite bound and `ceil(NaN)` 0.0,
        // where WASM returns 1e30 / ±inf / NaN. That is the #709
        // "more-total-than-WASM" class, latent only because the op was
        // undecodable — the selector reject arm keeps it latent (a real
        // `VRINT{P,M,Z,N}.F32` twin of the shipping F64 path is a later
        // increment). RV32 has no floats and declines everything.
        F32Ceil => Some(WasmOp::F32Ceil),
        F32Floor => Some(WasmOp::F32Floor),
        F32Trunc => Some(WasmOp::F32Trunc),
        F32Nearest => Some(WasmOp::F32Nearest),
        // #708 (phase 1b): the f32<->i32 bit-casts. Pure `VMOV` between a core
        // register and a single-precision S-register — no numeric conversion.
        F32ReinterpretI32 => Some(WasmOp::F32ReinterpretI32),
        I32ReinterpretF32 => Some(WasmOp::I32ReinterpretF32),
        // #851 (GI-FPU-001): the f64<->i64 bit-casts, the 64-bit twins of the
        // pair above. The WasmOp variants already existed and every backend
        // that lowers f64 has a lowering (ARM: `ArmOp::{F64ReinterpretI64,
        // I64ReinterpretF64}` VFP moves; aarch64: `fmov d,x` / `fmov x,d`);
        // they were merely never DECODED, so they globally declined. Backends
        // without an f64 lowering (RV32) still loud-decline downstream — this
        // only un-drops the op at decode.
        F64ReinterpretI64 => Some(WasmOp::F64ReinterpretI64),
        I64ReinterpretF64 => Some(WasmOp::I64ReinterpretF64),
        F32ConvertI32S => Some(WasmOp::F32ConvertI32S),
        F32ConvertI32U => Some(WasmOp::F32ConvertI32U),
        I32TruncF32S => Some(WasmOp::I32TruncF32S),
        I32TruncF32U => Some(WasmOp::I32TruncF32U),
        // #869: the 64-bit integer<->float conversion family — previously all
        // dropped here (`_ => None`), which loud-skipped every function using
        // them (3 of 5 falcon cascade stages at their public entry points).
        // ARMv7E-M VFP has no 64-bit-integer<->float instruction (VCVT on
        // FPv4-SP/FPv5-D16 encodes only S32/U32 <-> F32/F64), so the ARM32
        // lowering is a self-contained multi-step expansion on cortex-m7dp
        // (see `try_lower_f32`/`try_lower_f64`); the TRAPPING trunc forms
        // carry the #709-class i64 domain guard (WASM §4.3.3 requires a trap
        // on NaN/out-of-range — the saturating decompose alone would be a
        // silent miscompile). Backends without the machinery (RV32, aarch64's
        // current subset, single-precision ARM) still loud-decline downstream.
        F32ConvertI64S => Some(WasmOp::F32ConvertI64S),
        F32ConvertI64U => Some(WasmOp::F32ConvertI64U),
        I64TruncF32S => Some(WasmOp::I64TruncF32S),
        I64TruncF32U => Some(WasmOp::I64TruncF32U),
        // #782a: the nontrapping trunc_sat family (0xFC-prefixed,
        // saturating-float-to-int proposal) — TOTAL ops (§4.3.2: NaN → 0,
        // out-of-range saturates to INT_MIN/INT_MAX, no traps). Un-dropped so
        // the selectors see them: ARM32 lowers the i32-target forms as a bare
        // VCVT (round-toward-zero VCVT already saturates and gives 0 for NaN —
        // exactly trunc_sat, the very behavior the #709 guard exists to keep
        // away from the TRAPPING forms); aarch64 lowers all eight via
        // FCVTZS/FCVTZU. The i64-target forms LOUD-decline on 32-bit ARM (no
        // i64 register-pair conversion path) and RV32 (no floats at all).
        I32TruncSatF32S => Some(WasmOp::I32TruncSatF32S),
        I32TruncSatF32U => Some(WasmOp::I32TruncSatF32U),
        I64TruncSatF32S => Some(WasmOp::I64TruncSatF32S),
        I64TruncSatF32U => Some(WasmOp::I64TruncSatF32U),

        // === Scalar f64 (GI-FPU-002 phase 2, #369) ===
        // Un-dropped for the DOUBLE-precision FPU target (cortex-m7dp D0..D15);
        // the capability gate lives in `select_with_stack`'s preamble — any
        // f64 op on m4f/m7 (single-precision) or m0/m3/r5 (no FPU) still
        // honest-rejects its function. Exactly this set is lowered by
        // `try_lower_f64` + the `F64Load`/`F64Store` selector arms; the rest
        // of the f64 surface (min/max/copysign/rounding/i64<->f64/…) stays at
        // `_ => None` (loud-skip) until a later increment wires it.
        F64Const { value } => Some(WasmOp::F64Const(f64::from_bits(value.bits()))),
        F64PromoteF32 => Some(WasmOp::F64PromoteF32),
        F64Add => Some(WasmOp::F64Add),
        F64Sub => Some(WasmOp::F64Sub),
        F64Mul => Some(WasmOp::F64Mul),
        F64Div => Some(WasmOp::F64Div),
        F64Abs => Some(WasmOp::F64Abs),
        F64Neg => Some(WasmOp::F64Neg),
        F64Sqrt => Some(WasmOp::F64Sqrt),
        F64Eq => Some(WasmOp::F64Eq),
        F64Ne => Some(WasmOp::F64Ne),
        F64Lt => Some(WasmOp::F64Lt),
        F64Le => Some(WasmOp::F64Le),
        F64Gt => Some(WasmOp::F64Gt),
        F64Ge => Some(WasmOp::F64Ge),
        F64Load { memarg } => Some(WasmOp::F64Load {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        F64Store { memarg } => Some(WasmOp::F64Store {
            offset: memarg.offset as u32,
            align: memarg.align as u32,
        }),
        // GI-FPU-002 phase 3 (#369): the f64 op tail — rounding via single
        // VRINT{P,M,Z,N}.F64 (FPv5), min/max via VMINNM/VMAXNM + the
        // NaN-propagating fix-up, copysign via the VABS/conditional-VNEG
        // splice, f32.demote_f64 / i32<->f64 conversions via VCVT
        // (i32.trunc_f64_* carries the #709 trap-on-out-of-range domain
        // guard). Still m7dp-only (the selector preamble honest-rejects any
        // f64 op elsewhere). The i64<->f64 reinterprets were un-dropped by
        // #851 and the i64<->f64 conversions by #869 (below).
        F64Ceil => Some(WasmOp::F64Ceil),
        F64Floor => Some(WasmOp::F64Floor),
        F64Trunc => Some(WasmOp::F64Trunc),
        F64Nearest => Some(WasmOp::F64Nearest),
        F64Min => Some(WasmOp::F64Min),
        F64Max => Some(WasmOp::F64Max),
        F64Copysign => Some(WasmOp::F64Copysign),
        F32DemoteF64 => Some(WasmOp::F32DemoteF64),
        F64ConvertI32S => Some(WasmOp::F64ConvertI32S),
        F64ConvertI32U => Some(WasmOp::F64ConvertI32U),
        I32TruncF64S => Some(WasmOp::I32TruncF64S),
        I32TruncF64U => Some(WasmOp::I32TruncF64U),
        // #869 (+#756): the f64 half of the 64-bit integer<->float family —
        // i64->f64 exact two-word VCVT+scale+add, i64.trunc_f64_* via the
        // #709-class i64 domain guard + the #782 word-decompose. See the f32
        // group above for the family story.
        F64ConvertI64S => Some(WasmOp::F64ConvertI64S),
        F64ConvertI64U => Some(WasmOp::F64ConvertI64U),
        I64TruncF64S => Some(WasmOp::I64TruncF64S),
        I64TruncF64U => Some(WasmOp::I64TruncF64U),
        // #782a: f64-source trunc_sat twins (see the f32 group above). falcon
        // v1.123 carries 7× i32.trunc_sat_f64_s — the m7dp double-precision
        // VCVT twins lower the i32-target forms; i64 targets loud-decline.
        I32TruncSatF64S => Some(WasmOp::I32TruncSatF64S),
        I32TruncSatF64U => Some(WasmOp::I32TruncSatF64U),
        I64TruncSatF64S => Some(WasmOp::I64TruncSatF64S),
        I64TruncSatF64U => Some(WasmOp::I64TruncSatF64U),

        // f32x4
        F32x4Add => Some(WasmOp::F32x4Add),
        F32x4Sub => Some(WasmOp::F32x4Sub),
        F32x4Mul => Some(WasmOp::F32x4Mul),
        F32x4Div => Some(WasmOp::F32x4Div),
        F32x4Abs => Some(WasmOp::F32x4Abs),
        F32x4Neg => Some(WasmOp::F32x4Neg),
        F32x4Sqrt => Some(WasmOp::F32x4Sqrt),
        F32x4Eq => Some(WasmOp::F32x4Eq),
        F32x4Ne => Some(WasmOp::F32x4Ne),
        F32x4Lt => Some(WasmOp::F32x4Lt),
        F32x4Le => Some(WasmOp::F32x4Le),
        F32x4Gt => Some(WasmOp::F32x4Gt),
        F32x4Ge => Some(WasmOp::F32x4Ge),
        F32x4Splat => Some(WasmOp::F32x4Splat),
        F32x4ExtractLane { lane } => Some(WasmOp::F32x4ExtractLane(*lane)),
        F32x4ReplaceLane { lane } => Some(WasmOp::F32x4ReplaceLane(*lane)),

        // Other operators not yet supported
        _ => None,
    }
}

#[cfg(test)]
mod tests {

    // RQ-91-COMPEXPORTS (#1191): shape 4 of the lane's oracle — two core
    // modules in one component. Before the refusal, the flattened decode
    // named the body `i32.const 2` as `g` (wasmtime: g() = 101).
    const COMPONENT_1191: &str = r#"(component
      (core module $A (func (export "f") (result i32) i32.const 1))
      (core module $B
        (import "x" "f" (func $f (result i32)))
        (func (result i32) i32.const 2)
        (func (export "g") (result i32) call $f i32.const 100 i32.add))
      (core instance $a (instantiate $A))
      (core instance $b (instantiate $B (with "x" (instance $a))))
      (func $g (result u32) (canon lift (core func $b "g")))
      (export "g" (func $g)))"#;

    #[test]
    fn component_1191_refused_by_decode_wasm_module() {
        let wasm = wat::parse_str(COMPONENT_1191).expect("component parses");
        let err = decode_wasm_module(&wasm).expect_err("a component must be refused");
        let msg = format!("{err:#}");
        assert!(msg.contains("WebAssembly COMPONENT"), "{msg}");
        assert!(msg.contains("#1191"), "{msg}");
        assert!(msg.contains("meld fuse"), "{msg}");
    }

    #[test]
    fn component_1191_refused_by_decode_wasm_functions() {
        let wasm = wat::parse_str(COMPONENT_1191).expect("component parses");
        let err = decode_wasm_functions(&wasm).expect_err("a component must be refused");
        assert!(format!("{err:#}").contains("#1191"));
    }

    // #1207: the issue's module. The `br_if` pops the only value the loop's
    // `(result i32)` needs, so the loop's end is reached with an empty stack.
    const INVALID_1207: &str = r#"(module
      (func (export "cu_add_tee") (param i32) (result i32) (local i32)
        (loop (result i32)
          local.get 1 i32.const 1 i32.add local.tee 1
          local.get 0 i32.lt_s
          br_if 0)))"#;

    #[test]
    fn invalid_module_1207_refused_by_both_decode_entry_points() {
        let wasm = wat::parse_str(INVALID_1207).expect("well-formed text");
        for err in [
            decode_wasm_module(&wasm).map(|_| ()).expect_err("refused"),
            decode_wasm_functions(&wasm)
                .map(|_| ())
                .expect_err("refused"),
            validate_core_module(&wasm).expect_err("refused"),
        ] {
            let msg = format!("{err:#}");
            assert!(msg.contains(INVALID_MODULE_NEEDLE), "{msg}");
            // The validator's own words, not a paraphrase.
            assert!(msg.contains("type mismatch"), "{msg}");
            assert!(msg.contains("#1207"), "{msg}");
        }
    }

    #[test]
    fn validation_feature_set_1207_is_wasm3_plus_custom_page_sizes() {
        // Accepted on purpose (#1315/#1441): valid only with the
        // custom-page-sizes proposal on.
        let pagesize = wat::parse_str("(module (memory 1 (pagesize 1)))").expect("parses");
        validate_core_module(&pagesize).expect("custom page sizes validate");
        // WebAssembly 3.0: multi-memory and memory64 validate (synth declines
        // memory64 later, by name, #1209 — validity is not acceptance).
        let wasm3 = wat::parse_str("(module (memory 1) (memory i64 1))").expect("parses");
        validate_core_module(&wasm3).expect("wasm 3.0 validates");
        // A post-3.0 proposal synth does not claim is NOT valid input, though
        // the decode parser's own feature set would read it.
        let wide = wat::parse_str(
            "(module (func (param i64 i64 i64 i64) (result i64 i64)
               local.get 0 local.get 1 local.get 2 local.get 3 i64.add128))",
        )
        .expect("parses");
        let msg = format!("{:#}", validate_core_module(&wide).expect_err("refused"));
        assert!(msg.contains(INVALID_MODULE_NEEDLE), "{msg}");
        // An in-flight proposal relaxes a 3.0 typing rule: a tag with a
        // result is invalid WebAssembly 3.0 and valid under stack-switching.
        let tag = wat::parse_str("(module (tag (result i32)))").expect("parses");
        assert!(validate_core_module(&tag).is_err());
        assert!(
            wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
                .validate_all(&tag)
                .is_ok(),
            "control: `all()` accepts it, which is why the set is an allow-list"
        );
    }

    #[test]
    fn component_1191_core_module_twin_still_decodes() {
        // Paired control: the same bodies as ONE core module are accepted,
        // and `g` is the body that calls `f` and adds 100.
        let wasm = wat::parse_str(
            r#"(module
              (func $f (export "f") (result i32) i32.const 1)
              (func (result i32) i32.const 2)
              (func (export "g") (result i32) call $f i32.const 100 i32.add))"#,
        )
        .expect("core module parses");
        assert!(refuse_component_encoding(&wasm).is_ok());
        let m = decode_wasm_module(&wasm).expect("core module decodes");
        let g = m
            .functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("g"))
            .expect("g exported");
        assert_eq!(g.index, 2);
        assert!(g.ops.contains(&WasmOp::Call(0)), "{:?}", g.ops);
    }
    use super::*;

    // ---- #1441: the declared page size, and the TWIN (initial/max) ----------
    //
    // Both getters had ZERO assertions before this lane, which is how a twin
    // diverges silently. Every case below asserts BOTH, over the same memory,
    // so a change to one of them cannot stay invisible.

    fn mem(pages: u32, max: Option<u32>, log2: Option<u32>) -> WasmMemory {
        WasmMemory {
            index: 0,
            initial_pages: pages,
            max_pages: max,
            shared: false,
            memory64: false,
            page_size_log2: log2,
        }
    }

    #[test]
    fn undeclared_page_size_is_64_kib_on_both_twins() {
        let m = mem(3, Some(5), None);
        assert_eq!(m.page_bytes(), 65536);
        assert_eq!(m.initial_bytes(), 3 * 65536);
        assert_eq!(m.max_bytes(), 5 * 65536);
    }

    #[test]
    fn pagesize_65536_is_identical_to_undeclared_on_both_twins() {
        // The proposal's other legal value equals the default, so declaring it
        // must be byte-identical to not declaring it — that equality is what
        // proves the field is READ rather than merely branched on.
        let declared = mem(3, Some(5), Some(16));
        let implied = mem(3, Some(5), None);
        assert_eq!(declared.page_bytes(), implied.page_bytes());
        assert_eq!(declared.initial_bytes(), implied.initial_bytes());
        assert_eq!(declared.max_bytes(), implied.max_bytes());
    }

    #[test]
    fn pagesize_1_is_byte_granular_on_both_twins() {
        // THE CAPABILITY (#1441). gale's board: two ~20 KiB tenants in a
        // G474's 96 KiB, which 64 KiB-page granularity cannot express at all.
        let m = mem(20000, Some(20000), Some(0));
        assert_eq!(m.page_bytes(), 1);
        assert_eq!(m.initial_bytes(), 20000, "initial must be the BYTE count");
        assert_eq!(m.max_bytes(), 20000, "max must be the BYTE count too");
        // And the pre-fix answer must no longer be produced by either twin.
        assert_ne!(m.initial_bytes(), 20000 * 65536);
        assert_ne!(m.max_bytes(), 20000 * 65536);
    }

    #[test]
    fn max_defaults_to_initial_under_a_custom_page_size() {
        // `max_pages: None` is the branch unique to `max_bytes`, so it is the
        // one place the twins legitimately differ in CODE and must still agree
        // in ANSWER.
        let m = mem(777, None, Some(0));
        assert_eq!(m.initial_bytes(), 777);
        assert_eq!(m.max_bytes(), 777, "max falls back to initial, in BYTES");
    }

    #[test]
    fn a_malformed_page_size_log2_saturates_rather_than_panicking() {
        // synth-core is PUBLISHED and the refusal deliberately lives in the CLI
        // (gale, #1145), so a library caller can reach these getters with a
        // log2 no refusal has filtered. `1u32 << 40` would panic in debug and
        // wrap in release; both are worse answers than a saturated one.
        let m = mem(2, Some(2), Some(40));
        assert_eq!(m.page_bytes(), u32::MAX);
        assert_eq!(m.initial_bytes(), u32::MAX, "saturates, does not wrap");
        assert_eq!(m.max_bytes(), u32::MAX);
    }

    #[test]
    fn a_page_count_that_would_overflow_saturates_on_both_twins() {
        // Pre-existing hazard, not introduced here: `initial_pages * 65536`
        // wrapped in release for any count above 65535. Saturating is a strictly
        // better answer and it is asserted so it cannot regress to wrapping.
        let m = mem(70000, Some(70000), None);
        assert_eq!(m.initial_bytes(), u32::MAX);
        assert_eq!(m.max_bytes(), u32::MAX);
    }

    #[test]
    fn initial_bytes_u64_is_exact_where_initial_bytes_saturates_1826() {
        // 65536 pages is legal wasm (the full 4 GiB): the u32 reading is one
        // byte short, the u64 one is the memory's size.
        let m = mem(65536, None, None);
        assert_eq!(m.initial_bytes(), u32::MAX);
        assert_eq!(m.initial_bytes_u64(), 1u64 << 32);
        // Below the saturation point the two agree.
        let m = mem(65535, None, None);
        assert_eq!(m.initial_bytes_u64(), u64::from(m.initial_bytes()));
        let m = mem(20000, None, Some(0));
        assert_eq!(m.initial_bytes_u64(), 20000);
    }

    #[test]
    fn test_decode_simple_add() {
        let wat = r#"
            (module
                (func (export "add") (param i32 i32) (result i32)
                    local.get 0
                    local.get 1
                    i32.add
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert_eq!(functions[0].index, 0);
        assert_eq!(functions[0].export_name, Some("add".to_string()));
        assert_eq!(
            functions[0].ops,
            vec![
                WasmOp::LocalGet(0),
                WasmOp::LocalGet(1),
                WasmOp::I32Add,
                WasmOp::End
            ]
        );
    }

    /// #782a: the 0xFC-prefixed trunc_sat family must DECODE (it was
    /// previously unmapped → the whole function loud-skipped as
    /// "unsupported operator", the falcon #782 `ts32`/`ts64` class). All
    /// eight forms must surface as their `WasmOp` variants so the selectors
    /// can lower (ARM32 i32-targets, aarch64 all) or LOUD-decline (ARM32
    /// i64-targets, RV32) per backend.
    #[test]
    fn test_decode_trunc_sat_family() {
        let wat = r#"
            (module
                (func (export "ts") (param f32 f64) (result i32)
                    (i32.trunc_sat_f32_s (local.get 0))
                    (i32.trunc_sat_f32_u (local.get 0))
                    i32.add
                    (i32.trunc_sat_f64_s (local.get 1))
                    i32.add
                    (i32.trunc_sat_f64_u (local.get 1))
                    i32.add
                    (i32.wrap_i64 (i64.trunc_sat_f32_s (local.get 0)))
                    i32.add
                    (i32.wrap_i64 (i64.trunc_sat_f32_u (local.get 0)))
                    i32.add
                    (i32.wrap_i64 (i64.trunc_sat_f64_s (local.get 1)))
                    i32.add
                    (i32.wrap_i64 (i64.trunc_sat_f64_u (local.get 1)))
                    i32.add
                )
            )
        "#;
        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");
        assert_eq!(functions.len(), 1);
        let f = &functions[0];
        assert!(
            f.unsupported.is_none(),
            "trunc_sat must decode, not loud-skip: {:?}",
            f.unsupported
        );
        for want in [
            WasmOp::I32TruncSatF32S,
            WasmOp::I32TruncSatF32U,
            WasmOp::I32TruncSatF64S,
            WasmOp::I32TruncSatF64U,
            WasmOp::I64TruncSatF32S,
            WasmOp::I64TruncSatF32U,
            WasmOp::I64TruncSatF64S,
            WasmOp::I64TruncSatF64U,
        ] {
            assert!(
                f.ops.contains(&want),
                "decoded ops must contain {want:?}: {:?}",
                f.ops
            );
        }
    }

    /// #204 regression: `i64.extend_i32_u`, `i64.extend_i32_s` and
    /// `i32.wrap_i64` must DECODE (they were previously unmapped → silently
    /// dropped by `convert_operator`, leaving an i32 value as a 64-bit operand
    /// with a garbage high half — the root cause of gale's miscompiled
    /// `(new_count << 32)` pack). The decoder must surface all three.
    #[test]
    fn test_decode_i64_i32_width_conversions() {
        let wat = r#"
            (module
                (func (export "conv") (param i32 i64) (result i32)
                    local.get 0
                    i64.extend_i32_u
                    local.get 0
                    i64.extend_i32_s
                    i64.add
                    local.get 1
                    i64.add
                    i32.wrap_i64
                )
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let functions = decode_wasm_functions(&wasm).expect("decode");
        let ops = &functions[0].ops;
        assert!(
            ops.contains(&WasmOp::I64ExtendI32U),
            "i64.extend_i32_u must decode (not be dropped): {ops:?}"
        );
        assert!(
            ops.contains(&WasmOp::I64ExtendI32S),
            "i64.extend_i32_s must decode (not be dropped): {ops:?}"
        );
        assert!(
            ops.contains(&WasmOp::I32WrapI64),
            "i32.wrap_i64 must decode (not be dropped): {ops:?}"
        );
    }

    /// #204 WAKE-path regression: `br_table` must DECODE (it was unmapped in
    /// `convert_operator` → silently dropped, so the selector emitted no index
    /// dispatch and every `br_table` fell through to target 0 — gale's binary
    /// semaphore never took its WAKE branch). Targets + default are preserved.
    #[test]
    fn test_decode_br_table() {
        let wat = r#"
            (module
                (func (export "bt") (param i32) (result i32)
                    (block (block (block
                        local.get 0
                        br_table 2 0 1 2)
                      i32.const 30 return)
                      i32.const 20 return)
                    i32.const 10))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let functions = decode_wasm_functions(&wasm).expect("decode");
        let bt = functions[0]
            .ops
            .iter()
            .find_map(|o| match o {
                WasmOp::BrTable { targets, default } => Some((targets.clone(), *default)),
                _ => None,
            })
            .expect("br_table must decode (not be dropped)");
        assert_eq!(bt.0, vec![2, 0, 1], "br_table targets preserved in order");
        assert_eq!(bt.1, 2, "br_table default preserved");
    }

    #[test]
    fn test_decode_arithmetic() {
        let wat = r#"
            (module
                (func (export "calc") (result i32)
                    i32.const 5
                    i32.const 3
                    i32.mul
                    i32.const 2
                    i32.add
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert_eq!(functions[0].export_name, Some("calc".to_string()));
        assert_eq!(
            functions[0].ops,
            vec![
                WasmOp::I32Const(5),
                WasmOp::I32Const(3),
                WasmOp::I32Mul,
                WasmOp::I32Const(2),
                WasmOp::I32Add,
                WasmOp::End,
            ]
        );
    }

    #[test]
    fn test_decode_multi_function_module() {
        let wat = r#"
            (module
                (func $helper)
                (func (export "add") (param i32 i32) (result i32)
                    local.get 0
                    local.get 1
                    i32.add
                )
                (func (export "sub") (param i32 i32) (result i32)
                    local.get 0
                    local.get 1
                    i32.sub
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 3);
        assert_eq!(functions[0].index, 0);
        assert_eq!(functions[0].export_name, None);
        assert_eq!(functions[1].index, 1);
        assert_eq!(functions[1].export_name, Some("add".to_string()));
        assert_eq!(functions[2].index, 2);
        assert_eq!(functions[2].export_name, Some("sub".to_string()));
    }

    #[test]
    fn test_decode_module_with_imports() {
        let wat = r#"
            (module
                (import "env" "log" (func $log (param i32)))
                (import "env" "memory" (memory 1))
                (func (export "run") (param i32)
                    local.get 0
                    call 0
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let module = decode_wasm_module(&wasm).expect("Failed to decode");

        // Should have 2 imports (1 func, 1 memory)
        assert_eq!(module.imports.len(), 2);
        assert_eq!(module.num_imported_funcs, 1);

        // First import is the function
        assert_eq!(module.imports[0].module, "env");
        assert_eq!(module.imports[0].name, "log");
        assert!(matches!(module.imports[0].kind, ImportKind::Function(_)));

        // Second import is memory
        assert_eq!(module.imports[1].module, "env");
        assert_eq!(module.imports[1].name, "memory");
        assert_eq!(module.imports[1].kind, ImportKind::Memory);

        // Should have 1 local function (index 1, because import is index 0)
        assert_eq!(module.functions.len(), 1);
        assert_eq!(module.functions[0].index, 1);
        assert_eq!(module.functions[0].export_name, Some("run".to_string()));
    }

    #[test]
    fn test_find_function_by_export_name() {
        let wat = r#"
            (module
                (func $helper)
                (func (export "add") (param i32 i32) (result i32)
                    local.get 0
                    local.get 1
                    i32.add
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        let add_func = functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("add"))
            .expect("Should find 'add' function");

        assert_eq!(add_func.index, 1);
        assert!(add_func.ops.contains(&WasmOp::I32Add));
    }

    #[test]
    fn test_decode_subword_loads() {
        let wat = r#"
            (module
                (memory 1)
                (func (export "test") (param i32) (result i32)
                    local.get 0
                    i32.load8_u
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::I32Load8U {
            offset: 0,
            align: 0,
        }));
    }

    #[test]
    fn test_decode_subword_stores() {
        let wat = r#"
            (module
                (memory 1)
                (func (export "test") (param i32 i32)
                    local.get 0
                    local.get 1
                    i32.store8
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::I32Store8 {
            offset: 0,
            align: 0,
        }));
    }

    #[test]
    fn test_decode_memory_size_grow() {
        let wat = r#"
            (module
                (memory 1)
                (func (export "test") (result i32)
                    memory.size
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::MemorySize(0)));
    }

    #[test]
    fn test_decode_memory_grow() {
        let wat = r#"
            (module
                (memory 1)
                (func (export "test") (param i32) (result i32)
                    local.get 0
                    memory.grow
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::MemoryGrow(0)));
    }

    #[test]
    fn test_decode_bulk_memory_374() {
        // #374: memory.copy / memory.fill on the single linear memory decode to
        // the new WasmOp variants (was `_ => None` -> loud-skip).
        let wat = r#"
            (module
                (memory 1)
                (func (export "cpy") (param i32 i32 i32)
                    local.get 0 local.get 1 local.get 2 memory.copy)
                (func (export "fil") (param i32 i32 i32)
                    local.get 0 local.get 1 local.get 2 memory.fill)
            )
        "#;
        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");
        assert_eq!(functions.len(), 2);
        assert!(functions[0].ops.contains(&WasmOp::MemoryCopy));
        assert!(functions[1].ops.contains(&WasmOp::MemoryFill));
        // Neither function is flagged unsupported (they now lower).
        assert!(functions[0].unsupported.is_none());
        assert!(functions[1].unsupported.is_none());
    }

    #[test]
    fn test_decode_i64_subword_loads() {
        let wat = r#"
            (module
                (memory 1)
                (func (export "test") (param i32) (result i64)
                    local.get 0
                    i64.load8_s
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::I64Load8S {
            offset: 0,
            align: 0,
        }));
    }

    #[test]
    fn test_decode_all_subword_memory_ops() {
        // Test that all sub-word operations are decoded from WAT
        let wat = r#"
            (module
                (memory 1)
                (func (export "test") (param i32)
                    ;; i32 sub-word loads
                    local.get 0
                    i32.load8_s
                    drop
                    local.get 0
                    i32.load8_u
                    drop
                    local.get 0
                    i32.load16_s
                    drop
                    local.get 0
                    i32.load16_u
                    drop

                    ;; i32 sub-word stores
                    local.get 0
                    i32.const 42
                    i32.store8
                    local.get 0
                    i32.const 42
                    i32.store16

                    ;; i64 sub-word loads
                    local.get 0
                    i64.load8_s
                    drop
                    local.get 0
                    i64.load8_u
                    drop
                    local.get 0
                    i64.load16_s
                    drop
                    local.get 0
                    i64.load16_u
                    drop
                    local.get 0
                    i64.load32_s
                    drop
                    local.get 0
                    i64.load32_u
                    drop

                    ;; i64 sub-word stores
                    local.get 0
                    i64.const 42
                    i64.store8
                    local.get 0
                    i64.const 42
                    i64.store16
                    local.get 0
                    i64.const 42
                    i64.store32
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        let ops = &functions[0].ops;

        // Verify i32 sub-word ops are present
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I32Load8S { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I32Load8U { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I32Load16S { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I32Load16U { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I32Store8 { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I32Store16 { .. })));

        // Verify i64 sub-word ops are present
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Load8S { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Load8U { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Load16S { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Load16U { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Load32S { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Load32U { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Store8 { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Store16 { .. })));
        assert!(ops.iter().any(|o| matches!(o, WasmOp::I64Store32 { .. })));
    }

    #[test]
    fn test_decode_simd_i32x4_add() {
        let wat = r#"
            (module
                (func (export "add_v128") (param v128 v128) (result v128)
                    local.get 0
                    local.get 1
                    i32x4.add
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(
            functions[0].ops.contains(&WasmOp::I32x4Add),
            "Should decode i32x4.add: {:?}",
            functions[0].ops
        );
    }

    #[test]
    fn test_decode_simd_v128_const() {
        let wat = r#"
            (module
                (func (export "const_v128") (result v128)
                    v128.const i32x4 1 2 3 4
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(
            functions[0]
                .ops
                .iter()
                .any(|o| matches!(o, WasmOp::V128Const(_))),
            "Should decode v128.const: {:?}",
            functions[0].ops
        );
    }

    #[test]
    fn test_decode_simd_v128_load_store() {
        let wat = r#"
            (module
                (memory 1)
                (func (export "load_store") (param i32)
                    ;; #1207: address first, then the value. The fixture
                    ;; used to push the value first, which does not validate.
                    local.get 0
                    local.get 0
                    v128.load
                    v128.store
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        let ops = &functions[0].ops;
        assert!(
            ops.iter().any(|o| matches!(o, WasmOp::V128Load { .. })),
            "Should decode v128.load"
        );
        assert!(
            ops.iter().any(|o| matches!(o, WasmOp::V128Store { .. })),
            "Should decode v128.store"
        );
    }

    #[test]
    fn test_decode_simd_bitwise_ops() {
        let wat = r#"
            (module
                (func (export "bitwise") (param v128 v128) (result v128)
                    local.get 0
                    local.get 1
                    v128.and
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::V128And));
    }

    #[test]
    fn test_decode_simd_splat() {
        let wat = r#"
            (module
                (func (export "splat") (param i32) (result v128)
                    local.get 0
                    i32x4.splat
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::I32x4Splat));
    }

    #[test]
    fn test_decode_simd_extract_lane() {
        let wat = r#"
            (module
                (func (export "extract") (param v128) (result i32)
                    local.get 0
                    i32x4.extract_lane 2
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(
            functions[0].ops.contains(&WasmOp::I32x4ExtractLane(2)),
            "Should decode i32x4.extract_lane 2"
        );
    }

    #[test]
    fn test_decode_simd_f32x4_arithmetic() {
        let wat = r#"
            (module
                (func (export "f32x4_add") (param v128 v128) (result v128)
                    local.get 0
                    local.get 1
                    f32x4.add
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        assert!(functions[0].ops.contains(&WasmOp::F32x4Add));
    }

    #[test]
    fn test_369_scalar_float_op_flags_function_unsupported_not_dropped() {
        // GI-FPU-002 (#619): the in-scope scalar f32 ops (add/sub/mul/div,
        // comparisons, i32.trunc_f32_s/u, f32.convert_i32_s/u, f32.const) are
        // now DECODED (routed to the VFP selector on FPU targets), so `f32.add`
        // is no longer flagged — and since phase 2 (#369) so is the lowered
        // f64 subset (`f64.add` here; the m7dp-only capability gate lives in
        // the selector). Since phase 3 the f64 op TAIL (`f64.min` here) is
        // decoded too; and since #869 the 64-bit integer<->float conversion
        // family (`i64.trunc_f64_s` here) decodes as well — the scalar float
        // decode surface is complete, with capability gating (m7dp-only)
        // living in the selector. The flag-never-drop honesty contract for
        // the remaining undecoded float surface is pinned by the
        // float-global test below. A pure-integer function stays clean.
        let wat = r#"
            (module
                (func (export "fadd") (param f32 f32) (result f32)
                    local.get 0 local.get 1 f32.add)
                (func (export "dadd") (param f64 f64) (result f64)
                    local.get 0 local.get 1 f64.add)
                (func (export "dmin") (param f64 f64) (result f64)
                    local.get 0 local.get 1 f64.min)
                (func (export "dtrunc64") (param f64) (result i64)
                    local.get 0 i64.trunc_f64_s)
                (func (export "iadd") (param i32 i32) (result i32)
                    local.get 0 local.get 1 i32.add))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let functions = decode_wasm_functions(&wasm).expect("decode");
        let fadd = functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("fadd"))
            .unwrap();
        let dadd = functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("dadd"))
            .unwrap();
        let dmin = functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("dmin"))
            .unwrap();
        let dtrunc64 = functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("dtrunc64"))
            .unwrap();
        let iadd = functions
            .iter()
            .find(|f| f.export_name.as_deref() == Some("iadd"))
            .unwrap();
        // In-scope f32 op: now decoded (reachable), not flagged.
        assert!(
            fadd.unsupported.is_none(),
            "GI-FPU-002: f32.add must now decode (not be flagged), got {:?}",
            fadd.unsupported
        );
        assert!(
            fadd.ops.contains(&WasmOp::F32Add),
            "f32.add must decode to WasmOp::F32Add: {:?}",
            fadd.ops
        );
        // In-scope f64 op (phase 2, #369): now decoded, not flagged.
        assert!(
            dadd.unsupported.is_none(),
            "GI-FPU-002 phase 2: f64.add must now decode (not be flagged), got {:?}",
            dadd.unsupported
        );
        assert!(
            dadd.ops.contains(&WasmOp::F64Add),
            "f64.add must decode to WasmOp::F64Add: {:?}",
            dadd.ops
        );
        // In-scope f64 tail op (phase 3, #369): now decoded, not flagged.
        assert!(
            dmin.unsupported.is_none(),
            "GI-FPU-002 phase 3: f64.min must now decode (not be flagged), got {:?}",
            dmin.unsupported
        );
        assert!(
            dmin.ops.contains(&WasmOp::F64Min),
            "f64.min must decode to WasmOp::F64Min: {:?}",
            dmin.ops
        );
        // #869: the i64<->f64 conversions are now IN scope — decoded, not
        // flagged (the m7dp capability gate lives in the selector preamble).
        assert!(
            dtrunc64.unsupported.is_none(),
            "#869: i64.trunc_f64_s must now decode (not be flagged), got {:?}",
            dtrunc64.unsupported
        );
        assert!(
            dtrunc64.ops.contains(&WasmOp::I64TruncF64S),
            "i64.trunc_f64_s must decode to WasmOp::I64TruncF64S: {:?}",
            dtrunc64.ops
        );
        assert!(
            iadd.unsupported.is_none(),
            "a pure-integer function must NOT be flagged: {:?}",
            iadd.unsupported
        );
    }

    #[test]
    fn test_369_float_global_access_flags_function_unsupported() {
        // GI-FPU-001 (#369): `global.get`/`global.set` on an f32/f64-typed
        // global decode fine (the ops are type-agnostic), but the float
        // initializer is dropped (`init_i32: None` -> slot zeroed), so a read
        // returned a silently-wrong 0.0 instead of the init (verified: the
        // 2.5f bit pattern 0x40200000 was absent from the output ELF). The
        // access must flag the function for the loud-skip path. Accesses to
        // integer globals stay clean.
        let wat = r#"
            (module
                (global $fg f32 (f32.const 2.5))
                (global $dg (mut f64) (f64.const 1.5))
                (global $ig (mut i32) (i32.const 7))
                (func (export "fget") (result f32) global.get $fg)
                (func (export "dset") (param f64) local.get 0 global.set $dg)
                (func (export "iget") (result i32) global.get $ig))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");

        // Both decode entry points must flag (the CLI compiles through both:
        // decode_wasm_module on the all-exports/module paths,
        // decode_wasm_functions on the single-function path).
        let module = decode_wasm_module(&wasm).expect("decode module");
        for functions in [
            &module.functions,
            &decode_wasm_functions(&wasm).expect("decode fns"),
        ] {
            let by_name = |n: &str| {
                functions
                    .iter()
                    .find(|f| f.export_name.as_deref() == Some(n))
                    .unwrap()
            };
            let fget = by_name("fget");
            assert!(
                fget.unsupported.is_some(),
                "global.get of an f32 global must flag the function (loud-skip), got {:?}",
                fget.unsupported
            );
            let reason = fget.unsupported.as_deref().unwrap();
            assert!(
                reason.contains("GlobalGet") && reason.contains("GI-FPU-001"),
                "diagnostic should name the op and GI-FPU-001: {reason:?}"
            );
            let dset = by_name("dset");
            assert!(
                dset.unsupported
                    .as_deref()
                    .is_some_and(|r| r.contains("GlobalSet")),
                "global.set of an f64 global must flag the function, got {:?}",
                dset.unsupported
            );
            assert!(
                by_name("iget").unsupported.is_none(),
                "an i32 global access must NOT be flagged: {:?}",
                by_name("iget").unsupported
            );
        }
    }

    #[test]
    fn test_369_imported_float_global_shifts_index_space() {
        // GI-FPU-001 (#369): imported globals come FIRST in the global index
        // space. An imported f64 global at index 0 must be flagged, and the
        // defined i32 global at index 1 must NOT be mistaken for it.
        let wat = r#"
            (module
                (import "env" "fg" (global f64))
                (global $ig i32 (i32.const 3))
                (func (export "fget") (result f64) global.get 0)
                (func (export "iget") (result i32) global.get 1))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let functions = decode_wasm_functions(&wasm).expect("decode");
        let by_name = |n: &str| {
            functions
                .iter()
                .find(|f| f.export_name.as_deref() == Some(n))
                .unwrap()
        };
        assert!(
            by_name("fget")
                .unsupported
                .as_deref()
                .is_some_and(|r| r.contains("GI-FPU-001")),
            "imported f64 global access must flag: {:?}",
            by_name("fget").unsupported
        );
        assert!(
            by_name("iget").unsupported.is_none(),
            "defined i32 global at shifted index 1 must NOT flag: {:?}",
            by_name("iget").unsupported
        );
    }

    #[test]
    fn test_680_simd_ops_flag_function_unsupported_not_dropped() {
        // #680: SIMD (v128) ops decode into WasmOp variants no production
        // target can select (`has_helium` is test-only), so they were silently
        // dropped at selection — `i32x4.add` compiled to an operand
        // passthrough (`mov r0,r1`) and shipped a wrong result. The issue's
        // exact reproducer must flag the function; the scalar sibling must
        // stay compilable (non-vacuity).
        let wat = r#"
            (module
                (memory 1)
                (func (export "vadd") (param i32 i32) (result i32)
                    (i32x4.extract_lane 2
                        (i32x4.add (i32x4.splat (local.get 0))
                                   (i32x4.splat (local.get 1)))))
                (func (export "vstore") (param i32 i32) (result i32)
                    (v128.store (i32.const 0) (i32x4.splat (local.get 0)))
                    (i32.load (i32.const 0)))
                (func (export "iadd") (param i32 i32) (result i32)
                    local.get 0 local.get 1 i32.add))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");

        // Both decode entry points must flag (the CLI compiles through both).
        let module = decode_wasm_module(&wasm).expect("decode module");
        for functions in [
            &module.functions,
            &decode_wasm_functions(&wasm).expect("decode fns"),
        ] {
            let by_name = |n: &str| {
                functions
                    .iter()
                    .find(|f| f.export_name.as_deref() == Some(n))
                    .unwrap()
            };
            for name in ["vadd", "vstore"] {
                let reason = by_name(name).unsupported.as_deref();
                assert!(
                    reason.is_some(),
                    "{name}: v128 ops must flag the function (loud-skip), got None"
                );
                let reason = reason.unwrap();
                assert!(
                    reason.contains("no SIMD lowering for this target") && reason.contains("#680"),
                    "{name}: diagnostic must name the target gap and #680: {reason:?}"
                );
            }
            // The reason names the FIRST SIMD op hit (splat in both bodies).
            assert!(
                by_name("vadd")
                    .unsupported
                    .as_deref()
                    .unwrap()
                    .contains("I32x4Splat"),
                "diagnostic should name the op: {:?}",
                by_name("vadd").unsupported
            );
            assert!(
                by_name("iadd").unsupported.is_none(),
                "a scalar function in the same module must NOT be flagged: {:?}",
                by_name("iadd").unsupported
            );
        }
    }

    #[test]
    fn test_680_v128_local_and_signature_flag_function() {
        // #680: v128 VALUES are expressible with ZERO SIMD-proposal operators
        // in the body — a v128-typed local or a v128 param/result is reached
        // through type-agnostic `local.get`/`local.set`, which the selectors
        // lower as 4-byte moves (silent 16-byte truncation). Both must flag.
        let wat = r#"
            (module
                (func (export "vlocal") (result i32) (local v128)
                    i32.const 7)
                (func (export "vpass") (param v128) (result v128)
                    local.get 0)
                (func (export "scalar") (param i32) (result i32)
                    local.get 0))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode module");
        for functions in [
            &module.functions,
            &decode_wasm_functions(&wasm).expect("decode fns"),
        ] {
            let by_name = |n: &str| {
                functions
                    .iter()
                    .find(|f| f.export_name.as_deref() == Some(n))
                    .unwrap()
            };
            assert!(
                by_name("vlocal")
                    .unsupported
                    .as_deref()
                    .is_some_and(|r| r.contains("v128-typed local") && r.contains("#680")),
                "a v128-typed local declaration must flag: {:?}",
                by_name("vlocal").unsupported
            );
            assert!(
                by_name("vpass")
                    .unsupported
                    .as_deref()
                    .is_some_and(|r| r.contains("v128 param/result") && r.contains("#680")),
                "a v128 param/result signature must flag (op-free body!): {:?}",
                by_name("vpass").unsupported
            );
            assert!(
                by_name("scalar").unsupported.is_none(),
                "a scalar function must NOT be flagged: {:?}",
                by_name("scalar").unsupported
            );
        }
    }

    #[test]
    fn test_680_v128_global_access_flags_function() {
        // #680: `global.get`/`global.set` on a v128-typed global decode fine
        // (type-agnostic ops), but the access would move 4 of the 16 bytes and
        // the `v128.const` initializer is never captured. Same lane as the
        // float globals (#648/GI-FPU-001); imported globals shift the index
        // space (imports first). The i32-global sibling stays compilable.
        let wat = r#"
            (module
                (import "env" "vg" (global v128))
                (global $ig (mut i32) (i32.const 7))
                (global $dg (mut v128) (v128.const i32x4 1 2 3 4))
                (func (export "vget") global.get 0 drop)
                (func (export "iget") (result i32) global.get $ig))
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode module");
        for functions in [
            &module.functions,
            &decode_wasm_functions(&wasm).expect("decode fns"),
        ] {
            let by_name = |n: &str| {
                functions
                    .iter()
                    .find(|f| f.export_name.as_deref() == Some(n))
                    .unwrap()
            };
            let reason = by_name("vget").unsupported.as_deref();
            assert!(
                reason.is_some_and(|r| r.contains("GlobalGet")
                    && r.contains("v128-typed global")
                    && r.contains("#680")),
                "global.get of an imported v128 global must flag: {reason:?}"
            );
            assert!(
                by_name("iget").unsupported.is_none(),
                "an i32 global access must NOT be flagged: {:?}",
                by_name("iget").unsupported
            );
        }
    }

    #[test]
    fn test_decode_simd_multiple_ops() {
        let wat = r#"
            (module
                (func (export "simd_ops") (param v128 v128 v128) (result v128)
                    ;; (a + b) * c
                    local.get 0
                    local.get 1
                    i32x4.add
                    local.get 2
                    i32x4.mul
                )
            )
        "#;

        let wasm = wat::parse_str(wat).expect("Failed to parse WAT with SIMD");
        let functions = decode_wasm_functions(&wasm).expect("Failed to decode");

        assert_eq!(functions.len(), 1);
        let ops = &functions[0].ops;
        assert!(ops.contains(&WasmOp::I32x4Add));
        assert!(ops.contains(&WasmOp::I32x4Mul));
    }

    /// VCR-DBG-001 step 1 (#394): the decoder records a module-relative wasm byte
    /// offset per emitted op — the DWARF-for-wasm address space that bridges
    /// synth's op-index `source_line` to the input wasm's `.debug_line`. Purely
    /// additive metadata (no codegen consumer ⇒ frozen fixtures byte-identical,
    /// verified separately); this test pins the structural invariants.
    #[test]
    fn test_decode_records_aligned_increasing_op_offsets_dbg001() {
        let wat = r#"
            (module
                (func (export "f") (param i32 i32) (result i32)
                    local.get 0
                    local.get 1
                    i32.add
                    i32.const 7
                    i32.mul))
        "#;
        let wasm = wat::parse_str(wat).expect("parse WAT");
        let functions = decode_wasm_functions(&wasm).expect("decode");
        let f = &functions[0];

        // One offset per emitted op, index-aligned with `ops`.
        assert_eq!(
            f.op_offsets.len(),
            f.ops.len(),
            "op_offsets must be parallel to ops"
        );
        assert!(!f.op_offsets.is_empty());

        // Byte offsets are strictly increasing through the body (each op consumes
        // at least one byte) and module-relative (well past the header).
        assert!(
            f.op_offsets.windows(2).all(|w| w[1] > w[0]),
            "wasm byte offsets must strictly increase: {:?}",
            f.op_offsets
        );
        assert!(
            f.op_offsets[0] >= 8,
            "module-relative offset is past the 8-byte wasm header"
        );
    }

    /// #237: the decoder captures a global's `i32.const` initializer + mutability,
    /// so the native-pointer ABI can recognize the stack-pointer global.
    #[test]
    fn test_decode_captures_global_initializer() {
        let wat = r#"
            (module
                (memory 2)
                (global $__stack_pointer (mut i32) (i32.const 65536))
                (global $immutable_const i32 (i32.const 7))
                (func (export "f") (result i32) global.get 0)
            )
        "#;
        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let module = decode_wasm_module(&wasm).expect("Failed to decode");

        assert_eq!(module.globals.len(), 2, "both globals captured");
        let sp = &module.globals[0];
        assert_eq!(sp.index, 0);
        assert_eq!(
            sp.init,
            Some(GlobalInit::I32(65536)),
            "stack-pointer init captured"
        );
        assert!(sp.mutable, "stack pointer is mutable");
        let c = &module.globals[1];
        assert_eq!(c.init, Some(GlobalInit::I32(7)));
        assert!(!c.mutable, "second global is immutable");
        assert_eq!(sp.slot_bytes, 4, "i32 global occupies one 4-byte slot");
        assert_eq!(c.slot_bytes, 4);
    }

    // rivet: verifies RQ-93-MULTISP
    #[test]
    fn a_computed_global_start_value_is_evaluated_whole() {
        let wat = r#"
            (module
                (import "m" "g" (global $imp i32))
                (global $a i32 (i32.add (i32.const 0) (i32.const 8192)))
                (global $b i32 (i32.sub (i32.const 70000) (i32.const 60000)))
                (global $c i64 (i64.mul (i64.const 3) (i64.const 0x100000000)))
                (global $d i32 (i32.add (global.get $a) (i32.const 16)))
                (global $e i32 (global.get $imp))
            )
        "#;
        let module = decode_wasm_module(&wat::parse_str(wat).unwrap()).unwrap();
        let inits: Vec<_> = module.globals.iter().map(|g| g.init).collect();
        assert_eq!(
            inits,
            vec![
                Some(GlobalInit::I32(8192)),
                Some(GlobalInit::I32(10000)),
                Some(GlobalInit::I64(0x3_0000_0000)),
                Some(GlobalInit::I32(8208)),
                None,
            ]
        );
    }

    /// #643: the decoder records the DECLARED slot width per global — an i64
    /// (or f64) global occupies 8 bytes, so the globals-table layout can give
    /// it room for both words and shift every later global's offset.
    #[test]
    fn test_decode_records_global_slot_widths_643() {
        let wat = r#"
            (module
                (global $c (mut i64) (i64.const 0))
                (global $k (mut i32) (i32.const 0))
                (global $f (mut f64) (f64.const 0))
                (func (export "f") (result i32) global.get 1)
            )
        "#;
        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let module = decode_wasm_module(&wasm).expect("Failed to decode");

        assert_eq!(module.globals.len(), 3);
        assert_eq!(module.globals[0].slot_bytes, 8, "i64 global is 8 bytes");
        assert_eq!(module.globals[1].slot_bytes, 4, "i32 global is 4 bytes");
        assert_eq!(module.globals[2].slot_bytes, 8, "f64 global is 8 bytes");
    }

    /// #649: a nonzero `i64.const` initializer is captured as BOTH words — the
    /// `init_i32`-shaped capture dropped it to `None` and every consumer's
    /// `unwrap_or(0)` silently ZEROED the global. f32/f64 inits stay `None`
    /// (GI-FPU-001/#369 loud-skip lane — never fabricate a float bit-pattern).
    #[test]
    fn test_decode_captures_i64_global_initializer_649() {
        let wat = r#"
            (module
                (global $g (mut i64) (i64.const 0x123456789ABCDEF0))
                (global $n (mut i64) (i64.const -1))
                (global $f (mut f64) (f64.const 1.5))
                (global $h (mut f32) (f32.const 2.5))
                (func (export "f") (result i32) i32.const 0)
            )
        "#;
        let wasm = wat::parse_str(wat).expect("Failed to parse WAT");
        let module = decode_wasm_module(&wasm).expect("Failed to decode");

        assert_eq!(module.globals.len(), 4);
        assert_eq!(
            module.globals[0].init,
            Some(GlobalInit::I64(0x123456789ABCDEF0u64 as i64)),
            "nonzero i64 init captured with both words"
        );
        assert_eq!(module.globals[1].init, Some(GlobalInit::I64(-1)));
        assert_eq!(
            module.globals[2].init, None,
            "f64 init is NOT captured (GI-FPU-001 loud-skip lane)"
        );
        assert_eq!(
            module.globals[3].init, None,
            "f32 init is NOT captured (GI-FPU-001 loud-skip lane)"
        );
    }

    /// #509: the decoder records `(param_count, result_count)` for every
    /// `Block`/`Loop`/`If`, ordinal-keyed in op order, covering all three
    /// blocktype encodings: `Empty → (0,0)`, `ValType → (0,1)`, and
    /// `FuncType(i) →` counts from the type section (here a multi-result
    /// block, which wat encodes as a functype blocktype).
    #[test]
    fn test_decode_records_block_arity_side_table_509() {
        let wat = r#"
            (module
                (func (export "f") (param i32) (result i32)
                    (block (result i32)
                        (block (nop))
                        (local.get 0)
                        (if (result i32)
                            (then (i32.const 1))
                            (else (i32.const 2)))))
                (func (export "g") (result i32)
                    (block (result i32 i32)
                        (i32.const 1) (i32.const 2))
                    i32.add)
                (func (export "h") (param i32) (result i32)
                    (local.get 0)
                    (loop (param i32) (result i32))))
        "#;
        let wasm = wat::parse_str(wat).expect("parse WAT");

        // Both decode entry points must produce the same side-table.
        for functions in [
            decode_wasm_functions(&wasm).expect("decode"),
            decode_wasm_module(&wasm).expect("decode").functions,
        ] {
            // f: Block(result i32), Block(void), If(result i32) — in op order.
            assert_eq!(
                functions[0].block_arity,
                vec![(0, 1), (0, 0), (0, 1)],
                "f: ValType/Empty/ValType blocktypes"
            );
            // g: one multi-result block via a FuncType blocktype.
            assert_eq!(
                functions[1].block_arity,
                vec![(0, 2)],
                "g: functype blocktype result count from the type section"
            );
            // h: a parameterized loop — the input arity is what a br to the
            // header would carry (the #509 loud-decline discriminator).
            assert_eq!(
                functions[2].block_arity,
                vec![(1, 1)],
                "h: loop params captured"
            );
        }
    }

    /// #642: the decoder captures table 0's compile-time size, per-segment
    /// element shapes and per-function type indices, and the closed-world
    /// verdict VERIFIES a fully-covered homogeneous table.
    #[test]
    fn test_call_indirect_guards_closed_world_verified_642() {
        // The #642 repro shape: 3-entry table, fully covered, one signature.
        let wat = r#"
            (module
                (type $bin (func (param i32 i32) (result i32)))
                (table 3 funcref)
                (elem (i32.const 0) $add $sub $mul)
                (func $add (param i32 i32) (result i32)
                    (i32.add (local.get 0) (local.get 1)))
                (func $sub (param i32 i32) (result i32)
                    (i32.sub (local.get 0) (local.get 1)))
                (func $mul (param i32 i32) (result i32)
                    (i32.mul (local.get 0) (local.get 1)))
                (func (export "f") (param i32 i32) (result i32)
                    (call_indirect (type $bin)
                        (local.get 0) (i32.const 10) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");

        assert_eq!(module.table_size, Some(3), "table section min size");
        assert_eq!(module.table_sizes, vec![Some(3)], "#650 per-table sizes");
        assert_eq!(
            module.elem_segments,
            vec![ElemSegmentInfo {
                table_index: 0,
                offset: Some(0),
                funcs: Some(vec![0, 1, 2]),
            }]
        );
        // 2 type-section entries ($bin + the export's (i32 i32)->i32 dedups
        // to one in practice, but don't assume — just check func 0..2 share
        // a signature with type 0).
        assert_eq!(module.func_type_indices.len(), 4);

        let guards = module.call_indirect_guards();
        assert_eq!(guards.tables.len(), 1);
        assert_eq!(guards.tables[0].table_size, Some(3));
        assert_eq!(
            guards.tables[0].base_byte_offset,
            Some(0),
            "#650: a single-table module keeps table 0 at R11 offset 0 by construction"
        );
        // Type index 0 ($bin) must be VERIFIED: every table entry has its
        // exact signature.
        assert_eq!(
            guards.tables[0].type_reject.first(),
            Some(&None),
            "closed-world type check must verify the homogeneous table: {:?}",
            guards.tables[0].type_reject
        );
        assert!(
            !guards.tables[0].has_null_slots,
            "#664: a fully-initialized table must NOT request the runtime \
             null check (dispatch bytes stay identical by construction)"
        );
    }

    /// #642: a heterogeneous table (an entry whose signature differs from the
    /// expected type) must REJECT that expected type — the raw code-pointer
    /// table cannot be runtime-type-checked, so the lowering has to decline.
    #[test]
    fn test_call_indirect_guards_heterogeneous_table_rejects_642() {
        let wat = r#"
            (module
                (type $bin (func (param i32 i32) (result i32)))
                (type $un (func (param i32) (result i32)))
                (table 2 funcref)
                (elem (i32.const 0) $add $neg)
                (func $add (type $bin)
                    (i32.add (local.get 0) (local.get 1)))
                (func $neg (type $un)
                    (i32.sub (i32.const 0) (local.get 0)))
                (func (export "f") (param i32 i32) (result i32)
                    (call_indirect (type $bin)
                        (local.get 0) (i32.const 10) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        assert_eq!(guards.tables[0].table_size, Some(2));
        // BOTH expected types must be rejected: the table holds one function
        // of each signature, so neither type's closed world holds.
        assert!(
            guards.tables[0].type_reject[0].is_some() && guards.tables[0].type_reject[1].is_some(),
            "heterogeneous table must reject every expected type: {:?}",
            guards.tables[0].type_reject
        );
        // #676: ... but the image is statically known, so the mismatch trap
        // is dischargeable at RUNTIME via the type-id sidecar.
        assert!(
            guards.tables[0].runtime_type_check,
            "heterogeneous-but-known table must offer the runtime check (#676)"
        );
        assert_eq!(
            guards.type_ids_byte_offset,
            Some(8),
            "sidecar sits after the 2-slot pointer region"
        );
        assert_eq!(
            guards.type_ids_image,
            vec![1, 2],
            "slot 0 = $bin (class 1), slot 1 = $un (class 2)"
        );
        assert_eq!(guards.type_class_ids, vec![1, 2]);
    }

    /// #664 (relaxes the #642 all-reject): an uninitialized table slot (elem
    /// covers less than the declared size) is a null funcref — calling it
    /// must trap, which is now discharged at RUNTIME (null check on the
    /// zero-linked pointer), so the closed-world verdict verifies the
    /// INITIALIZED slots and sets `has_null_slots` for the lowering.
    #[test]
    fn test_call_indirect_guards_null_slot_verifies_with_flag_664() {
        let wat = r#"
            (module
                (type $s (func (result i32)))
                (table 3 funcref)
                (elem (i32.const 0) $f0 $f1)
                (func $f0 (result i32) (i32.const 10))
                (func $f1 (result i32) (i32.const 11))
                (func (export "run") (param i32) (result i32)
                    (call_indirect (type $s) (local.get 0)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        assert_eq!(guards.tables[0].table_size, Some(3));
        assert_eq!(
            guards.tables[0].type_reject.first(),
            Some(&None),
            "initialized slots are homogeneous in $s — the verdict must \
             verify despite the null slot (#664): {:?}",
            guards.tables[0].type_reject
        );
        assert!(
            guards.tables[0].has_null_slots,
            "slot 2 is uninitialized — the lowering must emit the runtime \
             null check (#664)"
        );
    }

    /// #664: the falcon shape — a SPARSE table (only slots 1 and 3 of 4
    /// initialized, by two separate segments) verifies with the null flag;
    /// a sparse table whose INITIALIZED slots are heterogeneous still
    /// rejects (the runtime null check cannot discharge a TYPE mismatch).
    #[test]
    fn test_call_indirect_guards_sparse_table_664() {
        let wat = r#"
            (module
                (type $t (func (param i32) (result i32)))
                (table 4 4 funcref)
                (func $f1 (type $t) (i32.add (local.get 0) (i32.const 100)))
                (func $f3 (type $t) (i32.sub (i32.const 1000) (local.get 0)))
                (elem (i32.const 1) $f1)
                (elem (i32.const 3) $f3)
                (func (export "via") (param i32 i32) (result i32)
                    (call_indirect (type $t) (local.get 0) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        assert_eq!(guards.tables[0].table_size, Some(4));
        assert_eq!(
            guards.tables[0].type_reject.first(),
            Some(&None),
            "slots 1,3 are homogeneous in $t — verified: {:?}",
            guards.tables[0].type_reject
        );
        assert!(guards.tables[0].has_null_slots, "slots 0,2 are null");

        // Heterogeneous INITIALIZED slots in a sparse table: still rejected.
        let wat = r#"
            (module
                (type $t (func (param i32) (result i32)))
                (type $u (func (param i32 i32) (result i32)))
                (table 4 4 funcref)
                (func $f1 (type $t) (local.get 0))
                (func $f3 (type $u) (i32.add (local.get 0) (local.get 1)))
                (elem (i32.const 1) $f1)
                (elem (i32.const 3) $f3)
                (func (export "via") (param i32 i32) (result i32)
                    (call_indirect (type $t) (local.get 0) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        assert!(
            guards.tables[0].type_reject[0].is_some() && guards.tables[0].type_reject[1].is_some(),
            "a heterogeneous sparse table must still reject every type: {:?}",
            guards.tables[0].type_reject
        );
        // #676: the sparse-heterogeneous case is now dischargeable at
        // runtime too — null slots take the reserved class id 0, so ONE
        // sidecar compare covers both the type mismatch and the null trap.
        assert!(guards.tables[0].runtime_type_check, "#676 runtime check");
        assert_eq!(guards.type_ids_byte_offset, Some(16), "4 pointer slots");
        assert_eq!(
            guards.type_ids_image,
            vec![0, 1, 0, 2],
            "nulls at 0/2 carry the reserved id 0; $t slot 1 = class 1, \
             $u slot 3 = class 2"
        );
    }

    /// #676: the heterogeneous type-id sidecar — structural duplicate types
    /// share one class id (the meld 31-decls/25-distinct shape), null slots
    /// take the reserved id 0, and the sidecar base is the total pointer
    /// region size. A module with NO heterogeneous table gets NO sidecar
    /// (empty image, `None` offset) — homogeneous modules stay untouched.
    #[test]
    fn test_call_indirect_guards_heterogeneous_sidecar_676() {
        let wat = r#"
            (module
                (type $bin (func (param i32 i32) (result i32)))
                (type $un (func (param i32) (result i32)))
                (type $bin2 (func (param i32 i32) (result i32)))
                (table 5 5 funcref)
                (func $add (type $bin) (i32.add (local.get 0) (local.get 1)))
                (func $neg (type $un) (i32.sub (i32.const 0) (local.get 0)))
                (func $sub (type $bin2) (i32.sub (local.get 0) (local.get 1)))
                (elem (i32.const 0) func $add $neg $sub)
                (func (export "via2") (param i32 i32) (result i32)
                    (call_indirect (type $bin)
                        (local.get 0) (i32.const 3) (local.get 1)))
                (func (export "via1") (param i32 i32) (result i32)
                    (call_indirect (type $un) (local.get 0) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        assert!(guards.tables[0].runtime_type_check);
        assert_eq!(
            guards.type_class_ids,
            vec![1, 2, 1],
            "$bin2 is a structural duplicate of $bin — one class id (#676)"
        );
        assert_eq!(
            guards.type_ids_image,
            vec![1, 2, 1, 0, 0],
            "slots: $add(bin)=1, $neg(un)=2, $sub(bin2 ≡ bin)=1, null, null"
        );
        assert_eq!(
            guards.type_ids_byte_offset,
            Some(20),
            "sidecar starts after the 5 pointer words"
        );

        // Homogeneous module → NO sidecar, no runtime check anywhere.
        let wat = r#"
            (module
                (type $t (func (param i32) (result i32)))
                (table 2 2 funcref)
                (func $f0 (type $t) (local.get 0))
                (func $f1 (type $t) (i32.const 7))
                (elem (i32.const 0) func $f0 $f1)
                (func (export "via") (param i32 i32) (result i32)
                    (call_indirect (type $t) (local.get 0) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        assert!(!guards.tables[0].runtime_type_check);
        assert_eq!(guards.type_ids_byte_offset, None, "no heterogeneous table");
        assert!(guards.type_ids_image.is_empty());
        assert!(guards.type_class_ids.is_empty());
    }

    /// #1211: an element segment's offset may be a WASM "extended-const"
    /// arithmetic expression (`i32.add`/`i32.sub`/`i32.mul` over
    /// `i32.const` operands), not only a bare `i32.const` — spec
    /// `elem.wast`'s "Extended constant expressions" tests use exactly this
    /// shape. Before the fix, only the FIRST operator of the offset
    /// expression was read, so `(i32.add (i32.const 1) (i32.const 2))`
    /// silently evaluated to 1 instead of 3 and the funcref landed in the
    /// wrong table slot (`call_indirect.wast`/`elem.wast` `call_in_table`).
    #[test]
    fn test_elem_segment_extended_const_offset_1211() {
        let wat = r#"
            (module
                (table 10 funcref)
                (func $f (result i32) (i32.const 42))
                (elem (table 0) (offset (i32.add (i32.const 1) (i32.const 2))) funcref (ref.func $f))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        assert_eq!(module.elem_segments.len(), 1);
        assert_eq!(
            module.elem_segments[0].offset,
            Some(3),
            "1 + 2 == 3, not the first operand alone"
        );
    }

    /// #1211: anything outside the extended-const grammar (here `global.get`
    /// on an imported immutable global) still declines — the fix widens
    /// what is EVALUATED, not what is ACCEPTED as statically known.
    #[test]
    fn test_elem_segment_non_extended_const_offset_still_declines_1211() {
        let wat = r#"
            (module
                (import "env" "base" (global $base i32))
                (table 10 funcref)
                (func $f (result i32) (i32.const 42))
                (elem (table 0) (offset (global.get $base)) funcref (ref.func $f))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        assert_eq!(module.elem_segments[0].offset, None);
    }

    /// #642: no table at all → no compile-time bound → table_size None and
    /// every type rejected (the lowering declines).
    #[test]
    fn test_call_indirect_guards_no_table_642() {
        let wat = r#"
            (module
                (func (export "f") (param i32) (result i32) (local.get 0))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        assert_eq!(module.table_size, None);
        assert!(module.table_sizes.is_empty(), "#650: no tables declared");
        let guards = module.call_indirect_guards();
        assert!(
            guards.tables.is_empty(),
            "no table → no guard entry → every call_indirect declines"
        );
    }

    /// #642: duplicate-but-structurally-identical types stay interchangeable —
    /// the closed-world check compares SIGNATURES, not type indices.
    #[test]
    fn test_call_indirect_guards_duplicate_types_verified_642() {
        let wat = r#"
            (module
                (type $a (func (result i32)))
                (type $b (func (result i32)))
                (table 1 funcref)
                (elem (i32.const 0) $f)
                (func $f (type $a) (i32.const 7))
                (func (export "run") (param i32) (result i32)
                    (call_indirect (type $b) (local.get 0)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        let guards = module.call_indirect_guards();
        // $f has type $a; the call expects $b — structurally identical, so
        // BOTH type indices must verify. (A third type — the export's
        // (i32)->i32 — is correctly rejected: different signature.)
        assert_eq!(
            &guards.tables[0].type_reject[0..2],
            &[None, None],
            "structural signature comparison must accept duplicate types: {:?}",
            guards.tables[0].type_reject
        );
        assert!(
            guards.tables[0].type_reject[2].is_some(),
            "the structurally-different third type must still be rejected"
        );
    }

    /// #650: TWO tables become a contiguous R11 region — table 0 at offset 0
    /// (byte-identical single-table degeneration), table 1 at
    /// `size(table 0) * 4`. Each table gets its OWN size, base offset, and
    /// per-type closed-world verdicts (segments only poison the table they
    /// target).
    #[test]
    fn test_call_indirect_guards_multi_table_650() {
        // The #650 repro shape: overlapping indices, distinct functions —
        // table0[1] != table1[1] (the aliasing canary).
        let wat = r#"
            (module
                (type $t (func (param i32) (result i32)))
                (type $u (func (param i32 i32) (result i32)))
                (table $t0 3 3 funcref)
                (table $t1 2 2 funcref)
                (func $a0 (type $t) (i32.add (local.get 0) (i32.const 100)))
                (func $a1 (type $t) (i32.add (local.get 0) (i32.const 200)))
                (func $a2 (type $t) (i32.add (local.get 0) (i32.const 300)))
                (func $b0 (type $u) (i32.add (local.get 0) (local.get 1)))
                (func $b1 (type $u) (i32.sub (local.get 0) (local.get 1)))
                (elem (table $t0) (i32.const 0) func $a0 $a1 $a2)
                (elem (table $t1) (i32.const 0) func $b0 $b1)
                (func (export "f") (param i32 i32) (result i32)
                    (call_indirect $t1 (type $u)
                        (local.get 0) (i32.const 10) (local.get 1)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        assert_eq!(module.table_sizes, vec![Some(3), Some(2)]);
        assert_eq!(module.table_size, Some(3), "compat accessor = table 0");
        assert_eq!(
            module.elem_segments[0].table_index, 0,
            "segment 0 targets table 0"
        );
        assert_eq!(
            module.elem_segments[1],
            ElemSegmentInfo {
                table_index: 1,
                offset: Some(0),
                funcs: Some(vec![3, 4]),
            },
            "segment 1 is statically attributed to table 1 (#650)"
        );

        let guards = module.call_indirect_guards();
        assert_eq!(guards.tables.len(), 2);
        assert_eq!(guards.tables[0].table_size, Some(3));
        assert_eq!(guards.tables[0].base_byte_offset, Some(0));
        assert_eq!(guards.tables[1].table_size, Some(2));
        assert_eq!(
            guards.tables[1].base_byte_offset,
            Some(12),
            "table 1 base = size(table 0) * 4 within the contiguous R11 region"
        );
        // Table 0 is homogeneous in $t (type 0); table 1 in $u (type 1) —
        // each verifies ITS type and rejects the other's.
        assert_eq!(guards.tables[0].type_reject[0], None, "table 0 vs $t");
        assert!(guards.tables[0].type_reject[1].is_some(), "table 0 vs $u");
        assert!(guards.tables[1].type_reject[0].is_some(), "table 1 vs $t");
        assert_eq!(guards.tables[1].type_reject[1], None, "table 1 vs $u");
    }

    /// #650: an unknown-size table (growable import) declines ITSELF and
    /// makes every LATER table's base offset non-constant — but a table
    /// BEFORE it is unaffected.
    #[test]
    fn test_call_indirect_guards_unknown_size_poisons_later_bases_650() {
        let wat = r#"
            (module
                (type $t (func (result i32)))
                (import "env" "tbl" (table 4 funcref))
                (table $d 1 1 funcref)
                (func $f (type $t) (i32.const 7))
                (elem (table $d) (i32.const 0) func $f)
                (func (export "run") (param i32) (result i32)
                    (call_indirect $d (type $t) (local.get 0)))
            )
        "#;
        let wasm = wat::parse_str(wat).expect("parse");
        let module = decode_wasm_module(&wasm).expect("decode");
        assert_eq!(
            module.table_sizes,
            vec![None, Some(1)],
            "growable import (no max) has no sound compile-time size"
        );
        let guards = module.call_indirect_guards();
        assert_eq!(guards.tables[0].base_byte_offset, Some(0));
        assert!(
            guards.tables[0].type_reject.iter().all(|r| r.is_some()),
            "unknown-size table rejects every type"
        );
        assert_eq!(
            guards.tables[1].base_byte_offset, None,
            "a later table's base is not a compile-time constant when a \
             preceding table's size is unknown (#650)"
        );
        assert_eq!(guards.tables[1].table_size, Some(1));
    }

    // ---- #1643: iso-recursive type equivalence + declared subtyping ----

    fn classes_1643(wat: &str) -> (DecodedModule, Vec<u32>) {
        let m = decode_wasm_module(&wat::parse_str(wat).expect("parse")).expect("decode");
        assert_eq!(m.type_canon_error, None);
        let c = m.structural_type_class_ids();
        (m, c)
    }

    /// type-rec.wast:170 — EQUIVALENT rec groups share a class (the call
    /// must succeed); 179/188 — the same `(func)` at a different position
    /// in its group, or in a group of a different shape, is a DIFFERENT
    /// class (the call must trap).
    #[test]
    fn test_1643_rec_group_canonical_classes() {
        let (_, c) = classes_1643(
            "(module (rec (type $f1 (func)) (type (struct))) \
                     (rec (type $f2 (func)) (type (struct))))",
        );
        assert_eq!(c[0], c[2], "equivalent rec groups: same class");
        let (_, c) = classes_1643(
            "(module (rec (type $f1 (func)) (type (struct))) \
                     (rec (type (struct)) (type $f2 (func))))",
        );
        assert_ne!(c[0], c[3], "different position in group: different class");
        let (_, c) = classes_1643(
            "(module (rec (type $f1 (func)) (type (struct))) (rec (type $f2 (func))))",
        );
        assert_ne!(c[0], c[2], "different group shape: different class");
        // Two `(func)` in ONE group are distinct types (positions differ).
        let (_, c) = classes_1643("(module (rec (type $a (func)) (type $b (func))))");
        assert_ne!(c[0], c[1]);
        // A singleton explicit rec group IS the plain type.
        let (_, c) = classes_1643("(module (type (func)) (rec (type (func))))");
        assert_eq!(c[0], c[1]);
    }

    /// Pre-GC modules keep the structural partition AND its first-occurrence
    /// numbering (the #676 sidecar ids — byte identity by construction).
    #[test]
    fn test_1643_pre_gc_classes_unchanged() {
        let (_, c) = classes_1643(
            "(module (type (func (param i32) (result i32))) (type (func)) \
                     (type (func (param i32) (result i32))) (type (func (param f64))) \
                     (type (func)))",
        );
        assert_eq!(c, vec![1, 2, 1, 3, 2]);
    }

    /// type-subtyping.wast:290 — `sub` (non-final) and `sub final` `(func)`
    /// are different types; 318 — a declared chain: `$t3 <: $t2 <: $t1`.
    #[test]
    fn test_1643_subtyping() {
        let (m, c) = classes_1643("(module (type $t1 (sub (func))) (type $t2 (sub final (func))))");
        assert_ne!(c[0], c[1]);
        assert!(!m.type_is_subtype(1, 0, &c) && !m.type_is_subtype(0, 1, &c));
        let (m, c) = classes_1643(
            "(module (type $t1 (sub (func))) (type $t2 (sub $t1 (func))) \
                     (type $t3 (sub $t2 (func))) (type $t4 (sub final (func))))",
        );
        assert!(m.type_is_subtype(1, 0, &c) && m.type_is_subtype(2, 0, &c));
        assert!(m.type_is_subtype(2, 1, &c) && m.type_is_subtype(2, 2, &c));
        assert!(!m.type_is_subtype(1, 2, &c) && !m.type_is_subtype(0, 1, &c));
        assert!(!m.type_is_subtype(1, 3, &c) && !m.type_is_subtype(3, 0, &c));
    }

    /// The guards the ARM lowering consumes for type-subtyping.wast:318's
    /// module: a closed world under `<:` for $t1/$t2 (no runtime check), a
    /// runtime EQUALITY check for $t3/$t4 (exact: no slot is a strict
    /// subtype of them), and the equality reject is raised only where a
    /// strict subtype sits in the table.
    #[test]
    fn test_1643_guards_subtype_closed_world() {
        let (m, _) = classes_1643(
            "(module (type $t1 (sub (func))) (type $t2 (sub $t1 (func))) \
                     (type $t3 (sub $t2 (func))) (type $t4 (sub final (func))) \
                     (func $f2 (type $t2)) (func $f3 (type $t3)) \
                     (table (ref null $t2) (elem $f2 $f3)))",
        );
        let g = m.call_indirect_guards();
        let tr = &g.tables[0].type_reject;
        assert_eq!(tr[0], None, "$t2,$t3 <: $t1");
        assert_eq!(tr[1], None, "$t2,$t3 <: $t2");
        assert!(tr[2].is_some() && tr[3].is_some());
        assert!(g.tables[0].runtime_type_check, "two classes in the table");
        assert!(g.runtime_check_reject[0].is_some() && g.runtime_check_reject[1].is_some());
        assert_eq!(g.runtime_check_reject[2], None);
        assert_eq!(g.runtime_check_reject[3], None);
        let d = m.dispatch_type_class_ids();
        assert_eq!((d[0], d[1]), (0, 0), "aarch64 declines $t1/$t2");
        assert!(d[2] != 0 && d[3] != 0);
    }

    /// type-rec.wast:179 — a homogeneous table whose only slot is a
    /// structurally identical `(func)` of a DIFFERENT rec group no longer
    /// verifies (pre-#1643 it did, and the call ran).
    #[test]
    fn test_1643_guards_rec_group_mismatch_rejects() {
        let (m, _) = classes_1643(
            "(module (rec (type $f1 (func)) (type (struct))) \
                     (rec (type (struct)) (type $f2 (func))) \
                     (table funcref (elem $f1)) (func $f1 (type $f1)))",
        );
        let g = m.call_indirect_guards();
        assert_eq!(g.tables[0].type_reject[0], None);
        assert!(g.tables[0].type_reject[3].is_some());
    }

    // ---- #1649: memarg flag bits 4/5 decode as ALIGNMENT, as in 0.262 ----
    //
    // wasmparser 0.263's `WasmFeatures::all()` reassigns bit 4 (an ordering
    // immediate) and bit 5 (a GC array type index). `decode_parser` turns both
    // proposals off. Reverting it to `Parser::new(0)` makes the first case a
    // decode error and the second an `Array(4)` target that reads the `end`
    // byte as its offset.
    //
    // #1207: a load with either bit set has an alignment far above natural,
    // so the module is INVALID and the decode entry points now refuse it
    // before `decode_parser` runs. These tests therefore read the operator
    // from `decode_parser` directly (the #1649 pin, unchanged in substance),
    // and separately require the refusal to be the validator's ALIGNMENT
    // verdict — the same reading of the bits, one layer earlier.

    fn i32_load_module(memop: &[u8]) -> Vec<u8> {
        let sec = |id: u8, b: &[u8]| {
            let mut v = vec![id, b.len() as u8];
            v.extend_from_slice(b);
            v
        };
        let mut body = vec![0x00, 0x41, 0x00, 0x28];
        body.extend_from_slice(memop);
        body.push(0x0b);
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        let mut m = b"\0asm\x01\0\0\0".to_vec();
        m.extend(sec(1, &[0x01, 0x60, 0x00, 0x01, 0x7f]));
        m.extend(sec(3, &[0x01, 0x00]));
        m.extend(sec(5, &[0x01, 0x00, 0x01]));
        m.extend(sec(7, &[0x01, 0x01, b'f', 0x00, 0x00]));
        m.extend(sec(10, &code));
        m
    }

    /// The module's one `i32.load`, as `decode_parser` reads it and as
    /// `convert_operator` lowers it.
    fn only_load(memop: &[u8]) -> Vec<WasmOp> {
        let module = i32_load_module(memop);
        let mut loads = Vec::new();
        for payload in decode_parser().parse_all(&module) {
            if let wasmparser::Payload::CodeSectionEntry(body) = payload.expect("payload") {
                for op in body.get_operators_reader().expect("operators") {
                    let op = op.expect("decodes as 0.262 did");
                    assert!(
                        !matches!(memarg_target(&op), Some(wasmparser::MemArgTarget::Array(_))),
                        "bit 5 read as a GC array target"
                    );
                    if matches!(op, wasmparser::Operator::I32Load { .. }) {
                        loads.push(convert_operator(&op).expect("i32.load lowers"));
                    }
                }
            }
        }
        // #1207: the same bytes through the decode entry point are refused,
        // and for the ALIGNMENT, not for an ordering or array immediate.
        let err = decode_wasm_functions(&module).expect_err("alignment above natural");
        let msg = format!("{err:#}");
        assert!(msg.contains(INVALID_MODULE_NEEDLE), "{msg}");
        assert!(
            msg.contains("alignment must not be larger than natural"),
            "{msg}"
        );
        loads
    }

    #[test]
    fn memarg_bit4_is_alignment_not_an_ordering_flag_1649() {
        assert_eq!(
            only_load(&[0x12, 0x00]),
            vec![WasmOp::I32Load {
                offset: 0,
                align: 0x12
            }]
        );
    }

    #[test]
    fn memarg_bit5_is_alignment_not_an_array_target_1649() {
        assert_eq!(
            only_load(&[0x22, 0x04]),
            vec![WasmOp::I32Load {
                offset: 4,
                align: 0x22
            }]
        );
    }
}
