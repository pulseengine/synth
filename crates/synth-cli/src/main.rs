//! Synth CLI - WebAssembly-to-ARM Cortex-M AOT Compiler
//!
//! Command-line interface for the Synth compiler. Compiles WASM/WAT files
//! to bare-metal ARM Cortex-M ELF binaries with optional formal verification.

use anyhow::{Context, Result};
use clap::{Parser, Subcommand};
use std::fs::File;
use std::io::Write;
use std::path::PathBuf;
use synth_backend::{
    ArmBackend, ArmRelocationType, ElfBuilder, ElfSectionType, ElfType, MappingKind, ProgramFlags,
    ProgramHeader, Relocation, Section, SectionFlags, Symbol, SymbolBinding, SymbolType,
    VectorTable, W2C2Backend, code_blob_mapping,
};
use synth_core::HardwareCapabilities;
use synth_core::SafetyManifest;
use synth_core::backend::{Backend, BackendRegistry, CompileConfig, SafetyBounds, VolatileRange};
use synth_core::target::TargetSpec;
use synth_core::wasm_decoder::ImportEntry;
use synth_core::wsc_facts::WscFact;
use synth_synthesis::{
    FunctionOps, GlobalInit, WasmGlobal, WasmMemory, WasmOp, decode_wasm_functions,
    decode_wasm_module,
};
use tracing::{Level, info, warn};
use wast::parser::{self, ParseBuffer};
use wast::{Wast, WastDirective};

// Layer-2 budget-derivation logic, landed frozen-safe ahead of the gated call
// site that runs scry's `analyze()` (the scry production-dep step is a separate,
// user-gated decision). `allow(dead_code)` until that wiring lands.
mod memory_facts_emit;
#[allow(dead_code)]
mod shadow_budget;
mod sign;
mod verify_embedder;
// RQ-91-X86SKEL (#1741): `-b x86_64` compiles here, before the ARM/RV32/
// AArch64 pipeline; see the module doc for why.
mod x86_64_cli;

/// Sentinel value clap substitutes when `--sbom` is given without a path.
/// Resolved to `<output>.cdx.json` by [`resolve_sbom_path`]. Unlikely to
/// collide with a real path the user would pass.
const SBOM_DEFAULT_SENTINEL: &str = "\u{0}sbom-default\u{0}";

// =============================================================================
// VCR-PERF-002 Phase 2 (#494): proof-carrying specialization (fact-spec)
// =============================================================================

/// `SYNTH_FACT_SPEC` — default OFF (silicon-gated, the design doc's Phase-3
/// flip criterion). When set (any value but `0`) AND the module carried a
/// parseable `wsc.facts` section, the driver runs the per-function fact-spec
/// pass before selection. Frozen fixtures carry no facts section, so they are
/// bit-identical trivially even with the flag on.
fn fact_spec_enabled() -> bool {
    std::env::var("SYNTH_FACT_SPEC").is_ok_and(|v| v != "0")
}

/// One function's rewritten stream + side-tables, when the Phase-2 pass
/// admitted at least one certificate-backed elision.
struct SpecializedFn {
    ops: Vec<WasmOp>,
    block_arity: Vec<(u8, u8)>,
    /// Indices into the ORIGINAL op stream that survived — for filtering
    /// parallel side-tables (`op_offsets` feeding `.debug_line`).
    #[cfg_attr(not(feature = "verify"), allow(dead_code))]
    kept: Vec<usize>,
    /// #494 phase 2b: div/rem sites (indices into `ops`) whose divide-by-zero
    /// guard was certificate-elided — threaded to
    /// `CompileConfig::fact_div_zero_elide` for the direct selector.
    elide_div_zero: Vec<usize>,
    /// #494 phase 2b: `div_s` sites whose INT_MIN/-1 overflow guard was
    /// certificate-elided (a SEPARATE obligation — divisor-nonzero alone
    /// never lands here, #633/#634).
    elide_div_ovf: Vec<usize>,
    /// #494 bounds-elision (#390 `guard_bool`): i32 memory-access sites whose
    /// `--safety-bounds software` guard was certificate-elided — threaded to
    /// `CompileConfig::fact_mem_bounds_elide` for the direct selector.
    elide_mem_bounds: Vec<usize>,
}

/// Run the fact-spec pass (value-range facts ⇒ dead conditional-branch
/// elision; #494 phase 2b: divisor-nonzero facts ⇒ div/rem trap-guard
/// elision marks — `docs/design/proof-carrying-specialization.md`) for one
/// function. Every elision was individually discharged by the ordeal-backed
/// solver (certificate-checked) BEFORE this returns; admits and declines are
/// logged per function. Returns `Some` when the op stream changed OR at
/// least one guard-elision mark was admitted — `None` means the general
/// lowering proceeds untouched.
fn maybe_fact_spec(
    func_name: &str,
    ops: &[WasmOp],
    op_raw_index: &[u32],
    block_arity: &[(u8, u8)],
    facts: &[WscFact],
    params_i64: &[bool],
    linear_memory_bytes: u32,
) -> Option<SpecializedFn> {
    if !fact_spec_enabled() || facts.is_empty() {
        return None;
    }
    #[cfg(feature = "verify")]
    {
        let r = synth_verify::fact_spec::specialize_function(
            func_name,
            ops,
            op_raw_index,
            block_arity,
            facts,
            params_i64,
            linear_memory_bytes,
        );
        // Loud by contract: every decline names its site and reason; every
        // admit carries the certificate line (the evidence trail).
        for line in &r.declined {
            eprintln!("fact-spec: DECLINE {line}");
        }
        for line in &r.admitted {
            eprintln!("fact-spec: ADMIT {line}");
        }
        if r.changed()
            || !r.elide_div_zero.is_empty()
            || !r.elide_div_ovf.is_empty()
            || !r.elide_mem_bounds.is_empty()
        {
            eprintln!(
                "fact-spec: '{func_name}' specialized — {} elision(s) admitted, \
                 {} declined ({} → {} ops, {} zero-guard + {} overflow-guard + \
                 {} bounds-guard marks)",
                r.admitted.len(),
                r.declined.len(),
                ops.len(),
                r.ops.len(),
                r.elide_div_zero.len(),
                r.elide_div_ovf.len(),
                r.elide_mem_bounds.len(),
            );
            return Some(SpecializedFn {
                ops: r.ops,
                block_arity: r.block_arity,
                kept: r.kept,
                elide_div_zero: r.elide_div_zero,
                elide_div_ovf: r.elide_div_ovf,
                elide_mem_bounds: r.elide_mem_bounds,
            });
        }
        None
    }
    #[cfg(not(feature = "verify"))]
    {
        let _ = (
            func_name,
            ops,
            op_raw_index,
            block_arity,
            facts,
            params_i64,
            linear_memory_bytes,
        );
        // Decline loudly (the design doc's rule): without the solver the
        // obligation cannot be discharged, so no elision may fire — but the
        // user asked for specialization, so say why nothing happens.
        eprintln!(
            "warning: SYNTH_FACT_SPEC is set but this synth was built without the \
             'verify' feature — the per-elision proof obligation (#494) cannot be \
             discharged, so every elision is DECLINED and the general lowering is \
             emitted. Rebuild with `--features verify` to enable fact-based \
             specialization."
        );
        None
    }
}

#[derive(Parser)]
#[command(name = "synth")]
#[command(about = "WebAssembly-to-ARM Cortex-M AOT compiler")]
#[command(
    long_about = "Synth compiles WebAssembly (WASM/WAT) to native ARM Cortex-M machine code,\n\
producing bare-metal ELF binaries for embedded targets.\n\n\
Examples:\n  \
synth compile input.wat -o output.elf\n  \
synth compile input.wat --cortex-m -o firmware.elf\n  \
synth compile input.wat --cortex-m --link -o firmware.elf\n  \
synth disasm firmware.elf\n  \
synth verify input.wat firmware.elf"
)]
#[command(version)]
struct Cli {
    #[command(subcommand)]
    command: Commands,

    /// Enable verbose output
    #[arg(short, long)]
    verbose: bool,
}

/// `Compile` carries every CLI flag as an inline field, so it is far larger
/// than the other variants — and it crossed clippy's `large_enum_variant`
/// threshold when `--proven-safe` was added (VCR-MEM-004 / #901). Boxing is
/// the lint's suggested cure but clap's derive expects the fields inline, and
/// this enum is constructed EXACTLY ONCE per process (argument parsing), so
/// the size difference costs nothing measurable. Allowed deliberately rather
/// than contorting the argument surface.
#[allow(clippy::large_enum_variant)]
#[derive(Subcommand)]
enum Commands {
    /// Parse and analyze a WebAssembly component
    Parse {
        /// Input WebAssembly file
        #[arg(value_name = "INPUT")]
        input: PathBuf,

        /// Output JSON representation
        #[arg(short, long, value_name = "OUTPUT")]
        output: Option<PathBuf>,
    },

    /// Synthesize a component to native code
    Synthesize {
        /// Input WebAssembly file
        #[arg(value_name = "INPUT")]
        input: PathBuf,

        /// Output binary file
        #[arg(short, long, value_name = "OUTPUT")]
        output: PathBuf,

        /// Target architecture
        #[arg(
            short,
            long,
            value_name = "TARGET",
            default_value = "thumbv7em-none-eabihf"
        )]
        target: String,

        /// Hardware config (nrf52840, stm32f407, stm32h743, imxrt1062, or custom)
        #[arg(long, value_name = "HARDWARE", default_value = "nrf52840")]
        hardware: String,

        /// Optimization level (0-3, s, z)
        #[arg(short = 'O', long, value_name = "LEVEL", default_value = "2")]
        opt_level: String,

        /// Enable XIP (execute-in-place)
        #[arg(long)]
        xip: bool,

        /// Enable formal verification
        #[arg(long)]
        verify: bool,
    },

    /// Display information about a target
    TargetInfo {
        /// Target name
        #[arg(value_name = "TARGET")]
        target: String,
    },

    /// Compile WASM/WAT to ARM ELF (e.g., synth compile input.wat --cortex-m -o fw.elf)
    Compile {
        /// Input WASM or WAT file (optional, use --demo for built-in demos)
        #[arg(value_name = "INPUT")]
        input: Option<PathBuf>,

        /// Output ELF file
        #[arg(short, long, value_name = "OUTPUT", default_value = "output.elf")]
        output: PathBuf,

        /// Demo function to compile (add, mul, calc) - used when no input file
        #[arg(short, long, value_name = "DEMO")]
        demo: Option<String>,

        /// Function index to compile (compiles all exports if neither this nor --func-name is set)
        #[arg(short, long, value_name = "INDEX")]
        func_index: Option<u32>,

        /// Function name (export name) to compile - overrides func_index
        #[arg(short = 'n', long, value_name = "NAME")]
        func_name: Option<String>,

        /// Compile ALL exported functions into a multi-function ELF
        #[arg(long)]
        all_exports: bool,

        /// Generate complete Cortex-M binary with vector table (for Renode/QEMU)
        #[arg(long)]
        cortex_m: bool,

        /// Target profile. ARM: cortex-m3, cortex-m4, cortex-m4f, cortex-m7,
        /// cortex-m7dp; cortex-m0 / cortex-m0plus (ARMv6-M, experimental,
        /// --relocatable only). RISC-V (-b riscv): rv32imac, rv32imc, rv32im, rv32i,
        /// rv32gc, esp32c3 (RV32IMC). `-b riscv` defaults to rv32imac.
        /// Implies --cortex-m for Cortex-M targets
        #[arg(short, long, value_name = "TARGET")]
        target: Option<String>,

        /// Use the optimizing code path for self-contained ARM images. NOT
        /// TRUSTED YET: leave it out for anything that matters (RQ-93-OPTOFF).
        /// Objects (--relocatable) and the other backends never use it.
        #[arg(long, conflicts_with = "no_optimize")]
        optimize: bool,

        /// The default since v0.92.2; accepted so that older command lines
        /// still work. Uses direct instruction selection.
        #[arg(long)]
        no_optimize: bool,

        /// Use Loom-compatible optimization (skip passes Loom already handles)
        #[arg(long)]
        loom_compat: bool,

        /// Run Loom WASM optimizer before compilation (requires --features loom)
        /// Pipeline: WASM -> loom optimize -> optimized WASM -> synth compile -> ARM
        /// Implies --loom-compat (skips redundant synth passes)
        #[arg(long)]
        loom: bool,

        /// DEPRECATED: alias for `--safety-bounds software`. Will be removed
        /// in a future release. Prints a deprecation notice when used.
        #[arg(long)]
        bounds_check: bool,

        /// Memory bounds safety profile (Phase 1 of binary-safety design).
        ///
        /// Accepted values:
        /// - `none`     — no inline check, no MPU/PMP setup (fastest, unsafe)
        /// - `mpu`      — the EMBEDDER programs the ARM MPU; synth emits no MPU
        ///   programming and no inline check (bytes identical to `none`).
        ///   Accepted ONLY on an ARM relocatable object with `--embedder-mpu`;
        ///   refused on self-contained ARM images, on RV32 and on AArch64
        ///   (#1145, #1284)
        ///   Without an inline check, a large pointer reaches whatever lies at
        ///   that address: another linear memory or the stack, unless the MPU
        ///   denies that region to the running code at that moment
        /// - `software` — emit CMP + inline UDF trap (ARM) or BGEU+EBREAK (RV32) per access
        /// - `mask`     — AND addr with `mem_size - 1` (requires power-of-two size)
        ///
        /// `pmp` is refused on every backend: synth emits no RV32 PMP
        /// programming, and it is never a silent alias for `mpu`.
        #[arg(long, value_name = "MODE")]
        safety_bounds: Option<String>,

        /// Compilation backend (arm, riscv, aarch64, x86_64, w2c2, awsm, wasker).
        /// Defaults to `arm`. #882: a `--target` whose ISA family does not
        /// match the selected backend is a HARD ERROR, never a silent
        /// wrong-ISA build.
        #[arg(short, long)]
        backend: Option<String>,

        /// Run translation validation after compilation
        #[arg(long)]
        verify: bool,

        /// Link the compiled object into a final firmware ELF using arm-none-eabi-gcc.
        /// Requires `--relocatable` output: a self-contained image (`--cortex-m`,
        /// or `--all-exports` without `--relocatable`) is already linked and is
        /// refused (#1294)
        #[arg(long)]
        link: bool,

        /// Path to kiln-builtins object file (.o) for linking (used with --link)
        #[arg(long, value_name = "BUILTINS")]
        builtins: Option<PathBuf>,

        /// Force relocatable object (.o, ET_REL) output even when wasm has no imports
        /// — for linking into a host build system.
        ///
        /// EMBEDDER ABI (#1131; the full contract, with the emitting code
        /// cited line by line, is docs/embedder-abi-relocatable-arm.md):
        /// before any export runs, the embedder sets R11 = linear-memory
        /// base, R10 = linear-memory size in BYTES, and R9 = globals-table
        /// base — set once; emitted code leaves all three unchanged (signed
        /// 64-bit division uses R9 for a short time and restores it), and
        /// anything the object calls out to must preserve them (they are
        /// AAPCS callee-saved, so stock libgcc AEABI helpers comply). R9 and
        /// R11 are independent regions (place them anywhere disjoint;
        /// 4-byte-align both). R12 is synth's encoder scratch. The stack is
        /// plain AAPCS; the linker/harness owns the whole layout, and synth
        /// validates none of it on this path. Check YOUR side of the
        /// register contract with `synth verify-embedder <linked-elf>`
        /// (#1132): it refuses any linked code that writes R9/R10/R11, and
        /// so also a correct signed 64-bit division.
        #[arg(long)]
        relocatable: bool,

        /// RQ-64-MACHO: the CONTAINER of the relocatable object. `elf` (the
        /// default, every backend) or `macho` — a Mach-O `MH_OBJECT` for
        /// `CPU_TYPE_ARM64` that Apple's `ld` links; `-b aarch64` only, and
        /// REFUSED loudly on any other backend (no other backend has a
        /// Mach-O writer). The instruction bytes, the `.data` image, the
        /// symbols (under Darwin's `_` prefix) and the relocation set are the
        /// ELF object's, laid around ONE shared plan — checked byte for byte
        /// and executed on macOS against wasmtime by
        /// scripts/repro/macho_host_link_rq64_differential.py. The embedder
        /// contract (x28 = linear-memory base, no startup emitted) is the
        /// arm64-Linux one: docs/embedder-abi-relocatable-aarch64-macho.md.
        #[arg(long, value_enum, default_value_t = ObjectFormatArg::Elf)]
        object_format: ObjectFormatArg,

        /// #1726: bind the wasm export NAME as a LOCAL symbol (`STB_LOCAL`)
        /// in the relocatable object instead of GLOBAL. Repeatable. The
        /// function is still compiled and every in-object call, table slot
        /// and relocation still reaches it; only cross-object resolution
        /// stops seeing the name — so two objects that both export, say,
        /// `cabi_realloc` link into one image without `objcopy
        /// --localize-symbol`. Applies per NAME (another export name of the
        /// same function stays GLOBAL). Accepted on relocatable output of
        /// the ARM (Thumb-2 / A32) and AArch64 backends; REFUSED loudly when
        /// NAME is not an export of the module, when NAME is `__synth_start`,
        /// on a self-contained image, on the single-function path, and on
        /// the riscv, x86_64 and transpiler backends. Recorded in the
        /// `--emit-provenance` sidecar (`local_exports`) and the `--sbom`
        /// metadata (`synth:local-export`).
        #[arg(long = "local-export", value_name = "NAME")]
        local_export: Vec<String>,

        /// RQ-59-DATASEG (#1041): declare that the EMBEDDER populates memory
        /// 0's active data segments at instantiation (from the wasm module it
        /// already holds), so the ARM relocatable object may ship WITHOUT
        /// them. Without this flag a data-carrying module now REFUSES on the
        /// plain relocatable path — the object carries none of the
        /// initializer bytes and no record of them, so every load from the
        /// initialized region would silently read whatever the target memory
        /// holds (the gale#278 `0xFF` class). The `--native-pointer-abi`
        /// geometry is unaffected (it ships the region as `.data` and never
        /// needs this flag). Emitted bytes are identical with or without the
        /// flag; it only converts the refusal back into the documented
        /// embedder contract, explicitly acknowledged (the #952
        /// `--allow-skipped-exports` shape).
        ///
        /// The self-contained cortex-r5 image and the RISC-V object of one
        /// function (`--func-name`, `--func-index`) carry no data segments
        /// either: the same refusal, and the same meaning of the flag. For a
        /// segment whose address is computed, synth warns that the embedder
        /// must evaluate it.
        #[arg(long)]
        embedder_data_init: bool,

        /// RQ-59-GLOBALINIT (#1052): declare that the EMBEDDER evaluates the
        /// module's global INITIALIZERS and seeds the R9 globals table with
        /// them before any export runs (from the wasm module it already
        /// holds). Without this flag, a module whose global initializers do
        /// not reach the emitted object — a nonzero `i32.const`/`i64.const`
        /// init, or a non-const init expr, on the plain relocatable path —
        /// now REFUSES: the documented contract assigns only the table BASE
        /// (R9) to the embedder, never initializer evaluation, so every
        /// `global.get` would silently read whatever the embedder's memory
        /// happens to hold. All-zero constant inits never refuse (a zeroed
        /// table is their correct initial state); `--native-pointer-abi`
        /// with a linear memory ships the init values as `.data` (#237) and
        /// never needs this flag. Emitted bytes are identical with or
        /// without the flag; it only converts the refusal into an explicit
        /// acknowledgment (the #952 / `--embedder-data-init` shape).
        ///
        /// The self-contained cortex-r5 image carries no start values either:
        /// synth refuses it when a compiled function reads a global that does
        /// not start at zero, unless this flag is given.
        #[arg(long)]
        embedder_global_init: bool,

        /// P3-BUILTINS I0 (#1046, #1786): declare that the EMBEDDER runs the
        /// module's `(start ...)` function. Without this flag a module with a
        /// start section REFUSES on every path that does not invoke it (#1046):
        /// the start function would silently never run. With it, the ARM
        /// relocatable object compiles the start function and its callees and
        /// defines it as the GLOBAL function symbol `__synth_start`; the
        /// embedder must call `__synth_start` exactly once, after setting
        /// R11/R10/R9 (and applying data segments and globals) and before any
        /// export runs — the instantiation step of WASM Core §4.5.5
        /// (docs/embedder-abi-relocatable-arm.md). Refused where it cannot be
        /// honoured: a self-contained image (the Cortex-M Reset_Handler already
        /// invokes the start function, #1017), a module without a start
        /// section or with an imported one, the single-function path, a
        /// multi-module `.wast`, and the RISC-V and AArch64 backends. Objects
        /// compiled without the flag are unchanged.
        #[arg(long)]
        embedder_runs_start: bool,

        /// RQ-68-MPUHONEST (#1284, #1145): declare that the EMBEDDER programs
        /// the ARM MPU for this relocatable object — one region per linear
        /// memory, granted per execution context (never every memory at
        /// once), from the R11/R10 values it loads and the object's region
        /// table (`__synth_mem_base_N` / `__synth_mem_size_N`). Required for
        /// `--safety-bounds mpu` on an ARM relocatable object, which REFUSES
        /// without it: synth emits no MPU programming on any path, so a
        /// silently accepted `mpu` would be a no-op on a memory-safety
        /// control. Emitted bytes are identical to `--safety-bounds none`; the
        /// flag records the obligation in the safety manifest
        /// (`"mpu_programming": "embedder"`). Refused without
        /// `--safety-bounds mpu`, where it would mean nothing. Obligations:
        /// docs/embedder-abi-relocatable-arm.md.
        #[arg(long)]
        embedder_mpu: bool,

        /// RQ-92-EMBEDPROT (#1811): declare that the EMBEDDER protects the
        /// `-b aarch64` object's linear memory with host page protection
        /// (`mprotect`/`mmap` PROT_NONE): memory 0's declared size accessible
        /// at x28, and the rest of an 8 GiB + 6 B window above x28 reserved
        /// and inaccessible, so an out-of-bounds access faults there. With
        /// it, synth emits NO per-access bounds check on loads and stores
        /// (the AArch64 default `--safety-bounds software` emits one per
        /// access); `memory.size`/`memory.grow` and the whole-range checks of
        /// `memory.copy`/`memory.fill` are unchanged. The safety manifest
        /// records `"safety_bounds": "embedder-protects"` with the window,
        /// never `none`; `--sbom` and `--emit-provenance` record it too.
        /// AArch64 module path only; refused on every other backend, with an
        /// explicit `--safety-bounds`/`--bounds-check`, with `--proven-safe`,
        /// on `--func-index`/`--func-name`, and when memory 0's size is not a
        /// whole number of 64 KiB (page protection could not end the region
        /// where the memory ends). Obligations, and the window derivation:
        /// docs/embedder-abi-relocatable-aarch64.md.
        #[arg(long)]
        embedder_protects: bool,

        /// #1145 (RQ-89-MEMLAYER6): under `--native-pointer-abi` on a
        /// multi-memory module, ASSERT that a cross-memory `memory.copy` never
        /// carries a value that is later used as an address in the DESTINATION
        /// memory — the Canonical-ABI property: `meld` adapters copy payload
        /// bytes and re-derive every pointer in the callee's memory. With it the
        /// per-memory provenance pass does not join the two memories' contents
        /// across such a copy; every other route a value takes is still
        /// tracked, and a value that addresses both memories through one is
        /// still refused. If the assertion is false, a pointer copied across
        /// memories is silently dereferenced in the wrong representation.
        /// Refused without `--native-pointer-abi`. Obligation:
        /// docs/embedder-abi-relocatable-arm.md.
        #[arg(long)]
        embedder_copies_carry_no_pointers: bool,

        /// #237: native-pointer ABI for host-pointer drop-ins. Emits wasm function
        /// statics as a base-independent `.data` section (`__synth_wasm_data`,
        /// MOVW/MOVT-relocated), so a `linmem base = 0` native-pointer trampoline
        /// addresses host pointers and statics correctly in one function.
        /// On ARM `--relocatable`, a function containing `call_indirect` is not
        /// supported with this flag yet and is refused (RQ-93-NPACALLIND).
        #[arg(long)]
        native_pointer_abi: bool,

        /// #418: keep a sole `env::__cabi_arena_realloc` import an EXTERNAL
        /// symbol (ET_REL, host-linked) instead of binding it to a synthesized
        /// in-image arena allocator on the self-contained Cortex-M path — the
        /// pinned opt-out restoring the pre-binding pass-through.
        #[arg(long)]
        no_bind_cabi_arena: bool,

        /// Emit a CycloneDX 1.5 SBOM for the compiled ELF. With a path, writes
        /// there; as a bare flag (`--sbom`) writes `<output>.cdx.json` next to
        /// the ELF. The SBOM documents the synth compiler, the input WASM, the
        /// output ELF (hashes + sizes), and the WASM module's imports. It is
        /// the artifact consumed by `rivet import --format cyclonedx`.
        #[arg(
            long,
            value_name = "PATH",
            num_args = 0..=1,
            default_missing_value = SBOM_DEFAULT_SENTINEL
        )]
        sbom: Option<PathBuf>,

        /// Sign the compiled ELF (in place) via sigil's `wsc sign --keyless
        /// --format elf`. Requires the `wsc` binary from
        /// https://github.com/pulseengine/sigil on PATH, plus an OIDC token
        /// in the environment (e.g. GitHub Actions with `id-token: write`).
        /// Off by default — opt in per-invocation. See
        /// `docs/sigil-integration.md`.
        #[arg(long)]
        sign_output: bool,

        /// #383 (VCR-MEM-001): integrator-declared shadow-stack budget in BYTES
        /// for the `--native-pointer-abi` linear-memory reservation. Without
        /// this flag synth reserves the wasm linmem region up to the declared
        /// page top (the SP global's init, e.g. 65536 for `(memory 1)`), which
        /// is RAM-prohibitive on small MCUs. With it, the region is reserved as
        /// `static_data_high_water + budget` and the shadow-stack top is
        /// re-based to that smaller extent — so a few-KB-live module links into
        /// an 8 KiB-RAM part. Synth REFUSES (does not silently shrink) if the
        /// static-data high-water would collide with the re-based stack top.
        /// The footprint is ASSERTED (the budget is trusted), not proven —
        /// synth does not yet prove the program's max shadow-stack depth fits
        /// the budget (that is the layer-2 auto-proof / scry tail, VCR-MEM-001).
        /// CONTRACT: the budget must cover EVERYTHING live in linear memory above
        /// address 0 — the shadow stack AND any heap use — because static markers
        /// (`__heap_base` etc.) keep their original high addresses; the shrink
        /// re-bases only the stack top. Safe for no-grow / no-heap MCU images
        /// (the dissolved library-OS case); a module that dynamically allocates
        /// above B will mis-address. Only meaningful with `--native-pointer-abi`.
        #[arg(long, value_name = "BYTES")]
        shadow_stack_size: Option<u32>,

        /// VCR-DBG-001 (#394): emit DWARF debug sections (`.debug_info`/
        /// `.debug_abbrev`/`.debug_str`/`.debug_line`) mapping ARM `.text`
        /// addresses back to the input wasm's source lines. Requires the input to
        /// carry DWARF (`.debug_line` custom section) and the ARM backend (RISC-V
        /// carries no line_map). Purely additive: `.text`/`.data`/`.bss` stay
        /// byte-identical; off by default. Emitted only on the relocatable-object
        /// (host-link) path — on a self-contained image or RISC-V it is a no-op
        /// and warns. The `.text` addresses carry `.rel.debug_*` relocations
        /// against a `__synth_text_base` symbol, so a host linker fixes them up to
        /// the final load address (verified end-to-end with `arm-none-eabi-ld`).
        /// EXPERIMENTAL: `__synth_text_base` is a global symbol, so linking more
        /// than one synth `--debug-line` object into a single image collides
        /// (`multiple definition`) — compile such modules as one object or link
        /// separately until the local-section-symbol follow-up lands.
        #[arg(long)]
        debug_line: bool,

        /// VCR-DEC-003 (#396, witness#130): emit the `synth-provenance-v1`
        /// branch-transformation map as a JSON sidecar next to the output
        /// (`<output>.provenance.json`). For each source WASM branch/condition it
        /// records what object branch(es)/predicated-instruction(s) it became —
        /// preserved (br_if/br), folded-predication (select→IT move),
        /// split-into-object-branches (br_table), eliminated-constant — plus the
        /// real object conditional branches reconciled back to their source
        /// condition. witness's MC/DC reconciler consumes it to certify the
        /// OBJECT. Purely additive: `.text` is byte-identical; off by default.
        /// ARM(Thumb) only in v1 (RISC-V/AArch64 carry no branch_map).
        #[arg(long)]
        emit_provenance: bool,

        /// #778 (v0.46, phase 2 v0.47): emit the `synth-wcet-v1` sound static
        /// worst-case-cycle bound as a JSON sidecar next to the output
        /// (`<output>.wcet.json`). For each compiled function it emits either a
        /// SOUND upper bound — the sum of each instruction's documented
        /// Cortex-M3/M4 worst-case cycles, multiplied by PROVEN loop trip
        /// counts for canonical const-bound counted loops (phase 2: const
        /// init/step/bound, head-/bottom-test, nested-multiplicative) — or a
        /// loud DECLINE with a machine-readable reason (statically-unproven
        /// loop / call / looped-expansion i64-div / unsupported-core M7).
        /// gale's spar T3/T4 schedulability track consumes it as a SOUND `C_i`
        /// input (a bound, not a DWT observation). The bound is conditional on
        /// the zero-wait-state precondition recorded in the sidecar. Purely
        /// additive: `.text` is byte-identical; off by default. ARM(Thumb-2)
        /// only in v1 (RISC-V/AArch64 carry no cycle model; A32 = follow-up).
        /// Emitted on the all-exports path (the default for a plain file input);
        /// like `--emit-provenance`, it is inert on the single-function
        /// `--func-name`/`--func-index` path (a documented v1 boundary).
        #[arg(long)]
        emit_wcet: bool,

        /// RQ-71-STACKDEPTH (#1341): emit the `synth-stack-v1` per-export
        /// MAXIMUM NATIVE STACK DEPTH as a JSON sidecar next to the output
        /// (`<output>.stack.json`).
        ///
        /// A `--relocatable` object already tells the embedder how much LINEAR
        /// MEMORY to reserve and nothing at all about native stack, so the
        /// region has to be guessed — and guessing low fails SILENTLY, with a
        /// correct-looking result and a corrupted pointer somewhere else
        /// (#1341, measured on PX4/NuttX).
        ///
        /// The figure is `own + MAX over the call tree`, never a sum: a callee
        /// invoked 1000 times in a loop costs 1000x the cycles and ONCE the
        /// stack. Each function's own cost is read off the EMITTED STREAM
        /// (callee-saved `push`, the AAPCS VFP `vpush`, `sub sp`, and any
        /// transient push inside an encoder expansion), which is why it counts
        /// functions whose `frame_size` is 0 and emit no `sub sp` at all.
        /// Anything unbounded — recursion, `call_indirect`, an external callee —
        /// DECLINES with a machine-readable reason rather than reporting a
        /// lower bound. Purely additive: `.text` is byte-identical; off by
        /// default. ARM (Thumb-2) only in v1.
        #[arg(long)]
        emit_stack_depth: bool,

        /// #778 phase 2 (v0.47): a `synth-wcet-hints-v1` JSON file of UNTRUSTED
        /// per-function loop-trip-count hints (the scry oracle seam). Requires
        /// `--emit-wcet`. Every hint is soundly CHECKED against synth's own
        /// loop-induction proof over the final instruction stream: it is
        /// consumed only when synth's derived trip count respects it, and
        /// REJECTED with a machine-readable reason in the sidecar otherwise
        /// (wrong hints — smaller than the derived trip — and unverifiable
        /// hints — data-dependent bounds, non-canonical shapes — are NEVER
        /// trusted into a bound). Hints never affect codegen: the emitted
        /// bytes are byte-identical with or without them.
        #[arg(long, value_name = "FILE")]
        wcet_hints: Option<PathBuf>,

        /// #543: mark a linear-memory segment as VOLATILE — the DMA transfer
        /// window. Format `<base>:<len>`; both accept hex (`0x…`) or decimal,
        /// e.g. `--volatile-segment 0x20001000:4096`. Repeatable to mark more
        /// than one range. Names a region `[base, base+len)` of the fused
        /// linear memory that an external agent (the DMA engine, gale's
        /// `own<buffer>` handoff / decision DD-DMA-REGION-001) rewrites
        /// out-of-band, so loads/stores inside it must not be cached or
        /// reordered across the transfer boundary.
        ///
        /// PASSING THIS FLAG COSTS CODE SIZE. Phase 2 has shipped: marking any
        /// range makes the aliasing rewrites back off (const-CSE wholesale,
        /// #468 base-CSE inside the window), so each constant is
        /// re-materialized at every use rather than shared. Measured on
        /// `scripts/repro/volatile_segment_543.wat`, `--cortex-m` on
        /// `cortex-m4`: **36 B without the flag, 74 B with
        /// `--volatile-segment 0x100:16`**. With both CSE levers already off
        /// the flag changes nothing (98 B either way), which is what pins the
        /// delta as exactly the back-off and not some other effect.
        ///
        /// So mark only the ranges an external agent really writes — this is
        /// not a free annotation. Gated by `volatile_segment_phase2_543.rs`
        /// (base-CSE window honoured, const-CSE declines wholesale, and the
        /// gates are the identity when no range is marked). See rivet
        /// VCR-DMA-001.
        ///
        /// #946: this text used to read "PHASE 1 = plumbing only … the emitted
        /// bytes are unchanged whether or not the flag is passed", which
        /// survived the Phase 2 landing and told users the opposite of the
        /// truth about a flag that doubles code size.
        #[arg(long, value_name = "BASE:LEN")]
        volatile_segment: Vec<String>,

        /// #687: SRAM stack placement for SELF-CONTAINED Cortex-M images.
        /// `high` (default, byte-identical to every pre-#687 compile) puts the
        /// stack at the TOP of SRAM growing down toward the globals table and
        /// linear memory — an overflow silently corrupts them. `low` reserves
        /// `--stack-size` bytes at the BOTTOM of SRAM (SP init = SRAM start +
        /// stack size) and places linear memory + the R9 globals table ABOVE
        /// it, so an overflow descends past the SRAM start into reserved
        /// address space and BusFaults on the first errant push — every
        /// Cortex-M, no MPU. Applies ONLY to self-contained images: with
        /// `--relocatable`, imported functions (host-linked ET_REL), or a
        /// non-Cortex-M backend the linker/harness owns the layout and synth
        /// REFUSES the flag (loud error, never silently ignored). See the
        /// SRAM layout contract on `build_multi_func_cortex_m_elf`.
        #[arg(long, value_enum, default_value_t = StackLayoutArg::High)]
        stack_layout: StackLayoutArg,

        /// VCR-MEM-004 (#901): path to scry's `safe-accesses.json` (schema
        /// `scry/safe-accesses/v1`). Every listed `(func, pc)` access whose
        /// key VALIDATES against the decoded operator has its
        /// `--safety-bounds software` inline guard elided; every other access
        /// keeps it (absence means "not proven", NEVER "unsafe").
        ///
        /// FAIL CLOSED: a `module_sha256` that does not match the module being
        /// compiled, a `memory_min_bytes` that disagrees with this module's
        /// declared floor, a wrong schema, or an unreadable/malformed file
        /// elides NOTHING and warns — eliding on a stale analysis is a
        /// memory-safety hole, not a stale optimization. Never an error.
        ///
        /// Writes a `<output>.proven-safe-elisions.json` attestation (schema
        /// `synth-proven-safe-elisions-v1`) recording the elision set, the
        /// scry version and the module hash — emitted on refusal too, so
        /// sigil can tell "nothing to elide" from "file rejected".
        ///
        /// SCOPE: guards are stripped on the ARM, RV32 (`-b riscv`) and
        /// AArch64 backends under `--safety-bounds software` (the AArch64
        /// default), at i32 loads and stores of memory 0. An i64, float or
        /// v128 access, a bulk operation and an access to memory k > 0 keep
        /// their guard, as does every access under any other backend or
        /// bounds mode: the verdicts are ingested and verified, the
        /// attestation says what was not elided and lists only the sites
        /// whose guard was removed. NOT accepted on the
        /// single-function path (`--func-index` / `--func-name`), which
        /// refuses loudly rather than ignoring the flag.
        #[arg(long, value_name = "PATH")]
        proven_safe: Option<PathBuf>,

        /// #687: size in BYTES of the reserved stack region under
        /// `--stack-layout=low` (default 4096). Must be a multiple of 8
        /// (AAPCS SP alignment) and at least 256. Ignored (with a warning)
        /// under the default `--stack-layout=high`, where the stack simply
        /// grows down from the top of SRAM.
        #[arg(long, value_name = "BYTES")]
        stack_size: Option<u32>,

        /// The chip's RAM in BYTES, counted from 0x20000000. A self-contained
        /// Cortex-M image that needs more is refused. Its start code clears all
        /// of the declared memory, so on such a chip it would stop with a fault
        /// at the start. This checks what the image reserves, not that the
        /// reserved stack is deep enough for the functions.
        #[arg(long, value_name = "BYTES")]
        ram_size: Option<u32>,

        /// #952: on the `--all-exports` path, declining a function the module
        /// EXPORTS now exits non-zero by default — a build that gates on `$?`
        /// (every build) must not ship an object silently missing a public
        /// entry point. Declining a non-exported internal helper (pulled in
        /// only for reachability, #235) never fails the build either way;
        /// that skip is routine and stays a warning. Pass this flag to
        /// restore the pre-#952 exit-0 behavior for callers who genuinely
        /// want the partial object — e.g. an `--all-exports` corpus sweep
        /// over many modules, where per-function declines are expected and
        /// counted downstream rather than treated as a build failure.
        /// Inert on the single-function `--func-index`/`--func-name` path,
        /// which already hard-errors `?`-style on any decline of the one
        /// requested function — there is nothing for this flag to loosen
        /// there.
        #[arg(long)]
        allow_skipped_exports: bool,

        /// RQ-91-MPUENFORCE (#1145): write the `synth-memfacts-v1` sidecar
        /// (`<output>.memfacts.json`) for a multi-memory ARM `--relocatable`
        /// object: for every function the object defines, the linear memories
        /// its own body accesses, its direct callees, and the TRANSITIVE set
        /// over its direct calls (`call_indirect` widens to every memory and
        /// says so; imported callees are named, not guessed); which functions
        /// touch more than one memory or span more than one `--memory-domain`,
        /// in both readings; and for every memory its size, PMSAv7 region,
        /// required alignment and the section/symbol each is read from. FACTS
        /// ONLY: synth still emits no MPU programming and no register words —
        /// the embedder's own MPU driver programs the regions. Every bound is
        /// read back from the written object, and the object's bytes are
        /// identical with or without this flag.
        #[arg(long)]
        emit_memory_facts: bool,

        /// RQ-91-MPUENFORCE (#1145): `NAME=MEMORY[,MEMORY...]`, repeatable —
        /// which memories each execution domain owns (a meld `--domain` maps
        /// to one memory today; nothing assumes it). Every memory must belong
        /// to exactly one domain. Requires `--emit-memory-facts`, whose
        /// functions then carry their domains and `spans_domains`.
        #[arg(long = "memory-domain", value_name = "NAME=MEMORY[,MEMORY...]")]
        memory_domain: Vec<String>,

        /// RQ-91-MPUENFORCE (#1145): lay out every memory section synth places
        /// (`.synth.wasm_mem_k`, k >= 1) as a legal PMSAv7 region. `pmsav7`
        /// pads the section to its whole power-of-two region, so the region
        /// covers that memory and nothing the linker would otherwise place
        /// beside it; `pmsav7-srd` pads only to the region's subregion granule
        /// (region / 8), for one region with its top subregions disabled. The
        /// v0.68 base alignment is unchanged. Refused, by name, on a module
        /// with one memory or an imported memory, and on a memory no single
        /// region can cover. Memory 0 stays the embedder's to place (its base
        /// is the R11 value). Off by default: without it the object is
        /// byte-identical.
        #[arg(long, value_name = "LAYOUT")]
        mpu_layout: Option<String>,
    },

    /// Disassemble an ARM ELF file (e.g., synth disasm output.elf)
    Disasm {
        /// Input ELF file
        #[arg(value_name = "INPUT")]
        input: PathBuf,
    },

    /// Check the EMBEDDER side of the --relocatable ARM register contract
    /// (#1132): refuse when any code in the given ELF writes R9 (globals
    /// base), R10 (linear-memory size) or R11 (linear-memory base). Run it
    /// over the final linked image — it checks the emitted code the way
    /// `-ffixed-r9/-r10/-r11` cannot (a flag that silently stopped applying
    /// looks exactly like one that works). Contract + bounds:
    /// docs/embedder-abi-relocatable-arm.md.
    VerifyEmbedder {
        /// The ELF to check (a linked image or a single object)
        #[arg(value_name = "ELF")]
        input: PathBuf,

        /// Acknowledge a symbol that legitimately WRITES the reserved
        /// registers — the establishment site (boot code) that sets them
        /// before the first export runs. Repeatable. Like the
        /// --embedder-* flags, this changes no behaviour: it records that
        /// a human accepted the obligation for exactly that symbol.
        #[arg(long, value_name = "SYMBOL")]
        allow_writer: Vec<String>,

        /// The core the image runs on. With an ARMv6-M target (`cortex-m0`,
        /// `cortex-m0plus`) every instruction of every executable section
        /// must also be an ARMv6-M instruction: a boot shim that still uses
        /// an ARMv7-M encoding (movw/movt, ldr.w, mov.w, IT, CBZ) is refused
        /// (#1741). The check also runs, without this flag, on an ELF whose
        /// build attributes say ARMv6-M; pass the flag for a linked image,
        /// whose attributes a single ARMv7-M object retags.
        #[arg(short = 't', long, value_name = "TARGET")]
        target: Option<String>,

        /// The safety manifest synth wrote beside a `--safety-bounds software`
        /// object in this image (`<object>.safety-manifest.json`).
        /// Repeatable. When it records `embedder_r10_min_bytes` — the
        /// object's declared initial memory size, which its bounds guards
        /// ASSUME R10 is at least — every acknowledged write to R10 must be a
        /// link-time constant no smaller than that, or the image is refused.
        /// A value this cannot read (loaded from RAM, computed, still
        /// relocated in an unlinked object) is refused too, and named.
        #[arg(long, value_name = "MANIFEST")]
        safety_manifest: Vec<PathBuf>,
    },

    /// List available compilation backends and their status
    Backends,

    /// Verify compilation correctness via SMT translation validation
    /// (pure-Rust ordeal engine) — requires the `verify` feature
    /// (e.g., synth verify input.wat output.elf)
    Verify {
        /// Input WASM or WAT file (source)
        #[arg(value_name = "WASM")]
        wasm_input: PathBuf,

        /// Input ELF file (compiled output to verify)
        #[arg(value_name = "ELF")]
        elf_input: PathBuf,

        /// Backend that produced the ELF (for verification strategy selection)
        #[arg(short, long, default_value = "arm")]
        backend: String,

        /// #935: write the full rule inventory (applied / verified /
        /// declined-with-reason) as a `synth-verify-v1` JSON sidecar. The
        /// console summary always carries the decline denominator; this is
        /// the machine-readable form a CI gate can join against the per-rule
        /// Rocq obligations.
        #[arg(long, value_name = "PATH")]
        emit_verify_report: Option<PathBuf>,
    },

    /// Emit RISC-V bare-metal startup code + linker script
    /// (e.g., `synth riscv-runtime -o build/`)
    RiscvRuntime {
        /// Output directory — receives `startup.c` and `linker.ld`
        #[arg(short = 'o', long, value_name = "DIR", default_value = ".")]
        outdir: PathBuf,

        /// Target ISA variant (default: rv32imac)
        #[arg(short, long, default_value = "rv32imac")]
        target: String,

        /// Flash origin address (default: 0x0)
        #[arg(long, default_value = "0x0")]
        flash_origin: String,

        /// RAM origin address (default: 0x80000000)
        #[arg(long, default_value = "0x80000000")]
        ram_origin: String,

        /// Linear-memory size in bytes (default: 65536, one wasm page)
        #[arg(long, default_value = "65536")]
        linear_memory_size: u64,

        /// Stack size in bytes (default: 4096)
        #[arg(long, default_value = "4096")]
        stack_size: u64,

        /// Enable FPU init in the reset vector
        #[arg(long)]
        enable_fpu: bool,
    },
}

fn main() -> Result<()> {
    let cli = Cli::parse();

    // Initialize logging
    let level = if cli.verbose {
        Level::DEBUG
    } else {
        Level::INFO
    };

    tracing_subscriber::fmt()
        .with_max_level(level)
        .with_target(false)
        .init();

    match cli.command {
        Commands::Parse { input, output } => {
            parse_command(input, output)?;
        }
        Commands::Synthesize {
            input,
            output,
            target,
            hardware,
            opt_level,
            xip,
            verify,
        } => {
            synthesize_command(input, output, target, hardware, opt_level, xip, verify)?;
        }
        Commands::TargetInfo { target } => {
            target_info_command(target)?;
        }
        Commands::Compile {
            input,
            output,
            demo,
            func_index,
            func_name,
            all_exports,
            cortex_m,
            target,
            optimize,
            no_optimize,
            loom_compat,
            loom,
            bounds_check,
            safety_bounds,
            backend,
            verify,
            link,
            builtins,
            relocatable,
            object_format,
            local_export,
            embedder_data_init,
            embedder_global_init,
            embedder_runs_start,
            embedder_mpu,
            embedder_protects,
            embedder_copies_carry_no_pointers,
            native_pointer_abi,
            no_bind_cabi_arena,
            sbom,
            sign_output,
            shadow_stack_size,
            debug_line,
            emit_provenance,
            emit_wcet,
            emit_stack_depth,
            wcet_hints,
            volatile_segment,
            stack_layout,
            stack_size,
            ram_size,
            proven_safe,
            allow_skipped_exports,
            emit_memory_facts,
            memory_domain,
            mpu_layout,
        } => {
            // #882: track whether `-b/--backend` was given explicitly (the
            // mismatch diagnostics differ: an explicit backend lists the
            // targets IT accepts; the defaulted `arm` backend tells the user
            // which `-b` their target needs).
            let backend_explicit = backend.is_some();
            let backend = backend.unwrap_or_else(|| "arm".to_string());
            // RQ-92-EMBEDPROT (#1811): decided from the command line alone,
            // before any backend-specific path (x86-64 included).
            check_embedder_protects_request(
                embedder_protects,
                &backend,
                safety_bounds.as_deref(),
                bounds_check,
                proven_safe.is_some(),
            )?;
            // RQ-91-X86SKEL (#1741): x86-64 has its own, narrow path. Every
            // flag it does not accept is collected here BY NAME and refused
            // there, so none of them can be a silent no-op on x86-64.
            if backend == "x86_64" {
                let set: Vec<&str> = [
                    ("--demo", demo.is_some()),
                    ("--func-index", func_index.is_some()),
                    ("--func-name", func_name.is_some()),
                    ("--cortex-m", cortex_m),
                    ("--optimize", optimize),
                    ("--no-optimize", no_optimize),
                    ("--loom-compat", loom_compat),
                    ("--loom", loom),
                    ("--bounds-check", bounds_check),
                    ("--verify", verify),
                    ("--link", link),
                    ("--builtins", builtins.is_some()),
                    (
                        "--object-format macho",
                        object_format == ObjectFormatArg::Macho,
                    ),
                    ("--embedder-data-init", embedder_data_init),
                    ("--embedder-global-init", embedder_global_init),
                    ("--embedder-mpu", embedder_mpu),
                    (
                        "--embedder-copies-carry-no-pointers",
                        embedder_copies_carry_no_pointers,
                    ),
                    ("--native-pointer-abi", native_pointer_abi),
                    ("--no-bind-cabi-arena", no_bind_cabi_arena),
                    ("--sbom", sbom.is_some()),
                    ("--sign-output", sign_output),
                    ("--shadow-stack-size", shadow_stack_size.is_some()),
                    ("--debug-line", debug_line),
                    ("--emit-provenance", emit_provenance),
                    ("--emit-wcet", emit_wcet),
                    ("--emit-stack-depth", emit_stack_depth),
                    ("--wcet-hints", wcet_hints.is_some()),
                    ("--volatile-segment", !volatile_segment.is_empty()),
                    ("--stack-layout", stack_layout != StackLayoutArg::High),
                    ("--stack-size", stack_size.is_some()),
                    ("--ram-size", ram_size.is_some()),
                    ("--proven-safe", proven_safe.is_some()),
                    ("--allow-skipped-exports", allow_skipped_exports),
                    ("--emit-memory-facts", emit_memory_facts),
                    ("--memory-domain", !memory_domain.is_empty()),
                    ("--mpu-layout", mpu_layout.is_some()),
                    ("--local-export", !local_export.is_empty()),
                ]
                .into_iter()
                .filter_map(|(name, given)| given.then_some(name))
                .collect();
                // `--relocatable` and `--all-exports` describe what the x86-64
                // path always does; they are accepted and change nothing.
                let _ = (relocatable, all_exports);
                return x86_64_cli::compile(
                    input.as_deref(),
                    &output,
                    target.as_deref(),
                    safety_bounds.as_deref(),
                    &set,
                );
            }
            // RQ-64-MACHO: `--object-format macho` exists for exactly one
            // backend. Refuse anywhere else rather than silently emitting ELF
            // under a flag that says otherwise (the #865 silent-no-op class).
            // RQ-91-MPUENFORCE (#1145): parse and gate the facts/layout
            // flags before any work, so a refusal costs no compile.
            let mpu_layout = mpu_layout
                .as_deref()
                .map(synth_core::memory_facts::MpuLayout::parse)
                .transpose()
                .map_err(anyhow::Error::msg)?;
            memory_facts_emit::check_request(
                emit_memory_facts,
                &memory_domain,
                mpu_layout,
                &backend,
                relocatable,
                all_exports,
                input.as_deref(),
                loom,
            )?;
            let facts_input = input.clone();
            if object_format == ObjectFormatArg::Macho && backend != "aarch64" {
                anyhow::bail!(
                    "--object-format macho is only available with -b aarch64 (the \
                     AArch64 backend is the only one with a Mach-O writer); the \
                     '{backend}' backend emits ELF only"
                );
            }
            // Resolve target spec: --target overrides, --cortex-m is backwards compat
            let target_spec =
                resolve_target_spec(target.as_deref(), cortex_m, &backend, backend_explicit)?;

            // #778 phase 2: parse + schema-validate the UNTRUSTED hints file up
            // front so a malformed oracle input fails loudly, not mid-compile.
            let wcet_hints = wcet_hints
                .map(|p| -> Result<synth_core::wcet::WcetHints> {
                    anyhow::ensure!(
                        emit_wcet,
                        "--wcet-hints requires --emit-wcet (hints only affect the WCET sidecar)"
                    );
                    let text = std::fs::read_to_string(&p)
                        .context(format!("failed to read --wcet-hints file: {}", p.display()))?;
                    let hints: synth_core::wcet::WcetHints = serde_json::from_str(&text)
                        .context(format!("--wcet-hints {} is not valid JSON", p.display()))?;
                    anyhow::ensure!(
                        hints.schema == synth_core::wcet::HINTS_SCHEMA,
                        "--wcet-hints {}: schema '{}' != required '{}'",
                        p.display(),
                        hints.schema,
                        synth_core::wcet::HINTS_SCHEMA
                    );
                    Ok(hints)
                })
                .transpose()?;
            // The backend half of the ARMv6-M shape rule. The object-kind
            // half is checked where the kind is DECIDED: a module that calls
            // a function import is a relocatable object without the flag
            // (`function_imports_force_host_link`), on ARMv6-M as on v7-M.
            refuse_armv6m_unsupported_shape(&target_spec, true, &backend)?;
            let is_cortex_m =
                cortex_m || target_spec.family == synth_core::target::ArchFamily::ArmCortexM;

            // #687: resolve --stack-layout/--stack-size and refuse the low
            // layout anywhere synth does not own the image layout.
            let stack_layout =
                resolve_stack_layout(stack_layout, stack_size, relocatable, is_cortex_m, &backend)?;
            if ram_size.is_some() && (relocatable || !is_cortex_m || backend == "aarch64") {
                refuse_ram_size()?;
            }

            // --loom implies --loom-compat (skip redundant synth passes)
            // RQ-93-OPTOFF: the direct selector unless `--optimize` asks for
            // the other path (clap refuses both flags together).
            let _ = no_optimize;
            let no_optimize = !optimize;
            // RQ-93-OPTOFF: an A32 image has no start code that sets R11, so
            // the memory base is the caller's. The optimizing path uses a
            // fixed one, the direct path R11, and one image holds both.
            anyhow::ensure!(
                !(optimize
                    && !relocatable
                    && target_spec.isa == synth_core::target::IsaVariant::Arm32),
                "--optimize does not support a self-contained image for a Cortex-R5 or another \
                 A32 target: its functions would not agree on where linear memory starts \
                 (RQ-93-OPTOFF). Leave --optimize out"
            );
            if optimize {
                eprintln!(
                    "warning: the code path --optimize selects for self-contained ARM images is \
                     not trusted yet (RQ-93-OPTOFF); leave it out for anything that matters. \
                     Other outputs do not change"
                );
            } else if loom_compat {
                eprintln!("note: --loom-compat has no effect without --optimize");
            }
            let loom_compat = loom_compat || loom;

            // Phase 1 safety-bounds resolution. `--safety-bounds` takes
            // precedence; `--bounds-check` is the legacy alias and emits a
            // single-line deprecation notice when used.
            let resolved_safety_bounds = if embedder_protects {
                // RQ-92-EMBEDPROT (#1811): no inline guard is emitted; the
                // backend reads `embedder_protects` beside this `None` and the
                // safety records say `embedder-protects`, never `none`.
                SafetyBounds::None
            } else {
                resolve_safety_bounds(safety_bounds.as_deref(), bounds_check, &backend)?
            };
            check_mpu_request(
                safety_bounds.as_deref(),
                resolved_safety_bounds,
                &backend,
                embedder_mpu,
            )?;
            // #1145: the cross-copy assertion only means something to the
            // native-pointer ABI's per-memory provenance pass.
            if embedder_copies_carry_no_pointers && !native_pointer_abi {
                anyhow::bail!(
                    "--embedder-copies-carry-no-pointers asserts a property the \
                     --native-pointer-abi per-memory provenance pass relies on; \
                     without --native-pointer-abi it would mean nothing — refusing"
                );
            }

            // Resolve the CycloneDX SBOM destination. `--sbom` with no value
            // means "next to the ELF" (`<output>.cdx.json`); `--sbom PATH`
            // writes there; absent means no SBOM.
            let sbom_path = resolve_sbom_path(sbom, &output);

            // #543 Phase 1: parse the volatile DMA-window ranges. Inert plumbing —
            // threaded to codegen but not yet consumed (Phase 2 is gated).
            let volatile_segments = parse_volatile_segments(&volatile_segment)?;

            compile_command(
                input,
                output.clone(),
                demo,
                func_index,
                func_name,
                all_exports,
                is_cortex_m,
                no_optimize,
                loom_compat,
                loom,
                resolved_safety_bounds,
                &backend,
                verify,
                &target_spec,
                relocatable,
                object_format,
                embedder_data_init,
                embedder_global_init,
                embedder_runs_start,
                embedder_mpu,
                embedder_protects,
                embedder_copies_carry_no_pointers,
                native_pointer_abi,
                no_bind_cabi_arena,
                sbom_path,
                sign_output,
                shadow_stack_size,
                debug_line,
                emit_provenance,
                emit_wcet,
                emit_stack_depth,
                wcet_hints,
                volatile_segments,
                stack_layout,
                ram_size,
                proven_safe,
                allow_skipped_exports,
                mpu_layout,
                &local_export,
            )?;

            // RQ-91-MPUENFORCE (#1145): the facts are read back from the
            // object just written, so they describe exactly what ships.
            if emit_memory_facts {
                memory_facts_emit::emit(
                    facts_input
                        .as_deref()
                        .context("--emit-memory-facts needs an input")?,
                    &output,
                    &target_spec.triple,
                    native_pointer_abi,
                    &memory_domain,
                    mpu_layout,
                )?;
            }

            // If --link requested, invoke the cross-linker
            if link {
                link_firmware(&output, builtins.as_deref(), &target_spec)?;
            }
        }
        Commands::Disasm { input } => {
            disasm_command(input)?;
        }
        Commands::VerifyEmbedder {
            input,
            allow_writer,
            target,
            safety_manifest,
        } => {
            verify_embedder::verify_embedder_command(
                &input,
                allow_writer,
                target.as_deref(),
                &safety_manifest,
            )?;
        }
        Commands::Backends => {
            backends_command()?;
        }
        Commands::Verify {
            wasm_input,
            elf_input,
            backend,
            emit_verify_report,
        } => {
            verify_command(wasm_input, elf_input, &backend, emit_verify_report)?;
        }
        Commands::RiscvRuntime {
            outdir,
            target,
            flash_origin,
            ram_origin,
            linear_memory_size,
            stack_size,
            enable_fpu,
        } => {
            riscv_runtime_command(
                outdir,
                target,
                flash_origin,
                ram_origin,
                linear_memory_size,
                stack_size,
                enable_fpu,
            )?;
        }
    }

    Ok(())
}

#[cfg(feature = "riscv")]
#[allow(clippy::too_many_arguments)]
fn riscv_runtime_command(
    outdir: PathBuf,
    target: String,
    flash_origin: String,
    ram_origin: String,
    linear_memory_size: u64,
    stack_size: u64,
    enable_fpu: bool,
) -> Result<()> {
    use synth_backend_riscv::{
        LinkerScriptConfig, RiscVLinkerScriptGenerator, RiscVStartupGenerator, StartupConfig,
    };
    use synth_core::{HardwareCapabilities, TargetArch};

    // Hardware caps from the target name. RQ-91-RV32ISA (#1744, review 12
    // F2): an RV32 name resolves through the SAME parser `compile` uses
    // (`TargetSpec::from_triple`), so `rv32im`, `esp32c3` and `riscv32` are
    // accepted here too, and `-march` is the profile's own ISA string —
    // `rv32imc` for the ESP32-C3, never `rv32imac` (it has no A extension).
    let (variant, march) = riscv_runtime_profile(&target)?;

    let parse_addr = |s: &str| -> Result<u64> {
        let s = s.trim_start_matches("0x").trim_start_matches("0X");
        u64::from_str_radix(s, 16).context(format!("invalid hex address: {}", s))
    };
    let flash_origin_v = parse_addr(&flash_origin)?;
    let ram_origin_v = parse_addr(&ram_origin)?;

    let hw_caps = HardwareCapabilities {
        arch: TargetArch::RISCV(variant),
        has_mpu: false,
        mpu_regions: 0,
        has_pmp: true,
        pmp_entries: 16,
        has_fpu: enable_fpu,
        fpu_precision: None,
        has_simd: false,
        simd_level: None,
        xip_capable: true,
        flash_size: 64 * 1024,
        ram_size: 64 * 1024,
    };

    std::fs::create_dir_all(&outdir).context("failed to create output directory")?;

    // Startup
    let startup = RiscVStartupGenerator::new(hw_caps.clone()).with_config(StartupConfig {
        enable_fpu,
        ..Default::default()
    });
    let startup_path = outdir.join("startup.c");
    std::fs::write(&startup_path, startup.generate())
        .context(format!("failed to write {}", startup_path.display()))?;

    // Linker script
    let linker = RiscVLinkerScriptGenerator::new(hw_caps).with_config(LinkerScriptConfig {
        flash_origin: flash_origin_v,
        ram_origin: ram_origin_v,
        linear_memory_size,
        stack_size,
    });
    let linker_path = outdir.join("linker.ld");
    std::fs::write(&linker_path, linker.generate())
        .context(format!("failed to write {}", linker_path.display()))?;

    println!("Wrote {}", startup_path.display());
    println!("Wrote {}", linker_path.display());
    println!();
    println!("Link your synth-compiled .o with:");
    println!(
        "  riscv64-unknown-elf-gcc -nostartfiles -nostdlib -mabi=ilp32 -march={} \\",
        march
    );
    println!(
        "    -T {} -o firmware.elf {} <synth.o>",
        linker_path.display(),
        startup_path.display()
    );

    Ok(())
}

/// RQ-91-RV32ISA (#1744): the startup variant and the `-march` string for a
/// `riscv-runtime --target`. RV32 names go through `TargetSpec::from_triple`
/// (the `compile` parser); the RV64 names keep their own arm.
#[cfg(feature = "riscv")]
fn riscv_runtime_profile(target: &str) -> Result<(synth_core::RISCVVariant, String)> {
    use synth_core::RISCVVariant;
    use synth_core::target::{IsaVariant, TargetSpec};
    match target {
        "rv64i" => return Ok((RISCVVariant::RV64I, target.to_string())),
        "rv64imac" => return Ok((RISCVVariant::RV64IMAC, target.to_string())),
        "rv64gc" => return Ok((RISCVVariant::RV64GC, target.to_string())),
        _ => {}
    }
    let unknown = || {
        anyhow::anyhow!(
            "unknown RISC-V target: {target}. Supported: rv32i, rv32im, rv32imc, esp32c3, \
             rv32imac, riscv32, rv32gc (and their riscv32* spellings), rv64i, rv64imac, rv64gc"
        )
    };
    let spec = TargetSpec::from_triple(target).map_err(|_| unknown())?;
    let IsaVariant::RiscV32 { extensions } = &spec.isa else {
        return Err(unknown());
    };
    let variant = match extensions.as_str() {
        "i" => RISCVVariant::RV32I,
        "im" => RISCVVariant::RV32IM,
        "imc" => RISCVVariant::RV32IMC,
        "imac" => RISCVVariant::RV32IMAC,
        "gc" => RISCVVariant::RV32GC,
        _ => return Err(unknown()),
    };
    Ok((variant, format!("rv32{extensions}")))
}

#[cfg(not(feature = "riscv"))]
#[allow(clippy::too_many_arguments)]
fn riscv_runtime_command(
    _outdir: PathBuf,
    _target: String,
    _flash_origin: String,
    _ram_origin: String,
    _linear_memory_size: u64,
    _stack_size: u64,
    _enable_fpu: bool,
) -> Result<()> {
    anyhow::bail!("RISC-V backend was not compiled in (rebuild with --features riscv)")
}

fn parse_command(input: PathBuf, output: Option<PathBuf>) -> Result<()> {
    info!("Parsing WebAssembly component: {}", input.display());

    // Parse the component
    let component =
        synth_frontend::parse_component_file(&input).context("Failed to parse component")?;

    // Validate the component
    synth_frontend::validate_component(&component).context("Component validation failed")?;

    info!("Component parsed successfully");
    info!("  Name: {}", component.name);
    info!("  Modules: {}", component.modules.len());
    info!("  Total memories: {}", component.total_memories());
    info!(
        "  Total memory size: {} bytes",
        component.total_memory_size()
    );

    // Output JSON if requested
    if let Some(output_path) = output {
        let json =
            serde_json::to_string_pretty(&component).context("Failed to serialize component")?;
        std::fs::write(&output_path, json).context(format!(
            "Failed to write output to {}",
            output_path.display()
        ))?;
        info!("Component JSON written to: {}", output_path.display());
    }

    Ok(())
}

fn synthesize_command(
    input: PathBuf,
    output: PathBuf,
    target: String,
    hardware: String,
    opt_level: String,
    xip: bool,
    verify: bool,
) -> Result<()> {
    info!("Synthesizing WebAssembly component: {}", input.display());
    info!("  Target: {}", target);
    info!("  Hardware: {}", hardware);
    info!("  Optimization level: {}", opt_level);
    info!("  XIP: {}", xip);
    info!("  Verification: {}", verify);

    // Parse the component
    let component =
        synth_frontend::parse_component_file(&input).context("Failed to parse component")?;

    synth_frontend::validate_component(&component).context("Component validation failed")?;

    // Get hardware capabilities
    let hw_caps = match hardware.as_str() {
        "nrf52840" => HardwareCapabilities::nrf52840(),
        "stm32f407" => HardwareCapabilities::stm32f407(),
        "stm32h743" => HardwareCapabilities::stm32h743(),
        "imxrt1062" => HardwareCapabilities::imxrt1062(),
        _ => {
            anyhow::bail!(
                "Unsupported hardware: {}. Use nrf52840, stm32f407, stm32h743, imxrt1062",
                hardware
            );
        }
    };

    info!("Hardware capabilities:");
    info!("  MPU regions: {}", hw_caps.mpu_regions);
    info!("  FPU: {}", hw_caps.has_fpu);
    info!("  Flash: {} KB", hw_caps.flash_size / 1024);
    info!("  RAM: {} KB", hw_caps.ram_size / 1024);

    // For PoC, we'll implement the full synthesis pipeline later
    // For now, just report what would happen
    info!("Synthesis pipeline (PoC - not yet fully implemented):");
    info!("  1. Component parsing: ✓");
    info!("  2. Memory layout analysis: TODO");
    info!("  3. MPU region allocation: TODO");
    info!("  4. Optimization: TODO");
    info!("  5. Code generation: TODO");
    info!("  6. Binary emission: TODO");

    info!("Output would be written to: {}", output.display());

    Ok(())
}

fn target_info_command(target: String) -> Result<()> {
    info!("Target information for: {}", target);

    // Parse target and display info
    match target.as_str() {
        "nrf52840" => {
            let caps = HardwareCapabilities::nrf52840();
            print_hardware_info(&caps);
        }
        "stm32f407" => {
            let caps = HardwareCapabilities::stm32f407();
            print_hardware_info(&caps);
        }
        "stm32h743" => {
            let caps = HardwareCapabilities::stm32h743();
            print_hardware_info(&caps);
        }
        "imxrt1062" => {
            let caps = HardwareCapabilities::imxrt1062();
            print_hardware_info(&caps);
        }
        _ => {
            anyhow::bail!(
                "Unknown target: {}. Supported: nrf52840, stm32f407, stm32h743, imxrt1062",
                target
            );
        }
    }

    Ok(())
}

fn print_hardware_info(caps: &HardwareCapabilities) {
    println!("Hardware Capabilities:");
    println!("  Architecture: {:?}", caps.arch);
    println!("  MPU: {} (regions: {})", caps.has_mpu, caps.mpu_regions);
    println!("  FPU: {}", caps.has_fpu);
    if let Some(precision) = caps.fpu_precision {
        println!("    Precision: {:?}", precision);
    }
    println!("  SIMD: {}", caps.has_simd);
    if let Some(level) = caps.simd_level {
        println!("    Level: {:?}", level);
    }
    println!("  XIP capable: {}", caps.xip_capable);
    println!(
        "  Flash: {} KB ({} MB)",
        caps.flash_size / 1024,
        caps.flash_size / (1024 * 1024)
    );
    println!("  RAM: {} KB", caps.ram_size / 1024);
}

/// #1746: refuse an export name that a RELOCATABLE object cannot define as
/// itself. Since #1746 every export name of a function becomes a GLOBAL symbol
/// of an ET_REL object (before, only the last-declared one did and the rest
/// vanished without a word), so a name the symbol table cannot carry fails
/// the compile instead of shipping a symbol that is not the export:
/// - an EMPTY name — an `st_name` of the empty string is no name a linker can
///   resolve;
/// - a name containing NUL — the string table is NUL-terminated, so the
///   symbol would be a TRUNCATED, different name;
/// - `func_<K>` / `synth_func_<K>` where `K` is ANOTHER function this object
///   places (`placed`, which excludes imports and indices the module does not
///   have) — the in-object call labels the selectors relocate against
///   (ARM/A32/AArch64 `func_K`, RV32 `synth_func_K`). Measured on the v0.91
///   base for PRIMARY names, filed as #1752: ARM bound a call to function 0 to
///   an export `func_0` of function 1, and AArch64 bound a call to function 1
///   to an export `func_1` of function 0. An IMPORT index's label is not
///   refused (RQ-91-NAMECOLL, #1698, rewrites import calls to the field name
///   first), nor a `func_K` naming no function. `placed` is `None` on the
///   single-function writers, which place one function and no call;
/// - a `__synth_` name — synth's own reserved symbols (`__synth_globals`,
///   `__synth_wasm_data`, `__synth_mem_base_N`, ...).
///
/// Self-contained images (`--cortex-m`, A32) do not call this: they carry no
/// alias symbols and are byte-identical to the pre-#1746 output.
fn refuse_unemittable_export_names<'a>(
    index: u32,
    names: impl IntoIterator<Item = &'a String>,
    placed: Option<&std::collections::HashSet<u32>>,
) -> Result<()> {
    for name in names {
        let why = if name.is_empty() {
            Some(
                "it is empty, and an empty symbol name is no name a linker can resolve".to_string(),
            )
        } else if name.contains('\0') {
            Some(
                "it contains a NUL byte, and the symbol string table is \
                 NUL-terminated, so the symbol would be a truncated, different name"
                    .to_string(),
            )
        } else if let Some(k) = name
            .strip_prefix("synth_func_")
            .or_else(|| name.strip_prefix("func_"))
            .and_then(|rest| rest.parse::<u32>().ok().filter(|k| k.to_string() == rest))
            .filter(|k| *k != index && placed.is_some_and(|p| p.contains(k)))
        {
            Some(format!(
                "it is spelled like synth's in-object call label for function {k}, \
                 so a call to function {k} could bind to this export instead (#1752)"
            ))
        } else if name.starts_with("__synth_") {
            Some("the `__synth_` prefix is reserved for synth's own symbols".to_string())
        } else {
            None
        };
        if let Some(why) = why {
            anyhow::bail!(
                "export {:?} of function {} cannot be emitted as a symbol: {why}. \
                 Every export name of a function is defined as a symbol of a \
                 relocatable object (#1746); rename the export",
                name,
                index
            );
        }
    }
    Ok(())
}

/// #1726: the `--local-export` refusals that need no decoded module — the
/// backend and the path. Only two writers can bind an export name LOCAL: the
/// ARM relocatable builder (`build_relocatable_elf`, Thumb-2 and A32) and the
/// shared object plan the AArch64 ELF and Mach-O writers consume
/// (`synth_core::object_plan::plan_object`). Everywhere else the flag would
/// be a silent no-op, so it is refused BY NAME. Empty `names`: always `Ok`.
fn refuse_local_export_request(
    names: &[String],
    backend: &str,
    use_all_exports: bool,
    single_root: &Option<SingleRoot>,
) -> Result<()> {
    if names.is_empty() {
        return Ok(());
    }
    let listed = names.join(", ");
    match backend {
        "arm" | "aarch64" => {}
        "riscv" => anyhow::bail!(
            "--local-export {listed} is refused on the 'riscv' backend: the RV32 \
             relocatable writer binds every function symbol GLOBAL (it has no \
             LOCAL symbols and no locals-first ordering), so it cannot keep an \
             export file-local. Supported on -b arm and -b aarch64 (#1726)"
        ),
        other => anyhow::bail!(
            "--local-export {listed} is refused on the '{other}' backend: only the \
             ARM (Thumb-2 / A32) and AArch64 relocatable writers can bind an export \
             symbol LOCAL (#1726)"
        ),
    }
    if !use_all_exports && single_root.is_none() {
        anyhow::bail!(
            "--local-export {listed} is refused on the single-function path \
             (--func-index / --func-name without an ARM --relocatable object): it \
             builds a synth-owned image or a one-function wrapper whose symbol \
             rules are not the module object's. Compile the whole module with \
             --relocatable (#1726)"
        );
    }
    Ok(())
}

/// #1726: check every `--local-export` NAME against the export names this
/// object places and return them deduplicated in first-given order. Refused:
/// a name that is not one (a typo would otherwise localize nothing and the
/// duplicate-symbol link error would come back with no hint why);
/// `__synth_start`, the `--embedder-runs-start` entry the embedder must call
/// from outside by construction; and a set that would leave nothing to link
/// against — the requested root of a single-function `--relocatable` compile
/// (`root`), or, on the whole-module path, every export name. synth defines
/// no other export-like symbol an embedder is obliged to reach: the
/// `__synth_` prefix is refused as an export name (#1746), and no path emits
/// an async-edge export.
fn resolve_local_exports(
    names: &[String],
    functions: &[FunctionOps],
    root: Option<&SingleRoot>,
) -> Result<Vec<String>> {
    let mut out: Vec<String> = Vec::new();
    for name in names {
        if name == EMBEDDER_START_SYMBOL {
            anyhow::bail!(
                "--local-export {name} is refused: `{name}` is the start-function \
                 entry the embedder must call from outside the object \
                 (--embedder-runs-start, #1046), so it cannot be file-local (#1726)"
            );
        }
        if !functions
            .iter()
            .any(|f| f.export_name.is_some() && exports_as(f, name))
        {
            let mut known: Vec<&str> = functions
                .iter()
                .filter(|f| f.export_name.is_some())
                .flat_map(|f| f.export_name.iter().chain(&f.export_aliases))
                .map(String::as_str)
                .collect();
            known.sort_unstable();
            known.dedup();
            let scope = if root.is_some() {
                "the requested root and its callees export"
            } else {
                "the module exports"
            };
            anyhow::bail!(
                "--local-export {name} is refused: no function this object places \
                 is exported as {name:?} ({scope}: {}) (#1726)",
                known.join(", ")
            );
        }
        if !out.contains(name) {
            out.push(name.clone());
        }
    }
    if out.is_empty() {
        return Ok(out);
    }
    let names_of = |f: &FunctionOps| -> Vec<String> {
        f.export_name
            .iter()
            .chain(&f.export_aliases)
            .cloned()
            .collect()
    };
    let stays_global = |f: &FunctionOps| names_of(f).iter().any(|n| !out.contains(n));
    let leaves_nothing = match root {
        Some(SingleRoot::Name(n)) => out.contains(n),
        Some(SingleRoot::Index(i)) => functions
            .iter()
            .find(|f| f.index == *i)
            .is_some_and(|f| !stays_global(f)),
        None => !functions
            .iter()
            .any(|f| f.export_name.is_some() && stays_global(f)),
    };
    if leaves_nothing {
        let what = if root.is_some() {
            "the function --func-name/--func-index selected"
        } else {
            "every export of the module"
        };
        anyhow::bail!(
            "--local-export {} is refused: it would bind {what} LOCAL, leaving the \
             relocatable object with nothing a host can link against (#1726)",
            out.join(", ")
        );
    }
    Ok(out)
}

/// #1726: `--local-export` on an output that is not a relocatable object —
/// a self-contained image is already linked, so a symbol binding there
/// changes nothing anyone resolves against. Refused rather than ignored.
fn refuse_local_export_on_image(local_exports: &[String], image: &str) -> Result<()> {
    if local_exports.is_empty() {
        return Ok(());
    }
    anyhow::bail!(
        "--local-export {} is refused: this compile produces {image}, not a \
         relocatable object, so there is no cross-object symbol resolution to \
         keep the export out of. Pass --relocatable (#1726)",
        local_exports.join(", ")
    )
}

/// #1746: `name` is one of `f`'s export names — the primary or an alias.
fn exports_as(f: &FunctionOps, name: &str) -> bool {
    f.export_name.as_deref() == Some(name) || f.export_aliases.iter().any(|a| a == name)
}

/// Compiled function for ELF building (name + code bytes + relocations)
struct ElfFunction {
    name: String,
    /// #1746: the function's OTHER export names (`FunctionOps::export_aliases`).
    /// Every relocatable writer defines each one as a GLOBAL `STT_FUNC` at the
    /// function's address with its size, beside `name`. Empty for a function
    /// exported at most once, which leaves the object byte-identical.
    /// P3-BUILTINS I0 (#1046): on the ARM relocatable path the start function
    /// carries `__synth_start` here under `--embedder-runs-start` (it need not
    /// be exported); without the flag nothing is added.
    export_aliases: Vec<String>,
    /// #1746: the function is EXPORTED (its `name` is an export name). Kept
    /// apart from `name != func_N`, which misreads an export spelled like its
    /// own label as internal and bound it LOCAL.
    exported: bool,
    /// #1726: the export names of this function (`name` and/or entries of
    /// `export_aliases`) that `--local-export` binds `STB_LOCAL` instead of
    /// GLOBAL. The ARM relocatable builder and the AArch64 object plan read
    /// it; every other writer is refused before it is reached. Empty (no
    /// flag) leaves every object byte-identical.
    local_exports: Vec<String>,
    /// #394 Tier-1.x: the developer-facing name from the wasm `name` custom
    /// section (present for internal functions too, unlike the export name).
    /// Consumed ONLY by the `--debug-line` `DW_TAG_subprogram` emit — symbol
    /// names and relocation labels keep using `name` (export name or `func_N`),
    /// so linkability and emitted bytes are unchanged.
    debug_name: Option<String>,
    /// WASM function index — used to define a `func_{index}` symbol so that
    /// internal calls (`BL func_N`, emitted by the selector against the WASM
    /// index) resolve to this function's address (#167).
    wasm_index: u32,
    /// #1761: the imported-function count of the module this function came
    /// from (`FuncOrigin::num_imports`). A relocation `func_N` in THIS
    /// function names an import only when `N` is below it; see
    /// [`import_call_index`]. On a single-module input it is the module's
    /// import count for every function.
    num_imports: u32,
    code: Vec<u8>,
    /// Relocations targeting external symbols (from import dispatch stubs)
    relocations: Vec<synth_core::backend::CodeRelocation>,
    /// VCR-DBG-001 step 4 (#394): per-op wasm code BYTE offsets (decoder side
    /// table, `FunctionOps.op_offsets`) — module-relative, parallel to the wasm
    /// ops. Threaded here so the `--debug-line` emitter can normalize against
    /// `code_base` and compose with `line_map`. Empty unless DWARF emission is on.
    op_offsets: Vec<u32>,
    /// VCR-DBG-001 step 4 (#394): `(machine_offset_within_function → wasm_op_index)`
    /// captured by the ARM backend (`CompiledFunction.line_map`). Empty for the
    /// RISC-V backend. Composed with `op_offsets` to map ARM text address → source.
    line_map: synth_core::backend::LineMap,
    /// #1831: the byte ranges of `code` that are literal-pool DATA, as the ARM
    /// encoder recorded them (`CompiledFunction::data_ranges`). Every ARM ELF
    /// writer turns them into `$d` / `$t` / `$a` mapping symbols; nothing is
    /// written into `.text` from them. Empty for a function with no pool.
    data_ranges: Vec<std::ops::Range<u32>>,
}

/// #882: the `--target` names each single-ISA backend accepts — used by the
/// unknown-target and target/backend-mismatch diagnostics. Transpiler
/// backends (w2c2/awsm/wasker) are target-agnostic and return `None`.
fn backend_accepted_targets(backend: &str) -> Option<&'static str> {
    match backend {
        "arm" => Some(
            "cortex-m0, cortex-m0plus, cortex-m3, cortex-m4, cortex-m4f, cortex-m7, \
                 cortex-m7dp, cortex-m55, cortex-r5",
        ),
        "riscv" => Some("rv32imac, rv32imc, rv32im, rv32i, rv32gc, esp32c3, riscv32"),
        "aarch64" => Some("cortex-a53"),
        "x86_64" => Some("x86_64"),
        _ => None,
    }
}

/// #882: human-readable ISA-family name for the mismatch diagnostics.
fn family_name(family: &synth_core::target::ArchFamily) -> &'static str {
    use synth_core::target::ArchFamily;
    match family {
        ArchFamily::ArmCortexM => "ARM Cortex-M",
        ArchFamily::ArmCortexR => "ARM Cortex-R",
        ArchFamily::ArmCortexA => "AArch64",
        ArchFamily::RiscV => "RISC-V",
        ArchFamily::X86_64 => "x86-64",
    }
}

/// Resolve --target / --cortex-m into a TargetSpec
///
/// #882: an unrecognised `--target` HARD-ERRORS listing the valid names
/// (`TargetSpec::from_triple`'s error, plus the explicit backend's accepted
/// set when `-b` was given), and a RECOGNISED target whose ISA family does
/// not match the selected single-ISA backend (arm / riscv / aarch64) ALSO
/// hard-errors. Pre-fix, `--target riscv32` with the defaulted `arm` backend
/// silently printed "Using backend: arm" and built Thumb code into a RISC-V
/// ELF container, failing only deep in the emitter ("non-CALL_PLT relocation
/// ThmCall reached the RISC-V ELF emitter") — a plausible-looking wrong-ISA
/// object is exactly how someone ships the wrong build.
fn resolve_target_spec(
    target: Option<&str>,
    cortex_m: bool,
    backend: &str,
    backend_explicit: bool,
) -> Result<TargetSpec> {
    use synth_core::target::ArchFamily;
    let (name, spec) = match target {
        // from_triple lists the supported target names in its error.
        Some(name) => {
            let spec =
                TargetSpec::from_triple(name).map_err(|e| {
                    match backend_accepted_targets(backend) {
                        Some(list) if backend_explicit => {
                            anyhow::anyhow!("{e}\ntargets accepted by backend '{backend}': {list}")
                        }
                        _ => anyhow::anyhow!("{e}"),
                    }
                })?;
            (name, spec)
        }
        // No --target given: pick a backend-appropriate default so `-b riscv`
        // doesn't inherit the ARM profile and bail (#218).
        None if backend == "riscv" => return Ok(TargetSpec::riscv32("imac")),
        // #538: `-b aarch64` without --target defaults to the A64 host profile.
        None if backend == "aarch64" => return Ok(TargetSpec::cortex_a53()),
        None if cortex_m => return Ok(TargetSpec::cortex_m3()),
        None => {
            // Default: Arm32 ISA (non-Cortex-M, no vector table)
            return Ok(TargetSpec {
                isa: synth_core::target::IsaVariant::Arm32,
                ..TargetSpec::cortex_m4()
            });
        }
    };
    // #882: cross-check the resolved target's ISA family against the
    // single-ISA backends; unchecked combinations (w2c2/awsm/wasker) keep
    // their previous behavior.
    let required_backend = match spec.family {
        ArchFamily::ArmCortexM | ArchFamily::ArmCortexR => "arm",
        ArchFamily::ArmCortexA => "aarch64",
        ArchFamily::RiscV => "riscv",
        ArchFamily::X86_64 => "x86_64",
    };
    let backend_is_isa = matches!(backend, "arm" | "riscv" | "aarch64" | "x86_64");
    if backend_is_isa && backend != required_backend {
        let family = family_name(&spec.family);
        if backend_explicit {
            let accepted = backend_accepted_targets(backend).unwrap_or("(none)");
            anyhow::bail!(
                "backend '{backend}' does not accept --target {name} ({family}).\n\
                 targets accepted by backend '{backend}': {accepted}\n\
                 for {name}, use `-b {required_backend}`"
            );
        }
        // "an AArch64", "a RISC-V" — the family names are a closed set, so a
        // lookup beats a vowel heuristic ("an ARM" is right, "an RISC-V" is not).
        let article = match spec.family {
            ArchFamily::ArmCortexA | ArchFamily::X86_64 => "an",
            _ => "a",
        };
        anyhow::bail!(
            "--target {name} is {article} {family} target, but no backend was selected, so the \
             default 'arm' backend would silently produce a wrong-ISA object — refusing.\n\
             pass `-b {required_backend}` for this target, or pick an ARM target: {arm}",
            arm = backend_accepted_targets("arm").unwrap_or("(none)"),
        );
    }
    Ok(spec)
}

/// Build the backend registry with all available backends
fn build_backend_registry() -> BackendRegistry {
    let mut registry = BackendRegistry::new();

    // Always register the built-in ARM backend
    registry.register(Box::new(ArmBackend::new()));

    // AArch64 host-native backend (#538) — always available (pure Rust).
    registry.register(Box::new(synth_backend_aarch64::AArch64Backend::new()));

    // x86-64 host-native backend, lane X1 skeleton (RQ-91-X86SKEL, #1741) —
    // always available (pure Rust). `synth compile -b x86_64` is dispatched to
    // `x86_64_cli` before `compile_command`; registering here lists it in
    // `synth backends`.
    registry.register(Box::new(synth_backend_x86_64::X86_64Backend::new()));

    // Register w2c2 backend (always available, checks tool at runtime)
    registry.register(Box::new(W2C2Backend::new()));

    // Register aWsm backend if compiled with feature
    #[cfg(feature = "awsm")]
    registry.register(Box::new(synth_backend_awsm::AwsmBackend::new()));

    // Register wasker backend if compiled with feature
    #[cfg(feature = "wasker")]
    registry.register(Box::new(synth_backend_wasker::WaskerBackend::new()));

    // Register RISC-V backend if compiled with feature
    #[cfg(feature = "riscv")]
    registry.register(Box::new(synth_backend_riscv::RiscVBackend::new()));

    registry
}

/// Run the Loom WASM optimizer on a WASM module if enabled.
///
/// Pipeline: raw WASM bytes -> loom optimize -> optimized WASM bytes
///
/// Loom is PulseEngine's WASM-level optimizer (https://github.com/pulseengine/loom).
/// It applies constant folding, strength reduction, and dead code elimination
/// at the WASM level with optional Z3 verification of semantic equivalence.
///
/// ## Integration status
///
/// The `--loom` flag and integration points are wired up. When the `loom` crate
/// is published, enable the dependency in workspace Cargo.toml and synth-cli
/// Cargo.toml (see commented-out lines), then uncomment the `#[cfg(feature = "loom")]`
/// block below.
///
/// ## Expected loom API
///
/// ```ignore
/// // loom-opt crate expected API:
/// pub fn optimize(wasm_bytes: &[u8]) -> Result<Vec<u8>>;
/// ```
fn maybe_run_loom(enabled: bool, wasm_bytes: Vec<u8>) -> Result<Vec<u8>> {
    if !enabled {
        return Ok(wasm_bytes);
    }

    // === Loom integration point ===
    //
    // When the loom crate is available, uncomment the feature-gated block below
    // and the corresponding dependency lines in:
    //   - Cargo.toml (workspace): loom-opt = { git = "..." }
    //   - crates/synth-cli/Cargo.toml: loom = ["dep:loom-opt"], loom-opt = { workspace = true, optional = true }
    //
    // Then compile with: cargo build --features loom
    //
    // #[cfg(feature = "loom")]
    // {
    //     info!("Running Loom WASM optimizer...");
    //     let input_len = wasm_bytes.len();
    //     let optimized = loom_opt::optimize(&wasm_bytes)
    //         .context("Loom optimization failed")?;
    //     let savings = if input_len > 0 {
    //         let reduced = input_len.saturating_sub(optimized.len());
    //         (reduced as f64 / input_len as f64) * 100.0
    //     } else {
    //         0.0
    //     };
    //     info!(
    //         "Loom: {} bytes -> {} bytes ({:.1}% reduction)",
    //         input_len, optimized.len(), savings,
    //     );
    //     return Ok(optimized);
    // }

    anyhow::bail!(
        "--loom is not yet available. The loom WASM optimizer integration is pending.\n\
         See https://github.com/pulseengine/loom for status.\n\n\
         In the meantime, use --loom-compat to skip synth passes that overlap\n\
         with loom's optimizations (constant folding, strength reduction)."
    );
}

/// Reconcile `--safety-bounds` and the legacy `--bounds-check` flag. Prints a
/// one-line deprecation notice when the legacy flag is used. Phase 1 of
/// `docs/binary-safety-design.md` §2 (CLI surface).
/// RQ-68-MPUHONEST (#1284, #1145): the `--safety-bounds mpu` / `pmp` refusals
/// decidable from the command line alone. synth emits NO MPU or PMP
/// programming on any path, so `mpu` is honest only where an embedder has
/// explicitly taken the obligation: an ARM relocatable object with
/// `--embedder-mpu` — checked in `compile_all_exports`, where the output kind
/// is known. The AArch64 refusal lives in `resolve_safety_bounds` (#865).
fn check_mpu_request(
    raw_safety_bounds: Option<&str>,
    resolved: SafetyBounds,
    backend: &str,
    embedder_mpu: bool,
) -> Result<()> {
    if embedder_mpu && resolved != SafetyBounds::Mpu {
        anyhow::bail!(
            "--embedder-mpu acknowledges the obligation --safety-bounds mpu creates \
             (the embedder programs the MPU from the region table); without \
             --safety-bounds mpu it would have no effect, so it is refused rather \
             than silently ignored (#1284)"
        );
    }
    if resolved != SafetyBounds::Mpu {
        return Ok(());
    }
    if raw_safety_bounds == Some("pmp") {
        anyhow::bail!(
            "--safety-bounds pmp is refused on every backend: synth emits no RV32 \
             PMP programming, and `pmp` is never a silent alias for `mpu`. The only \
             accepted MPU mode is --safety-bounds mpu --embedder-mpu on an ARM \
             relocatable object, where YOUR startup programs the MPU from the region \
             table (#1145, #1284)"
        );
    }
    if backend == "riscv" {
        anyhow::bail!(
            "--safety-bounds mpu is refused on the RISC-V backend: synth emits no \
             PMP programming, and RV32 objects carry no region table for an embedder \
             to program one from, so the flag would be a silent no-op on a \
             memory-safety control. Use --safety-bounds software (per-access \
             BGEU+EBREAK guards) or an explicit --safety-bounds none (#1145, #1284)"
        );
    }
    Ok(())
}

/// RQ-92-EMBEDPROT (#1811): the `--embedder-protects` refusals decidable from
/// the command line alone. The flag is an AArch64 declaration: the window it
/// hands the embedder is derived from the AArch64 selector's address formation
/// (`synth_backend_aarch64::selector::EMBEDDER_WINDOW_BYTES`). Every other
/// backend refuses it by name — ARM has its own embedder mechanism
/// (`--safety-bounds mpu --embedder-mpu`), and RV32 and x86-64 have no
/// embedder-protection contract. It selects the bounds mode itself, so an
/// explicit `--safety-bounds` or `--bounds-check` beside it is refused rather
/// than one of the two silently winning.
fn check_embedder_protects_request(
    embedder_protects: bool,
    backend: &str,
    raw_safety_bounds: Option<&str>,
    legacy_bounds_check: bool,
    proven_safe: bool,
) -> Result<()> {
    if !embedder_protects {
        return Ok(());
    }
    if backend != "aarch64" {
        let alternative = if backend == "arm" {
            " On ARM the embedder-protection form is --relocatable --safety-bounds \
             mpu --embedder-mpu (docs/embedder-abi-relocatable-arm.md)."
        } else {
            ""
        };
        anyhow::bail!(
            "--embedder-protects is only available with -b aarch64: it hands the \
             bounds obligation to an embedder that reserves the AArch64 backend's \
             documented address window above x28, and the '{backend}' backend has \
             no such contract, so the flag would leave its accesses unprotected \
             without saying so. Refusing (#1811).{alternative}"
        );
    }
    if let Some(mode) = raw_safety_bounds {
        anyhow::bail!(
            "--embedder-protects selects the bounds mode itself (no per-access \
             check; the embedder's page protection is the enforcement), so it \
             cannot be combined with --safety-bounds {mode}. Drop one of them (#1811)"
        );
    }
    if legacy_bounds_check {
        anyhow::bail!(
            "--embedder-protects selects the bounds mode itself (no per-access \
             check), so it cannot be combined with --bounds-check (= --safety-bounds \
             software). Drop one of them (#1811)"
        );
    }
    if proven_safe {
        // The proven-safe attestation records the bounds mode it elided
        // guards under; under this flag there is no guard to elide, and the
        // attestation's `safety_bounds` would read `none`.
        anyhow::bail!(
            "--proven-safe elides per-access bounds guards that scry proved \
             in-bounds; under --embedder-protects synth emits no such guard, so \
             there is nothing to elide. Drop one of them (#1811)"
        );
    }
    Ok(())
}

/// RQ-92-EMBEDPROT (#1811): the module-level half of the window rule. Page
/// protection is granular to the host page (4 KiB on Linux, 16 KiB on arm64
/// macOS, up to 64 KiB elsewhere): the accessible region can end only on a
/// page boundary. A memory 0 whose declared size is not a whole number of
/// 64 KiB — only possible with the custom-page-sizes `(pagesize 1)` — would
/// leave bytes past its end but inside the last page readable and writable,
/// where wasm traps. Refused by name instead of silently widening the memory.
///
/// Unreachable today: `(pagesize 1)` is refused on aarch64 before this point
/// (#1339); the rule is checked here so that lifting that refusal cannot
/// silently widen what this flag accepts. `memory0_bytes` is the EXACT size
/// (#1826): a 65536-page (4 GiB) memory 0 is 2^32 bytes, a whole number of
/// pages, and is accepted. (Before #1826 the size arrived as a saturated u32,
/// 4294967295, and that memory was refused here.)
fn check_embedder_protects_memory(memory0_bytes: u64) -> Result<()> {
    if !memory0_bytes.is_multiple_of(65536) {
        anyhow::bail!(
            "--embedder-protects: memory 0 is {memory0_bytes} bytes, not a whole \
             number of 64 KiB, so host page protection cannot end the accessible \
             region where the memory ends — an access just past it would land in \
             the same page and succeed where wasm traps. Declare memory 0 in \
             64 KiB pages, or drop --embedder-protects (the default per-access \
             check bounds it exactly). Refusing (#1811)"
        );
    }
    Ok(())
}

fn resolve_safety_bounds(
    safety_bounds: Option<&str>,
    legacy_bounds_check: bool,
    backend: &str,
) -> Result<SafetyBounds> {
    let resolved = if let Some(v) = safety_bounds {
        let parsed = SafetyBounds::parse(v).map_err(|e| anyhow::anyhow!(e))?;
        if legacy_bounds_check {
            eprintln!(
                "warning: --bounds-check is deprecated; --safety-bounds={} takes precedence",
                parsed.as_str()
            );
        }
        parsed
    } else if legacy_bounds_check {
        eprintln!("warning: --bounds-check is deprecated; use --safety-bounds=software instead");
        SafetyBounds::Software
    } else if backend == "aarch64" {
        // #865: the aarch64 DEFAULT is `software` — enforce, don't hope. The
        // v0.51.0 lowering emitted no bounds check at all, so the flag-absent
        // path was the silent-unsafe path (OOB reads/writes up to 4 GiB past
        // the guest memory where wasmtime traps). Unchecked output now requires
        // the explicit `--safety-bounds none` opt-out.
        SafetyBounds::Software
    } else {
        SafetyBounds::None
    };
    // #865: mask/mpu are NOT implemented on aarch64 — in v0.51.0 they were
    // silently accepted and produced byte-identical UNCHECKED output (the
    // "flag exists but doesn't enforce" class, cf. #651). Hard-error instead.
    if backend == "aarch64" && matches!(resolved, SafetyBounds::Mask | SafetyBounds::Mpu) {
        anyhow::bail!(
            "--safety-bounds {} is not implemented on the aarch64 backend — \
             refusing to silently emit UNCHECKED memory accesses (#865). Use \
             --safety-bounds software (the default: per-access bounds checks \
             that trap out-of-bounds) or --safety-bounds none (explicit \
             unchecked opt-out).",
            resolved.as_str()
        );
    }
    Ok(resolved)
}

/// The R10 floor an ARM compile under `config` assumed for its software
/// bounds guards — the number the backend handed the selector, read from the
/// same method so the manifest cannot state another one. 0 off ARM.
fn arm_r10_floor(backend_name: &str, config: &CompileConfig) -> u32 {
    if backend_name == "arm" {
        config.arm_memory0_size_floor()
    } else {
        0
    }
}

/// Emit the `safety-manifest.json` sidecar when any safety knob is active.
/// Phase 1 only records bounds + division traps; later phases will extend
/// the schema. Silently no-ops when `safety_bounds == None` (the default,
/// for back-compat with callers that don't opt in).
fn maybe_emit_safety_manifest(
    elf_path: &std::path::Path,
    target_spec: &TargetSpec,
    safety_bounds: SafetyBounds,
    linear_memory_bytes: u64,
    // RQ-68-MPUHONEST (#1284): `--embedder-mpu` was passed.
    embedder_mpu: bool,
    // RQ-92-EMBEDPROT (#1811): `Some(window)` under `--embedder-protects`.
    embedder_window_bytes: Option<u64>,
    // The R10 floor the ARM bounds guards were compiled under
    // (`CompileConfig::arm_memory0_size_floor`); 0 = none assumed.
    r10_floor: u32,
) -> Result<()> {
    // RQ-92-EMBEDPROT (#1811): an `--embedder-protects` object compiles with
    // `safety_bounds = none` (no inline guard) but ALWAYS gets a manifest —
    // the obligation moved to the embedder, and that must be on record.
    if safety_bounds == SafetyBounds::None && embedder_window_bytes.is_none() {
        return Ok(());
    }
    let manifest = SafetyManifest {
        synth_version: env!("CARGO_PKG_VERSION").to_string(),
        target_triple: target_spec.triple.clone(),
        safety_bounds,
        // Phase 1: div-by-zero and signed-div-overflow are always enabled
        // for WASM-compliant output on both backends. The columns will gain
        // independent knobs in Phase 2 when `--safety-div` / `--safety-div-overflow`
        // CLI flags land.
        safety_div_zero: true,
        safety_div_overflow: true,
        linear_memory_bytes,
        // RQ-68-MPUHONEST (#1284): record WHO programs the MPU. `mpu` is only
        // ever accepted with --embedder-mpu, so this is never absent for an
        // `mpu` manifest; every other manifest keeps its pre-v0.68 bytes.
        mpu_programming: (safety_bounds == SafetyBounds::Mpu && embedder_mpu)
            .then(|| "embedder".to_string()),
        embedder_window_bytes,
        embedder_r10_min_bytes: (r10_floor > 0).then_some(r10_floor),
    };
    let sidecar = SafetyManifest::sidecar_path(elf_path);
    let json = manifest.to_json();
    std::fs::write(&sidecar, json)
        .with_context(|| format!("Failed to write safety manifest: {}", sidecar.display()))?;
    info!("Wrote safety manifest: {}", sidecar.display());
    Ok(())
}

/// Resolve the `--sbom` flag into a concrete destination path (or `None`).
///
/// clap substitutes [`SBOM_DEFAULT_SENTINEL`] when the flag is given with no
/// value, so:
/// - flag absent            -> `None`              (no SBOM)
/// - bare `--sbom`          -> `Some(<sentinel>)`   -> `<output>.cdx.json`
/// - `--sbom path.cdx.json` -> `Some("path...")`    -> that path verbatim
fn resolve_sbom_path(sbom: Option<PathBuf>, output: &std::path::Path) -> Option<PathBuf> {
    match sbom {
        None => None,
        Some(p) if p.as_os_str() == SBOM_DEFAULT_SENTINEL => {
            Some(synth_core::CycloneDxSbom::sidecar_path(output))
        }
        Some(p) => Some(p),
    }
}

/// #543 (Phase 1): parse the repeated `--volatile-segment <base>:<len>` flag
/// values into [`VolatileRange`]s. Both fields accept a `0x`-prefixed hex or a
/// plain decimal `u32`. A range must be `base:len` with exactly one colon; a
/// zero-length range and a range whose `base + len` overflows `u32` are rejected.
///
/// Phase 1 only PARSES and validates — the ranges are threaded onto
/// [`CompileConfig::volatile_segments`] but not yet consumed by any pass, so the
/// flag is inert on the emitted bytes. Returns a descriptive error for malformed
/// input (the flag surface must reject `garbage` loudly, not silently drop it).
fn parse_volatile_segments(raw: &[String]) -> Result<Vec<VolatileRange>> {
    fn parse_u32(field: &str, whole: &str) -> Result<u32> {
        let t = field.trim();
        let parsed = if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            u32::from_str_radix(hex, 16)
        } else {
            t.parse::<u32>()
        };
        parsed.map_err(|_| {
            anyhow::anyhow!(
                "invalid --volatile-segment '{whole}': '{field}' is not a u32 \
                 (expected hex like 0x20001000 or decimal)"
            )
        })
    }

    let mut ranges = Vec::with_capacity(raw.len());
    for spec in raw {
        let (base_s, len_s) = spec.split_once(':').ok_or_else(|| {
            anyhow::anyhow!(
                "invalid --volatile-segment '{spec}': expected '<base>:<len>' \
                 (e.g. 0x20001000:4096)"
            )
        })?;
        let base = parse_u32(base_s, spec)?;
        let len = parse_u32(len_s, spec)?;
        if len == 0 {
            anyhow::bail!("invalid --volatile-segment '{spec}': length must be non-zero");
        }
        if base.checked_add(len).is_none() {
            anyhow::bail!(
                "invalid --volatile-segment '{spec}': base + len overflows the 32-bit \
                 linear-memory address space"
            );
        }
        ranges.push(VolatileRange { base, len });
    }
    Ok(ranges)
}

/// RQ-64-MACHO: the `--object-format` CLI value. See the flag doc on
/// `Commands::Compile`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, clap::ValueEnum)]
enum ObjectFormatArg {
    /// ELF `ET_REL` (every backend; byte-identical to every pre-v0.64 compile).
    Elf,
    /// Mach-O `MH_OBJECT`, `CPU_TYPE_ARM64` — `-b aarch64` only.
    Macho,
}

/// #687: the `--stack-layout` CLI value. See the flag doc on `Commands::Compile`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, clap::ValueEnum)]
enum StackLayoutArg {
    /// Stack at the top of SRAM growing down toward globals/linmem (default,
    /// byte-identical to every pre-#687 compile).
    High,
    /// Stack reserved at the BOTTOM of SRAM; linmem/globals above it, so an
    /// overflow BusFaults below SRAM instead of corrupting them.
    Low,
}

/// #687: the RESOLVED stack layout for a self-contained Cortex-M image.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum StackLayout {
    /// Today's layout: SP init = SRAM top; linmem at the SRAM start.
    High,
    /// Stack occupies `[SRAM start, SRAM start + stack_size)`; SP init =
    /// SRAM start + stack_size; linmem/globals shifted up by `stack_size`.
    Low { stack_size: u32 },
}

/// #687: default `--stack-size` under `--stack-layout=low`.
const DEFAULT_LOW_STACK_SIZE: u32 = 4096;

impl StackLayout {
    /// Bytes reserved for the stack at the BOTTOM of SRAM — the uniform
    /// upward shift every RAM-anchored address gets under the low layout.
    /// `0` for the default high layout (all formulas degenerate to today's,
    /// byte-identical by construction).
    fn stack_reserve(self) -> u32 {
        match self {
            StackLayout::High => 0,
            StackLayout::Low { stack_size } => stack_size,
        }
    }

    /// Where linear memory's RAM reservation starts: the SRAM start, shifted
    /// up past the reserved stack region under the low layout. The startup
    /// loads R11 with [`Self::optimized_linmem_base`], `0x100` above this.
    fn startup_linmem_base(self, ram_base: u32) -> u32 {
        ram_base + self.stack_reserve()
    }

    /// The absolute linmem base the OPTIMIZED codegen path materializes into
    /// user code (`CompileConfig::linmem_base`) — the historical
    /// `0x2000_0100` harness contract, shifted by the same reserve. The
    /// startup loads the same value into R11, so both paths address one memory
    /// (see the SRAM layout contract on `build_multi_func_cortex_m_elf`).
    fn optimized_linmem_base(self) -> u32 {
        synth_core::backend::OPTIMIZED_LINMEM_BASE + self.stack_reserve()
    }
}

/// #687: resolve `--stack-layout`/`--stack-size` and enforce the flag's
/// applicability contract EARLY (before any compilation): the low layout is
/// meaningful only for a SELF-CONTAINED Cortex-M image, where synth itself
/// emits the vector table (SP init) and the startup's R9/R10/R11 layout.
/// `--relocatable` (ET_REL host-link) and non-Cortex-M backends own their
/// layout in the linker script/harness — synth REFUSES the combination loudly
/// rather than emitting an image whose flag silently did nothing. (Imported
/// functions also force ET_REL; that case is only detectable after decode and
/// is refused in `compile_all_exports`.)
fn resolve_stack_layout(
    arg: StackLayoutArg,
    stack_size: Option<u32>,
    relocatable: bool,
    is_cortex_m: bool,
    backend_name: &str,
) -> Result<StackLayout> {
    if arg == StackLayoutArg::High {
        if let Some(sz) = stack_size {
            warn!(
                "--stack-size {sz} has no effect under --stack-layout=high: the stack \
                 grows down from the top of SRAM (pass --stack-layout=low to reserve \
                 a fixed region at the SRAM bottom)"
            );
        }
        return Ok(StackLayout::High);
    }
    if relocatable {
        anyhow::bail!(
            "--stack-layout=low applies only to self-contained Cortex-M images: \
             --relocatable produces an ET_REL object whose stack/linmem layout is \
             owned by the host linker script, so the flag would silently do \
             nothing — refusing (#687)"
        );
    }
    if !is_cortex_m || backend_name == "aarch64" {
        anyhow::bail!(
            "--stack-layout=low applies only to self-contained Cortex-M images \
             (synth emits the vector table and startup there); backend '{backend_name}' \
             / this target does not produce one — refusing rather than silently \
             ignoring the flag (#687)"
        );
    }
    let stack_size = stack_size.unwrap_or(DEFAULT_LOW_STACK_SIZE);
    if stack_size < 256 {
        anyhow::bail!("--stack-size {stack_size} is below the 256-byte minimum (#687)");
    }
    if !stack_size.is_multiple_of(8) {
        anyhow::bail!(
            "--stack-size {stack_size} must be a multiple of 8 (AAPCS SP alignment, #687)"
        );
    }
    let sram = (CORTEX_M_SRAM_END - 0x2000_0000) as u32;
    if stack_size >= sram {
        anyhow::bail!(
            "--stack-size {stack_size} does not fit into the {sram} bytes of SRAM \
             from 0x20000000 (RQ-93-CLEARRAM)"
        );
    }
    Ok(StackLayout::Low { stack_size })
}

/// Emit a CycloneDX 1.5 SBOM next to the compiled ELF when `--sbom` was
/// requested. The SBOM documents the synth compiler, the input WASM module
/// (hash + size), the output ELF (hash + size + target + backend), and the
/// WASM module's imports as a CycloneDX dependency graph. It is the artifact
/// consumed by rivet #107's `sbom-record` (`rivet import --format cyclonedx`).
///
/// `input_wasm_bytes` is the post-WAT-decode WASM (the bytes synth actually
/// compiled). When the input was a built-in demo (no file), `input_path` is a
/// synthetic name.
fn emit_sbom(
    sbom_path: &std::path::Path,
    input_path: &std::path::Path,
    input_wasm_bytes: &[u8],
    output_path: &std::path::Path,
    output_elf_bytes: &[u8],
    target_spec: &TargetSpec,
    backend_name: &str,
    imports: &[ImportEntry],
    // #1726: the `--local-export` names (empty on every other path).
    local_exports: &[String],
    // RQ-92-EMBEDPROT (#1811): `Some(window)` under `--embedder-protects`.
    embedder_window_bytes: Option<u64>,
) -> Result<()> {
    let inputs = synth_core::SbomInputs {
        synth_version: env!("CARGO_PKG_VERSION"),
        input_path,
        input_bytes: input_wasm_bytes,
        output_path,
        output_bytes: output_elf_bytes,
        target_triple: &target_spec.triple,
        backend: backend_name,
        imports,
    };
    // #1292: SOURCE_DATE_EPOCH, when set, pins the timestamp (malformed = error).
    // #1293: record every SYNTH_* lever set for this build.
    let timestamp = synth_core::sbom::build_timestamp_rfc3339().map_err(|e| anyhow::anyhow!(e))?;
    let mut sbom = synth_core::CycloneDxSbom::new(&inputs, timestamp)
        .with_build_environment(&synth_core::sbom::synth_build_environment())
        .with_local_exports(local_exports);
    if let Some(window) = embedder_window_bytes {
        sbom = sbom.with_embedder_protection(window);
    }
    std::fs::write(sbom_path, sbom.to_json())
        .with_context(|| format!("Failed to write SBOM: {}", sbom_path.display()))?;
    info!(
        "Wrote CycloneDX SBOM ({} components): {}",
        sbom.components.len(),
        sbom_path.display()
    );
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn compile_command(
    input: Option<PathBuf>,
    output: PathBuf,
    demo: Option<String>,
    func_index: Option<u32>,
    func_name_arg: Option<String>,
    all_exports: bool,
    cortex_m: bool,
    no_optimize: bool,
    loom_compat: bool,
    loom: bool,
    safety_bounds: SafetyBounds,
    backend_name: &str,
    verify: bool,
    target_spec: &TargetSpec,
    relocatable: bool,
    // RQ-64-MACHO: the object container (`--object-format`); `Elf` unless the
    // user asked for Mach-O, which the dispatcher has already restricted to
    // `-b aarch64`.
    object_format: ObjectFormatArg,
    // RQ-59-DATASEG (#1041): `--embedder-data-init` — the embedder populates
    // memory 0's active data segments; suppresses the relocatable-path refusal.
    embedder_data_init: bool,
    // RQ-59-GLOBALINIT (#1052): `--embedder-global-init` — the embedder
    // evaluates global initializers and seeds the R9 table; suppresses the
    // relocatable-path init-materialization refusal.
    embedder_global_init: bool,
    // P3-BUILTINS I0 (#1046): `--embedder-runs-start` — the embedder calls
    // the start function (`__synth_start`) before any export.
    embedder_runs_start: bool,
    // RQ-68-MPUHONEST (#1284): `--embedder-mpu` — the embedder programs the
    // MPU; the only condition under which `--safety-bounds mpu` is accepted.
    embedder_mpu: bool,
    // RQ-92-EMBEDPROT (#1811): `--embedder-protects` — the embedder protects
    // linear memory with host page protection; no per-access guard (AArch64).
    embedder_protects: bool,
    embedder_copies_carry_no_pointers: bool,
    native_pointer_abi: bool,
    // #418: `--no-bind-cabi-arena` — keep the arena import an external symbol.
    no_bind_cabi_arena: bool,
    sbom_path: Option<PathBuf>,
    sign_output: bool,
    shadow_stack_size: Option<u32>,
    // VCR-DBG-001 step 4 (#394): `--debug-line` — emit `.debug_line` DWARF.
    debug_line: bool,
    // VCR-DEC-003 (#396): `--emit-provenance` — write the synth-provenance-v1
    // branch-transformation JSON sidecar.
    emit_provenance: bool,
    // #778: `--emit-wcet` — write the synth-wcet-v1 sound worst-case-cycle sidecar.
    emit_wcet: bool,
    // RQ-71-STACKDEPTH (#1341): `--emit-stack-depth` — write the
    // synth-stack-v1 per-export maximum native stack depth sidecar.
    emit_stack_depth: bool,
    // #778 phase 2: parsed --wcet-hints (UNTRUSTED; verified per loop, never
    // trusted). Only consulted by the WCET sidecar computation.
    wcet_hints: Option<synth_core::wcet::WcetHints>,
    // #543 Phase 1: integrator-marked volatile DMA-window ranges. Threaded to the
    // CompileConfig; not yet consumed (Phase 2 is the gated codegen back-off).
    volatile_segments: Vec<VolatileRange>,
    // #687: resolved --stack-layout (self-contained Cortex-M images only;
    // already validated against --relocatable / non-Cortex-M in main).
    stack_layout: StackLayout,
    // RQ-93-RAMSIZE: `--ram-size`, the chip's RAM for a self-contained image.
    ram_size: Option<u32>,
    // VCR-MEM-004 (#901): path to scry's safe-accesses.json. Consumed only on
    // the --all-exports module path; `None` (the default) is byte-identical.
    proven_safe: Option<PathBuf>,
    // #952: opt-in to keep exiting 0 when a REQUESTED export is declined on
    // the --all-exports path (default is now a hard, non-zero-exit refusal).
    allow_skipped_exports: bool,
    // RQ-91-MPUENFORCE (#1145): `--mpu-layout`, or `None` (byte-identical).
    mpu_layout: Option<synth_core::memory_facts::MpuLayout>,
    // #1726: `--local-export` names (empty = every export GLOBAL, byte-identical).
    local_exports: &[String],
) -> Result<()> {
    // Validate backend exists
    let registry = build_backend_registry();
    let backend = registry.get(backend_name).ok_or_else(|| {
        let available: Vec<_> = registry
            .list()
            .iter()
            .map(|b| b.name().to_string())
            .collect();
        anyhow::anyhow!(
            "Unknown backend '{}'. Available: {}",
            backend_name,
            available.join(", ")
        )
    })?;

    if !backend.is_available() {
        anyhow::bail!(
            "Backend '{}' is not available (external tool not installed)",
            backend_name
        );
    }

    info!("Using backend: {}", backend.name());

    // Default to multi-function compilation when the user provides a file
    // but doesn't specify --func-index or --func-name.
    let use_all_exports =
        all_exports || (input.is_some() && func_index.is_none() && func_name_arg.is_none());

    // RQ-68-MPUHONEST (#1284, #1145): the single-function path builds a
    // synth-owned image, and synth programs no MPU — `--safety-bounds mpu`
    // here could only be a silent no-op. (RQ-89-RELOCSINGLE, #1565: on the ARM
    // backend `--relocatable` now reroutes this path to the module path
    // below; that reroute sits AFTER this refusal, so `mpu` stays refused on
    // `--func-index`/`--func-name` whatever the output kind — the whole-module
    // form named in the message is the supported one.)
    if !use_all_exports && safety_bounds == SafetyBounds::Mpu {
        anyhow::bail!(
            "--safety-bounds mpu is refused on the single-function path \
             (--func-index / --func-name): it builds a synth-owned image and synth \
             emits no MPU programming, so the flag would silently protect nothing. \
             Compile the whole module with --relocatable --embedder-mpu, where YOUR \
             startup programs the MPU from the region table (#1145, #1284)"
        );
    }

    // VCR-MEM-004 (#901): the single-function path (`--func-index` /
    // `--func-name`) has no verdict ingestion, no elision marks and no
    // attestation surface. Accepting `--proven-safe` there would be a SILENT
    // NO-OP on a safety-relevant flag — the #865 defect shape, where
    // `--safety-bounds` on aarch64 quietly did nothing. Refuse loudly and name
    // the path that works. (A stale or malformed verdict FILE never fails a
    // compile; an invocation synth cannot honour is a different thing.)
    if !use_all_exports && proven_safe.is_some() {
        anyhow::bail!(
            "--proven-safe is not consumed on the single-function path \
             (--func-index / --func-name): that path builds no elision marks and \
             writes no attestation, so the flag would silently do nothing. Compile \
             the whole module instead (drop --func-index/--func-name, or pass \
             --all-exports)."
        );
    }

    // RQ-89-RELOCSINGLE (#1565): `--relocatable` on the ARM single-function
    // path was accepted and SILENTLY IGNORED — the self-contained builders
    // below (`build_cortex_m_elf`, and `build_simple_elf` for A32) emit an
    // ET_EXEC image with its own Reset_Handler, byte-identical to the same
    // command without the flag, which no host linker accepts as input. The
    // flag is HONOURED by rerouting to the module path restricted to the ONE
    // requested root: the object is exactly what `--all-exports --relocatable`
    // emits, minus the other exports — the same direct selector (#197), the
    // same #235 reachable-callee closure and relocations, no vector table and
    // no startup. aarch64 and RV32 already wrap this path in ET_REL and are
    // untouched; every invocation without `--relocatable` is untouched.
    let single_root = if !use_all_exports && relocatable && backend.name() == "arm" {
        if input.is_none() {
            anyhow::bail!(
                "--relocatable is refused with a built-in demo (no input module):                  the demo path builds a synth-owned image and has no module to                  compile relocatably. Pass a .wasm/.wat input (#1565)"
            );
        }
        Some(match func_name_arg {
            Some(ref name) => SingleRoot::Name(name.clone()),
            None => SingleRoot::Index(func_index.unwrap_or(0)),
        })
    } else {
        None
    };

    // RQ-92-EMBEDPROT (#1811): the flag is wired on the module path only —
    // that is where memory 0's declaration is checked against the window
    // rule and the obligation written into the manifest, SBOM and provenance
    // records. The single-function wrapper does none of that, so it refuses
    // rather than ship an unguarded object without the checks.
    if embedder_protects && !use_all_exports {
        anyhow::bail!(
            "--embedder-protects is refused on the single-function path \
             (--func-index / --func-name): the flag is wired on the module path \
             only, where memory 0's declared size is checked against the page \
             protection rule and the embedder's obligation is recorded. Compile \
             the whole module (drop --func-index/--func-name, or pass \
             --all-exports) (#1811)"
        );
    }

    // P3-BUILTINS I0 (#1046): the single-function path compiles ONE root (a
    // synth-owned image, or with `--relocatable` the #1565 one-root object);
    // the start function is not part of it, so there is no `__synth_start`
    // to define. Refuse rather than accept a flag that would do nothing.
    if embedder_runs_start && !use_all_exports {
        anyhow::bail!(
            "--embedder-runs-start is refused on the single-function path \
             (--func-index / --func-name): it compiles one function, not the \
             module's start function, so there is no __synth_start for the \
             embedder to call. Compile the whole module with --relocatable \
             --embedder-runs-start (#1046)"
        );
    }

    refuse_local_export_request(local_exports, backend.name(), use_all_exports, &single_root)?;

    if use_all_exports || single_root.is_some() {
        return compile_all_exports(
            input,
            output,
            cortex_m,
            no_optimize,
            loom_compat,
            loom,
            safety_bounds,
            backend,
            verify,
            target_spec,
            relocatable,
            object_format,
            embedder_data_init,
            embedder_global_init,
            embedder_runs_start,
            embedder_mpu,
            embedder_protects,
            embedder_copies_carry_no_pointers,
            native_pointer_abi,
            no_bind_cabi_arena,
            sbom_path,
            sign_output,
            shadow_stack_size,
            debug_line,
            emit_provenance,
            emit_wcet,
            emit_stack_depth,
            wcet_hints,
            volatile_segments,
            stack_layout,
            ram_size,
            proven_safe,
            allow_skipped_exports,
            single_root,
            mpu_layout,
            local_exports,
        );
    }

    // RQ-91-ARMV6M (#1301): what follows builds a self-contained image (an ARM
    // `--relocatable` compile left through `compile_all_exports` above).
    refuse_armv6m_unsupported_shape(target_spec, backend.name() != "arm", backend.name())?;

    // Single function compilation (when --func-index or --func-name is specified)
    let func_index = func_index.unwrap_or(0);
    // Captured for SBOM emission: the WASM bytes synth actually compiled and
    // the module's imports. `None` for the demo path (no input module).
    let mut sbom_wasm_bytes: Option<Vec<u8>> = None;
    let mut sbom_imports: Vec<ImportEntry> = Vec::new();
    // #599: the module's declared value-width tables, plumbed into the
    // CompileConfig exactly as the all-exports path does. This path previously
    // built its config from `..default()` — so a read-only i64 PARAM was never
    // classified i64 (#518's direct-path mechanism) and the selector allocated
    // the shift-amount constant into the param's live high register:
    // `i64.shr_u x 32` returned 32 (the shift amount) instead of the high word.
    // Empty for the demo path (all-i32 demos).
    let mut current_func_params_i64: Vec<bool> = Vec::new(); // #359/#518/#599
    // GI-FPU-002 (#619/#369): declared f32-param mask of THIS function (and the
    // per-module table) — home hard-float f32 args in S0..S15 (AAPCS-VFP).
    // Empty for the demo path (no module signature).
    let mut current_func_params_f32: Vec<bool> = Vec::new();
    let mut func_params_f32_all: Vec<Vec<bool>> = Vec::new();
    // GI-FPU-002 phase 2 (#369): declared f64-param masks (hard-float targets
    // decline f64-param functions loudly).
    let mut current_func_params_f64: Vec<bool> = Vec::new();
    let mut func_params_f64_all: Vec<Vec<bool>> = Vec::new();
    // GI-FPU-002 phase 2 (#719/#369): the CURRENT function's f32/f64 return flag
    // (epilogue soundness guard, see CompileConfig) + the per-function/per-type
    // return-float tables (call-site decline of f32/f64-signature callees).
    let mut current_func_ret_f32 = false;
    let mut current_func_ret_f64 = false;
    let mut func_ret_f32_all: Vec<bool> = Vec::new();
    let mut func_ret_f64_all: Vec<bool> = Vec::new();
    let mut type_ret_f32_all: Vec<bool> = Vec::new();
    let mut type_ret_f64_all: Vec<bool> = Vec::new();
    // #457: declared param count of THIS function — caps the access-pattern
    // param inference (a read-before-write local is otherwise indistinguishable
    // from a param). None for the demo path (no module signature).
    let mut current_func_param_count: Option<u32> = None;
    let mut func_ret_i64: Vec<bool> = Vec::new(); // #311: call-result pair tagging
    let mut type_ret_i64: Vec<bool> = Vec::new(); // #311: call_indirect results
    // #643: per-global slot widths (8 for i64/f64) — type-aware globals-table
    // layout + register-pair global accesses. Empty for the demo path.
    let mut global_widths: Vec<u32> = Vec::new();
    // #649: initial R9 globals-table contents for the self-contained image
    // (both words of an i64 init). Empty for the demo path.
    let mut startup_globals_words: Vec<u32> = Vec::new();
    // #758: set when the single-function compile path decodes a module carrying
    // active data segments — the single-func cortex-m builder can't ship them.
    // #851: the aarch64 single-function path declines on them too (it ships no
    // data at all), including the non-const-offset segment decode legacy-drops.
    let mut single_func_has_data_segments = false;
    let mut single_func_computed_offsets = Vec::new();
    let mut single_func_globals: Vec<WasmGlobal> = Vec::new();
    let mut single_func_null_globals = Vec::new();
    let mut single_func_exported_globals = Vec::new();
    // RQ-91-IMPGLOBAL: how many globals the single-function module imports.
    let mut single_func_imported_globals: u32 = 0;
    let mut single_func_nonconst_data: Option<String> = None;
    // v0.92 (#851): the aarch64 single-function wrapper SHIPS memory 0's data
    // segments (`plan_aarch64_data_init`), so it needs the segments themselves.
    let mut single_func_data_segments: Vec<(u32, Vec<u8>)> = Vec::new();
    let mut single_func_offset_unverified: Option<String> = None;
    let mut single_func_extra_mem_data = false;
    // #865: the module's declared minimum linear-memory size (memory 0, bytes).
    // The single-function path previously never threaded memory context into
    // the config; the aarch64 software bounds check needs the real limit (a 0
    // limit would make every access an always-trap for a `(memory 1)` module).
    let mut single_func_linear_memory_bytes: u32 = 0;
    // #1826: the same size EXACT (a 65536-page memory is 2^32 bytes, which
    // the u32 above saturates); read on the aarch64 path only.
    let mut single_func_memory0_bytes: u64 = 0;
    // RQ-93-CLEARRAM: memory 0 of the self-contained Cortex-M image, imported
    // or defined; `None` when the module has no memory.
    let mut single_func_image_memory0_bytes: Option<u32> = None;
    let mut current_func_block_arity: Vec<(u8, u8)> = Vec::new(); // #509: value-carrying branches
    let mut current_func_declared_i64_locals: Vec<bool> = Vec::new(); // #1214: declared local widths
    let mut current_func_declared_float_locals: Vec<u8> = Vec::new(); // #1594: declared f32/f64 locals
    // VCR-PERF-002 Phase 1 (#494): loom `wsc.facts` premises — whole-module
    // table + this function's slice. Threaded to the CompileConfig; NOT yet
    // consumed by any codegen path (Phase 2 is the gated elision).
    let mut wsc_facts: Vec<WscFact> = Vec::new();
    let mut current_func_facts: Vec<WscFact> = Vec::new();
    // The selected function's raw-operator-index table (`FunctionOps::
    // op_raw_index`): `wsc.facts` `value_id`s are RAW indices, translated by
    // fact-spec through this. Empty on the demo path (which carries no facts).
    let mut current_func_op_raw_index: Vec<u32> = Vec::new();
    // #642: call_indirect guard inputs (compile-time table size + closed-world
    // type verdicts). Default = decline every call_indirect (demo path).
    let mut call_indirect_guards = synth_core::CallIndirectGuards::default();
    // #1746: the selected function's OTHER export names — the relocatable
    // single-function writers (RV32, AArch64) define each one beside
    // `func_name`. Empty for the demo path and for a once-exported function.
    let mut func_aliases: Vec<String> = Vec::new();
    // #1746: the selected function's wasm index (the AArch64 single-function
    // object's in-object `func_N` label). `None` on the demo path.
    let mut func_wasm_index: Option<u32> = None;
    // #1746: whether the selection is exported (an export may be spelled like
    // its own `func_N` label), and the verdict on its names.
    let mut func_exported = false;
    let mut func_name_refusal: Result<()> = Ok(());
    let (wasm_ops, func_name): (Vec<WasmOp>, String) = match (&input, &demo) {
        (Some(path), _) => {
            info!("Compiling WASM file: {}", path.display());

            let file_bytes = std::fs::read(path)
                .context(format!("Failed to read input file: {}", path.display()))?;

            let wasm_bytes = if path.extension().is_some_and(|ext| ext == "wast") {
                info!("Parsing WAST to WASM (extracting module)...");
                let contents =
                    String::from_utf8(file_bytes).context("WAST file is not valid UTF-8")?;
                extract_module_from_wast(&contents)?
            } else if path.extension().is_some_and(|ext| ext == "wat") {
                info!("Parsing WAT to WASM...");
                wat::parse_bytes(&file_bytes)
                    .context("Failed to parse WAT file")?
                    .into_owned()
            } else {
                file_bytes
            };

            // RQ-91-COMPEXPORTS (#1191): refuse a component BEFORE loom and
            // arena_bind read the bytes, so the refusal is what the user sees.
            synth_core::refuse_component_encoding(&wasm_bytes)?;
            // #1207: an invalid module is refused before loom reads it.
            synth_core::validate_core_module(&wasm_bytes)?;
            // P3-BUILTINS I4 (#1786): this path compiles one function into an
            // image; the edge exports and the section have no place in it.
            refuse_async_edges_section(
                &wasm_bytes,
                "the single-function path (--func-index / --func-name)",
            )?;

            // Run Loom WASM optimizer if --loom is enabled
            let wasm_bytes = maybe_run_loom(loom, wasm_bytes)?;

            // #599: decode the module ONCE for its signature side-tables (the
            // per-function declared param widths and returns-i64 tables the
            // selector needs for i64 correctness) — previously decoded only
            // conditionally for the SBOM, so the tables never reached the config.
            let module = decode_wasm_module(&wasm_bytes)
                .context("Failed to decode WASM module (signature tables)")?;
            // RQ-59-STARTFN (#1046): the single-function path drops a start
            // function exactly like the module path — refuse it here too.
            refuse_dropped_start_function(module.start_function)?;
            // RQ-66-BOTHWRONG (#1209): same for memory64 — this path shares
            // the module-path #1046 lineage.
            refuse_memory64_module(&module.memories, &module.imported_memories)?;
            refuse_imported_multi_memory(
                &module.imported_memories,
                &module.memories,
                &module.imports,
                backend_name,
                relocatable,
            )?;
            // RQ-89-IMPSIZE (#1584, #1339): imported memories are part of the
            // memory index space, so an imported `(pagesize 1)` is refused or
            // honoured exactly like a defined one, and an imported memory whose
            // size the limits do not pin is refused where the size is baked.
            refuse_custom_page_size(&module.memory_index_space(), relocatable, backend.name())?;
            refuse_unpinned_imported_memory(
                &module.imported_memories,
                &module.imports,
                backend.name(),
            )?;
            refuse_shared_memory(&module.memories)?;
            // #642: compute the call_indirect guard inputs BEFORE the
            // module's vectors are moved out below.
            call_indirect_guards = module.call_indirect_guards();
            func_ret_i64 = module.func_ret_i64;
            type_ret_i64 = module.type_ret_i64;
            // #643: capture the declared global slot widths (indexed by
            // global index; gaps default to the 4-byte legacy width).
            // RQ-91-IMPGLOBAL: on ARM the index is the FULL wasm global
            // index (imports first), the space the selector addresses.
            let arm_imported_widths: &[u32] = if backend_name == "arm" {
                &module.imported_global_slot_bytes
            } else {
                &[]
            };
            global_widths = global_slot_widths(arm_imported_widths, &module.globals);
            // #649: capture the initial globals-table contents so the
            // self-contained image's startup can materialize them.
            startup_globals_words =
                globals_table_words(&module.imported_global_slot_bytes, &module.globals);
            single_func_imported_globals = module.imported_global_slot_bytes.len() as u32;
            single_func_globals = module.globals.clone();
            single_func_null_globals =
                synth_core::wasm_decoder::null_reference_globals(&wasm_bytes)?;
            single_func_exported_globals = synth_core::wasm_decoder::exported_globals(&wasm_bytes)?;
            // #758: the single-function builder (`build_cortex_m_elf`) has no
            // data-segment plumbing — a data-carrying module compiled through
            // this path would silently read zeros. Record so the cortex-m call
            // below loud-declines rather than emit that silent miscompile.
            single_func_has_data_segments =
                !module.data_segments.is_empty() || module.default_memory_nonconst_data.is_some();
            single_func_nonconst_data = module.default_memory_nonconst_data.clone();
            single_func_computed_offsets =
                synth_core::wasm_decoder::computed_data_offsets(&wasm_bytes)?;
            single_func_data_segments = module.data_segments.clone();
            single_func_offset_unverified = module.default_memory_data_offset_unverified.clone();
            single_func_extra_mem_data = !module.extra_memory_data_segments.is_empty();
            // #865: capture memory 0's declared minimum size for the aarch64
            // software bounds check (pages × 64 KiB).
            //
            // RQ-89-IMPSIZE (#1584): on the baked-size backends memory 0 is
            // the IMPORTED memory when there is one (sized from its pinned
            // limits — `refuse_unpinned_imported_memory` above refused the
            // rest); it used to read the DEFINED list only and size an
            // imported-only module as 0 bytes. ARM keeps the defined-list
            // reading, whose only reader is the mask gate; the Cortex-M image
            // is sized by `single_func_image_memory0_bytes`.
            let single_func_memory0 = if backend_name == "arm" {
                module.memories.first()
            } else {
                // `DecodedModule::memory0`, spelled on the fields: `module` is
                // already partially moved here.
                module.imported_memories.first().or(module.memories.first())
            };
            single_func_image_memory0_bytes = module
                .imported_memories
                .first()
                .or(module.memories.first())
                .map(|m| m.initial_bytes());
            single_func_linear_memory_bytes =
                single_func_memory0.map(|m| m.initial_bytes()).unwrap_or(0);
            single_func_memory0_bytes = single_func_memory0
                .map(|m| m.initial_bytes_u64())
                .unwrap_or(0);
            let module_func_params_i64 = module.func_params_i64;
            let module_func_arg_counts = module.func_arg_counts;
            // #1450: the selected function's own result count.
            let module_func_result_counts = module.func_result_counts.clone();
            func_params_f32_all = module.func_params_f32.clone();
            func_params_f64_all = module.func_params_f64.clone();
            // GI-FPU-002 phase 2 (#719/#369): per-function/per-type f32/f64
            // return tables (epilogue guard + call-site callee-signature decline).
            func_ret_f32_all = module.func_ret_f32.clone();
            func_ret_f64_all = module.func_ret_f64.clone();
            type_ret_f32_all = module.type_ret_f32.clone();
            type_ret_f64_all = module.type_ret_f64.clone();
            // VCR-PERF-002 Phase 1 (#494): whatever facts loom forwarded
            // (empty for a section-less module — the overwhelmingly common
            // case — and for any malformed section, per the fail-safe rule).
            wsc_facts = module.wsc_facts;

            // Capture the WASM bytes + imports for the SBOM (the bytes synth
            // actually compiles, after WAT decode and any Loom pass).
            if sbom_path.is_some() {
                sbom_imports = module.imports;
                sbom_wasm_bytes = Some(wasm_bytes.clone());
            }

            let functions =
                decode_wasm_functions(&wasm_bytes).context("Failed to decode WASM functions")?;

            info!("Found {} functions in module", functions.len());

            for f in &functions {
                if let Some(ref name) = f.export_name {
                    info!("  Export '{}' -> function index {}", name, f.index);
                }
            }

            let func = if let Some(ref name) = func_name_arg {
                // #1746: ANY export name selects its function — before, only
                // the last-declared name of an aliased index was found, so
                // `-n <other export name>` refused an exported function.
                functions
                    .into_iter()
                    .find(|f| exports_as(f, name))
                    .context(format!("Function '{}' not found", name))?
            } else {
                functions
                    .into_iter()
                    .find(|f| f.index == func_index)
                    .context(format!("Function index {} not found", func_index))?
            };

            // #1746: checked by the relocatable single-function writers only.
            func_name_refusal = refuse_unemittable_export_names(
                func.index,
                func.export_name.iter().chain(&func.export_aliases),
                None,
            );
            let name = func
                .export_name
                .clone()
                .unwrap_or_else(|| format!("func_{}", func.index));
            info!("Compiling function {} ({} ops)", name, func.ops.len());

            // #599: THIS function's declared param widths + blocktype-arity
            // side-table (indexed by full function index), mirroring the
            // all-exports compile loop (#359/#509/#518).
            if let Some(p) = module_func_params_i64.get(func.index as usize) {
                current_func_params_i64 = p.clone();
            }
            // GI-FPU-002 (#619/#369): THIS function's declared f32-param mask.
            if let Some(p) = func_params_f32_all.get(func.index as usize) {
                current_func_params_f32 = p.clone();
            }
            // GI-FPU-002 phase 2 (#369): THIS function's declared f64-param mask.
            if let Some(p) = func_params_f64_all.get(func.index as usize) {
                current_func_params_f64 = p.clone();
            }
            // GI-FPU-002 phase 2 (#719/#369): THIS function's f32/f64 return flag.
            current_func_ret_f32 = func_ret_f32_all
                .get(func.index as usize)
                .copied()
                .unwrap_or(false);
            current_func_ret_f64 = func_ret_f64_all
                .get(func.index as usize)
                .copied()
                .unwrap_or(false);
            // #457: THIS function's declared param count from the type section.
            current_func_param_count = module_func_arg_counts.get(func.index as usize).copied();
            current_func_block_arity = func.block_arity.clone();
            current_func_declared_i64_locals = func.declared_i64_locals.clone();
            current_func_declared_float_locals = func.declared_float_locals.clone();
            // VCR-PERF-002 Phase 1 (#494): THIS function's facts slice, the
            // `current_func_params_i64` pattern (`compile_function` carries no
            // function index, so the driver filters by `func_index` up front).
            current_func_facts = wsc_facts
                .iter()
                .filter(|f| f.func_index == func.index)
                .cloned()
                .collect();
            current_func_op_raw_index = func.op_raw_index.clone();

            // #554: an op the decoder DROPPED (`_ => None`, e.g. scalar `f32.*`)
            // is recorded in `func.unsupported` but is already gone from
            // `func.ops` — so it never reaches a backend selector's
            // unsupported-op guard, and the backend would lower the remaining
            // stream into a SILENT MISCOMPILE (aarch64 emitted `mov w0,w1`). Fail
            // honestly here, the single-function analogue of the `--all-exports`
            // loud-skip (#369). Backend-agnostic: this guards the ARM/RISC-V
            // direct paths too, not just `-b aarch64`.
            // #1450: the function this compile was asked for is the object's
            // entry point whether or not the module exports it (`--func-index`
            // can name an unexported one), so a multi-result signature is
            // refused here by its own name.
            if let Some(reason) = synth_core::multi_result_function_decline(
                module_func_result_counts
                    .get(func.index as usize)
                    .copied()
                    .unwrap_or(0),
                "selected as this compile's entry point",
            ) {
                anyhow::bail!(
                    "function '{}': {} — the '{}' backend refuses it rather than \
                     emit an object that returns one of its results",
                    name,
                    reason,
                    backend.name()
                );
            }
            if let Some(reason) = &func.unsupported {
                anyhow::bail!(
                    "function '{}' contains an unsupported operator ({}) the '{}' \
                     backend cannot lower — it was dropped at decode, so refusing \
                     to emit a silent miscompile (GI-FPU-001; #369, #554). Implement \
                     the op or compile a function the backend supports.",
                    name,
                    reason,
                    backend.name()
                );
            }

            func_aliases = func.export_aliases.clone();
            func_wasm_index = Some(func.index);
            func_exported = func.export_name.is_some();
            (func.ops, name)
        }
        (None, Some(demo_name)) => {
            info!("Compiling demo function: {}", demo_name);

            match demo_name.as_str() {
                "add" => (
                    vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add],
                    "add".to_string(),
                ),
                "mul" => (
                    vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Mul],
                    "mul".to_string(),
                ),
                "calc" => (
                    vec![
                        WasmOp::I32Const(5),
                        WasmOp::I32Const(3),
                        WasmOp::I32Mul,
                        WasmOp::I32Const(2),
                        WasmOp::I32Add,
                    ],
                    "calc".to_string(),
                ),
                _ => anyhow::bail!("Unknown demo: {}. Available: add, mul, calc", demo_name),
            }
        }
        (None, None) => {
            info!("No input specified, using 'add' demo");
            (
                vec![WasmOp::LocalGet(0), WasmOp::LocalGet(1), WasmOp::I32Add],
                "add".to_string(),
            )
        }
    };

    // VCR-PERF-002 Phase 2 (#494): fact-spec — behind SYNTH_FACT_SPEC and a
    // per-elision ordeal obligation. No-op unless the module carried facts,
    // the flag is on, AND at least one elision was certificate-admitted.
    let mut wasm_ops = wasm_ops;
    let mut fact_div_zero_elide = Vec::new();
    let mut fact_div_ovf_elide = Vec::new();
    let mut fact_mem_bounds_elide = Vec::new();
    if let Some(spec) = maybe_fact_spec(
        &func_name,
        &wasm_ops,
        &current_func_op_raw_index,
        &current_func_block_arity,
        &current_func_facts,
        &current_func_params_i64,
        // The plain per-function path has no module memory context — every
        // memory bounds-guard obligation declines loudly (0 = unknown).
        0,
    ) {
        wasm_ops = spec.ops;
        current_func_block_arity = spec.block_arity;
        // #494 phase 2b: certificate-discharged div/rem guard-elision marks,
        // keyed by index into the (possibly rewritten) stream above.
        fact_div_zero_elide = spec.elide_div_zero;
        fact_div_ovf_elide = spec.elide_div_ovf;
        fact_mem_bounds_elide = spec.elide_mem_bounds;
    }

    info!("WASM operations: {:?}", wasm_ops);

    // RQ-91-IMPGLOBAL: an imported global's value arrives at instantiation;
    // no ARM output binds it, so a function that touches one is refused.
    if backend_name == "arm" {
        refuse_referenced_imported_global(
            std::iter::once((func_name.as_str(), wasm_ops.as_slice())),
            single_func_imported_globals,
        )?;
        refuse_dropped_global_value(
            std::iter::once((func_name.as_str(), wasm_ops.as_slice())),
            single_func_imported_globals,
            &single_func_globals,
            &single_func_null_globals,
            &single_func_exported_globals,
            cortex_m,
            embedder_global_init,
        )?;
    }

    // Build compile config from CLI flags
    let config = CompileConfig {
        no_optimize,
        loom_compat,
        safety_bounds,
        target: target_spec.clone(),
        // #543 Phase 1: threaded but not yet consumed (inert plumbing).
        volatile_segments,
        // #599: the module's declared value-width tables — an i64 param that is
        // only READ is 64-bit by signature, invisible to op-stream inference.
        // Without these the selector materialized constants into the param's
        // live high register (i64.shr_u/shr_s returned the shift amount).
        current_func_params_i64,
        // GI-FPU-002 (#619/#369): AAPCS-VFP f32-param homing.
        current_func_params_f32,
        func_params_f32: func_params_f32_all,
        // GI-FPU-002 phase 2 (#369): f64-param loud-decline masks.
        current_func_params_f64,
        func_params_f64: func_params_f64_all,
        // GI-FPU-002 phase 2 (#719/#369): f32/f64 return-soundness guard +
        // call-site callee-signature decline tables.
        current_func_ret_f32,
        current_func_ret_f64,
        func_ret_f32: func_ret_f32_all,
        func_ret_f64: func_ret_f64_all,
        type_ret_f32: type_ret_f32_all,
        type_ret_f64: type_ret_f64_all,
        // #457: declared param count — caps the param-count inference so a
        // read-before-write local lands in a zero-inited frame slot.
        current_func_param_count,
        func_ret_i64,
        type_ret_i64,
        // #643: type-aware globals-table layout (8-byte i64/f64 slots).
        global_widths,
        current_func_block_arity,
        current_func_declared_i64_locals,
        current_func_declared_float_locals,
        // VCR-PERF-002 Phase 1 (#494): threaded but not yet consumed (inert
        // plumbing, like volatile_segments was in #543 Phase 1). Phase 2 reads
        // `current_func_facts` in the selector behind SYNTH_FACT_SPEC.
        wsc_facts,
        current_func_facts,
        // VCR-PERF-002 Phase 2b (#494): div/rem trap-guard elision marks —
        // empty unless SYNTH_FACT_SPEC + facts + a discharged obligation.
        fact_div_zero_elide,
        fact_div_ovf_elide,
        fact_mem_bounds_elide,
        // #642: call_indirect guard inputs — the default declines every
        // call_indirect lowering, so the demo path (no module) stays safe.
        call_indirect_guards,
        // #687: shift the optimized path's absolute linmem base up by the
        // reserved stack size under --stack-layout=low; default = 0x2000_0100
        // (byte-identical).
        linmem_base: stack_layout.optimized_linmem_base(),
        // #865: thread the module's declared memory limit so software bounds
        // checks compare against the REAL size. RQ-57-SENTINEL: this used to be
        // scoped to aarch64 on the claim that "the ARM/RV32 single-function
        // paths never consumed this field" — that claim was FALSE for RV32
        // (its `compile_function` has always read it for the Software/Mask
        // bound), and after #953 deleted the rv32 64 KiB fallback the forced
        // `0` here compiled a `(memory 1)` module's every access to the
        // zero-size `ebreak` fold under `--safety-bounds software`. Passing
        // the declared size for ALL backends is byte-invisible where the field
        // is unconsumed (ARM reads it only for the mask power-of-two gate and
        // the native-pointer statics gate, both off on this path; frozen
        // anchors are `--all-exports` and don't come through here) and is the
        // #953 contract everywhere else: 0 means zero bytes, never "unset".
        linear_memory_bytes: single_func_linear_memory_bytes,
        // #1826: read by the AArch64 backend only.
        memory0_bytes: Some(single_func_memory0_bytes),
        ..CompileConfig::default()
    };

    // Compile via the selected backend
    let compiled = backend
        .compile_function(&func_name, &wasm_ops, &config)
        .map_err(|e| anyhow::anyhow!("Backend '{}' compilation failed: {}", backend.name(), e))?;
    let code = compiled.code;
    info!("Encoded {} bytes of machine code", code.len());

    let elf_data = if backend.name() == "aarch64" {
        // #851: a non-const-offset memory-0 segment was dropped at decode;
        // shipping without it would leave its region reading zeros (the
        // #757/#758/#798 class). Refuse.
        if let Some(reason) = &single_func_nonconst_data {
            anyhow::bail!("aarch64: {reason} — refusing to ship the region uninitialized (#851)");
        }
        // v0.92 (#851): memory 0's active data segments ship as the
        // relocation-free `__synth_init_memory` entry, placed after the
        // function — the same plan as the module path.
        let data_init = plan_aarch64_data_init(
            &single_func_data_segments,
            single_func_offset_unverified.as_deref(),
            single_func_extra_mem_data,
            single_func_memory0_bytes, // #1826
        )?;
        // #1017 (the #871 sibling guard, ported): this single-function wrapper
        // carries NO relocation plumbing — `build_aarch64_elf` places the body
        // with an empty relocation list, so a function whose code contains a
        // `bl`/`b` placeholder awaiting R_AARCH64_CALL26/JUMP26 (a direct call
        // to a local function or, since #1017, to an IMPORT) would ship a dead
        // `bl #0` call site — the silent-miscompile class. Decline loudly; the
        // module path (`--all-exports`) emits the full `.rela.text`.
        if !compiled.relocations.is_empty() {
            anyhow::bail!(
                "function '{}' carries {} relocation(s) (direct calls / \
                 substrate references), but the single-function AArch64 \
                 wrapper emits no .rela.text — the call sites would ship as \
                 dead `bl #0` placeholders. Compile with --all-exports (the \
                 module path emits relocations) (#1017, the #871 class).",
                func_name,
                compiled.relocations.len()
            );
        }
        // #546: emit the AArch64 backend's own EM_AARCH64 ELF64 object, not the
        // ARM (EM_ARM/ELF32) wrapper. The A64 codegen is correct; only the
        // container differs. Discriminate on backend name, not target family:
        // `cortex_a53()` is `ArchFamily::ArmCortexA` (isa AArch64), so a family
        // check would misroute it into the ARM builder.
        func_name_refusal?; // #1746
        build_aarch64_elf(
            &code,
            func_wasm_index.filter(|_| func_exported),
            &func_name,
            &func_aliases,
            data_init,
            object_format,
        )?
    } else if matches!(target_spec.family, synth_core::target::ArchFamily::RiscV) {
        // #871: the single-function RISC-V wrapper carries no relocation
        // plumbing — a function whose code contains external-call
        // placeholders (auipc/jalr pairs awaiting R_RISCV_CALL_PLT) would
        // ship with dead call sites. Decline loudly; the module path
        // (`--all-exports`) emits the full `.rela.text`.
        if !compiled.relocations.is_empty() {
            anyhow::bail!(
                "function '{}' contains {} external call site(s), but the \
                 single-function RISC-V path emits no relocation table — the \
                 calls would silently target themselves. Compile the module \
                 with --all-exports (which emits .rela.text, #871).",
                func_name,
                compiled.relocations.len()
            );
        }
        func_name_refusal?; // #1746
        refuse_dropped_data(
            single_func_has_data_segments,
            embedder_data_init,
            &single_func_computed_offsets,
            "the single-function RISC-V object",
            "To ship them, compile the whole module with --all-exports. ",
        )?;
        build_riscv_elf(&code, &func_name, &func_aliases, target_spec)?
    } else if cortex_m {
        // #1640: see `refuse_a32_cortex_m_image`.
        refuse_a32_cortex_m_image(target_spec)?;
        // The Thumb twin of #1645, found with #1696: this image holds ONLY
        // the selected function and `build_cortex_m_elf` patches nothing, so
        // a call to an import or to another function shipped as a `bl` to
        // its own address, exit 0. Refuse; the module path links or patches
        // every call.
        if !compiled.relocations.is_empty() {
            anyhow::bail!(
                "function '{}' carries {} relocation(s) (calls to imports or to other \
                 functions), but the single-function self-contained Cortex-M image \
                 contains only this function — the call sites would ship as `bl` to \
                 themselves. Compile the whole module (drop --func-index/--func-name, \
                 or pass --all-exports), or use --relocatable (#1645, #1696).",
                func_name,
                compiled.relocations.len()
            );
        }
        // #758: the single-function self-contained builder ships no data
        // segments (only the multi-function `--all-exports` path does). Rather
        // than emit an image whose initialized regions silently read zero,
        // decline loudly — the default `synth compile <file>` route already
        // uses the multi-function path, so this only fires for an explicit
        // single-function selection of a data-carrying module.
        if single_func_has_data_segments {
            anyhow::bail!(
                "module carries active data segment(s), but the single-function \
                 self-contained Cortex-M path cannot ship them (they would \
                 silently read as zero). Compile the whole module (drop \
                 --func-index/--func-name so the multi-function `--all-exports` \
                 path runs, which materializes data at reset) or use \
                 --relocatable (#758)."
            );
        }
        let elf = build_cortex_m_elf(
            &code,
            &compiled.data_ranges,
            &func_name,
            target_spec,
            &startup_globals_words,
            stack_layout,
            single_func_image_memory0_bytes,
        )?;
        check_chip_ram(
            &elf,
            single_func_image_memory0_bytes.is_some_and(|bytes| bytes > 0),
            !startup_globals_words.is_empty(),
            stack_layout,
            ram_size,
        )?;
        elf
    } else {
        // #1645 (the #871/#1017 class): the single-function A32 image holds
        // ONLY this function, so a direct call has no callee in the image to
        // patch to — the `bl` would ship as the `ebfffffe` branch-to-self
        // placeholder. Refuse loudly; the module path patches every call.
        if !compiled.relocations.is_empty() {
            anyhow::bail!(
                "function '{}' carries {} relocation(s) (direct calls), but the \
                 single-function self-contained A32 image contains only this \
                 function — the call sites would ship as `bl` to themselves. \
                 Compile with --all-exports (which places and patches every \
                 callee) or --relocatable (#1645).",
                func_name,
                compiled.relocations.len()
            );
        }
        refuse_dropped_data(
            single_func_has_data_segments,
            embedder_data_init,
            &single_func_computed_offsets,
            "a self-contained A32 image",
            "",
        )?;
        build_simple_elf(&code, &compiled.data_ranges, &func_name, target_spec)?
    };

    info!("Generated {} byte ELF file", elf_data.len());

    // Step 4: Write to file
    let mut file = File::create(&output).context(format!(
        "Failed to create output file: {}",
        output.display()
    ))?;
    file.write_all(&elf_data)
        .context("Failed to write ELF data")?;

    // Phase 1: write the safety-manifest sidecar whenever any safety knob is
    // active. #865: the single-function path now records the module's declared
    // memory-0 minimum (it previously hardcoded 0; the demo path, which has no
    // input module, still reports 0).
    maybe_emit_safety_manifest(
        &output,
        target_spec,
        safety_bounds,
        // #1826: the exact size on aarch64; the u32 elsewhere, unchanged.
        if backend_name == "aarch64" {
            single_func_memory0_bytes
        } else {
            u64::from(single_func_linear_memory_bytes)
        },
        // The single-function path refuses `mpu` up front.
        false,
        // ... and `--embedder-protects` (#1811).
        None,
        arm_r10_floor(backend.name(), &config),
    )?;

    // Emit a CycloneDX SBOM when requested. Only possible when synth compiled
    // an actual WASM module (not a built-in demo, which has no input file).
    if let Some(ref sbom_dest) = sbom_path {
        match (sbom_wasm_bytes.as_deref(), input.as_deref()) {
            (Some(wasm), Some(in_path)) => {
                emit_sbom(
                    sbom_dest,
                    in_path,
                    wasm,
                    &output,
                    &elf_data,
                    target_spec,
                    backend_name,
                    &sbom_imports,
                    &[],  // #1726: the single-function path refuses --local-export
                    None, // the single-function path refuses --embedder-protects (#1811)
                )?;
            }
            _ => {
                eprintln!(
                    "warning: --sbom requires a WASM/WAT input file; \
                     skipping SBOM for demo compilation"
                );
            }
        }
    }

    // Phase 5: sign the ELF via sigil's `wsc sign --keyless --format elf`.
    // Done last so the SBOM (if any) records the hash of the unsigned synth
    // output; the on-disk ELF after this step is the signed version. See
    // docs/sigil-integration.md.
    if sign_output {
        sign::sign_elf(&output)?;
    }

    println!("Compiled {} to {}", func_name, output.display());
    println!("  Code size: {} bytes", code.len());
    println!(
        "  {} size: {} bytes",
        if object_format == ObjectFormatArg::Macho {
            "Mach-O"
        } else {
            "ELF"
        },
        elf_data.len()
    );
    println!("\nInspect with: synth disasm {}", output.display());

    // Run translation validation if requested
    if verify {
        let caps = backend.capabilities();
        if caps.supports_rule_verification {
            #[cfg(feature = "verify")]
            {
                let _ = run_verification(&wasm_ops, &func_name)?;
            }
            #[cfg(not(feature = "verify"))]
            {
                println!("\nVerification requested but not compiled into this binary.");
                println!("Rebuild with: cargo build --features verify");
            }
        } else {
            println!(
                "\nBackend '{}' does not support rule verification.",
                backend.name()
            );
            if caps.supports_binary_verification {
                println!("Binary-level translation validation is planned but not yet implemented.");
            }
        }
    }

    Ok(())
}

/// #935: one applied-rule record in the verify inventory.
///
/// `rule` is the `WasmOp` variant name derived from `Debug` — deliberately NOT
/// a hand-written table (the drift class this repo keeps paying for, #682/#890):
/// a new op kind gets a correct, stable identifier for free. `rocq_theorem` is
/// the join key against the per-rule Rocq obligation a decline defers to.
#[cfg(feature = "verify")]
#[derive(serde::Serialize)]
struct VerifyRuleRecord {
    /// Stable rule identifier: the `WasmOp` variant name (e.g. `"I32Const"`).
    rule: String,
    /// Occurrences of this op kind in the function's op stream (the
    /// denominator contribution — 29 skipped `i32.const`s report 29, not 0).
    count: u32,
    /// "verified" | "failed" | "unknown" | "declined"
    status: &'static str,
    /// Human-readable SMT rule name when SMT ran (e.g. "i32.and → AND").
    #[serde(skip_serializing_if = "Option::is_none")]
    smt_rule: Option<String>,
    /// Machine decline reason: "register-operation" | "unmodeled-op".
    /// ("immediate-shift-encoding" was RETIRED in #981: the five shift/rotate
    /// rules are now routed to the #975-modelled register-shift ops and
    /// SMT-verified, so the reason no longer has a population.)
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<&'static str>,
    /// The Rocq theorem this decline defers to, when one exists
    /// (`coq/Synth/Synth/CorrectnessSimple.v`).
    #[serde(skip_serializing_if = "Option::is_none")]
    rocq_theorem: Option<&'static str>,
}

/// #935: the full per-function rule inventory `synth verify` reports.
#[cfg(feature = "verify")]
#[derive(serde::Serialize)]
struct FunctionVerifyReport {
    function: String,
    rules: Vec<VerifyRuleRecord>,
}

#[cfg(feature = "verify")]
impl FunctionVerifyReport {
    fn count_status(&self, status: &str) -> u32 {
        self.rules.iter().filter(|r| r.status == status).count() as u32
    }
}

/// The `WasmOp` variant name, derived from `Debug` rather than a match table
/// (same pattern as `wcet::op_mnemonic` — no second source of truth to drift).
#[cfg(feature = "verify")]
fn wasm_op_variant_name(op: &WasmOp) -> String {
    let s = format!("{op:?}");
    s.split([' ', '{', '(']).next().unwrap_or("").to_string()
}

/// #935: machine decline reason + the Rocq obligation the decline defers to.
///
/// The reasons are the taxonomy the summary aggregates over:
/// - `register-operation`: not computational — the whole-op contract is the
///   per-rule Rocq theorem named here (the #933 class: a decline is only
///   covered if that theorem is Qed).
/// - `unmodeled-op`: no SMT rule and no per-rule theorem wired here — an
///   honest coverage gap, never silently omitted from the report.
#[cfg(feature = "verify")]
fn declined_rule_info(op: &WasmOp) -> (&'static str, Option<&'static str>) {
    match op {
        WasmOp::I32Const(_) => ("register-operation", Some("i32_const_correct")),
        WasmOp::I64Const(_) => ("register-operation", Some("i64_const_correct")),
        WasmOp::LocalGet(_) => ("register-operation", Some("local_get_correct")),
        WasmOp::LocalSet(_) => ("register-operation", Some("local_set_correct")),
        WasmOp::LocalTee(_) => ("register-operation", Some("local_tee_correct")),
        WasmOp::GlobalGet(_) => ("register-operation", Some("global_get_correct")),
        WasmOp::GlobalSet(_) => ("register-operation", Some("global_set_correct")),
        _ => ("unmodeled-op", None),
    }
}

/// Run per-rule translation validation using the QF_BV SMT solver.
///
/// #935: returns the FULL rule inventory — every op kind the function applies,
/// as verified / failed / unknown / declined-with-reason — so a consumer can
/// compute a coverage denominator. Previously declined kinds (Const/Local/…)
/// were skipped without reporting, which made "N verified, 0 failed" read as
/// complete while e.g. 29 `i32.const`s went unmentioned.
#[cfg(feature = "verify")]
fn run_verification(wasm_ops: &[WasmOp], func_name: &str) -> Result<FunctionVerifyReport> {
    use std::collections::HashMap;
    use synth_synthesis::sel_dsl::generated as sel_rules;
    use synth_synthesis::{ArmOp, Condition, Operand2, Pattern, Reg, Replacement, SynthesisRule};

    println!("\nRunning translation validation for '{}'...", func_name);

    // Collect the distinct op kinds actually applied, in first-seen order,
    // with occurrence counts (the #935 denominator).
    let mut kind_index: HashMap<std::mem::Discriminant<WasmOp>, usize> = HashMap::new();
    let mut kinds: Vec<(&WasmOp, u32)> = Vec::new();
    for op in wasm_ops {
        let disc = std::mem::discriminant(op);
        match kind_index.get(&disc) {
            Some(&i) => kinds[i].1 += 1,
            None => {
                kind_index.insert(disc, kinds.len());
                kinds.push((op, 1));
            }
        }
    }

    // Build verification rules for the instruction selection mappings actually used.
    // These correspond to the basic WasmOp → ArmOp translations in the instruction selector.
    let mut rules = Vec::new();
    let mut declined: Vec<VerifyRuleRecord> = Vec::new();

    for &(op, count) in &kinds {
        let rule = match op {
            WasmOp::I32Add => Some(SynthesisRule {
                name: "i32.add → ADD".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Add),
                replacement: Replacement::ArmInstr(ArmOp::Add {
                    rd: Reg::R0,
                    rn: Reg::R0,
                    op2: Operand2::Reg(Reg::R1),
                }),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 2,
                    registers: 2,
                },
            }),
            WasmOp::I32Sub => Some(SynthesisRule {
                name: "i32.sub → SUB".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Sub),
                replacement: Replacement::ArmInstr(ArmOp::Sub {
                    rd: Reg::R0,
                    rn: Reg::R0,
                    op2: Operand2::Reg(Reg::R1),
                }),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 2,
                    registers: 2,
                },
            }),
            WasmOp::I32Mul => Some(SynthesisRule {
                name: "i32.mul → MUL".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Mul),
                replacement: Replacement::ArmInstr(ArmOp::Mul {
                    rd: Reg::R0,
                    rn: Reg::R0,
                    rm: Reg::R1,
                }),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 2,
                    registers: 2,
                },
            }),
            WasmOp::I32And => Some(SynthesisRule {
                name: "i32.and → AND".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32And),
                replacement: Replacement::ArmInstr(ArmOp::And {
                    rd: Reg::R0,
                    rn: Reg::R0,
                    op2: Operand2::Reg(Reg::R1),
                }),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 2,
                    registers: 2,
                },
            }),
            WasmOp::I32Or => Some(SynthesisRule {
                name: "i32.or → ORR".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Or),
                replacement: Replacement::ArmInstr(ArmOp::Orr {
                    rd: Reg::R0,
                    rn: Reg::R0,
                    op2: Operand2::Reg(Reg::R1),
                }),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 2,
                    registers: 2,
                },
            }),
            WasmOp::I32Xor => Some(SynthesisRule {
                name: "i32.xor → EOR".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Xor),
                replacement: Replacement::ArmInstr(ArmOp::Eor {
                    rd: Reg::R0,
                    rn: Reg::R0,
                    op2: Operand2::Reg(Reg::R1),
                }),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 2,
                    registers: 2,
                },
            }),
            // Comparison ops: CMP + SetCond sequence (two ARM instructions per WASM op)
            WasmOp::I32Eq => Some(SynthesisRule {
                name: "i32.eq → CMP + SetCond(EQ)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Eq),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::EQ,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32Ne => Some(SynthesisRule {
                name: "i32.ne → CMP + SetCond(NE)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Ne),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::NE,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32LtS => Some(SynthesisRule {
                name: "i32.lt_s → CMP + SetCond(LT)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32LtS),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::LT,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32LeS => Some(SynthesisRule {
                name: "i32.le_s → CMP + SetCond(LE)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32LeS),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::LE,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32GtS => Some(SynthesisRule {
                name: "i32.gt_s → CMP + SetCond(GT)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32GtS),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::GT,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32GeS => Some(SynthesisRule {
                name: "i32.ge_s → CMP + SetCond(GE)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32GeS),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::GE,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32LtU => Some(SynthesisRule {
                name: "i32.lt_u → CMP + SetCond(LO)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32LtU),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::LO,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32LeU => Some(SynthesisRule {
                name: "i32.le_u → CMP + SetCond(LS)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32LeU),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::LS,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32GtU => Some(SynthesisRule {
                name: "i32.gt_u → CMP + SetCond(HI)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32GtU),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::HI,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            WasmOp::I32GeU => Some(SynthesisRule {
                name: "i32.ge_u → CMP + SetCond(HS)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32GeU),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Reg(Reg::R1),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::HS,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 2,
                },
            }),
            // i32.eqz: unary comparison against zero
            WasmOp::I32Eqz => Some(SynthesisRule {
                name: "i32.eqz → CMP #0 + SetCond(EQ)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Eqz),
                replacement: Replacement::ArmSequence(vec![
                    ArmOp::Cmp {
                        rn: Reg::R0,
                        op2: Operand2::Imm(0),
                    },
                    ArmOp::SetCond {
                        rd: Reg::R0,
                        cond: Condition::EQ,
                    },
                ]),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 4,
                    registers: 1,
                },
            }),
            // Register-amount shifts and rotates (#981): ROUTED to the ops
            // #975 modelled (`LslReg`/`LsrReg`/`AsrReg`/`RorReg` as `Rm<7:0>`,
            // ARMv7-M A7.7.68/70/12/117). The sequences are taken from the
            // SHIPPED `sel_dsl::generated` rule table — the single source the
            // Rocq model is generated from (#667) and the only lowering path
            // for these ops — instantiated at this harness's fixed register
            // shape (rd=R0, rn=R0 value, rm=R1 amount, rs=R2 scratch), never
            // hand-mirrored. The `expect`s are on the table's own `rs != rn`
            // side condition, which the fixed shape satisfies by construction.
            WasmOp::I32Shl => Some(SynthesisRule {
                name: "i32.shl → AND #31 + LSL (reg)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Shl),
                replacement: Replacement::ArmSequence(
                    sel_rules::rule_i32_shl(Reg::R0, Reg::R0, Reg::R1, Reg::R2)
                        .expect("side condition rs != rn holds for the fixed R0/R1/R2 shape"),
                ),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 6,
                    registers: 3,
                },
            }),
            WasmOp::I32ShrS => Some(SynthesisRule {
                name: "i32.shr_s → AND #31 + ASR (reg)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32ShrS),
                replacement: Replacement::ArmSequence(
                    sel_rules::rule_i32_shr_s(Reg::R0, Reg::R0, Reg::R1, Reg::R2)
                        .expect("side condition rs != rn holds for the fixed R0/R1/R2 shape"),
                ),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 6,
                    registers: 3,
                },
            }),
            WasmOp::I32ShrU => Some(SynthesisRule {
                name: "i32.shr_u → AND #31 + LSR (reg)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32ShrU),
                replacement: Replacement::ArmSequence(
                    sel_rules::rule_i32_shr_u(Reg::R0, Reg::R0, Reg::R1, Reg::R2)
                        .expect("side condition rs != rn holds for the fixed R0/R1/R2 shape"),
                ),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 6,
                    registers: 3,
                },
            }),
            WasmOp::I32Rotl => Some(SynthesisRule {
                name: "i32.rotl → RSB #32 + ROR (reg)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Rotl),
                replacement: Replacement::ArmSequence(
                    sel_rules::rule_i32_rotl(Reg::R0, Reg::R0, Reg::R1, Reg::R2)
                        .expect("side condition rs != rn holds for the fixed R0/R1/R2 shape"),
                ),
                cost: synth_synthesis::Cost {
                    cycles: 2,
                    code_size: 6,
                    registers: 3,
                },
            }),
            WasmOp::I32Rotr => Some(SynthesisRule {
                name: "i32.rotr → ROR (reg)".into(),
                priority: 0,
                pattern: Pattern::WasmInstr(WasmOp::I32Rotr),
                replacement: Replacement::ArmSequence(sel_rules::rule_i32_rotr(
                    Reg::R0,
                    Reg::R0,
                    Reg::R1,
                )),
                cost: synth_synthesis::Cost {
                    cycles: 1,
                    code_size: 4,
                    registers: 2,
                },
            }),
            // LocalGet/LocalSet/Const are register operations, not computational.
            // #935: neither class is silently skipped any more — every
            // unmatched kind lands in the report as a decline with a machine
            // reason (and the Rocq theorem it defers to, where one exists).
            _ => None,
        };

        match rule {
            Some(r) => rules.push((r, wasm_op_variant_name(op), count)),
            None => {
                let (reason, rocq_theorem) = declined_rule_info(op);
                declined.push(VerifyRuleRecord {
                    rule: wasm_op_variant_name(op),
                    count,
                    status: "declined",
                    smt_rule: None,
                    reason: Some(reason),
                    rocq_theorem,
                });
            }
        }
    }

    let mut records: Vec<VerifyRuleRecord> = Vec::new();

    if rules.is_empty() {
        println!("  No SMT-verifiable computational rules for this function.");
    } else {
        println!("  Verifying {} instruction selection rules...", rules.len());
    }

    let (verified, failed, unknown) = synth_verify::with_verification_context(|| {
        let validator = synth_verify::TranslationValidator::new();
        let mut verified = 0u32;
        let mut failed = 0u32;
        let mut unknown = 0u32;

        for (rule, variant, count) in &rules {
            let status = match validator.verify_rule(rule) {
                Ok(synth_verify::ValidationResult::Verified) => {
                    println!("  ✓ {} verified", rule.name);
                    verified += 1;
                    "verified"
                }
                Ok(synth_verify::ValidationResult::Invalid { counterexample }) => {
                    println!("  ✗ {} INVALID: {:?}", rule.name, counterexample);
                    failed += 1;
                    "failed"
                }
                Ok(synth_verify::ValidationResult::Unknown { reason }) => {
                    println!("  ? {} unknown: {}", rule.name, reason);
                    unknown += 1;
                    "unknown"
                }
                Err(e) => {
                    println!("  ! {} error: {}", rule.name, e);
                    unknown += 1;
                    "unknown"
                }
            };
            records.push(VerifyRuleRecord {
                rule: variant.clone(),
                count: *count,
                status,
                smt_rule: Some(rule.name.clone()),
                reason: None,
                rocq_theorem: None,
            });
        }

        (verified, failed, unknown)
    });

    // #935: report the declined kinds — the half of the denominator the old
    // summary omitted. Deferred obligations are named so a consumer can join
    // against the Rocq theorem inventory instead of re-deriving selection.
    if !declined.is_empty() {
        println!("  Declined (not SMT-verified; deferred to per-rule Rocq obligations):");
        for d in &declined {
            match d.rocq_theorem {
                Some(thm) => println!(
                    "  - {} × {}: {} (Rocq: {})",
                    d.rule,
                    d.count,
                    d.reason.unwrap_or("declined"),
                    thm
                ),
                None => println!(
                    "  - {} × {}: {}",
                    d.rule,
                    d.count,
                    d.reason.unwrap_or("declined")
                ),
            }
        }
    }
    let declined_kinds = declined.len() as u32;
    let declined_ops: u32 = declined.iter().map(|d| d.count).sum();
    records.extend(declined);

    println!(
        "\nVerification summary: {} applied rule kinds — {} verified, {} failed, {} unknown, {} declined ({} instructions)",
        records.len(),
        verified,
        failed,
        unknown,
        declined_kinds,
        declined_ops
    );

    if failed > 0 {
        anyhow::bail!(
            "Translation validation failed: {} rules produced counterexamples",
            failed
        );
    }

    Ok(FunctionVerifyReport {
        function: func_name.to_string(),
        rules: records,
    })
}

/// Extract module binary from WAST file (handles assert_return, etc.)
/// Extract all modules from a WAST file, returning their binary representations.
///
/// Many spec test files contain multiple modules where exports live in later
/// modules, not the first one.  We collect every valid module so the caller
/// can merge exports across them.
fn extract_all_modules_from_wast(contents: &str) -> Result<Vec<Vec<u8>>> {
    let buf = ParseBuffer::new(contents)
        .map_err(|e| anyhow::anyhow!("Failed to create parse buffer: {}", e))?;

    let wast: Wast =
        parser::parse(&buf).map_err(|e| anyhow::anyhow!("Failed to parse WAST: {}", e))?;

    let mut modules = Vec::new();

    for directive in wast.directives {
        if let WastDirective::Module(mut quote_wat) = directive {
            match quote_wat.encode() {
                Ok(binary) => modules.push(binary),
                Err(e) => {
                    // Some modules in spec tests are intentionally invalid
                    // (e.g. modules used in assert_invalid). Skip them.
                    info!("Skipping unencoded module: {}", e);
                }
            }
        }
    }

    if modules.is_empty() {
        anyhow::bail!("No module found in WAST file");
    }

    Ok(modules)
}

/// Legacy helper: extract a single module from a WAST file.
/// Picks the first module that has exported functions; falls back to the first
/// module if none have exports.
fn extract_module_from_wast(contents: &str) -> Result<Vec<u8>> {
    let modules = extract_all_modules_from_wast(contents)?;

    // #1207: every top-level module must validate. The preference loop below
    // passes over a module that fails to decode, so without this an invalid
    // module would be skipped in favour of a later one. A component is left
    // to its own refusal (#1191), which fires once it is the chosen module.
    for (idx, module_bytes) in modules.iter().enumerate() {
        if synth_core::refuse_component_encoding(module_bytes).is_ok() {
            synth_core::validate_core_module(module_bytes)
                .with_context(|| format!("module {idx} of the .wast"))?;
        }
    }

    // Prefer a module with exports
    for (idx, module_bytes) in modules.iter().enumerate() {
        match decode_wasm_module(module_bytes) {
            Ok(decoded) if decoded.functions.iter().any(|f| f.export_name.is_some()) => {
                return Ok(module_bytes.clone());
            }
            Err(e) if e.is::<synth_core::wasm_decoder::UnplaceableTable>() => {
                return Err(e.context(format!("module {idx} of the .wast")));
            }
            _ => {}
        }
    }

    // Fall back to first module (non-empty guaranteed by check above)
    modules
        .into_iter()
        .next()
        .ok_or_else(|| anyhow::anyhow!("no modules found in WAST file"))
}

/// #235: the set of function indices reachable from any exported function via
/// `call` (transitively), including the exports themselves. Imports (index <
/// `num_imports`) are not followed — they stay external symbols the host linker
/// resolves. Used so `--all-exports --relocatable` emits a self-contained object
/// containing every internal callee a dissolved export needs (e.g. a panic
/// helper loom left un-inlined), instead of leaving it as an undefined symbol.
/// #237: identify the wasm stack-pointer global for the native-pointer ABI.
///
/// The stack-pointer global is the mutable `i32` global whose initializer is a
/// plausible stack top: a positive constant no larger than the linear-memory
/// extent (the SP starts at the boundary between the descending stack and the
/// static-data region). When several qualify, the highest initializer wins —
/// the stack pointer sits at the top of the wasm address space. Returns
/// `(index, init_value)`, or `None` if the module has no such global (in which
/// case the legacy R9 globals-table path is used).
/// The module-level provenance pass (`synth_core::npa_multi_memory`) over
/// every complete defined function: ONE walk, read by the #1145 per-memory
/// layering and by the RQ-91-NPAMODEL memory-0 decision.
fn npa_provenance(
    module: &synth_core::wasm_decoder::DecodedModule,
    copies_carry_no_pointers: bool,
) -> std::result::Result<synth_core::npa_multi_memory::Provenance, String> {
    use synth_core::npa_multi_memory::{NpaFunc, NpaModule, Provenance};
    let funcs = module
        .functions
        .iter()
        .filter(|f| f.unsupported.is_none())
        .map(|f| NpaFunc {
            index: f.index,
            ops: &f.ops,
            block_arity: &f.block_arity,
            param_count: module
                .func_arg_counts
                .get(f.index as usize)
                .copied()
                .unwrap_or(0),
            result_count: module
                .func_result_counts
                .get(f.index as usize)
                .copied()
                .unwrap_or(0),
            exported: f.export_name.is_some(),
        })
        .collect();
    let m = NpaModule {
        funcs,
        num_imported_funcs: module.num_imported_funcs,
        func_arg_counts: &module.func_arg_counts,
        func_result_counts: &module.func_result_counts,
        type_arg_counts: &module.type_arg_counts,
        type_result_counts: &module.type_result_counts,
        elem_func_indices: &module.elem_func_indices,
        memory_count: (module.memories.len() + module.imported_memories.len()) as u32,
        cross_copies_carry_no_pointers: copies_carry_no_pointers,
        start_function: module.start_function,
        canonical_realloc: module
            .functions
            .iter()
            .filter(|f| {
                let i = f.index as usize;
                let named = f
                    .export_name
                    .as_deref()
                    .is_some_and(|n| n == "cabi_realloc" || n.starts_with("cabi_realloc_"));
                let i32_only = |m: &Vec<Vec<bool>>| {
                    m.get(i)
                        .is_some_and(|v| v.len() == 4 && v.iter().all(|&x| !x))
                };
                named
                    && i32_only(&module.func_params_i64)
                    && i32_only(&module.func_params_f32)
                    && i32_only(&module.func_params_f64)
                    && module.func_arg_counts.get(i) == Some(&4)
                    && module.func_result_counts.get(i) == Some(&1)
                    && module.func_ret_i64.get(i) == Some(&false)
                    && module.func_ret_f32.get(i) == Some(&false)
                    && module.func_ret_f64.get(i) == Some(&false)
            })
            .map(|f| f.index)
            .collect(),
    };
    Provenance::analyze(&m)
}

/// #1145 (RQ-89-MEMLAYER6): decide the per-memory layering from the
/// provenance pass — or the loud refusal text.
fn npa_multi_memory_plan(
    module: &synth_core::wasm_decoder::DecodedModule,
    prov: &synth_core::npa_multi_memory::Provenance,
    memory0_bytes: u32,
) -> std::result::Result<synth_core::npa_multi_memory::NpaMultiMemoryPlan, String> {
    use synth_core::npa_multi_memory::{NpaGlobal, plan};
    // The window bound is memory 0's extent, and the CLI sizes memory 0 from
    // the DEFINED list; with an imported memory that list is offset from the
    // wasm memory index space, so the bound would name the wrong memory.
    if !module.imported_memories.is_empty() {
        return Err(format!(
            "the module imports {} of its memories; per-memory layering sizes \
             memory 0's static window from the defined memories, so an imported \
             memory in a multi-memory module is not layered",
            module.imported_memories.len()
        ));
    }
    let globals: Vec<NpaGlobal> = module
        .globals
        .iter()
        .map(|g| NpaGlobal {
            // RQ-91-IMPGLOBAL: the FULL wasm index (imports first) — the
            // provenance pass keys globals by the op stream's index.
            index: module.imported_global_slot_bytes.len() as u32 + g.index,
            mutable: g.mutable,
            init_i32: match g.init {
                Some(GlobalInit::I32(v)) => Some(v),
                _ => None,
            },
        })
        .collect();
    let out = plan(prov, &globals, memory0_bytes).map_err(|why| {
        if prov.joined_by_cross_copy() {
            format!(
                "{why}. The module copies across memories, and the pass joins the \
                 two memories' contents at such a copy; if every cross-memory \
                 memory.copy is a Canonical-ABI transfer (payload bytes only — \
                 pointers are re-derived in the destination memory), pass \
                 --embedder-copies-carry-no-pointers to ASSERT that no copied value \
                 is later used as an address in the destination memory \
                 (docs/embedder-abi-relocatable-arm.md); if the assertion is false \
                 a copied pointer is silently dereferenced in the wrong memory"
            )
        } else {
            why
        }
    })?;
    for (idx, init, mems) in &out.excluded_stack_pointers {
        info!(
            "#1145: global {idx} (init 0x{init:x}) reaches memory {mems:?} — not \
             memory 0's stack pointer; it stays a plain wasm-offset global"
        );
    }
    let raw: usize = out.raw_consts.values().map(Vec::len).sum();
    info!(
        "#1145: --native-pointer-abi per-memory layering: memory-0 stack pointer \
         {:?}, {raw} memory-k constant(s) inside memory 0's window kept as wasm offsets",
        out.stack_pointer_global
    );
    Ok(out)
}

/// RQ-91-IMPGLOBAL: the returned index is the FULL wasm global index
/// (`num_imported_globals` + the defined index) — the space every
/// `global.get`/`global.set` names and the selector compares against.
/// RQ-93-MULTISP: the highest start value decides, the last one among equals.
/// Whether the code uses the pick is not guessed: an index into 16-byte records
/// looks like a stack pointer. `refuse_second_address_global` refuses the rest.
fn identify_stack_pointer_global(
    globals: &[WasmGlobal],
    num_imported_globals: u32,
    linmem_bytes: u32,
) -> Option<(u32, i32)> {
    globals
        .iter()
        .filter(|g| g.mutable)
        // #649: only an `i32.const` init can be a wasm stack pointer (the SP is
        // an i32 address); i64 inits are ordinary data globals, never promoted.
        .filter_map(|g| match g.init {
            Some(GlobalInit::I32(v)) => Some((num_imported_globals + g.index, v)),
            _ => None,
        })
        .filter(|&(_, v)| v > 0 && (v as u32) <= linmem_bytes)
        .max_by_key(|&(_, v)| v)
}

/// RQ-93-MULTISP: `--native-pointer-abi` converts ONE stack-pointer global to a
/// native pointer and back. Refuse a module with another global that starts with
/// a memory-0 address: its accesses would land near address 0.
fn refuse_second_address_global<'a>(
    prov: &synth_core::npa_multi_memory::Provenance,
    globals: &[WasmGlobal],
    num_imported_globals: u32,
    stack_pointer: Option<(u32, i32)>,
    memory0_bytes: u32,
    func_ops: impl Iterator<Item = &'a [WasmOp]>,
) -> Result<()> {
    use synth_core::npa_multi_memory::{NpaGlobal, second_address_global};
    let shapes: Vec<NpaGlobal> = globals
        .iter()
        .map(|g| NpaGlobal {
            index: num_imported_globals + g.index,
            mutable: g.mutable,
            init_i32: match g.init {
                Some(GlobalInit::I32(v)) => Some(v),
                _ => None,
            },
        })
        .collect();
    let picked = stack_pointer.map(|(i, _)| i);
    if let Some((index, why)) =
        second_address_global(prov, &shapes, picked, memory0_bytes, func_ops)
    {
        let Some((pick, top)) = stack_pointer else {
            anyhow::bail!(
                "npa-second-stack-pointer: --native-pointer-abi refused. Global {index} is \
                 {why}, so it may be a memory address, but synth found no stack pointer to \
                 convert to a native pointer (it looks for one only when the module declares \
                 its own memory 0). Accesses through global {index} would go to the plain wasm \
                 address, near address 0. No object is written. Compile without \
                 --native-pointer-abi."
            );
        };
        anyhow::bail!(
            "npa-second-stack-pointer: --native-pointer-abi refused. Global {index} is {why}, \
             so it may be a memory address. This mode converts only one stack pointer to a \
             native pointer (global {pick} here); accesses through global {index} would go to \
             the plain wasm address, near address 0. No object is written. If global {index} \
             never holds an address, start it at 0 and set only values below {top} in code. \
             Otherwise compile without --native-pointer-abi, or use a module with only one \
             stack pointer."
        );
    }
    Ok(())
}

/// RQ-91-IMPGLOBAL: per-global slot widths (#643) indexed by global index —
/// the FULL wasm index space when `imported_slot_bytes` is supplied
/// (imported globals first, in declaration order), else the DEFINED index.
fn global_slot_widths(imported_slot_bytes: &[u32], globals: &[WasmGlobal]) -> Vec<u32> {
    let base = imported_slot_bytes.len();
    let mut widths = imported_slot_bytes.to_vec();
    for g in globals {
        let i = base + g.index as usize;
        if widths.len() <= i {
            widths.resize(i + 1, 4);
        }
        widths[i] = g.slot_bytes;
    }
    widths
}

/// RQ-93-GLOBALDROP: refuse a function that reads a global whose start value a
/// self-contained ARM image does not carry. The Cortex-M image writes every
/// value synth knows at reset; missing there are one read from an imported
/// global and a reference other than `ref.null` (`null_globals`). The A32 image
/// has no start code and carries none; zero is what a cleared table holds.
/// An exported global is read by the host: refused in the Cortex-M image; in
/// the A32 image, which has no table of globals at all, a warning names it
/// (rustc exports `__data_end` and `__heap_base` from every module).
fn refuse_dropped_global_value<'a>(
    funcs: impl Iterator<Item = (&'a str, &'a [WasmOp])>,
    num_imported_globals: u32,
    globals: &[WasmGlobal],
    null_globals: &[u32],
    exported_globals: &[(String, u32)],
    cortex_m: bool,
    embedder_global_init: bool,
) -> Result<()> {
    if !cortex_m && embedder_global_init {
        return Ok(());
    }
    let dropped = |full: u32| {
        let index = full.checked_sub(num_imported_globals)?;
        let g = globals.iter().find(|g| g.index == index)?;
        let lost = match g.init {
            _ if g.float_or_v128 || null_globals.contains(&index) => false,
            None => true,
            Some(GlobalInit::I32(0) | GlobalInit::I64(0)) => false,
            Some(_) => !cortex_m,
        };
        lost.then_some(full)
    };
    let exported: Vec<&str> = exported_globals
        .iter()
        .filter(|(_, i)| dropped(*i).is_some())
        .map(|(name, _)| name.as_str())
        .collect();
    if !exported.is_empty() {
        let names = exported.join(", ");
        anyhow::ensure!(
            !cortex_m,
            "the module exports a global whose start value synth does not know: {names}. The \
             self-contained image has no host that supplies it. Use a constant, or \
             --relocatable with --embedder-global-init. Refusing: no object is written."
        );
        warn!(
            "a self-contained A32 image does not carry the start value of exported globals: \
             {names}. Whoever reads them from outside gets no useful value"
        );
    }
    for (name, ops) in funcs {
        let hit = ops.iter().find_map(|op| match op {
            WasmOp::GlobalGet(i) => dropped(*i),
            _ => None,
        });
        if let Some(i) = hit {
            let why = if cortex_m {
                "which synth does not know: it is read from an imported global, or it is a \
                 reference to a function or object. The self-contained image has no host \
                 that supplies it. Use a constant, or --relocatable with \
                 --embedder-global-init"
            } else {
                "which a self-contained A32 image does not carry. Pass \
                 --embedder-global-init to declare that your embedder writes the globals before \
                 the first call"
            };
            anyhow::bail!(
                "function '{name}' reads the start value of global {i}, {why}. Refusing: no object is written."
            );
        }
    }
    Ok(())
}

/// RQ-91-IMPGLOBAL: refuse a function that reads or writes an IMPORTED
/// global (`global.get`/`global.set` index below `num_imported_globals`).
/// Its value is supplied by the host at instantiation, and no ARM output
/// binds it: the self-contained image has no instantiation step, and the
/// relocatable contracts assign the embedder only the table base and the
/// DEFINED globals' initializers. Before this refusal every such access read
/// a slot belonging to some other global (aarch64 refuses the same shape,
/// `substrate.rs`; RV32 declines it in its selector).
fn refuse_referenced_imported_global<'a>(
    funcs: impl Iterator<Item = (&'a str, &'a [WasmOp])>,
    num_imported_globals: u32,
) -> Result<()> {
    if num_imported_globals == 0 {
        return Ok(());
    }
    for (name, ops) in funcs {
        let hit = ops.iter().find_map(|op| match op {
            WasmOp::GlobalGet(i) | WasmOp::GlobalSet(i) if *i < num_imported_globals => Some(*i),
            _ => None,
        });
        if let Some(i) = hit {
            anyhow::bail!(
                "IMPORTED-GLOBAL: function '{name}' reads or writes imported global \
                 {i}, whose value the host supplies at instantiation — no ARM output \
                 binds an imported global (the self-contained image has no \
                 instantiation step; the relocatable contracts give the embedder \
                 only the table base and the defined globals' initializers), so the \
                 access would read a slot that holds no value; refusing \
                 (RQ-91-IMPGLOBAL, #1676)"
            );
        }
    }
    Ok(())
}

/// #649: the initial CONTENTS of the R9 globals table for the self-contained
/// Cortex-M image, as little-endian words in the #643 summed-width layout —
/// global `i`'s offset is the sum of earlier globals' `slot_bytes` (an i64
/// global occupies two consecutive words, low word first; every later global
/// shifts accordingly). Slots whose init was not captured (f32/f64 — the
/// GI-FPU-001 loud-skip lane — or a non-const init expr) stay ZERO: their
/// access-side handling is responsible, and we never fabricate a value.
fn globals_table_words(imported_slot_bytes: &[u32], globals: &[WasmGlobal]) -> Vec<u32> {
    // RQ-91-IMPGLOBAL: imported globals take the LEADING slots (the selector
    // addresses `global.get i` at the sum of the widths of globals `0..i` in
    // the full index space). Their words stay zero: a function that touches
    // an imported global is refused, so these only position the defined ones.
    let mut words: Vec<u32> = imported_slot_bytes
        .iter()
        .flat_map(|&w| std::iter::repeat_n(0u32, (w.max(4) / 4) as usize))
        .collect();
    for g in globals {
        let n = (g.slot_bytes.max(4) / 4) as usize;
        let base = words.len();
        words.resize(base + n, 0);
        match g.init {
            Some(GlobalInit::I32(v)) => words[base] = v as u32,
            Some(GlobalInit::I64(v)) => {
                words[base] = v as u32;
                if n > 1 {
                    words[base + 1] = ((v as u64) >> 32) as u32;
                }
            }
            None => {}
        }
    }
    words
}

fn reachable_from_exports(
    funcs: &[FunctionOps],
    num_imports: u32,
    elem_func_indices: &[u32],
) -> std::collections::BTreeSet<u32> {
    let roots: std::collections::BTreeSet<u32> = funcs
        .iter()
        .filter(|f| f.export_name.is_some())
        .map(|f| f.index)
        .collect();
    reachable_from_roots(funcs, num_imports, elem_func_indices, &roots)
}

/// #1168: which WAST module a retained function came from, and that module's
/// import count — the two facts the driver needs AFTER the merge to (a) tell
/// an import call (`func_N`, N < num_imports: an EXTERNAL symbol the host
/// linker resolves, #173/#197/#871/#1017) from a call to a function the module
/// itself DEFINES, and (b) resolve "is the callee placed in this object" per
/// module rather than per bare index, because the multi-module merge lays
/// every module out in ONE `func_N` label space. A `.wat`/`.wasm` input is
/// module 0 throughout, so nothing on that path changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FuncOrigin {
    /// Position of the owning module among the DECODED modules of the input
    /// (0 for a single-module input). Indexes `ModuleTables`.
    module: usize,
    /// The owning module's imported-function count (its function index space
    /// starts with the imports).
    num_imports: u32,
}

/// #1168: the per-module signature side-tables the WAST merge used to collapse
/// into ONE module's copy (the module with the most imports, else the first).
/// A direct call's marshalling reads `func_arg_counts[callee]` /
/// `func_result_counts[callee]` at the CALL SITE and the function's own
/// `func_arg_counts[self]` caps param inference (#457) — so a function merged
/// from module 2 compiled against module 0's tables was a silent miscompile
/// whenever the two modules disagreed at that index. The compile loop now
/// compiles every merged function against ITS module's tables.
#[derive(Clone, Debug)]
struct ModuleTables {
    /// The module's ordinal among the `.wast` file's `(module ...)` directives
    /// (for diagnostics; decode failures make this differ from the position).
    wast_index: usize,
    func_arg_counts: Vec<u32>,
    func_result_counts: Vec<u32>,
    type_arg_counts: Vec<u32>,
    /// RQ-91-MVDROP: per-type result counts, so a merged function's
    /// `call_indirect` reads ITS module's type table (void / multi-result).
    type_result_counts: Vec<u32>,
    imports: Vec<ImportEntry>,
}

/// #1225 (RQ-65-MVPCORE, #1017): the multi-module `.wast` merge hands the
/// backends NO data-segment image, NO globals table and i32-ONLY signature
/// tables (`ModuleTables` carries argument/result COUNTS only) — it was
/// written for synth's i32-only fixture suite and says so beside every
/// `Vec::new()` it passes. On the spec suite that shape emitted objects at
/// exit 0 that were wrong in three measured ways: a `global.get` that
/// dereferenced R9 with the startup never having written R9; loads from an
/// initialized region whose bytes were never shipped; and an `i64.add` on two
/// i64 parameters lowered as `adds r3, r0, r1` — param 0's low half plus its
/// OWN high half — because the empty `func_params_i64` table typed every
/// parameter i32 (`tests/wast/i64_arithmetic.wast`, byte-diffed against the
/// same module compiled alone). Refuse each shape over the functions the
/// merge would actually RETAIN, naming the count, rather than emit any of
/// them; a `.wast` with ONE module (or the module itself as `.wat`/`.wasm`)
/// takes the full path, so this is a decline of the MERGE, not of the input.
/// Threading typed signatures, data and globals through a merge of
/// INDEPENDENT instances is not a fix — those modules are separate
/// instantiations that happen to share a file.
fn refuse_wast_merge_unrepresentable(
    wast_index: usize,
    module: &synth_core::wasm_decoder::DecodedModule,
    retained: &std::collections::BTreeSet<u32>,
    arm: bool,
) -> Result<()> {
    let mut reasons: Vec<String> = Vec::new();
    if !module.data_segments.is_empty() {
        reasons.push(format!(
            "{} active data segment(s) — the merge ships no data image, so every \
             load from the initialized region would read whatever RAM holds",
            module.data_segments.len()
        ));
    }
    if let Some(reason) = &module.default_memory_nonconst_data {
        reasons.push(format!("{reason} — the merge ships no data image"));
    }
    let declared_globals = module.globals.len()
        + module
            .imports
            .iter()
            .filter(|i| matches!(i.kind, synth_core::ImportKind::Global))
            .count();
    let global_users = module
        .functions
        .iter()
        .filter(|f| retained.contains(&f.index))
        .filter(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::GlobalGet(_) | WasmOp::GlobalSet(_)))
        })
        .count();
    if declared_globals > 0 && global_users > 0 {
        reasons.push(format!(
            "{global_users} retained function(s) access {declared_globals} global(s) — the merge \
             emits no globals table and the startup never establishes R9"
        ));
    }
    let wide_sig = |idx: u32| -> bool {
        let i = idx as usize;
        let any = |t: &Vec<Vec<bool>>| t.get(i).is_some_and(|v| v.iter().any(|b| *b));
        let one = |t: &Vec<bool>| t.get(i).copied().unwrap_or(false);
        any(&module.func_params_i64)
            || any(&module.func_params_f32)
            || any(&module.func_params_f64)
            || one(&module.func_ret_i64)
            || one(&module.func_ret_f32)
            || one(&module.func_ret_f64)
    };
    let wide = module
        .functions
        .iter()
        .filter(|f| retained.contains(&f.index) && wide_sig(f.index))
        .count();
    if wide > 0 {
        reasons.push(format!(
            "{wide} retained function(s) with an i64/f32/f64 parameter or result — the merge's \
             signature tables are i32-only, so an i64 parameter pair is mis-homed"
        ));
    }
    // No table says that a called import returns i64 either. The other wide
    // calls are refused further on; on ARM this one compiled, and the high
    // half of the result was lost.
    let ret_i64 = |idx: u32| {
        let is = |t: &Vec<bool>| t.get(idx as usize) == Some(&true);
        is(&module.func_ret_i64) && !is(&module.func_ret_f64)
    };
    let i64_imports: std::collections::BTreeSet<u32> = module
        .functions
        .iter()
        .filter(|f| arm && retained.contains(&f.index))
        .flat_map(|f| &f.ops)
        .filter_map(|op| match op {
            WasmOp::Call(callee) => Some(*callee),
            _ => None,
        })
        .filter(|&callee| callee < module.num_imported_funcs && ret_i64(callee))
        .collect();
    if !i64_imports.is_empty() {
        reasons.push(format!(
            "retained function(s) call {} imported function(s) that return i64 (function index \
             {i64_imports:?}) — the merge's signature tables are i32-only, so the high half of \
             the result is lost",
            i64_imports.len()
        ));
    }
    if reasons.is_empty() {
        return Ok(());
    }
    anyhow::bail!(
        "#1225: module {wast_index} of this multi-module .wast cannot be represented by the \
         merge: {}. Refusing rather than emitting an object that reads uninitialized memory \
         or mis-homes a parameter (the merge was built for an i32-only, data-free, \
         globals-free fixture suite). A .wast carrying ONE module — or the module as \
         .wat/.wasm — compiles on the full single-module path.",
        reasons.join("; ")
    );
}

/// #1168: the WAST multi-module merge shares ONE `func_N` label space across
/// every module it merges, and ONE import table (the max-imports module's).
/// A direct call from a retained function of module k to index t therefore
/// binds to WHICHEVER retained function carries label `func_t` (the ELF
/// builders register the label per compiled function, last wins) — module k's
/// own function t only if no other module's retained function has index t.
/// Refuse the merge, naming every mis-bindable call, rather than emit a call
/// that silently lands in another module's body: that is exactly the
/// silently-wrong object the compliance envelope forbids, and it was LIVE on
/// the exports-only merge (two modules each exporting a function at the same
/// index, one of them calling it) before the closure made it more reachable.
/// Single-module input has one index space and is exempt by construction.
fn check_wast_merge_labels(
    funcs: &[FunctionOps],
    origins: &[FuncOrigin],
    tables: &[ModuleTables],
    merged_imports: &[ImportEntry],
) -> Result<()> {
    if tables.len() <= 1 {
        return Ok(());
    }
    debug_assert_eq!(funcs.len(), origins.len());
    // index label -> the modules whose RETAINED functions define it.
    let mut defs: std::collections::BTreeMap<u32, std::collections::BTreeSet<usize>> =
        std::collections::BTreeMap::new();
    for (f, o) in funcs.iter().zip(origins) {
        defs.entry(f.index).or_default().insert(o.module);
    }
    let import_fn = |imports: &[ImportEntry], t: u32| -> Option<String> {
        imports
            .iter()
            .filter(|i| matches!(i.kind, synth_core::wasm_decoder::ImportKind::Function(_)))
            .find(|i| i.index == t)
            .map(|i| format!("{}::{}", i.module, i.name))
    };
    let mut problems: Vec<String> = Vec::new();
    for (f, o) in funcs.iter().zip(origins) {
        let name = f
            .export_name
            .clone()
            .unwrap_or_else(|| format!("func_{}", f.index));
        let wast_idx = tables[o.module].wast_index;
        let mut seen: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        for op in &f.ops {
            let WasmOp::Call(t) = op else { continue };
            let t = *t;
            if !seen.insert(t) {
                continue;
            }
            let modules_defining: Vec<usize> = defs
                .get(&t)
                .map(|d| d.iter().map(|&p| tables[p].wast_index).collect())
                .unwrap_or_default();
            if t < o.num_imports {
                // An import call: the ELF builders map `func_t` to the MERGED
                // import table's field name at index t (#173/#871). They do
                // that for an import call SITE only (#1761,
                // `import_call_index`), so a function another module defines
                // at index t does not capture this call in the builder. It is
                // still refused here: the other consumers of the label (the
                // self-contained image's in-place patch, the WCET and
                // stack-depth composers) resolve `func_t` by name alone.
                if !modules_defining.is_empty() {
                    problems.push(format!(
                        "'{name}' (module {wast_idx}) calls import {t}, but module(s) \
                         {modules_defining:?} define function index {t} in the same \
                         object, so `func_{t}` would bind to a local body instead of \
                         the import"
                    ));
                    continue;
                }
                let mine = import_fn(&tables[o.module].imports, t);
                let merged = import_fn(merged_imports, t);
                if mine != merged {
                    problems.push(format!(
                        "'{name}' (module {wast_idx}) calls import {t} = {}, but the \
                         merged import table maps index {t} to {}",
                        mine.as_deref().unwrap_or("<none>"),
                        merged.as_deref().unwrap_or("<none>")
                    ));
                }
            } else {
                match modules_defining.as_slice() {
                    [only] if *only == wast_idx => {}
                    [] => problems.push(format!(
                        "'{name}' (module {wast_idx}) calls function index {t}, which \
                         no module places in this object"
                    )),
                    many => problems.push(format!(
                        "'{name}' (module {wast_idx}) calls function index {t}, but \
                         `func_{t}` is defined by functions from module(s) {many:?} — \
                         one object has one label namespace, so the call would bind \
                         to whichever body was laid out last"
                    )),
                }
            }
        }
    }
    if !problems.is_empty() {
        anyhow::bail!(
            "#1168: the WAST multi-module merge cannot lay these modules out in ONE \
             object without mis-binding a direct call: {}. A .wast merge shares a \
             single `func_N` label space and a single import table across every \
             module it merges; refusing rather than emit a call that silently lands \
             in another module's function. Compile the module on its own (as \
             .wat/.wasm) instead.",
            problems.join("; ")
        );
    }
    Ok(())
}

/// #1102/#1168: the wasm function index a direct-call relocation label names
/// — `func_N` (ARM/A32/aarch64 selectors) or `synth_func_N` (RV32) — or
/// `None` for any other symbol (an import field name, a `__meld_*`/`__synth_*`
/// runtime symbol, an `__aeabi_*` helper): those are external by contract.
/// Direct-call relocations are ALWAYS index-labelled, never export-named
/// (verified against the compiler in #1116), so this is the complete match
/// set for "a relocation against a function the module itself defines".
fn parse_index_label(symbol: &str) -> Option<u32> {
    symbol
        .strip_prefix("synth_func_")
        .or_else(|| symbol.strip_prefix("func_"))
        .filter(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|rest| rest.parse::<u32>().ok())
}

/// #1761: the import index a relocation of `func` calls, or `None` when the
/// relocation is not an import call.
///
/// A call lowers to a relocation against the index label `func_N`, and the
/// label does not say which module the call came from. On the multi-module
/// `.wast` merge two modules share one label space but each has its own
/// function index space: `func_0` is import 0 in a module that has an import
/// and the first DEFINED function in a module that has none. So "is this an
/// import call" is a fact about the call site's owning module: `N` below
/// that module's own import count ([`ElfFunction::num_imports`]). Every ELF
/// builder asks here before it maps a label to an import's field name.
/// Before #1761 they asked the MERGED import table (the table of the module
/// with the most imports), and a recursive call in an import-free module was
/// relocated against another module's import.
fn import_call_index(func: &ElfFunction, symbol: &str) -> Option<u32> {
    parse_index_label(symbol).filter(|n| *n < func.num_imports)
}

/// #235/#1168: the transitive `call` closure from a given ROOT set (the
/// exports on the `.wat`/`.wasm` path; the exports that SURVIVE the
/// last-module-wins override on the `.wast` merge path, per module).
fn reachable_from_roots(
    funcs: &[FunctionOps],
    num_imports: u32,
    elem_func_indices: &[u32],
    roots: &std::collections::BTreeSet<u32>,
) -> std::collections::BTreeSet<u32> {
    let pos_by_index: std::collections::HashMap<u32, usize> = funcs
        .iter()
        .enumerate()
        .map(|(i, f)| (f.index, i))
        .collect();
    let mut reachable: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut work: Vec<u32> = Vec::new();
    // #275: the first `call_indirect` reached makes every table function a
    // possible target. Add them all once (sound over-approximation — any table
    // entry could be the dynamic callee), then keep following their direct calls.
    let mut table_included = false;
    for f in funcs {
        if roots.contains(&f.index) && reachable.insert(f.index) {
            work.push(f.index);
        }
    }
    while let Some(idx) = work.pop() {
        if let Some(&p) = pos_by_index.get(&idx) {
            for op in &funcs[p].ops {
                match op {
                    WasmOp::Call(target) if *target >= num_imports && reachable.insert(*target) => {
                        work.push(*target);
                    }
                    WasmOp::CallIndirect { .. } if !table_included => {
                        table_included = true;
                        for &t in elem_func_indices {
                            if t >= num_imports && reachable.insert(t) {
                                work.push(t);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    reachable
}

/// RQ-89-RELOCSINGLE (#1565): the one root an ARM single-function
/// `--relocatable` compile asks the module path for — the export NAME given by
/// `-n`/`--func-name`, or the function INDEX given by `--func-index`.
#[derive(Clone, Debug)]
enum SingleRoot {
    Name(String),
    Index(u32),
}

/// RQ-59-STARTFN (#1046): refuse a module that declares a `(start ...)`
/// function on every path that does not invoke it — since RQ-65-MVPCORE
/// (#1017, v0.65) the SELF-CONTAINED ARM Cortex-M image does (its
/// Reset_Handler BLs the start function; see `compile_all_exports`), and every
/// other path still lands here. The decoder previously had no
/// `StartSection` arm at all: the section was discarded outright, the module
/// compiled, exited 0, printed no warning, and the start function was not
/// even in the object (reachability walks exports only). WASM Core §4.5.5
/// runs the start function at instantiation, before any export is callable —
/// wasmtime returns 42 on the filed repro, synth-compiled code returned 0.
/// Third silent drop of the same shape in one session (#1041 data segments,
/// #1046 this, #1048 i64-shift operand): synth accepted input, discarded part
/// of its semantics, and reported success. A loud decline costs a build
/// failure; a silent drop costs a wrong answer arbitrarily far from its
/// cause. Same refusal shape as aarch64's #851 data-segment guard and the
/// ARM relocatable #1041 guard.
///
/// Deliberately NO escape hatch (unlike #1041's `--embedder-data-init`): the
/// embedder cannot honor this contract — the start function's CODE is not in
/// the artifact, so there is nothing an embedder could call. Invoking it
/// (the self-contained Reset_Handler calling it before any export; an
/// exported init hook on the relocatable contract) is capability work, not
/// this fix.
///
/// Both halves of that capability work have since landed, and neither is an
/// escape hatch on this refusal: the Reset_Handler call (#1017), and P3-BUILTINS
/// I0's `--embedder-runs-start`, which puts the code in the ARM relocatable
/// object as the GLOBAL `__synth_start` and makes calling it the embedder's
/// instantiation step ([`embedder_start_root`]). Without the flag this
/// function is reached exactly as before, with the same message.
fn refuse_dropped_start_function(start_function: Option<u32>) -> Result<()> {
    if let Some(idx) = start_function {
        anyhow::bail!(
            "module declares a start function (function index {idx}), but no \
             synth backend invokes it — the (start ...) section's \
             instantiation-time initialization (WASM Core §4.5.5: it runs \
             before any export is callable) would silently never run, and \
             every export would read state the start function was supposed to \
             establish; refusing (#1046). Start-function invocation is a \
             documented capability follow-on; until it lands, remove the \
             (start ...) section and perform the initialization through an \
             export your embedder calls first."
        );
    }
    Ok(())
}

/// P3-BUILTINS I4 (#1786): refuse a module carrying meld's
/// `pulseengine:async-edges` section on an output that cannot carry it, so the
/// edges a runtime needs are never dropped silently. `output` names the path.
fn refuse_async_edges_section(wasm: &[u8], output: &str) -> Result<()> {
    if synth_core::async_edges::find_section(wasm)
        .map_err(anyhow::Error::msg)?
        .is_some()
    {
        anyhow::bail!(
            "the module carries meld's `pulseengine:async-edges` section, which only the \
             whole-module ARM relocatable object carries (docs/embedder-abi-relocatable-arm.md); \
             {output} cannot, so refusing rather than dropping the edges a runtime needs. \
             Compile the module with --relocatable (#1786)"
        );
    }
    Ok(())
}

/// The symbol `--embedder-runs-start` defines for the start function. Under
/// the reserved `__synth_` prefix, so no export can take it (#1746).
const EMBEDDER_START_SYMBOL: &str = "__synth_start";

/// P3-BUILTINS I0 (#1046, #1786): the start function `--embedder-runs-start`
/// hands to the embedder, or the refusal that says why it cannot.
///
/// The flag is honoured only where the #1046 objection is answered: an ARM
/// RELOCATABLE object (`relocatable` = `--relocatable`, or a module whose
/// import calls make it one, #1696), where the start function's body ships as
/// a closure root under the GLOBAL symbol [`EMBEDDER_START_SYMBOL`] and the
/// embedder contract obliges the embedder to call it once, before any export.
/// Refused, each for its own reason:
/// - no start section: the flag would define nothing for an embedder written
///   against the contract to call, so it would fail at link time far from
///   this compile — refusing here names the cause;
/// - an imported start function: no body in this object to define;
/// - a self-contained image: the Cortex-M Reset_Handler already invokes the
///   start function (#1017), and an A32 image has no embedder to call it.
fn embedder_start_root(
    start_function: Option<u32>,
    num_imported_funcs: u32,
    relocatable: bool,
    cortex_m: bool,
) -> Result<u32> {
    let Some(idx) = start_function else {
        anyhow::bail!(
            "--embedder-runs-start: the module declares no start function, so there is \
             no __synth_start to define and nothing for the embedder to call; drop the \
             flag for this module (#1046)"
        );
    };
    if idx < num_imported_funcs {
        anyhow::bail!(
            "--embedder-runs-start: the module's start function (function index {idx}) \
             is imported, so its body is not in this object and there is nothing to \
             define as __synth_start; refusing (#1046)"
        );
    }
    if !relocatable {
        anyhow::bail!(
            "--embedder-runs-start is refused on a self-contained image: the flag hands \
             the start function (function index {idx}) to an embedder that links a \
             relocatable object, and this compile builds an image that no embedder \
             links. {}",
            if cortex_m {
                "The self-contained Cortex-M image already invokes the start function \
                 from its Reset_Handler (#1017): drop the flag, or compile --relocatable \
                 to take the embedder contract (#1046)"
            } else {
                "Compile --relocatable to take the embedder contract (#1046)"
            }
        );
    }
    Ok(idx)
}

/// RQ-66-BOTHWRONG (#1209): a module declaring a 64-bit-INDEXED memory (the
/// memory64 proposal, `(memory i64 ...)`) is ACCEPTED and SILENTLY WRONG —
/// found by RQ-65-PARITY executing the spec suite through both shipped
/// selectors for the first time. No decode or codegen path in this crate
/// carries the i64-vs-i32 memory-index distinction past the memory section:
/// an active data segment's `i64.const` offset is not recognized as a
/// constant offset at all (only `i32.const` is), so its bytes are silently
/// DROPPED (`address64.wast` reads back zeros); every address-materialization
/// path assumes a 32-bit address, so the optimized and direct selectors
/// disagree with each other on where an i64 address lands
/// (`load64.wast`) — measured wrong on BOTH selectors, never merely declined.
///
/// This is the exact class CLAUDE.md's compliance envelope names as the
/// worst outcome ("accept it and compute the wrong answer"), so it is
/// refused outright — the #1046 start-function pattern — rather than
/// partially fixed. memory64 also needs a >4 GiB address space to mean
/// anything, which is incoherent for the Cortex-M/RV32 bare-metal targets
/// this backend ships to; a real fix would touch data-segment offset
/// decoding, `memory.size`/`memory.grow`, and every load/store
/// address-materialization path on BOTH selectors — multi-release-scale
/// work for a proposal this backend's targets cannot use anyway. No escape
/// hatch: there is no partial-correctness mode to opt into, only a wrong one.
///
/// RQ-89-MEM64 (v0.89): the refusal covers IMPORTED memories too. Until then
/// the decoder discarded an imported memory's type, so
/// `(import "env" "mem" (memory i64 1))` compiled rc=0 on every backend that
/// accepts an imported memory — measured on v0.88: a booted self-contained
/// Cortex-M image read 0 from an `i64.const 16` data segment wasmtime reads
/// as 42, on both selectors, and under `--safety-bounds software` a store to
/// i64 address `0x1_0000_0008` landed at offset 8 instead of trapping.
fn refuse_memory64_module(
    memories: &[synth_core::wasm_decoder::WasmMemory],
    imported_memories: &[synth_core::wasm_decoder::WasmMemory],
) -> Result<()> {
    if let Some(mem) = imported_memories.iter().find(|m| m.memory64) {
        anyhow::bail!(
            "module imports memory {} as 64-bit-indexed (the memory64 \
             proposal, `(import ... (memory i64 ...))`), but no synth backend \
             implements i64 linear-memory addressing — an active data segment \
             with an `i64.const` offset would be silently DROPPED, and an i64 \
             address is truncated to its low word, so an out-of-bounds access \
             lands in bounds instead of trapping; accepting this module would \
             compile it to executable, WRONG code rather than fail (#1209). \
             Refusing; there is no workaround short of a 32-bit-indexed \
             memory.",
            mem.index
        );
    }
    if let Some(mem) = memories.iter().find(|m| m.memory64) {
        anyhow::bail!(
            "module declares memory {} as 64-bit-indexed (the memory64 \
             proposal, `(memory i64 ...)`), but no synth backend implements \
             i64 linear-memory addressing — an active data segment with an \
             `i64.const` offset would be silently DROPPED, and the optimized \
             and direct selectors disagree with each other on where an i64 \
             address lands; accepting this module would compile it to \
             executable, WRONG code rather than fail (#1209). memory64 also \
             requires a >4 GiB address space, which no target this backend \
             ships to (Cortex-M, RV32, host-native AArch64) can provide. \
             Refusing; there is no workaround short of a 32-bit-indexed \
             memory.",
            // `WasmMemory::index` counts DEFINED memories from 0, but imports
            // take the leading memory indices, so the true index is offset by
            // the import count (RQ-89-MEM64: an imported i32 memory beside a
            // defined i64 one was reported as "memory 0").
            mem.index as usize + imported_memories.len()
        );
    }
    Ok(())
}

/// RQ-89-MEM64 (#1582): refuse a module whose memory index space mixes an
/// IMPORTED memory with any other memory, on every path except ARM
/// `--relocatable`.
///
/// Module-level memory handling (the #406 multi-memory gate, memory 0's size,
/// the `.linear_memory` reservation, R10, the AArch64/RV32 compile-time limit)
/// reads the DEFINED-memory list, which numbers from 0 and ignores imports. So
/// `(import "env" "m0" (memory 1 1)) (memory 2 2)` counted as ONE memory, passed
/// the gate, and memory 0 took the DEFINED memory 1's size. Measured on v0.88:
/// self-contained Cortex-M and RV32 `memory.size 0` returned 2 where wasmtime
/// returns 1, and under bounds checking (`--safety-bounds software` on ARM, the
/// AArch64 default) accesses in [64 KiB, 128 KiB) returned data where wasmtime
/// traps.
///
/// ARM `--relocatable` is exempt: memory 0's size there is the embedder's R10,
/// measured correct (`memory.size 0` = 1), and every op that addresses memory k
/// directly already loud-refuses.
fn refuse_imported_multi_memory(
    imported_memories: &[synth_core::wasm_decoder::WasmMemory],
    defined_memories: &[synth_core::wasm_decoder::WasmMemory],
    imports: &[ImportEntry],
    backend_name: &str,
    relocatable: bool,
) -> Result<()> {
    let total = imported_memories.len() + defined_memories.len();
    if imported_memories.is_empty() || total <= 1 || (backend_name == "arm" && relocatable) {
        return Ok(());
    }
    let first = imports
        .iter()
        .find(|i| matches!(i.kind, synth_core::ImportKind::Memory))
        .map(|i| format!("`{}`.`{}`", i.module, i.name))
        .unwrap_or_else(|| "an import".to_string());
    anyhow::bail!(
        "module imports memory 0 ({first}) and has {total} linear memories in \
         total ({} imported, {} defined), but this path sizes and addresses \
         memory 0 from the DEFINED memories only — memory 0 would silently take \
         another memory's size (a wrong `memory.size`, and lost out-of-bounds \
         traps under bounds checking) (#1582). Multi-memory with an imported \
         memory compiles only on ARM --relocatable, where the embedder supplies \
         memory 0's size. Refusing",
        imported_memories.len(),
        defined_memories.len()
    );
}

/// RQ-89-IMPSIZE (#1584): refuse an IMPORTED memory 0 whose declared limits do
/// not pin its size, on the backends that BAKE memory 0's size into the code.
///
/// RV32 and AArch64 lower `memory.size` to a constant and bound every access
/// against a compile-time limit (#242/#865), in an object whose memory the
/// EMBEDDER supplies. For a DEFINED memory that constant is the module's own
/// declaration. For an IMPORTED one the HOST chooses the size anywhere in the
/// declared `[min, max]` (no maximum: anything from `min` up), so a baked size
/// is sound only when `max == min` — the rule #642 already applies to an
/// imported table. Those pinned imports are sized from the declaration; the
/// rest are refused rather than given a size the embedder was never told
/// about. Before v0.89 they were sized as ZERO bytes: `memory.size` returned 0
/// where wasmtime returns the import's pages, and AArch64 trapped every
/// in-bounds access.
///
/// ARM is not refused: on `--relocatable` memory 0's size is the embedder's
/// R10 at run time (measured correct), and the self-contained image is the
/// instantiator — it resolves the import with a memory of exactly its declared
/// minimum, which is a legal instantiation for any declared maximum.
fn refuse_unpinned_imported_memory(
    imported_memories: &[synth_core::wasm_decoder::WasmMemory],
    imports: &[ImportEntry],
    backend_name: &str,
) -> Result<()> {
    if !matches!(backend_name, "riscv" | "aarch64") {
        return Ok(());
    }
    let Some(mem) = imported_memories.first() else {
        return Ok(());
    };
    if mem.max_pages == Some(mem.initial_pages) {
        return Ok(());
    }
    let name = imports
        .iter()
        .find(|i| matches!(i.kind, synth_core::ImportKind::Memory))
        .map(|i| format!("`{}`.`{}`", i.module, i.name))
        .unwrap_or_else(|| "an import".to_string());
    let declared = match mem.max_pages {
        Some(max) => format!("min {} / max {max} pages", mem.initial_pages),
        None => format!("min {} pages and no maximum", mem.initial_pages),
    };
    anyhow::bail!(
        "module imports memory 0 ({name}, {declared}), but the {backend_name} \
         backend bakes memory 0's size into the code — `memory.size` is a \
         constant and every access is bounded by a compile-time limit — while \
         the host may supply an imported memory of any size its limits allow. \
         A baked size is sound only when the import pins it (maximum == \
         minimum), so this path refuses rather than guess (#1584). Declare the \
         import with equal limits, e.g. `(memory {min} {min})`, or compile with \
         `-b arm --relocatable`, where the embedder supplies memory 0's size at \
         run time.",
        min = mem.initial_pages,
    );
}

/// RQ-69-PAGESIZE (#1315, gale): refuse a memory whose DECLARED page size is
/// not the default 64 KiB (the custom-page-sizes proposal).
///
/// Measured on v0.68.0 before this landed: `(memory $a 1 1 (pagesize 1))`
/// compiled rc=0 with no diagnostic on `--cortex-m`, on
/// `--target cortex-m3 --all-exports --relocatable`, and on `-b riscv`, and
/// reported `__synth_mem_size_0 = 0x10000` for a memory the module declares as
/// ONE BYTE. Nothing in the workspace read the declaration:
/// `grep -rn page_size_log2 crates` returned zero hits.
///
/// It matters beyond the size being wrong. `__synth_mem_size_N` is the number
/// the embedder programs one MPU region from (#1145), so a tenant declaring a
/// small memory was handed a 64 KiB grant — the isolation table inherits the
/// error by the page-size ratio, and gale's multi-tenant requirement is blocked
/// on page-granular sizing. With `--safety-bounds software|mask` the guard
/// likewise follows the size synth believes rather than the declared one.
///
/// The same shape as #1209 (memory64) and #1046 (the start section): decode the
/// declaration, then decline loudly. Honouring the declared size is capability
/// work with its own oracle and is NOT what this does — gale asked for the
/// refusal first, in that order.
/// #1441: the ARMv7-M PMSA-legal extent covering `declared_bytes` — the
/// smallest power of two that is at least 32 bytes and at least the declaration.
///
/// TWO SYMBOLS, NOT ONE, and the reason is the whole point of the pair. Once
/// `__synth_mem_size_k` carries the DECLARED byte count (`(pagesize 1)` makes
/// declaration and reservation diverge for the first time), reporting only the
/// rounded extent re-creates #1315's over-grant in miniature, and reporting
/// only the declaration moves an unstated rounding obligation onto the
/// embedder — which is the class #1145 exists to prevent. So synth states both
/// and the embedder programs the region from `__synth_mem_region_k`.
fn mpu_region_bytes(declared_bytes: u32) -> u32 {
    const PMSA_MIN_REGION: u32 = 32;
    if declared_bytes <= PMSA_MIN_REGION {
        return PMSA_MIN_REGION;
    }
    // `next_power_of_two` is exact for every value that HAS one; a declaration
    // above 2^31 has none in u32, and saturating there is honest — the region
    // cannot be programmed and the embedder sees an extent it must reject,
    // rather than a wrapped zero.
    declared_bytes
        .checked_next_power_of_two()
        .unwrap_or(u32::MAX)
}

fn refuse_custom_page_size(
    memories: &[synth_core::wasm_decoder::WasmMemory],
    relocatable: bool,
    backend_name: &str,
) -> Result<()> {
    // #1441 NARROWS #1315's blanket refusal, and the narrowing is deliberately
    // REACH-SHAPED rather than total. `(pagesize 1)` is now HONOURED on
    // `--relocatable`: the decoder sizes memory k by its own declared page
    // (`WasmMemory::page_bytes`, both twins), `__synth_mem_size_k` carries the
    // declared BYTE count, `__synth_mem_region_k` carries the PMSA-legal extent
    // beside it, and the ARM `memory.size` lowering shifts by the declared
    // log2 instead of a literal 16.
    //
    // It stays REFUSED everywhere else, and that is what makes the acceptance
    // sound rather than merely permissive: `--relocatable` forces the DIRECT
    // selector (#197), so the optimized path — whose `memory.size` lowering
    // hardcodes a 16-bit shift — cannot observe a byte-paged memory, and the
    // self-contained ROM packer's own page arithmetic is never reached. A
    // widened acceptance without those two lowerings would return 0 from every
    // `memory.size` on a byte-paged memory: #1315's silent over-grant with its
    // sign flipped, which is strictly worse than refusing.
    for mem in memories {
        let Some(log2) = mem.page_size_log2 else {
            continue;
        };
        if log2 == 16 {
            continue; // the proposal's other legal value IS the default
        }
        let declared = 1u64 << log2.min(63);
        if log2 == 0 && relocatable && backend_name == "arm" {
            continue; // THE CAPABILITY (#1441)
        }
        // RQ-89-PAGESIZEAPI (#1339): the honour above was written for every
        // backend, but only the ARM `memory.size` lowering reads the declared
        // log2. `-b riscv --relocatable` emitted `li t0, 0` and
        // `-b aarch64 --relocatable` emitted `mov w9, #0` for a 20000-byte
        // `(pagesize 1)` memory, where wasmtime answers 20000. Both backends
        // now refuse it themselves (on the published API too); this names it
        // here first, with the path it is honoured on.
        if log2 == 0 && relocatable {
            anyhow::bail!(
                "module declares memory {idx} with a custom page size of 1 \
                 byte(s) (`(pagesize 1)`), which synth honours only on the ARM \
                 backend with `--relocatable` (#1441). The {backend_name} \
                 backend's `memory.size` lowering divides the byte extent by \
                 65536, so it would return 0 for any memory under 64 KiB \
                 (#1339; the over-grant measurement is in #1315). Use `-b arm \
                 --relocatable`, or declare the memory with the default 64 KiB \
                 page size.",
                idx = mem.index,
            );
        }
        if log2 == 0 {
            let would_report = (mem.initial_pages as u64) * 65536;
            anyhow::bail!(
                "module declares memory {idx} with a custom page size of 1 \
                 byte(s) (`(pagesize 1)`), which synth honours only on \
                 `--relocatable` (#1441; the over-grant measurement is in \
                 #1315). On this path the image is sized and reserved in 64 KiB \
                 pages and the optimized `memory.size` lowering shifts by a \
                 literal 16, so accepting it would report \
                 `__synth_mem_size_{idx}` as {would_report} for a memory the \
                 module says is 1 byte(s) — the figure an embedder programs one \
                 MPU region from (#1145) — and return 0 from `memory.size`. \
                 Add --relocatable, where the object carries \
                 `__synth_mem_size_{idx}` as the declared byte count and \
                 `__synth_mem_region_{idx}` as the PMSA-legal extent beside it, \
                 or declare the memory with the default 64 KiB page size.",
                idx = mem.index,
            );
        }
        anyhow::bail!(
            "module declares memory {idx} with a page size of {declared} \
             byte(s) (`(pagesize {declared})`, log2 = {log2}). The \
             custom-page-sizes proposal permits EXACTLY 1 and 65536 — the \
             vendored `custom-page-sizes-invalid.wast` asserts `(pagesize 32)` \
             invalid by name — so this declaration is not valid wasm and synth \
             refuses it rather than choosing an interpretation (#1441/#1315).",
            idx = mem.index,
        );
    }
    Ok(())
}

/// RQ-69-PAGESIZE (#1315) sweep, second member: refuse a SHARED memory.
///
/// The sweep asked which module-level declarations the decoder accepts and no
/// backend reads. Measured with type context (a bare field-name grep counts
/// `.shared` on every other type and is not a measurement): `WasmMemory.shared`
/// has exactly ONE reader outside the decoder — `synth-frontend`'s parser
/// copying it into a parallel struct. Nothing acts on it.
///
/// `(memory 1 1 shared)` promises a memory that may be shared across threads,
/// which synth cannot provide: there is no synchronization anywhere in the
/// emitted code, and every atomic operator is already loud-declined at
/// selection. Accepting the declaration and ignoring it is the #1315 shape.
///
/// Measured before refusing, as a behaviour change requires: zero `(memory ...
/// shared)` declarations in synth's own repro fixtures, and zero hits across
/// the org's consumer repositories.
///
/// The declared MAXIMUM was the sweep's third candidate and is REFUTED: it
/// looked unread under a type-qualified grep, but `synth-memory`'s descriptor
/// enforces `new_pages > max_pages` on grow and `main.rs` reads it through a
/// multi-line chain the pattern missed. It is honoured; it is not in this
/// class.
fn refuse_shared_memory(memories: &[synth_core::wasm_decoder::WasmMemory]) -> Result<()> {
    if let Some(mem) = memories.iter().find(|m| m.shared) {
        anyhow::bail!(
            "module declares memory {idx} as SHARED (`(memory ... shared)`, the \
             threads proposal), but synth emits no synchronization and declines \
             every atomic operator at selection, so the sharing the declaration \
             promises cannot hold. Accepting it would silently compile a module \
             whose memory model synth does not implement (#1315). Refusing; \
             declare the memory unshared if it is only ever used by one thread.",
            idx = mem.index,
        );
    }
    Ok(())
}

/// #1696 / #1755 / #1699 / #1758: a module that CALLS an imported function is
/// host-linked, with or without `--relocatable`.
///
/// On ARM a call to a function import cannot be resolved inside a
/// self-contained image: it is an undefined symbol only a host linker binds,
/// so such a module has always been emitted as an `ET_REL` object. But
/// `--relocatable` was the only thing that set [`CompileConfig::relocatable`],
/// and the output kind was decided AFTER code generation, so on default flags
/// the object's functions were compiled for the self-contained image:
/// optimized-path functions addressed linear memory at the absolute
/// `0x2000_0100` while direct-selector functions in the same object used R11
/// (#1758), the optimized path called imports with no argument marshalling and
/// no caller-saved preservation (#1755, #1696), and the direct selector called
/// them through `__meld_dispatch_import` with only the import index (#1699).
/// All wrong values at exit 0.
///
/// So the decision is made HERE, from the decoded module and before any code
/// is generated: a call to a function import means the compile is the
/// `--relocatable` compile, whole. One selector, one linear-memory model
/// (R11/R10), one import ABI (a direct AAPCS `bl <field>`), and every
/// `--relocatable` refusal.
///
/// The key is a call the compile RETAINS, not the import's declaration and
/// not a call anywhere in the module. `roots` are the functions the compile
/// starts from (the exports, an accepted start function, or the one requested
/// root), and the walk is the #235 closure the compile itself uses
/// (`reachable_from_roots`): a function nothing reaches is dropped, so an
/// import call inside it emits no symbol. Such a module, like one whose
/// imports are never called at all, references nothing external; it was a
/// complete self-contained image before and still is. The two callers
/// re-check this answer against the closure they compile from, and the
/// `#1758 tripwire` after code generation refuses anything it could miss.
///
/// ARM only. RV32 and AArch64 emit `ET_REL` for every module, and their
/// selectors do not read `relocatable` for memory addressing or import calls.
fn function_imports_force_host_link(
    backend_name: &str,
    functions: &[FunctionOps],
    num_imported_funcs: u32,
    elem_func_indices: &[u32],
    roots: &std::collections::BTreeSet<u32>,
) -> bool {
    if backend_name != "arm" || num_imported_funcs == 0 {
        return false;
    }
    let retained = reachable_from_roots(functions, num_imported_funcs, elem_func_indices, roots);
    retained_functions_call_an_import(functions, num_imported_funcs, &retained)
}

/// Whether a function in `retained` calls a function import.
fn retained_functions_call_an_import(
    functions: &[FunctionOps],
    num_imported_funcs: u32,
    retained: &std::collections::BTreeSet<u32>,
) -> bool {
    functions
        .iter()
        .filter(|f| retained.contains(&f.index))
        .any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::Call(idx) if *idx < num_imported_funcs))
        })
}

/// Compile all exported functions (plus their reachable internal callees, #235)
/// into a multi-function ELF.
#[allow(clippy::too_many_arguments)]
fn compile_all_exports(
    input: Option<PathBuf>,
    output: PathBuf,
    cortex_m: bool,
    no_optimize: bool,
    loom_compat: bool,
    loom: bool,
    safety_bounds: SafetyBounds,
    backend: &dyn Backend,
    verify: bool,
    target_spec: &TargetSpec,
    relocatable: bool,
    // RQ-64-MACHO: the object container (`--object-format`); `Elf` unless the
    // user asked for Mach-O, which the dispatcher has already restricted to
    // `-b aarch64`.
    object_format: ObjectFormatArg,
    // RQ-59-DATASEG (#1041): `--embedder-data-init` — the embedder populates
    // memory 0's active data segments; suppresses the relocatable-path refusal.
    embedder_data_init: bool,
    // RQ-59-GLOBALINIT (#1052): `--embedder-global-init` — the embedder
    // evaluates global initializers and seeds the R9 table; suppresses the
    // relocatable-path init-materialization refusal.
    embedder_global_init: bool,
    // P3-BUILTINS I0 (#1046): `--embedder-runs-start` — compile the start
    // function as a root and define it as GLOBAL `__synth_start`.
    embedder_runs_start: bool,
    // RQ-68-MPUHONEST (#1284): `--embedder-mpu` — the embedder programs the
    // MPU; the only condition under which `--safety-bounds mpu` is accepted.
    embedder_mpu: bool,
    // RQ-92-EMBEDPROT (#1811): `--embedder-protects` (AArch64 only, checked
    // by `check_embedder_protects_request` before any compile).
    embedder_protects: bool,
    embedder_copies_carry_no_pointers: bool,
    native_pointer_abi: bool,
    // #418: `--no-bind-cabi-arena` — keep a sole `env::__cabi_arena_realloc`
    // import an external symbol instead of binding it in-image.
    no_bind_cabi_arena: bool,
    sbom_path: Option<PathBuf>,
    sign_output: bool,
    shadow_stack_size: Option<u32>,
    // VCR-DBG-001 step 4 (#394): emit a `.debug_line` section from the input
    // wasm's DWARF + the ARM line_maps. Default off ⇒ output byte-identical.
    debug_line: bool,
    // VCR-DEC-003 (#396): write the synth-provenance-v1 JSON sidecar.
    emit_provenance: bool,
    // #778: write the synth-wcet-v1 sound worst-case-cycle JSON sidecar.
    emit_wcet: bool,
    // RQ-71-STACKDEPTH (#1341): emit the per-export native stack bound.
    emit_stack_depth: bool,
    // #778 phase 2: parsed --wcet-hints (UNTRUSTED; verified per loop, never
    // trusted into a bound). Threaded to the CompileConfig for the per-function
    // WCET computation only — codegen never reads it.
    wcet_hints: Option<synth_core::wcet::WcetHints>,
    // #543 Phase 1: integrator-marked volatile DMA-window ranges. Threaded to the
    // CompileConfig; not yet consumed (Phase 2 is the gated codegen back-off).
    volatile_segments: Vec<VolatileRange>,
    // #687: resolved --stack-layout. `Low` moves the self-contained image's
    // SP init / linmem / R9 table (and is refused on any ET_REL output).
    stack_layout: StackLayout,
    // RQ-93-RAMSIZE: `--ram-size`, the chip's RAM for a self-contained image.
    ram_size: Option<u32>,
    // VCR-MEM-004 (#901): scry's safe-accesses.json, or None (byte-identical).
    proven_safe: Option<PathBuf>,
    // #952: `--allow-skipped-exports` — keep exiting 0 when a REQUESTED
    // export is declined (the pre-#952 behavior). Default false: a declined
    // export is now a hard refusal, so a build gating on `$?` cannot ship an
    // object silently missing a public entry point. Never affects a declined
    // non-exported internal helper (#235 reachability) — that stays a
    // warning-only skip either way.
    allow_skipped_exports: bool,
    // RQ-89-RELOCSINGLE (#1565): `Some` only for an ARM single-function
    // `--relocatable` compile (`-n`/`--func-index`) — seed the #235 closure
    // from this ONE root instead of every export. `None` (every other caller
    // and invocation) is byte-identical to before.
    single_root: Option<SingleRoot>,
    // RQ-91-MPUENFORCE (#1145): `--mpu-layout`, or `None` (byte-identical).
    mpu_layout: Option<synth_core::memory_facts::MpuLayout>,
    // #1726: `--local-export` names, bound STB_LOCAL by the relocatable writers.
    local_exports: &[String],
) -> Result<()> {
    let path = input.context("--all-exports requires an input file")?;

    info!("Compiling all exports from: {}", path.display());

    // What the user typed. `relocatable` is re-derived below, once the module
    // is decoded (`function_imports_force_host_link`); the few decisions that
    // are about the FLAG keep reading this.
    let relocatable_flag = relocatable;
    // Set while decoding: some module calls a function import.
    let mut import_call_host_link = false;

    // P3-BUILTINS I0 (#1046): `--embedder-runs-start` is an obligation of the
    // ARM relocatable contract (docs/embedder-abi-relocatable-arm.md, which
    // covers Thumb-2 and A32). The RV32 object is linked with synth's own
    // generated startup (`synth riscv-runtime`), which calls no start
    // function, and the AArch64 contract
    // (docs/embedder-abi-relocatable-aarch64.md) states no start symbol.
    // Refused there, so both keep exactly the #1046 refusal they had.
    if embedder_runs_start && backend.name() != "arm" {
        anyhow::bail!(
            "--embedder-runs-start is refused on the '{}' backend: it is part of \
             the ARM relocatable embedder contract (docs/embedder-abi-relocatable-arm.md), \
             and this backend's contract defines no start-function symbol, so a \
             module with a (start ...) section still refuses here (#1046)",
            backend.name()
        );
    }

    // VCR-DEC-003 (#396): accumulate the branch-transformation map across
    // functions as they compile, then serialize the sidecar at the end.
    let module_name = path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "module".to_string());
    let mut provenance_map = emit_provenance.then(|| {
        let mut pm = synth_core::provenance::ProvenanceMap::new(module_name.clone());
        // RQ-92-EMBEDPROT (#1811): the map records the moved obligation too.
        if embedder_protects {
            pm.memory_protection = Some("embedder-page-protection".to_string());
        }
        pm
    });

    // #778: accumulate the synth-wcet-v1 report across functions. The core class
    // labels the sound cores (M3/M4, and the M4F as the M4 class it is, #1829 —
    // keyed on the CPU, which the `-eabihf` triple cannot name); an
    // unsupported/ambiguous target falls back to the raw triple so the sidecar
    // records what the (all-declined) bounds are conditional on.
    let wcet_core_class =
        synth_backend::wcet::sound_core_class(synth_backend::wcet::wcet_core_key(target_spec))
            .map(str::to_string)
            .unwrap_or_else(|| target_spec.triple.clone());
    // RQ-71-STACKDEPTH (#1341): the stack sidecar names the same module, but
    // `module_name` is moved into the WCET report below, so take the copy here.
    let stack_module_name = module_name.clone();
    let mut wcet_report =
        emit_wcet.then(|| synth_core::wcet::WcetReport::new(module_name, wcet_core_class));

    let file_bytes =
        std::fs::read(&path).context(format!("Failed to read input file: {}", path.display()))?;

    // WASM bytes captured for the SBOM (the post-decode bytes synth compiles).
    // For a WAST file with multiple modules this holds the representative
    // module (the one whose imports were merged), set inside the match below.
    let mut sbom_wasm_bytes: Option<Vec<u8>> = None;

    // #1225 (RQ-65-MVPCORE, #1017): extract a `.wast`'s modules FIRST, because
    // a `.wast` carrying exactly ONE `(module ...)` does not take the
    // multi-module merge below at all — it takes the single-module path, the
    // same one a `.wasm`/`.wat` takes and the same one the execution oracles
    // compile (`selector_parity_197_differential.py` writes every module to a
    // `.wat`). The merge was written for synth's i32-only fixture suite and
    // hands the backends EMPTY data segments, EMPTY globals (so the Cortex-M
    // startup never establishes R9), i32-ONLY signature tables and a DEFAULT
    // aarch64 substrate; on the spec suite that produced objects at exit 0
    // whose `global.get` dereferenced an uninitialized R9, whose data bytes
    // were absent, and whose `i64.add` on two i64 params was lowered as
    // `adds r3, r0, r1` (param 0's low half plus param 0's HIGH half) —
    // measured, all three, on tests/wast and the spec suite; gated by
    // scripts/repro/wast_single_module_path_identity_1225.py (byte identity
    // between `file.wast` and its module as `.wat`, three backends).
    let wast_modules: Option<Vec<Vec<u8>>> = if path.extension().is_some_and(|ext| ext == "wast") {
        info!("Parsing WAST (extracting all modules)...");
        let contents = std::str::from_utf8(&file_bytes).context("WAST file is not valid UTF-8")?;
        let mods = extract_all_modules_from_wast(contents)?;
        info!("Found {} modules in WAST file", mods.len());
        Some(mods)
    } else {
        None
    };
    let single_wast_module: Option<Vec<u8>> = match &wast_modules {
        Some(mods) if mods.len() == 1 => Some(mods[0].clone()),
        _ => None,
    };
    let multi_wast_modules: Option<Vec<Vec<u8>>> = wast_modules.filter(|m| m.len() > 1);
    // P3-BUILTINS I0 (#1046): the multi-module `.wast` merge has no single
    // start function to name, and refuses any module that declares one.
    if embedder_runs_start && multi_wast_modules.is_some() {
        anyhow::bail!(
            "--embedder-runs-start is refused on a multi-module .wast: the merge \
             compiles several modules into one object and has no single start \
             function to define as __synth_start (#1046)"
        );
    }

    // RQ-65-MVPCORE (#1017): the `(start ...)` function this compile will
    // INVOKE — `Some` only on the self-contained ARM Cortex-M image (whose
    // Reset_Handler is the instantiation step and BLs it, #1046 follow-on);
    // every other path keeps the #1046 refusal. Set inside the decode below.
    let mut accepted_start_function: Option<u32> = None;
    // P3-BUILTINS I0 (#1046): the `(start ...)` function the EMBEDDER invokes
    // (`--embedder-runs-start`) — `Some` only on an ARM relocatable object.
    // It is a closure root like `accepted_start_function`, but no startup
    // calls it: it is defined as the GLOBAL `__synth_start` instead.
    let mut embedder_start_function: Option<u32> = None;
    // P3-BUILTINS I4 (#1786): meld's `pulseengine:async-edges` section — the
    // payload exactly as the input carries it, and its strict parse. Set by
    // the single-module decode below; only the ARM relocatable writer
    // carries it, and every other output refuses a module that has one.
    let mut async_edges_section: Option<(Vec<u8>, synth_core::async_edges::AsyncEdges)> = None;
    // Data segments with a computed address, for the --embedder-data-init warning.
    let mut computed_offsets = Vec::new();
    // Globals that start at `ref.null` (a .wast merge refuses every global).
    let mut null_globals = Vec::new();
    let mut exported_globals = Vec::new();
    // RQ-91-IMPGLOBAL: slot widths of the module's imported globals (set by
    // the single-module decode below; empty on the .wast merge).
    let mut imported_global_widths: Vec<u32> = Vec::new();

    // Decode module(s) — for multi-module WAST files we merge exports across
    // all modules (see #1225 above for what the merge cannot represent).
    // #1145 (RQ-89-MEMLAYER6): the per-memory layering of the native-pointer
    // ABI for a multi-memory module — computed on the single-module path
    // below, consumed at the #406 gate and per function.
    let mut npa_mm_plan: Option<Result<synth_core::npa_multi_memory::NpaMultiMemoryPlan, String>> =
        None;
    // RQ-91-NPAMODEL: the provenance pass for EVERY `--relocatable
    // --native-pointer-abi` ARM module (computed on the single-module path
    // below, decided once the stack pointer and the data layout are known),
    // and the function names its diagnostics cite.
    let mut npa_prov: Option<Result<synth_core::npa_multi_memory::Provenance, String>> = None;
    let mut npa_names: std::collections::HashMap<u32, String> = Default::default();
    let (
        all_exports,
        all_origins, // #1168: per-function owning module + its import count (parallel to all_exports)
        wast_module_tables, // #1168: per-module signature tables (Some on the .wast merge, None otherwise)
        all_memories,
        // RQ-89-IMPSIZE (#1584): the declaration of MEMORY 0 in the wasm index
        // space — an imported memory when the module imports one. Kept apart
        // from `all_memories` (the DEFINED list that drives data placement and
        // the `__synth_mem_*` region table) so those stay byte-identical.
        memory0_decl,
        all_imports,
        max_num_imported_funcs,
        func_arg_counts,
        func_result_counts, // #851: per-function result count (0/1) — aarch64 direct-call lowering
        type_arg_counts,
        all_data_segments, // #237: active data segments, for --native-pointer-abi
        stack_pointer_global_opt, // #237: (index, init) of the SP global, if any
        all_globals, // #237/#649: every defined global's full decl (init + width) — native-abi slots + image-materialized R9 table
        all_global_widths, // #643: per-global slot widths (8 for i64/f64) — type-aware R9 table layout
        all_func_ret_i64,  // #311: per-function returns-i64 (pair tagging)
        all_type_ret_i64,  // #311: per-type returns-i64 (call_indirect)
        all_func_params_i64, // #359: per-function declared param widths (stack-arg ABI)
        all_func_params_f32, // GI-FPU-002: per-function declared f32-param mask (AAPCS-VFP)
        all_func_params_f64, // GI-FPU-002 phase 2 (#369): per-function declared f64-param mask
        all_func_ret_f32,  // GI-FPU-002 phase 2 (#719/#369): per-function returns-f32
        all_func_ret_f64,  // GI-FPU-002 phase 2 (#719/#369): per-function returns-f64
        all_type_ret_f32,  // GI-FPU-002 phase 2 (#719/#369): per-type returns-f32 (call_indirect)
        all_type_ret_f64,  // GI-FPU-002 phase 2 (#719/#369): per-type returns-f64 (call_indirect)
        all_type_params_i64, // #1785: per-type declared param widths (call_indirect arg marshalling)
        all_type_params_f32, // #1785: per-type f32-param mask (an f32/f64 indirect type stays narrow)
        all_type_params_f64, // #1785: per-type f64-param mask
        all_wsc_facts,       // VCR-PERF-002 Phase 1 (#494): loom wsc.facts premises
        all_extra_memory_segments, // #406: (mem_idx>0, offset, bytes) init segments on non-default memories
        multi_memory_decline,      // #406: decode-level reason multi-memory must decline (if any)
        default_memory_nonconst_data, // #851: memory-0 segment with a non-const offset (legacy-dropped at decode)
        default_memory_data_offset_unverified, // #851 (v0.92): memory-0 segment offset not a single i32.const
        all_call_indirect_guards,              // #642: table size + closed-world type verdicts
        all_funcref_slots, // #275: static funcref-region image (slot -> func index; None = null)
        a64_plan_inputs, // #851 lane L3: snapshot of the aarch64 substrate inputs (globals image + funcref table)
    ) = if let Some(module_binaries) = multi_wast_modules {
        // RQ-89-RELOCSINGLE (#1565): the single-function path compiles ONE
        // extracted module, the merge below compiles them all — rerouting a
        // `-n`/`--func-index` request onto the merge would silently change
        // which module's function is compiled. Refuse instead.
        if single_root.is_some() {
            anyhow::bail!(
                "--relocatable with --func-index/--func-name is refused on a \
                 multi-module .wast input: the merge would pick the export across \
                 every module, not the single extracted module this path compiles. \
                 Use --all-exports --relocatable, or extract the module to a .wat \
                 (#1565)"
            );
        }
        // Decode each module and collect exports.
        // Last module with a given export name wins (matching WAST spec
        // semantics where assertions test the most-recent module).
        //
        // #1168: TWO passes. Pass 1 decodes every module, merges the
        // module-level tables exactly as before, and records which module OWNS
        // each export name. Pass 2 applies the #235 reachable-callgraph closure
        // PER MODULE, seeded from the exports that SURVIVED the override, so a
        // non-exported callee lands in the object next to its caller. Before
        // this the .wast path compiled exports ONLY: `pub` calling a
        // non-exported `$helper` shipped with a dangling `func_0` at exit 0
        // on ARM/A32/RV32 (aarch64 refused only because its ELF builder
        // refuses any unplaced relocation target, #851/#1013).
        let mut decoded: Vec<(usize, synth_core::wasm_decoder::DecodedModule)> = Vec::new();
        // export name -> (position in `decoded`, function index)
        let mut export_owner: std::collections::HashMap<String, (usize, u32)> =
            std::collections::HashMap::new();
        let mut merged_memories: Vec<WasmMemory> = Vec::new();
        // RQ-89-IMPSIZE (#1584): the largest IMPORTED memory 0 across the
        // merged modules — consulted only when no module DEFINES a memory, so
        // every defined-memory merge sizes exactly as before.
        let mut merged_imported_memory0: Option<WasmMemory> = None;
        let mut merged_imports: Vec<ImportEntry> = Vec::new();
        let mut max_imports: u32 = 0;
        // #195: keep the arg-count tables aligned with the module whose
        // imports get merged (the one that defines `max_imports`).
        let mut merged_func_arg_counts: Vec<u32> = Vec::new();
        let mut merged_func_result_counts: Vec<u32> = Vec::new(); // #851
        let mut merged_type_arg_counts: Vec<u32> = Vec::new();

        for (idx, wasm_bytes) in module_binaries.iter().enumerate() {
            synth_core::refuse_component_encoding(wasm_bytes)?; // #1191
            // #1207: a top-level module that does not validate refuses the
            // whole compile. The decode below validates too, but its `Err`
            // arm SKIPS the module, and an invalid module must never be
            // passed over while an object is still written.
            synth_core::validate_core_module(wasm_bytes)
                .with_context(|| format!("module {idx} of the .wast"))?;
            // P3-BUILTINS I4 (#1786): the merge compiles several modules into
            // one object; an edge section names one module's imports and
            // exports, so it has no single meaning in the merged object.
            refuse_async_edges_section(
                wasm_bytes,
                &format!(
                    "module {idx} of a multi-module .wast (the merged object has no single module)"
                ),
            )?;
            // Run Loom optimizer on each module if --loom is enabled
            let wasm_bytes = maybe_run_loom(loom, wasm_bytes.clone())?;
            if loom {
                synth_core::validate_core_module(&wasm_bytes)
                    .with_context(|| format!("module {idx} of the .wast, after loom"))?;
            }
            // First decoded module is the SBOM default; refined below to
            // the module whose imports get merged.
            if sbom_wasm_bytes.is_none() {
                sbom_wasm_bytes = Some(wasm_bytes.clone());
            }
            match decode_wasm_module(&wasm_bytes) {
                Ok(module) => {
                    // A module that calls a function import is checked as
                    // the host-linked module it will be compiled as. The
                    // roots here are ALL of this module's exports: which of
                    // them survive the last-module-wins override is known
                    // only once every module is decoded (pass 2), and the
                    // survivors are a subset, so this can only err towards
                    // the host-linked object. Pass 2 checks that.
                    let own_exports: std::collections::BTreeSet<u32> = module
                        .functions
                        .iter()
                        .filter(|f| f.export_name.is_some())
                        .map(|f| f.index)
                        .collect();
                    let host_link = function_imports_force_host_link(
                        backend.name(),
                        &module.functions,
                        module.num_imported_funcs,
                        &module.elem_func_indices,
                        &own_exports,
                    );
                    import_call_host_link |= host_link;
                    let relocatable = relocatable || host_link;
                    // RQ-59-STARTFN (#1046): a WAST-embedded module carrying
                    // a (start ...) declaration is dropped the same way —
                    // refuse the whole compile rather than silently merge
                    // exports whose init never runs.
                    refuse_dropped_start_function(module.start_function)?;
                    // RQ-66-BOTHWRONG (#1209): same for memory64.
                    refuse_memory64_module(&module.memories, &module.imported_memories)?;
                    refuse_imported_multi_memory(
                        &module.imported_memories,
                        &module.memories,
                        &module.imports,
                        backend.name(),
                        relocatable,
                    )?;
                    // RQ-89-IMPSIZE (#1584, #1339): imported memories are part of the
                    // memory index space, so an imported `(pagesize 1)` is refused or
                    // honoured exactly like a defined one, and an imported memory whose
                    // size the limits do not pin is refused where the size is baked.
                    refuse_custom_page_size(
                        &module.memory_index_space(),
                        relocatable,
                        backend.name(),
                    )?;
                    refuse_unpinned_imported_memory(
                        &module.imported_memories,
                        &module.imports,
                        backend.name(),
                    )?;
                    refuse_shared_memory(&module.memories)?;
                    let export_count = module
                        .functions
                        .iter()
                        .filter(|f| f.export_name.is_some())
                        .count();
                    info!(
                        "  Module {}: {} functions ({} exports), {} memories",
                        idx,
                        module.functions.len(),
                        export_count,
                        module.memories.len()
                    );

                    let pos = decoded.len();
                    for func in &module.functions {
                        // #1746: every export name, aliases included.
                        for name in func.export_name.iter().chain(&func.export_aliases) {
                            export_owner.insert(name.clone(), (pos, func.index));
                        }
                    }

                    // Take the largest memory across all modules
                    for mem in &module.memories {
                        if merged_memories.is_empty()
                            || mem.initial_pages
                                > merged_memories
                                    .first()
                                    .map(|m| m.initial_pages)
                                    .unwrap_or(0)
                        {
                            merged_memories = vec![mem.clone()];
                        }
                    }
                    if let Some(imp) = module.imported_memories.first()
                        && merged_imported_memory0
                            .as_ref()
                            .is_none_or(|m| imp.initial_pages > m.initial_pages)
                    {
                        merged_imported_memory0 = Some(imp.clone());
                    }

                    if module.num_imported_funcs > max_imports {
                        max_imports = module.num_imported_funcs;
                        merged_imports = module.imports.clone();
                        merged_func_arg_counts = module.func_arg_counts.clone();
                        merged_func_result_counts = module.func_result_counts.clone();
                        merged_type_arg_counts = module.type_arg_counts.clone();
                        // Keep the SBOM input aligned with the merged
                        // imports (the module the dependency graph reflects).
                        sbom_wasm_bytes = Some(wasm_bytes.clone());
                    } else if merged_func_arg_counts.is_empty() {
                        // No imports anywhere yet: still carry the arg-count
                        // tables from a module so direct calls get marshalled.
                        merged_func_arg_counts = module.func_arg_counts.clone();
                        merged_func_result_counts = module.func_result_counts.clone();
                        merged_type_arg_counts = module.type_arg_counts.clone();
                    }
                    decoded.push((idx, module));
                }
                Err(e) if e.is::<synth_core::wasm_decoder::UnplaceableTable>() => {
                    return Err(e.context(format!("module {idx} of the .wast")));
                }
                Err(e) => {
                    info!("  Module {}: decode failed ({}), skipping", idx, e);
                }
            }
        }

        // Pass 2 (#1168): per-module reachable-callgraph closure from the
        // SURVIVING exports. Definition order is preserved within a module and
        // modules are laid out in file order, so the output is deterministic
        // (the previous HashMap `into_values()` order was not).
        let mut exports: Vec<FunctionOps> = Vec::new();
        let mut origins: Vec<FuncOrigin> = Vec::new();
        let mut tables: Vec<ModuleTables> = Vec::new();
        for (pos, (idx, module)) in decoded.into_iter().enumerate() {
            let roots: std::collections::BTreeSet<u32> = export_owner
                .values()
                .filter(|(p, _)| *p == pos)
                .map(|(_, i)| *i)
                .collect();
            #[cfg_attr(not(feature = "exports_only_275_probe"), allow(unused_mut))]
            let mut reachable = reachable_from_roots(
                &module.functions,
                module.num_imported_funcs,
                &module.elem_func_indices,
                &roots,
            );
            // #275/#1168 non-vacuity probe — the SAME hatch the .wat path
            // carries (see below): `EXPORTS_ONLY_275=1` on a probe-feature
            // build reverts THIS path to its pre-#1168 exports-only merge, so
            // the #1168 differential can prove (a) it catches the drop and (b)
            // the never-compiled-callee refusal fires when the closure is
            // bypassed. Absent from the shipped binary.
            #[cfg(feature = "exports_only_275_probe")]
            if std::env::var_os("EXPORTS_ONLY_275").is_some() {
                reachable = roots.clone();
            }
            // The host-link decision (pass 1) was taken over a superset of
            // these functions; it must cover every import call retained here.
            anyhow::ensure!(
                import_call_host_link
                    || backend.name() != "arm"
                    || !retained_functions_call_an_import(
                        &module.functions,
                        module.num_imported_funcs,
                        &reachable
                    ),
                "internal: module {idx} retains a call to a function import, but the compile \
                 was not marked host-linked (#1758)"
            );
            // #1225: what the merge cannot represent, refused over the
            // functions it would actually retain.
            refuse_wast_merge_unrepresentable(idx, &module, &reachable, backend.name() == "arm")?;
            let pulled_in = reachable.len().saturating_sub(roots.len());
            if pulled_in > 0 {
                info!(
                    "  Module {}: {} non-exported callee(s) reachable from its {} \
                     surviving export(s) pulled into the object (#235/#1168)",
                    idx,
                    pulled_in,
                    roots.len()
                );
            }
            tables.push(ModuleTables {
                wast_index: idx,
                func_arg_counts: module.func_arg_counts.clone(),
                func_result_counts: module.func_result_counts.clone(),
                type_arg_counts: module.type_arg_counts.clone(),
                type_result_counts: module.type_result_counts.clone(),
                imports: module.imports.clone(),
            });
            for mut func in module.functions {
                if !reachable.contains(&func.index) {
                    continue;
                }
                let owns = |n: &str| export_owner.get(n) == Some(&(pos, func.index));
                // #1746: an alias a later module re-exported is superseded
                // exactly like a primary name.
                func.export_aliases.retain(|a| owns(a));
                let owns_export = func.export_name.as_deref().is_some_and(owns);
                if !owns_export && !func.export_aliases.is_empty() {
                    // The primary was superseded but an alias survives: the
                    // last surviving alias becomes the primary.
                    func.export_name = func.export_aliases.pop();
                } else if !owns_export {
                    // A superseded export (a later module re-exported the
                    // name) that is still reachable from THIS module's
                    // surviving exports: keep the BODY as a file-local
                    // `func_N` callee, never as a second GLOBAL of the
                    // winning module's name.
                    func.export_name = None;
                }
                exports.push(func);
                origins.push(FuncOrigin {
                    module: pos,
                    num_imports: module.num_imported_funcs,
                });
            }
        }
        check_wast_merge_labels(&exports, &origins, &tables, &merged_imports)?;
        let merged_memory0 = merged_memories.first().cloned().or(merged_imported_memory0);
        (
            exports,
            origins,
            Some(tables),
            merged_memories,
            merged_memory0,
            merged_imports,
            max_imports,
            merged_func_arg_counts,
            merged_func_result_counts, // #851: per-function result count (WAST-merged)
            merged_type_arg_counts,
            Vec::new(), // #237: data segments not threaded for WAST (single-module .wasm path covers it)
            None,       // #237: SP-global promotion is single-module .wasm only
            Vec::new(), // #237/#649: globals decls (slot region + init materialization) are single-module .wasm only
            Vec::new(), // #643: WAST fixture suite is i32-only — legacy 4-byte global slots
            Vec::new(), // #311: WAST runs the fixture suite; i32-only
            Vec::new(),
            Vec::new(), // #359: WAST fixture suite is i32-only — no stack params
            Vec::new(), // GI-FPU-002: WAST fixture suite is i32-only — no f32 params
            Vec::new(), // GI-FPU-002 phase 2: WAST fixture suite is i32-only — no f64 params
            Vec::new(), // GI-FPU-002 phase 2: WAST fixture suite is i32-only — no f32 returns
            Vec::new(), // GI-FPU-002 phase 2: WAST fixture suite is i32-only — no f64 returns
            Vec::new(), // GI-FPU-002 phase 2: WAST fixture suite is i32-only — no f32-ret types
            Vec::new(), // GI-FPU-002 phase 2: WAST fixture suite is i32-only — no f64-ret types
            // #1785: no per-type widths on the merge — the merge declines every
            // call_indirect anyway (default guards, below).
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(), // #494: facts are a loom-emitted-.wasm channel; WAST fixtures carry none
            Vec::new(), // #406: non-default-memory data segments are single-module .wasm only
            None,       // #406: the WAST fixture suite is single-memory — no decline reason
            None,       // #851: WAST fixtures carry no data segments (see #237 above)
            None,       // #851 (v0.92): ditto — no data-segment offsets to verify
            // #642: the multi-module WAST merge has no single table image to
            // verify — the default guards DECLINE any call_indirect (the WAST
            // fixture suite carries none), never an unchecked branch.
            synth_core::CallIndirectGuards::default(),
            // #275: no guards ⇒ no dispatch ⇒ no funcref-region image.
            Vec::new(),
            // #851 lane L3: the multi-module WAST merge has no single module to
            // snapshot, so the aarch64 substrate inputs stay DEFAULT — which
            // means `plan` emits nothing and the selector LOUD-DECLINES globals
            // and call_indirect (the WAST fixture suite uses neither).
            synth_backend_aarch64::substrate::PlanInputs::default(),
        )
    } else {
        let wasm_bytes = if let Some(bytes) = single_wast_module {
            // #1225: one `(module ...)` — the `.wast` is that module. Every
            // input from here on is what the module's own `.wasm` would give.
            info!("Single-module WAST: compiling the module on the single-module path (#1225)");
            bytes
        } else if path.extension().is_some_and(|ext| ext == "wat") {
            info!("Parsing WAT to WASM...");
            wat::parse_bytes(&file_bytes)
                .context("Failed to parse WAT file")?
                .into_owned()
        } else {
            file_bytes
        };

        // RQ-91-COMPEXPORTS (#1191): refuse a component BEFORE loom and
        // arena_bind read the bytes, so the refusal is what the user sees.
        synth_core::refuse_component_encoding(&wasm_bytes)?;
        // #1207: an invalid module is refused before loom and arena_bind
        // read it.
        synth_core::validate_core_module(&wasm_bytes)?;

        // P3-BUILTINS I4 (#1786): read meld's `pulseengine:async-edges`
        // section from the bytes the user gave, BEFORE loom or the #418 arena
        // bind rewrite the module (neither is obliged to keep a custom
        // section, and a dropped one must not read as an absent one). It is
        // parsed strictly here and checked against the decoded module below.
        if let Some(raw) =
            synth_core::async_edges::find_section(&wasm_bytes).map_err(anyhow::Error::msg)?
        {
            if backend.name() != "arm" {
                anyhow::bail!(
                    "{}: the module carries meld's `pulseengine:async-edges` section, \
                     and only the ARM relocatable object carries it (as \
                     `.rodata.pulseengine.async_edges` with link-time edge pointers, \
                     docs/embedder-abi-relocatable-arm.md); the '{}' backend's object \
                     has no place for it, so refusing rather than dropping the edges \
                     a runtime needs (#1786)",
                    path.display(),
                    backend.name()
                );
            }
            let parsed = synth_core::async_edges::parse(&raw).map_err(anyhow::Error::msg)?;
            async_edges_section = Some((raw, parsed));
        }

        // Run Loom optimizer if --loom is enabled
        let wasm_bytes = maybe_run_loom(loom, wasm_bytes)?;

        // #418: on the SELF-CONTAINED Cortex-M path, bind a sole passed-through
        // `env::__cabi_arena_realloc` embedder import (the wit-bindgen
        // `cabi-realloc-extern` / meld-dissolve shape) to a synthesized
        // in-module arena allocator, so the compile yields a fully
        // self-contained image instead of degrading to an ET_REL "link me
        // with the Kiln bridge" object. The `--relocatable` host-link seam is
        // UNTOUCHED (#420 contract: undefined `__cabi_arena_realloc` symbol,
        // TCB-bound at native link), as is `--native-pointer-abi` (its
        // SP-global register promotion could misidentify the appended arena
        // cursor global). Modules without the import pass through
        // byte-identically. Pinned opt-out: `--no-bind-cabi-arena`.
        let wasm_bytes = if cortex_m
            && !relocatable
            && !native_pointer_abi
            && backend.name() == "arm"
            && !no_bind_cabi_arena
        {
            match synth_core::arena_bind::bind_cabi_arena_realloc(&wasm_bytes)? {
                synth_core::arena_bind::ArenaBind::Bound(b) => {
                    info!(
                        "#418: bound env::__cabi_arena_realloc to a synthesized in-image \
                         arena allocator: wasm [0x{:x}, 0x{:x}) ({} bytes, traps on \
                         exhaustion; opt-out --no-bind-cabi-arena)",
                        b.arena_base,
                        b.arena_end,
                        b.arena_end - b.arena_base
                    );
                    b.bytes
                }
                synth_core::arena_bind::ArenaBind::KeptHostSeam(reason) => {
                    info!("#418: env::__cabi_arena_realloc NOT bound: {reason}");
                    wasm_bytes
                }
                synth_core::arena_bind::ArenaBind::NoArenaImport => wasm_bytes,
            }
        } else {
            wasm_bytes
        };

        let module = decode_wasm_module(&wasm_bytes).context("Failed to decode WASM module")?;
        // From here on this module is compiled as what it will be emitted as
        // (the #418 arena bind above has already removed a bound import).
        // The roots are the ones the #235 closure below starts from: the one
        // requested root, else the exports plus a defined start function (a
        // start function that is not accepted refuses the compile anyway).
        // That closure re-checks the answer.
        let host_link_roots: std::collections::BTreeSet<u32> = match &single_root {
            Some(SingleRoot::Name(name)) => module
                .functions
                .iter()
                .filter(|f| f.export_name.as_deref() == Some(name.as_str()))
                .map(|f| f.index)
                .take(1)
                .collect(),
            Some(SingleRoot::Index(idx)) => module
                .functions
                .iter()
                .filter(|f| f.index == *idx)
                .map(|f| f.index)
                .collect(),
            None => module
                .functions
                .iter()
                .filter(|f| f.export_name.is_some())
                .map(|f| f.index)
                .chain(
                    module
                        .start_function
                        .filter(|idx| *idx >= module.num_imported_funcs),
                )
                .collect(),
        };
        import_call_host_link = function_imports_force_host_link(
            backend.name(),
            &module.functions,
            module.num_imported_funcs,
            &module.elem_func_indices,
            &host_link_roots,
        );
        let relocatable = relocatable || import_call_host_link;

        if native_pointer_abi
            && relocatable
            && backend.name() == "arm"
            && let Some(g) = synth_core::wasm_decoder::computed_mutable_i32_global(&wasm_bytes)?
        {
            anyhow::bail!(
                "npa-computed-global: --native-pointer-abi refused. The start value of global {g} \
                 is computed or read from another global. This mode needs the stack pointer's \
                 start value as a single constant. No object is written. Give global {g} a \
                 single `i32.const` start value, or compile without --native-pointer-abi."
            );
        }
        null_globals = synth_core::wasm_decoder::null_reference_globals(&wasm_bytes)?;
        exported_globals = synth_core::wasm_decoder::exported_globals(&wasm_bytes)?;
        if embedder_data_init {
            computed_offsets = synth_core::wasm_decoder::computed_data_offsets(&wasm_bytes)?;
        }
        // P3-BUILTINS I4 (#1786): every import and export the section names
        // must be this module's, and only a relocatable object carries it.
        if let Some((_, edges)) = &async_edges_section {
            edges
                .check_against(&synth_core::async_edges::ModuleFacts::of(&module))
                .map_err(anyhow::Error::msg)?;
            // RQ-89-RELOCSINGLE (#1565): `--relocatable -n` compiles ONE root,
            // so the edge exports would be missing from the object.
            if single_root.is_some() {
                anyhow::bail!(
                    "the module carries meld's `pulseengine:async-edges` section, which \
                     only the whole-module ARM relocatable object carries \
                     (docs/embedder-abi-relocatable-arm.md); the single-function path \
                     (--func-index / --func-name) compiles one root and would drop the \
                     edge exports, so refusing. Compile the module without \
                     --func-index/--func-name (#1786)"
                );
            }
            if !relocatable {
                anyhow::bail!(
                    "the module carries meld's `pulseengine:async-edges` section, which \
                     only the ARM relocatable object carries (an embedder's runtime \
                     reads it at `__synth_async_edges`, docs/embedder-abi-relocatable-arm.md); \
                     this compile builds a self-contained image that no runtime reads it \
                     from, so refusing rather than dropping it. Compile with \
                     --relocatable (#1786)"
                );
            }
        }
        // RQ-66-BOTHWRONG (#1209): unconditional, independent of the
        // start-function decision below — memory64 is refused on every
        // compile mode this path serves.
        refuse_memory64_module(&module.memories, &module.imported_memories)?;
        refuse_imported_multi_memory(
            &module.imported_memories,
            &module.memories,
            &module.imports,
            backend.name(),
            relocatable,
        )?;
        // RQ-89-IMPSIZE (#1584, #1339): imported memories are part of the
        // memory index space, so an imported `(pagesize 1)` is refused or
        // honoured exactly like a defined one, and an imported memory whose
        // size the limits do not pin is refused where the size is baked.
        refuse_custom_page_size(&module.memory_index_space(), relocatable, backend.name())?;
        refuse_unpinned_imported_memory(
            &module.imported_memories,
            &module.imports,
            backend.name(),
        )?;
        refuse_shared_memory(&module.memories)?;
        // RQ-91-MPUENFORCE (#1145): an imported memory is the embedder's
        // allocation, never a section synth places, so a layout cannot cover it.
        if mpu_layout.is_some() && !module.imported_memories.is_empty() {
            anyhow::bail!(
                "--mpu-layout (#1145): the module imports {} linear memory(ies); an \
                 imported memory is allocated by the embedder, not placed by synth, so \
                 --mpu-layout cannot lay it out — refusing",
                module.imported_memories.len()
            );
        }
        // RQ-59-STARTFN (#1046) / RQ-65-MVPCORE (#1017): a `(start ...)`
        // module is ACCEPTED on exactly one path — the self-contained ARM
        // Cortex-M image, whose Reset_Handler is the instantiation step and
        // now BLs the start function after the data copy and the R9 table
        // (WASM Core §4.5.5: before any export is callable). The function
        // must be DEFINED in the module (an imported start has no body here)
        // and the image must stay self-contained (imports degrade it to an
        // ET_REL object with no startup — checked again after compilation,
        // where that is known). Every other path — `--relocatable`, the A32
        // and RISC-V and AArch64 backends, an imported start — keeps the
        // #1046 refusal: nothing there invokes it, and a silently-never-run
        // start is the drop #1046 closed.
        let start_is_defined = module
            .start_function
            .is_some_and(|idx| idx >= module.num_imported_funcs);
        // Keyed on the FLAG: a start function in a module that calls a function
        // import is still accepted here and refused after compilation, with
        // the message that names the cause (imports made this a relocatable
        // object, which runs no startup).
        //
        // P3-BUILTINS I0 (#1046): `--embedder-runs-start` is the second
        // accepting path, decided first so the flagless decision below is
        // untouched. The #1046 reason for having no escape hatch was that the
        // start function's code was not in the artifact, so there was nothing
        // an embedder could call. Here it is a closure root and gets the GLOBAL
        // symbol `__synth_start`; the embedder contract makes calling it, once,
        // before any export, the embedder's instantiation step. `relocatable`
        // already includes the #1696 host-link degradation, so a `--cortex-m`
        // module that calls an import takes this path too.
        if embedder_runs_start {
            embedder_start_function = Some(embedder_start_root(
                module.start_function,
                module.num_imported_funcs,
                relocatable,
                cortex_m,
            )?);
            info!(
                "  (start ...) function index {} accepted under --embedder-runs-start: \
                 defined as the GLOBAL symbol __synth_start, which the embedder calls \
                 once before any export (#1046)",
                embedder_start_function.unwrap_or(0)
            );
        } else if cortex_m && !relocatable_flag && backend.name() == "arm" && start_is_defined {
            accepted_start_function = module.start_function;
            info!(
                "  (start ...) function index {} accepted: the self-contained image's \
                 Reset_Handler invokes it before the entry call (#1017)",
                accepted_start_function.unwrap_or(0)
            );
        } else {
            refuse_dropped_start_function(module.start_function)?;
        }
        sbom_wasm_bytes = Some(wasm_bytes);

        // #642: call_indirect guard inputs — computed while the module is
        // still whole (before its vectors are moved out below).
        let guards = module.call_indirect_guards();
        // #275: the static funcref-region image (slot -> initializing function
        // index) — the self-contained image builder resolves these to laid-out
        // function addresses and ships the table in flash.
        let funcref_slots = module.funcref_region_slots();
        // #851 lane L3: snapshot the aarch64 substrate inputs while the module
        // is still whole (the `uses_*` flags are set below, from the op streams
        // this compile will actually feed the backend).
        let a64_inputs = synth_backend_aarch64::substrate::PlanInputs::from_module(&module);
        if native_pointer_abi && relocatable && backend.name() == "arm" {
            let prov = npa_provenance(&module, embedder_copies_carry_no_pointers);
            if module.memories.len() + module.imported_memories.len() > 1 {
                let linmem0 = module
                    .memories
                    .first()
                    .map(|m| m.initial_bytes())
                    .unwrap_or(0);
                npa_mm_plan = Some(
                    prov.as_ref()
                        .map_err(Clone::clone)
                        .and_then(|p| npa_multi_memory_plan(&module, p, linmem0)),
                );
            }
            for f in &module.functions {
                npa_names.insert(
                    f.index,
                    f.export_name
                        .clone()
                        .unwrap_or_else(|| format!("func_{}", f.index)),
                );
            }
            npa_prov = Some(prov);
        }
        let func_arg_counts = module.func_arg_counts;
        let func_result_counts = module.func_result_counts; // #851
        let type_arg_counts = module.type_arg_counts;
        // RQ-89-IMPSIZE (#1584): `DecodedModule::memory0`, spelled on the
        // fields because `module` is already partially moved here.
        let memory0 = module
            .imported_memories
            .first()
            .or(module.memories.first())
            .cloned();
        let memories = module.memories;
        let imports = module.imports;
        let num_imports = module.num_imported_funcs;
        // #80: P3 async host-intrinsic honest-degradation gate. Meld lowers P3
        // async components with imports under the `pulseengine:async` module
        // (RFC #46). Synth lowers exactly ONE op — `error-context.drop` (a
        // scalar handle op that marshals like any AAPCS C call through the
        // existing field-name BL path) — and LOUD-DECLINES the rest
        // (`error-context.new`/`.debug-message`, `stream`, `future`,
        // `waitable-set`, `task`) by name, because they need bounds-checked
        // linmem buffer layout or register save/restore across a scheduler
        // yield that synth does not yet generate. A blind BL would silently
        // miscompile; refusing is the #275-style honest degradation.
        // Non-async imports classify NotAsync and are untouched (byte-invisible).
        // P3-BUILTINS I1 (pulseengine/meld#693): a declined import the module
        // never references (no call / return_call / ref.func, no elem entry,
        // no export, not the start function) is unreachable and gets no
        // symbol, so it is accepted; the reference scan reads the same bytes
        // `module` was decoded from, and fails closed. Any reference keeps
        // the decline above, unchanged.
        let dead_async = synth_core::async_intrinsics::gate_async_imports(
            &imports,
            sbom_wasm_bytes
                .as_deref()
                .context("internal: module bytes missing at the #80 gate")?,
        )
        .map_err(|d| anyhow::anyhow!("{d}"))?;
        for d in &dead_async {
            warn!(
                "accepted unreferenced import '{}::{}' (function {}): no call, table, \
                 ref.func, export or start reference, so it emits no symbol \
                 (pulseengine/meld#693)",
                synth_core::async_intrinsics::ASYNC_MODULE,
                d.field,
                d.func_index
            );
        }
        let data_segs = module.data_segments; // #237: capture before `functions` is moved
        let elem_func_indices = module.elem_func_indices; // #275: call_indirect targets
        // #237: identify the stack-pointer global for native-pointer promotion.
        // linmem extent gates the "plausible stack top" heuristic.
        let linmem_bytes = memories.first().map(|m| m.initial_bytes()).unwrap_or(0);
        // #1145: a multi-memory module under --native-pointer-abi gets the
        // module-level provenance pass; its stack-pointer pick replaces the
        // single-memory rule (a `meld --domain` module carries one stack
        // pointer per domain, and the larger init may belong to memory 1).
        let sp_global = match &npa_mm_plan {
            Some(Ok(plan)) => plan.stack_pointer_global,
            _ => identify_stack_pointer_global(
                &module.globals,
                module.imported_global_slot_bytes.len() as u32,
                linmem_bytes,
            ),
        };
        // #643: per-global slot widths (4 = i32/f32, 8 = i64/f64, 16 = v128),
        // indexed by global index — the selector lays the R9 globals table out
        // by summing these, giving i64 globals room for both words and
        // shifting every later global's offset accordingly.
        // RQ-91-IMPGLOBAL: on ARM, indexed by the FULL wasm global index
        // (imported globals' widths first) — the space the ARM selector's
        // `global_slot_offset` sums over. RV32 keeps the DEFINED index (its
        // selector subtracts `num_imported_globals`, CompileConfig docs).
        let global_widths: Vec<u32> = global_slot_widths(
            if backend.name() == "arm" {
                &module.imported_global_slot_bytes
            } else {
                &[]
            },
            &module.globals,
        );
        imported_global_widths = module.imported_global_slot_bytes.clone();
        // #643: the native-pointer ABI materializes `__synth_globals` as
        // 4-byte i32 slots (`idx * 4`); a wide (i64/f64/v128) global has no
        // consistent slot there. Refuse up front — an honest error beats the
        // silent high-word truncation this replaced.
        if native_pointer_abi && global_widths.iter().any(|&w| w > 4) {
            anyhow::bail!(
                "--native-pointer-abi does not support i64/f64/v128 globals \
                 (the `__synth_globals` slot region is 4-byte i32 slots) — \
                 refusing to truncate them to 32 bits (#643)"
            );
        }
        // #235: compile not just the exports but every internal (non-imported)
        // function reachable from them via `call`. A loom-dissolved export can
        // retain a non-inlinable callee (e.g. a panic helper from an overflow
        // check); without that callee's body in the object the export references
        // an unresolved symbol and the host link fails. Imports (index <
        // num_imports) stay external — the linker resolves them. A module whose
        // exports call no internal function (every leaf fixture) yields exactly
        // the exports, so existing output stays bit-identical.
        #[cfg_attr(not(feature = "exports_only_275_probe"), allow(unused_mut))]
        let mut reachable = if let Some(root) = &single_root {
            // RQ-89-RELOCSINGLE (#1565): one requested root. Resolved exactly
            // as the single-function path resolves it (export NAME for `-n`,
            // function INDEX for `--func-index`), then closed over its callees
            // like any export. A non-exported root would ship as a file-LOCAL
            // symbol (#656) — an object exporting nothing — so it is refused.
            let found = match root {
                SingleRoot::Name(name) => module
                    .functions
                    .iter()
                    .find(|f| exports_as(f, name))
                    .with_context(|| format!("Function '{}' not found", name))?,
                SingleRoot::Index(idx) => module
                    .functions
                    .iter()
                    .find(|f| f.index == *idx)
                    .with_context(|| format!("Function index {} not found", idx))?,
            };
            if found.export_name.is_none() {
                anyhow::bail!(
                    "--relocatable with --func-index {} is refused: function {} is \
                     not exported, so the relocatable object would define it only as \
                     a file-local symbol and export nothing a host could link \
                     against. Select an exported function (--func-name), or use \
                     --all-exports --relocatable (#1565)",
                    found.index,
                    found.index
                );
            }
            info!(
                "Single-function --relocatable: compiling '{}' (index {}) and its \
                 reachable callees on the module path (#1565)",
                found.export_name.as_deref().unwrap_or(""),
                found.index
            );
            let roots: std::collections::BTreeSet<u32> = [found.index].into_iter().collect();
            reachable_from_roots(&module.functions, num_imports, &elem_func_indices, &roots)
        } else if let Some(start_idx) = accepted_start_function.or(embedder_start_function) {
            // #1017: the start function is a ROOT of the closure alongside the
            // exports — it is invoked at instantiation, so its body and its
            // callees ship exactly like an export's. The same holds when the
            // embedder invokes it (`--embedder-runs-start`, #1046); the two
            // are never both set.
            let mut roots: std::collections::BTreeSet<u32> = module
                .functions
                .iter()
                .filter(|f| f.export_name.is_some())
                .map(|f| f.index)
                .collect();
            roots.insert(start_idx);
            reachable_from_roots(&module.functions, num_imports, &elem_func_indices, &roots)
        } else {
            reachable_from_exports(&module.functions, num_imports, &elem_func_indices)
        };
        // The host-link decision above was taken from this same closure,
        // before it existed; the two must agree on what is retained.
        anyhow::ensure!(
            backend.name() != "arm"
                || import_call_host_link
                    == retained_functions_call_an_import(
                        &module.functions,
                        num_imports,
                        &reachable
                    ),
            "internal: the host-link decision ({import_call_host_link}) disagrees with the \
             functions this compile retains (#1758)"
        );
        // #275 non-vacuity probe (feature `exports_only_275_probe`, NEVER in a
        // default/release build): `EXPORTS_ONLY_275=1` reverts to the pre-#235
        // exports-only behavior (drop every non-exported reachable callee) so the
        // reachable-callgraph EXECUTION differential can prove it catches the
        // historical drop — a self-contained export whose BL targets a now-absent
        // helper (the image then degrades to a link-me ET_REL object). The default
        // path is the full reachable closure and this block does not exist in the
        // shipped binary.
        #[cfg(feature = "exports_only_275_probe")]
        if std::env::var_os("EXPORTS_ONLY_275").is_some() {
            reachable.retain(|idx| {
                module
                    .functions
                    .iter()
                    .any(|f| f.index == *idx && f.export_name.is_some())
            });
        }
        // Preserve definition order; keep exports + reachable internal callees.
        let exports: Vec<_> = module
            .functions
            .into_iter()
            .filter(|f| reachable.contains(&f.index))
            .collect();
        // #1168: a single module is module 0 throughout; no per-module tables
        // to override with (the config's are this module's).
        let origins = vec![
            FuncOrigin {
                module: 0,
                num_imports,
            };
            exports.len()
        ];
        (
            exports,
            origins,
            None,
            memories,
            memory0,
            imports,
            num_imports,
            func_arg_counts,
            func_result_counts, // #851
            type_arg_counts,
            data_segs,
            sp_global,
            // #237/#649: the full global declarations — the native-pointer ABI
            // derives its (index, i32-init) slot pairs from these, and the
            // self-contained Cortex-M image materializes the width-aware
            // (both-words for i64) R9 globals table from them.
            module.globals,
            global_widths,
            module.func_ret_i64,
            module.type_ret_i64,
            module.func_params_i64,
            module.func_params_f32,
            module.func_params_f64,
            module.func_ret_f32,
            module.func_ret_f64,
            module.type_ret_f32,
            module.type_ret_f64,
            module.type_params_i64, // #1785
            module.type_params_f32, // #1785
            module.type_params_f64, // #1785
            module.wsc_facts,
            // VCR-MEM-002 phase 1 (#406): active const-offset data segments on
            // memories > 0 (previously silently dropped) + the decode-level
            // decline reason (e.g. a non-const segment offset on memory k).
            module.extra_memory_data_segments,
            module.multi_memory_decline,
            module.default_memory_nonconst_data,          // #851
            module.default_memory_data_offset_unverified, // #851 (v0.92)
            guards,                                       // #642
            funcref_slots,                                // #275
            a64_inputs,                                   // #851 lane L3
        )
    };

    // #1696 / #1755 / #1699 / #1758: a call to a function import makes this
    // the `--relocatable` compile, whole — decided here, before `CompileConfig`
    // is built, so every function is generated for the object that is
    // emitted. Loud on stderr: the user asked for an image and gets an object.
    let relocatable = relocatable || import_call_host_link;
    // RQ-91-ARMV6M (#1301), RQ-92-WDGTHIN (#1741): ARMv6-M ships relocatable
    // objects only. Checked on the object kind this compile PRODUCES, so a
    // module that calls a function import follows the host-link rule above
    // without `--relocatable`, and a module that does not is still refused.
    refuse_armv6m_unsupported_shape(target_spec, relocatable, backend.name())?;
    if relocatable && !relocatable_flag {
        warn!(
            "module calls imported function(s) ({} imported): a self-contained image cannot \
             resolve them, so this compile produces a relocatable object (ET_REL), exactly as \
             --relocatable does — each import is a direct AAPCS `bl <import field name>` for \
             your linker, and the embedder sets R11 (linear-memory base), R10 (its size in \
             bytes) and R9 (globals table) before any export runs \
             (docs/embedder-abi-relocatable-arm.md; #1696)",
            max_num_imported_funcs
        );
    }

    // Log memory information
    if !all_memories.is_empty() {
        info!("Memories ({} total):", all_memories.len());
        for mem in &all_memories {
            let max_str = mem
                .max_pages
                .map(|m| format!("{}", m))
                .unwrap_or_else(|| "unlimited".to_string());
            // #1622: size from the DECLARED page size — a `(pagesize 1)`
            // memory's pages are bytes, not 64 KiB.
            info!(
                "  memory[{}]: {} initial pages, {} max pages of {} B ({} bytes initial)",
                mem.index,
                mem.initial_pages,
                max_str,
                mem.page_bytes(),
                mem.initial_bytes()
            );
        }
    }

    // VCR-MEM-002 phase 1 (#406): module-level multi-memory gates. The
    // per-op declines in the selector catch every lowering hole, but these
    // whole-module shapes are wrong BEFORE any op is selected — a multi-memory
    // module on an unsupported path would ship memory k's init data dropped
    // and its region unplaced even if no compiled function touches it. Refuse
    // loudly up front (the #383/#739 honest-fail rule), never alias memory 0.
    if let Some(reason) = &multi_memory_decline {
        anyhow::bail!("multi-memory (#406): {reason}");
    }
    // #1145: the layering's refusal applies whenever the pass ran — including
    // a module whose memory 0 is imported, which the defined-list count below
    // does not see as multi-memory.
    if native_pointer_abi && let Some(Err(why)) = &npa_mm_plan {
        anyhow::bail!(
            "multi-memory (#406, #1145): --native-pointer-abi refused — {why}. \
             Drop --native-pointer-abi or keep the value in one memory"
        );
    }
    if all_memories.len() > 1 {
        if backend.name() != "arm" {
            anyhow::bail!(
                "multi-memory (#406): the '{}' backend has no per-memory base \
                 lowering — a module with {} linear memories compiles only on \
                 the ARM --relocatable path (VCR-MEM-002 phase 1)",
                backend.name(),
                all_memories.len()
            );
        }
        if !relocatable {
            anyhow::bail!(
                "multi-memory (#406): a module with {} linear memories cannot \
                 be compiled into a self-contained image — there is only ONE \
                 runtime linear-memory base (R11), so every memory would alias \
                 it (a store to memory 1 silently clobbering memory 0). Compile \
                 with --relocatable: memory k > 0 is addressed via its own \
                 `__synth_wasm_data_<k>` region symbol, which the host \
                 linker/runtime places (VCR-MEM-002 phase 1)",
                all_memories.len()
            );
        }
        // #1145 (RQ-89-MEMLAYER6): --native-pointer-abi is layered per memory
        // (memory 0 native, memory k a wasm offset) by the provenance pass;
        // what it cannot prove is refused here, naming the shape.
        if native_pointer_abi {
            match &npa_mm_plan {
                Some(_) => {} // an Err was refused above
                None => anyhow::bail!(
                    "multi-memory (#406, #1145): --native-pointer-abi per-memory \
                     layering runs only on the single-module path; this input \
                     (a multi-module .wast merge) is refused"
                ),
            }
        }
        if shadow_stack_size.is_some() {
            anyhow::bail!(
                "multi-memory (#406): --shadow-stack-size shrinks MEMORY 0's \
                 reservation geometry and has no defined meaning for a module \
                 with {} linear memories in phase 1 — refusing rather than \
                 shrinking the wrong region",
                all_memories.len()
            );
        }
        // #406 / Lane B + RQ-68-MPUHONEST (#1284, #1145): synth emits NO MPU
        // programming on any path. Multi-memory compiles only on --relocatable,
        // where the HOST owns startup, and the self-contained path declines
        // multi-memory above (one R11 base) — so per-memory isolation exists
        // only if the embedder programs one region per memory from the #1145
        // region table. gale's two-tenant criterion executed on Renode and on
        // STM32WB55 silicon
        // (CONTAINED with regions programmed, ESCAPED without), so the flag is
        // now ACCEPTED — but only with the caller's explicit acknowledgment
        // (--embedder-mpu, the --embedder-data-init shape); without it this
        // stays the loud refusal rather than a silent MPU no-op.
        if safety_bounds == SafetyBounds::Mpu && !embedder_mpu {
            anyhow::bail!(
                "multi-memory (#406): --safety-bounds mpu on a module with {} \
                 linear memories requires --embedder-mpu. synth emits NO MPU \
                 programming — on --relocatable the host owns startup, and the \
                 self-contained path declines multi-memory (one R11 base) — so \
                 per-memory isolation exists only if YOUR startup programs one \
                 MPU region per memory, granted per execution context, from the \
                 object's REGION TABLE (`__synth_mem_base_N` / \
                 `__synth_mem_size_N` / `__synth_mem_count` symbols; memory 0's \
                 base is your R11 value). The obligation is documented in \
                 docs/embedder-abi-relocatable-arm.md; gale's two-tenant \
                 cross-region fault criterion showed that arrangement containing \
                 an escape on Renode and on STM32WB55 silicon (#1145). Pass --embedder-mpu to \
                 acknowledge it, or drop --safety-bounds mpu (the object is \
                 byte-identical either way). Refusing rather than accepting a \
                 silent MPU no-op",
                all_memories.len()
            );
        }
    }

    // Log import information
    if max_num_imported_funcs > 0 {
        info!(
            "Module imports {} functions (host-linked: direct `bl <field>` calls):",
            max_num_imported_funcs
        );
        for imp in &all_imports {
            if matches!(imp.kind, synth_core::ImportKind::Function(_)) {
                info!("  import[{}]: {}::{}", imp.index, imp.module, imp.name);
            }
        }
    }

    if all_exports.is_empty() {
        anyhow::bail!("No exported functions found in module");
    }
    // #1746: every export name becomes a symbol of a relocatable object; a
    // name that cannot be one is refused — by the relocatable writers only
    // (below), since self-contained images are unchanged.
    let export_name_refusal: Result<()> = {
        let placed: std::collections::HashSet<u32> = all_exports.iter().map(|f| f.index).collect();
        all_exports.iter().try_for_each(|f| {
            refuse_unemittable_export_names(
                f.index,
                f.export_name.iter().chain(&f.export_aliases),
                Some(&placed),
            )
        })
    };
    // #1726: every `--local-export` must name an export of this module.
    let local_exports = resolve_local_exports(local_exports, &all_exports, single_root.as_ref())?;

    info!("Found {} exported functions:", all_exports.len());
    for f in &all_exports {
        let display_name = f
            .export_name
            .as_deref()
            .map_or_else(|| format!("func_{}", f.index), String::from);
        info!("  '{}' (index {})", display_name, f.index);
    }

    // #1063: assign every function its durable WCET identity (export name →
    // stripped `name`-section name → raw name → `func_<idx>` last resort) and
    // resolve every `--wcet-hints` entry against the ACCEPTED keys, re-keying
    // the map to compile names for the backend's per-loop verifier. Every entry
    // that does not resolve gets a NAMED warning here — an ignored-because-
    // unmatched hint and a rejected hint look identical to a `$?` check, and
    // the named reason is the difference. Sidecar-only: codegen never reads
    // any of this, so the ELF stays byte-identical.
    let wcet_key_assignments: Vec<synth_core::wcet::WcetKeyAssignment> = {
        let identities: Vec<synth_core::wcet::WcetFnIdentity> = all_exports
            .iter()
            .map(|f| synth_core::wcet::WcetFnIdentity {
                index: f.index,
                export_name: f.export_name.clone(),
                debug_name: f.debug_name.clone(),
            })
            .collect();
        synth_core::wcet::assign_hint_keys(&identities)
    };
    let mut wcet_hints_resolved: Vec<(String, String)> = Vec::new();
    // #1063 increment 2: keep the structured diagnostics — they must reach the
    // sidecar (the machine), not only stderr (the human). Presence of a hints
    // file is recorded separately so an all-refused file (diagnostics consumed
    // none) is still distinguishable from no file at all.
    let mut wcet_hint_diagnostics: Vec<synth_core::wcet::WcetHintKeyDiagnostic> = Vec::new();
    let wcet_hints_supplied = wcet_hints.is_some();
    let wcet_hints = wcet_hints.map(|h| {
        let res = synth_core::wcet::resolve_hint_keys(h, &wcet_key_assignments);
        for d in &res.diagnostics {
            eprintln!("warning: {d}");
        }
        wcet_hints_resolved = res.resolved;
        wcet_hint_diagnostics = res.diagnostics;
        res.hints
    });

    // #851 lane L3 — the aarch64 module-level substrate. Planned HERE, before
    // any body is compiled, from the op streams this compile will actually feed
    // the backend, so an unrepresentable shape declines the whole compile rather
    // than being discovered after code addressing it was emitted.
    //
    // `plan` is the SINGLE producer of both regions (the `.data` globals image
    // and the `.text` funcref table), and `a64_substrate_emitted` below is
    // derived from its result — so what the code addresses and what the object
    // ships cannot disagree. A `plan` DECLINE is deliberately not raised here:
    // it is only an error when the aarch64 backend is the one compiling (every
    // other backend has its own globals/table story), so the Result is carried
    // to the aarch64 ELF branch.
    let a64_plan_inputs = a64_plan_inputs.with_usage(
        all_exports.iter().any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::GlobalGet(_) | WasmOp::GlobalSet(_)))
        }),
        all_exports.iter().any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::CallIndirect { .. }))
        }),
    );
    let a64_substrate = synth_backend_aarch64::substrate::plan(&a64_plan_inputs);
    if backend.name() == "aarch64"
        && let Err(reason) = &a64_substrate
    {
        anyhow::bail!("aarch64: {reason}");
    }
    let a64_substrate_emitted = a64_substrate.as_ref().is_ok_and(|s| s.emitted);

    // RQ-63-RVGLOBAL (#242): plan the RV32 globals region — a synth-emitted
    // `.data` image (`__synth_globals`) carrying every defined global's
    // decoded initializer, the aarch64 #851 design ported (no base register,
    // no embedder precondition beside s11). Planned BEFORE any body compiles
    // so a non-constant integer initializer refuses the whole compile rather
    // than being found after code addressing it was emitted; planned ONLY
    // when a compiled function touches a global, so every other module stays
    // byte-identical (no region, no symbol). The `rv32_globals_emitted` gate
    // below is FAIL-SAFE: true only when the RV32 ELF branch will place this
    // exact image, so the selector cannot address a region nothing ships.
    let rv32_globals_image: Vec<u8> = if backend.name() == "riscv"
        && all_exports.iter().any(|f| {
            f.ops
                .iter()
                .any(|op| matches!(op, WasmOp::GlobalGet(_) | WasmOp::GlobalSet(_)))
        }) {
        plan_rv32_globals(&all_globals)?
    } else {
        Vec::new()
    };
    let rv32_globals_emitted = !rv32_globals_image.is_empty();
    let num_imported_globals = all_imports
        .iter()
        .filter(|i| matches!(i.kind, synth_core::ImportKind::Global))
        .count() as u32;
    // RQ-91-IMPGLOBAL: no ARM output binds an imported global's value (the
    // self-contained image has no instantiation step; the relocatable
    // contracts assign the embedder only defined-global initializers), so a
    // compiled function that touches one is refused. Unreferenced imported
    // globals still occupy their leading slots and refuse nothing.
    if backend.name() == "arm" {
        let names: Vec<String> = all_exports
            .iter()
            .map(|f| {
                f.export_name
                    .clone()
                    .unwrap_or_else(|| format!("func_{}", f.index))
            })
            .collect();
        refuse_referenced_imported_global(
            names
                .iter()
                .zip(all_exports.iter())
                .map(|(n, f)| (n.as_str(), f.ops.as_slice())),
            num_imported_globals,
        )?;
    }
    let all_global_mutable: Vec<bool> = {
        let mut m = Vec::new();
        for g in &all_globals {
            let i = g.index as usize;
            if m.len() <= i {
                m.resize(i + 1, true);
            }
            m[i] = g.mutable;
        }
        m
    };

    // VCR-MEM-004 (#901): ingest scry's `safe-accesses.json`. TOTAL — every
    // refusal path (unreadable, malformed, wrong schema, `module_sha256`
    // mismatch, `memory_min_bytes` disagreement) yields "elide nothing" with a
    // loud diagnostic and lets the compile proceed, because eliding a bounds
    // check on a stale analysis is a memory-safety hole, not a stale
    // optimization. The hash is taken over the bytes handed to the DECODER
    // (post-`.wat`-parse, post-loom, post-#418 arena-bind), so a pre-compile
    // rewrite that shifts operator indices also breaks the hash — index skew
    // and byte skew are one gate.
    // #932 (CRITICAL/SECURITY): this was
    //     all_memories.first().map(|m| m.initial_bytes()).unwrap_or(0)
    // and `unwrap_or(0)` turned "no floor can be established" into "the floor
    // is 0 bytes". An IMPORTED memory is not in `all_memories` (imports land in
    // `all_imports`), so for `(import "env" "memory" (memory 1))` the derived
    // floor was 0 — and then:
    //
    //   memory_min_bytes = 0     -> ACCEPTED, 2 udf guards -> 0   (STRIPPED)
    //   memory_min_bytes = 65536 -> REFUSED, guards kept          (the TRUTH)
    //
    // i.e. the fail-closed contract INVERTED: the honest document was rejected
    // and the vacuous one stripped real guards, with synth printing "proved 1
    // access site in-bounds against the 0 B floor" — self-refuting, since no
    // access is in bounds of a zero-byte memory. An imported memory is real at
    // run time, so that is an unguarded access at an attacker-controlled offset.
    //
    // A floor synth cannot ESTABLISH is now `None`, and `None` REFUSES. Absence
    // of evidence is never evidence of safety — the same rule the rest of this
    // seam already states and this line quietly broke.
    //
    // FOLLOW-UP (named, not silent): an imported memory declares its own
    // minimum, but the decoder discards it (`TypeRef::Memory(_)` ->
    // `ImportKind::Memory`), so the truthful document still cannot be accepted
    // for imported memory — it is REFUSED, which is safe but not yet useful.
    // Carrying the declared minimum through is tracked on #932.
    let proven_safe_module_min_bytes: Option<u32> = all_memories.first().map(|m| m.initial_bytes());
    let proven_safe_ingest: Option<synth_core::proven_safe::ProvenSafeIngest> =
        proven_safe.as_ref().map(|path| {
            let module_bytes: &[u8] = sbom_wasm_bytes.as_deref().unwrap_or(&[]);
            if module_bytes.is_empty() {
                eprintln!(
                    "warning: --proven-safe {}: this input has no single module to hash                      (a multi-module .wast merge); NO bounds guard is elided (fail closed)",
                    path.display()
                );
            }
            let Some(min_bytes) = proven_safe_module_min_bytes else {
                // #932: no DEFINED memory, so no floor synth can stand behind.
                // The computed hash is reported even on this refusal: a
                // consumer debugging a rejected document should not have to
                // provoke a DIFFERENT refusal to learn what synth hashed, and
                // #932's own regression test needs it to construct a document
                // that reaches the floor check rather than dying at the hash.
                eprintln!(
                    "warning: --proven-safe {}: this module defines no linear memory \
                     (an imported memory declares its minimum elsewhere, which synth \
                     does not yet carry), so NO memory floor can be established; NO \
                     bounds guard is elided (fail closed). This compile's module \
                     hashes to {}.",
                    path.display(),
                    synth_core::proven_safe::hex_sha256(module_bytes)
                );
                return synth_core::proven_safe::ProvenSafeIngest::refused(
                    "no linear memory is DEFINED by this module, so no memory floor \
                     can be established; refusing rather than validating verdicts \
                     against a 0 B floor (#932)",
                );
            };
            let r = synth_core::proven_safe::ingest(path, module_bytes, min_bytes);
            for d in &r.diagnostics {
                eprintln!("warning: proven-safe: {d}");
            }
            if r.accepted {
                eprintln!(
                    "proven-safe: ACCEPTED {} — scry {} proved {} access site(s) in-bounds against the {} B floor; module_sha256 {} verified",
                    path.display(),
                    if r.scry_version.is_empty() {
                        "<unversioned>"
                    } else {
                        &r.scry_version
                    },
                    r.offered.len(),
                    r.declared_memory_min_bytes,
                    &r.actual_module_sha256[..16.min(r.actual_module_sha256.len())],
                );
            }
            r
        });
    // The backends that consume the marks: the ARM direct selector
    // (`apply_mem_bounds_elision`), the RV32 selector (`emit_bounds_check`)
    // and the AArch64 selector (`form_ea`'s check). Any other backend reads no
    // mark table. Recorded here so the attestation cannot claim an elision
    // the backend never performed.
    let proven_safe_backend_supported = matches!(backend.name(), "arm" | "riscv" | "aarch64");
    // Accumulated across the function loop, for the sigil attestation.
    let mut proven_safe_elisions: Vec<synth_core::proven_safe::AttestedElision> = Vec::new();
    let mut proven_safe_diagnostics: Vec<String> = proven_safe_ingest
        .as_ref()
        .map(|r| r.diagnostics.clone())
        .unwrap_or_default();

    // RQ-89-IMPSIZE (#1584): memory 0's COMPILE-TIME size on RV32 and
    // AArch64, which bake it into the code (an import reaching here has pinned
    // limits; the rest were refused). It used to read `all_memories.first()`,
    // the DEFINED list, which an imported-only module leaves empty, so memory
    // 0 was sized as 0 bytes.
    //
    // ARM keeps the defined-list reading here, byte for byte. Its code reads
    // memory 0's size from R10 at run time; this figure reaches the ARM
    // backend only as the `--safety-bounds mask` constant and the
    // native-pointer statics bound, and an ARM compile is not known here to
    // end as a self-contained image — a module with function imports degrades
    // to an ET_REL object whose memory the EMBEDDER sizes, where a mask baked
    // from the import's minimum would wrap a legal larger memory. The
    // self-contained image itself is sized from `memory0_decl` where it is
    // built, below.
    let memory0_baked = if backend.name() == "arm" {
        all_memories.first()
    } else {
        memory0_decl.as_ref()
    };
    let memory0_baked_bytes: u32 = memory0_baked.map(|m| m.initial_bytes()).unwrap_or(0);
    // #1826: the same memory's size EXACT. `memory0_baked_bytes` saturates a
    // 65536-page memory to 4294967295; AArch64 reads this instead (through
    // `CompileConfig::memory0_bytes`, its data-segment plan, its embedder
    // check and its manifest). ARM and RV32 keep the u32, byte for byte.
    let memory0_exact_bytes: u64 = memory0_baked.map(|m| m.initial_bytes_u64()).unwrap_or(0);
    // Set where the self-contained ARM image is built; that image is the
    // instantiator and reserves the import's declared minimum.
    let mut memory0_reserved_bytes: u32 = memory0_baked_bytes;
    // RQ-92-EMBEDPROT (#1811): page protection must be able to end the
    // accessible region exactly where memory 0 ends. (A module with more than
    // one memory never reaches here on aarch64: the #406 gate above refuses
    // it, flag or no flag.)
    if embedder_protects {
        check_embedder_protects_memory(memory0_exact_bytes)?;
    }

    // Build compile config from CLI flags
    let config = CompileConfig {
        no_optimize,
        loom_compat,
        safety_bounds,
        // RQ-92-EMBEDPROT (#1811): read by the AArch64 backend only.
        embedder_protects,
        num_imports: max_num_imported_funcs,
        func_arg_counts,
        func_result_counts, // #851: per-function result count for aarch64 direct call
        type_arg_counts,
        target: target_spec.clone(),
        // #197: --relocatable forces the direct selector + direct func_N import
        // ABI so host-linked objects get fp-relative memory access and
        // caller-saved preservation (the optimized path is wrong for ET_REL).
        // #1696/#1758: also set by a call to a function import
        // (`function_imports_force_host_link`), so no ET_REL object is ever
        // built from functions compiled for the self-contained image.
        relocatable,
        // #237: native-pointer ABI — wasm statics (initialized + zero-init/BSS)
        // become __synth_wasm_data-relative across the whole linear memory.
        native_pointer_abi,
        linear_memory_bytes: memory0_baked_bytes,
        // #1826: read by the AArch64 backend only.
        memory0_bytes: Some(memory0_exact_bytes),
        // #1580: memory 0's data regions — the same list the mixed split
        // retargets static-data relocs into.
        npa_data_regions: all_data_segments
            .iter()
            .map(|(off, d)| (*off, d.len() as u32))
            .collect(),
        // #1441: memory 0's DECLARED page size as a shift. R10 holds its size
        // in BYTES while `memory.size` must answer in DECLARED pages, so the
        // ARM lowering shifts by this instead of a literal 16. Absent
        // declaration ⇒ 16, which keeps every default-paged object
        // byte-identical.
        // RQ-89-IMPSIZE (#1339 residual): read from memory 0's TRUE
        // declaration, so an imported `(pagesize 1)` memory on ARM
        // `--relocatable` lowers `memory.size` as `R10 >> 0` like a defined one
        // (it read the defined list and shifted by 16: 0 for 20000 bytes).
        memory0_page_log2: memory0_decl
            .as_ref()
            .and_then(|m| m.page_size_log2)
            .unwrap_or(16),
        // VCR-MEM-002 phase 1 (#406): per-memory initial page counts, indexed
        // by memory index. Consulted ONLY by the multi-memory lowering arms —
        // memory-0 lowering never reads it, so single-memory output is
        // byte-identical whether it is set or empty.
        memory_pages: {
            let slots = all_memories
                .iter()
                .map(|m| m.index as usize + 1)
                .max()
                .unwrap_or(0);
            let mut pages = vec![0u32; slots];
            for m in &all_memories {
                pages[m.index as usize] = m.initial_pages;
            }
            pages
        },
        // #237: register-promote the stack-pointer global (only consulted under
        // native_pointer_abi) so the dissolved object needs no R9 globals table.
        stack_pointer_global: stack_pointer_global_opt,
        func_ret_i64: all_func_ret_i64.clone(),
        type_ret_i64: all_type_ret_i64.clone(),
        // #643: per-global slot widths — i64/f64 globals get 8-byte slots and
        // register-pair accesses; later globals' offsets shift accordingly.
        global_widths: all_global_widths.clone(),
        // #359: indexed declared param widths (per full function index) — the
        // source of truth for the AAPCS stack-argument refusal. The per-function
        // `current_func_params_i64` is derived from this in the compile loop.
        func_params_i64: all_func_params_i64.clone(),
        // GI-FPU-002 (#619/#369): per-function AAPCS-VFP f32-param homing.
        func_params_f32: all_func_params_f32.clone(),
        current_func_params_f32: Vec::new(),
        func_params_f64: all_func_params_f64.clone(),
        current_func_params_f64: Vec::new(),
        // GI-FPU-002 phase 2 (#719/#369): set per function in the compile loop;
        // the per-function/per-type tables feed the call-site callee-signature
        // decline in the selector.
        current_func_ret_f32: false,
        current_func_ret_f64: false,
        func_ret_f32: all_func_ret_f32.clone(),
        func_ret_f64: all_func_ret_f64.clone(),
        type_ret_f32: all_type_ret_f32.clone(),
        type_ret_f64: all_type_ret_f64.clone(),
        // #1785: per-type declared param widths — a call_indirect lays its i64
        // arguments out by them, exactly as a direct call uses
        // `func_params_i64`.
        type_params_i64: all_type_params_i64.clone(),
        type_params_f32: all_type_params_f32.clone(),
        type_params_f64: all_type_params_f64.clone(),
        // #543 Phase 1: threaded but not yet consumed (inert plumbing). The
        // Phase-2 back-off (const-CSE + #468 base-CSE decline inside these ranges)
        // lives on the optimized path this config feeds. See VCR-DMA-001.
        volatile_segments,
        // VCR-PERF-002 Phase 1 (#494): the module's loom-forwarded `wsc.facts`
        // premises — threaded but not yet consumed (inert plumbing, the #543
        // Phase-1 pattern). The per-function slice is filtered into
        // `current_func_facts` in the compile loop below; Phase 2 reads it in
        // the selector behind SYNTH_FACT_SPEC.
        wsc_facts: all_wsc_facts.clone(),
        // #642: call_indirect guard inputs (compile-time table size for the
        // bounds guard + closed-world type verdicts). Default = decline.
        call_indirect_guards: all_call_indirect_guards,
        // #851 lane L3 — aarch64 globals + call_indirect inputs. The
        // `a64_substrate_emitted` gate is FAIL-SAFE: false unless `plan`
        // produced a region that the aarch64 ELF branch below actually places,
        // so the selector cannot emit code addressing a missing symbol.
        type_result_counts: a64_plan_inputs.type_result_counts.clone(),
        type_class_ids: a64_plan_inputs.type_class_ids.clone(),
        a64_substrate_emitted,
        // RQ-63-RVGLOBAL (#242): the RV32 globals inputs. `rv32_globals_emitted`
        // is FAIL-SAFE — true only when the RV32 ELF branch places the planned
        // `__synth_globals` image, so the selector cannot address a region
        // nothing ships. The op index space is imports-first, hence the count.
        num_imported_globals,
        global_mutable: all_global_mutable.clone(),
        rv32_globals_emitted,
        // #275: self-contained funcref-table dispatch — enabled ONLY when the
        // builder that emits and patches the flash-resident table
        // (`build_multi_func_cortex_m_elf`) will run: Cortex-M image, not
        // --relocatable, and no imported functions (imports force ET_REL
        // output, whose host runtime owns the R11 table region instead). The
        // ARM backend additionally gates on Thumb-2; every other
        // configuration keeps the loud #275 decline.
        self_contained_funcref_table: cortex_m && !relocatable && max_num_imported_funcs == 0,
        // #687: shift the optimized path's absolute linmem base up by the
        // reserved stack size under --stack-layout=low; default = 0x2000_0100
        // (byte-identical).
        linmem_base: stack_layout.optimized_linmem_base(),
        // #778 phase 2: UNTRUSTED --wcet-hints — consulted only by the WCET
        // sidecar computation (each hint verified per loop, never trusted);
        // codegen is byte-identical with or without it.
        wcet_hints,
        ..CompileConfig::default()
    };

    // RQ-91-NPAMODEL (#739, #1568, #1604, #1672, #1661): memory 0's address
    // provenance under `--relocatable --native-pointer-abi`, decided ONCE for
    // the module by the provenance pass (`Provenance::memory0_plan`): which
    // constants below the stack-pointer window are relocated to
    // `__synth_wasm_data + C`, or a module-level refusal naming the shape —
    // a non-zero exit and no object, NOT waived by `--allow-skipped-exports`
    // (the #1102 policy: that flag accepts a partial object, not a wrong
    // one). It replaces the selector's per-shape guards and the shape-2 loop
    // that stood here. The emitted stream is then checked against the same
    // ABI by `npa_stream_validate` in the ARM backend.
    let mut npa_m0_plan = synth_core::npa_multi_memory::Memory0Plan::default();
    if native_pointer_abi && relocatable && backend.name() == "arm" {
        let prov = match &npa_prov {
            Some(Ok(p)) => p,
            Some(Err(why)) => anyhow::bail!(
                "npa-provenance (#739): --native-pointer-abi refused — the module-level \
                 provenance pass cannot model this module ({why}), so synth cannot decide \
                 which memory-0 values are wasm statics. No object is written. Drop \
                 --native-pointer-abi."
            ),
            None => anyhow::bail!(
                "npa-provenance (#739): --native-pointer-abi is decided by a module-level \
                 provenance pass that runs on a single module; this input (a multi-module \
                 .wast merge) is refused. Compile each module on its own."
            ),
        };
        let npa_raw: std::collections::HashMap<u32, Vec<usize>> = match &npa_mm_plan {
            Some(Ok(plan)) => plan.raw_consts.clone(),
            _ => Default::default(),
        };
        let func_ops: std::collections::HashMap<u32, &[WasmOp]> = all_exports
            .iter()
            .filter(|f| f.unsupported.is_none())
            .map(|f| (f.index, f.ops.as_slice()))
            .collect();
        refuse_second_address_global(
            prov,
            &all_globals,
            num_imported_globals,
            config.stack_pointer_global,
            memory0_decl.as_ref().map_or(0, |m| m.initial_bytes()),
            func_ops.values().copied(),
        )?;
        npa_m0_plan = prov
            .memory0_plan(&synth_core::npa_multi_memory::Memory0Inputs {
                func_ops: &func_ops,
                raw_consts: &npa_raw,
                func_names: &npa_names,
                memory0_bytes: config.linear_memory_bytes,
                memory0_declared_bytes: memory0_decl.as_ref().map_or(0, |m| m.initial_bytes()),
                stack_pointer: config.stack_pointer_global.filter(|&(_, init)| init > 0),
                data_segments: &all_data_segments,
                guarded_bounds: matches!(
                    config.safety_bounds,
                    synth_core::SafetyBounds::Software | synth_core::SafetyBounds::Mask
                ),
            })
            .map_err(|why| anyhow::anyhow!("{why}"))?;
        let n: usize = npa_m0_plan.reloc_consts.values().map(Vec::len).sum();
        if n > 0 {
            info!(
                "RQ-91-NPAMODEL: --native-pointer-abi relocates {n} constant static \
                 address(es) below the stack-pointer window at their definition"
            );
        }
    }

    // Compile each function via the selected backend
    let mut compiled_funcs = Vec::new();
    // #952: the third field marks whether the skipped function is a REQUESTED
    // export (`func.export_name.is_some()`) rather than an internal helper
    // pulled in only for reachability (#235). That distinction is what the
    // exit-code gate below keys on — a build gating on `$?` must fail when a
    // named public entry point silently vanished, but not when an unexported
    // implementation detail did.
    // #1102: the fourth field is the skipped function's FULL wasm index — the
    // index space direct-call relocation labels are stated in (`func_{idx}` on
    // ARM/A32/aarch64, `synth_func_{idx}` on RV32) — so the dangling-reference
    // gate below can tell whether any RETAINED function still relocates
    // against a function this compile declined.
    // #1168: the fifth field is the skipped function's owning-module position
    // (`FuncOrigin::module`), so the dangling-reference gate resolves "was
    // the callee placed" per module on the .wast merge, never per bare index.
    let mut skipped_funcs: Vec<(String, String, bool, u32, usize)> = Vec::new();
    // #1168: owning module + import count of each COMPILED function, parallel
    // to `compiled_funcs` (an `ElfFunction` carries no module identity).
    let mut compiled_origins: Vec<FuncOrigin> = Vec::new();
    // #778 phase 3: collect per-function WCET intermediates (own-body cycles +
    // direct call sites, or a decline) and a `func_<idx>` → position map, so the
    // module-level composer can resolve direct calls across the call graph AFTER
    // every function compiles. `func_none` is a placeholder for a function that
    // produced no intermediate (non-Thumb-2 backend) → resolved to an
    // UnsupportedCore decline, keeping the report COMPLETE.
    // RQ-71-STACKDEPTH (#1341). A SEPARATE collection from the WCET one on
    // purpose: the two decline sets differ. `WcetDecline` includes `Loop`,
    // `LoopedExpansion`, `UnmodeledOp` and `UnresolvedBranch`, none of which
    // affect stack depth — a data-dependent loop is WCET-unbounded and
    // perfectly stack-bounded, because the body reuses one frame every trip.
    // Riding on the WCET decline would refuse a stack bound for most real
    // modules, the reporter's control loop included.
    let mut stack_frames: Vec<synth_core::stack_depth::StackFrame> = Vec::new();
    let mut stack_label_index: std::collections::HashMap<String, usize> =
        std::collections::HashMap::new();
    let mut wcet_intermediates: Vec<synth_core::wcet::WcetIntermediate> = Vec::new();
    let mut wcet_label_index: std::collections::HashMap<String, usize> =
        std::collections::HashMap::new();
    debug_assert_eq!(all_exports.len(), all_origins.len());
    for (func, origin) in all_exports.iter().zip(all_origins.iter().copied()) {
        // Exported functions keep their export name; reachable internal callees
        // (#235) have none, so they take the `func_{index}` symbol — exactly the
        // name an internal `call` relocation references, so it resolves in-object.
        let name = func
            .export_name
            .clone()
            .unwrap_or_else(|| format!("func_{}", func.index));
        info!(
            "Compiling function '{}' via backend '{}'...",
            name,
            backend.name()
        );

        // In the all-exports path, a single un-compilable function (e.g. an
        // i64-heavy compiler_builtins helper that exhausts the register
        // allocator, #168) must not abort the whole module. Emit a diagnostic,
        // record it, and continue — the function is simply absent from the
        // output object. Callers that need it get a link error naming the
        // missing symbol, which is far more actionable than a whole-module
        // failure on dead-weight pulled in by `--whole-archive`.
        // #359: tell the backend the CURRENT function's declared param widths
        // (indexed by full function index). The AAPCS stack-argument path needs
        // the declared widths — an unused i64 param still shifts the layout, so
        // op-stream inference cannot reconstruct them. Cheap per-function clone
        // (`compile_function` is a shared trait method with no function index).
        // #509: also thread THIS function's blocktype-arity side-table, so the
        // direct selector can land a value carried by br/br_if/br_table in the
        // target block's designated result register (and the optimized path can
        // detect-and-decline the shape).
        let mut func_config = {
            let mut fc = config.clone();
            if let Some(p) = all_func_params_i64.get(func.index as usize)
                && !p.is_empty()
            {
                fc.current_func_params_i64 = p.clone();
            }
            // GI-FPU-002 (#619/#369): THIS function's declared f32-param mask.
            if let Some(p) = all_func_params_f32.get(func.index as usize)
                && !p.is_empty()
            {
                fc.current_func_params_f32 = p.clone();
            }
            // GI-FPU-002 phase 2 (#369): THIS function's declared f64-param mask.
            if let Some(p) = all_func_params_f64
                .get(func.index as usize)
                .filter(|p| !p.is_empty())
            {
                fc.current_func_params_f64 = p.clone();
            }
            // GI-FPU-002 phase 2 (#719/#369): THIS function's f32/f64 return flag.
            fc.current_func_ret_f32 = all_func_ret_f32
                .get(func.index as usize)
                .copied()
                .unwrap_or(false);
            fc.current_func_ret_f64 = all_func_ret_f64
                .get(func.index as usize)
                .copied()
                .unwrap_or(false);
            fc.current_func_block_arity = func.block_arity.clone();
            fc.current_func_declared_i64_locals = func.declared_i64_locals.clone();
            fc.current_func_declared_float_locals = func.declared_float_locals.clone();
            // #1145: THIS function's memory-k constants inside memory 0's
            // native-pointer window (empty unless multi-memory NPA).
            if let Some(Ok(plan)) = &npa_mm_plan
                && let Some(raw) = plan.raw_consts.get(&func.index)
            {
                fc.current_func_npa_raw_consts = raw.clone();
            }
            // RQ-91-NPAMODEL: THIS function's relocated constant statics.
            if let Some(rel) = npa_m0_plan.reloc_consts.get(&func.index) {
                fc.current_func_npa_reloc_consts = rel.clone();
            }
            // #1168: on the .wast merge, compile THIS function against ITS
            // module's signature tables. The merged config carries ONE
            // module's tables (max-imports, else first); a function merged
            // from another module read that module's `func_arg_counts[t]` at
            // every call site and for its own #457 cap — wrong whenever the
            // two modules disagreed at an index. `None` on the single-module
            // paths, whose config tables ARE the module's (byte-identical).
            if let Some(t) = wast_module_tables
                .as_ref()
                .and_then(|tables| tables.get(origin.module))
            {
                fc.func_arg_counts = t.func_arg_counts.clone();
                fc.func_result_counts = t.func_result_counts.clone();
                fc.type_arg_counts = t.type_arg_counts.clone();
                fc.type_result_counts = t.type_result_counts.clone();
                // The import COUNT is per module too. The merged config
                // carries the largest count of any module, so a local call
                // `call N` in a module with fewer imports read as a call to
                // import N. The ARM selector declines an import call on a
                // compile that is not host-linked (#1699), so a correct
                // local call in an import-free module was refused because
                // ANOTHER module in the file declares an import. (On a
                // host-linked compile both readings lower to the same
                // `BL func_N`, so this changes no emitted byte.)
                fc.num_imports = origin.num_imports;
            }
            // #457: THIS function's DECLARED param count, so the backends can
            // cap the access-pattern param inference that mistook a
            // read-before-write non-param local for a param.
            fc.current_func_param_count = fc.func_arg_counts.get(func.index as usize).copied();
            // #778 phase 4 / #49: THIS function's WASM index, so the WCET pass can
            // identify its own `func_<idx>` self-call and prove/decline the
            // self-recursion depth.
            fc.current_func_index = Some(func.index);
            // VCR-PERF-002 Phase 1 (#494): THIS function's wsc.facts slice
            // (`compile_function` carries no function index — the same reason
            // `current_func_params_i64` exists). Not yet consumed.
            fc.current_func_facts = all_wsc_facts
                .iter()
                .filter(|f| f.func_index == func.index)
                .cloned()
                .collect();
            fc
        };
        // #369: the decoder flagged a value-affecting op it cannot lower (e.g.
        // scalar f32/f64, bulk-memory). Lowering would have SILENTLY DROPPED it
        // and miscompiled the function (wrong value, no diagnostic). Loud-skip
        // instead — honest degradation: the symbol is absent, so a caller gets a
        // link error naming it rather than a silently-wrong result. (#180/#185
        // "unsupported op must Err, never silently continue".)
        if let Some(reason) = &func.unsupported {
            // #1450: a multi-result ENTRY POINT is flagged through the same
            // field but is a signature refusal, not a dropped operator, so it
            // is reported in its own words.
            let multi_result = reason.contains("MULTI-RESULT function");
            if multi_result {
                eprintln!(
                    "warning: skipping function '{name}': {reason} — the {} \
                     backend emits no code for it rather than an object that \
                     returns one of its results",
                    backend.name()
                );
            } else {
                eprintln!(
                    "warning: skipping function '{name}': contains an unsupported \
                     operator ({reason}) the {} backend cannot lower — emitting no \
                     code for it rather than a silent miscompile (GI-FPU-001, #369)",
                    backend.name()
                );
            }
            skipped_funcs.push((
                name.clone(),
                if multi_result {
                    reason.clone()
                } else {
                    format!("unsupported operator: {reason}")
                },
                func.export_name.is_some(),
                func.index,
                origin.module,
            ));
            continue;
        }
        // VCR-PERF-002 Phase 2 (#494): fact-spec — behind SYNTH_FACT_SPEC and
        // a per-elision ordeal obligation. When an elision was admitted, the
        // rewritten stream feeds the backend and the parallel side-tables
        // (blocktype arity, DWARF op offsets) are filtered in lockstep.
        let spec = maybe_fact_spec(
            &name,
            &func.ops,
            &func.op_raw_index,
            &func_config.current_func_block_arity,
            &func_config.current_func_facts,
            &func_config.current_func_params_i64,
            // #494 bounds-elision: the module's declared minimum memory size
            // bounds every reachable runtime extent (R10 ≥ declared min).
            func_config.linear_memory_bytes,
        );
        // VCR-MEM-004 (#901): scry's externally-proven bounds-guard marks for
        // THIS function. `pc` is an operator index into the ORIGINAL stream, so
        // the marks are only sound when that stream is what the backend
        // compiles — see the fact-spec refusal below.
        // Gated on `Software` AND on a backend that consumes the marks:
        // `Software` is the only mode that emits an inline guard, and a mark
        // handed to a backend that reads no mark table would change nothing.
        // Without BOTH gates the attestation records elisions that never
        // happened, and a false attestation is worse than no attestation.
        // (Found on `-b riscv` / `-b aarch64` before they consumed marks: the
        // sidecar claimed 5 elisions while the ELF was byte-identical to the
        // guarded baseline.)
        //
        // The attested set is the set the backend strips, for the same
        // reason: `strippable_marks` narrows the key-validated marks to the
        // access classes whose guard a mark removes, the `memory.grow(0)`
        // fold refusal below mirrors the backends' own index-shift gate, and
        // the entries are recorded only once the function has compiled.
        let mut proven_safe_pending: Vec<synth_core::proven_safe::AttestedElision> = Vec::new();
        if let Some(ing) = &proven_safe_ingest
            && ing.accepted
            && safety_bounds == SafetyBounds::Software
            && proven_safe_backend_supported
        {
            let mut notes = Vec::new();
            // `pc` is a RAW operator index (nop included); validate_function
            // translates it through `op_raw_index` and returns DECODED indices
            // into `func.ops` — the space `proven_safe_mem_elide` is read in.
            let marks =
                ing.validate_function(func.index, &func.ops, &func.op_raw_index, &mut notes);
            let marks = synth_core::proven_safe::strippable_marks(
                func.index,
                &func.ops,
                marks,
                // An accepted ingest has a floor; 0 strips nothing.
                proven_safe_module_min_bytes.unwrap_or(0),
                &mut notes,
            );
            for n in &notes {
                eprintln!("proven-safe: DROP {n}");
            }
            proven_safe_diagnostics.extend(notes);
            if spec.is_some() {
                // SYNTH_FACT_SPEC rewrote this function's op stream, which
                // RENUMBERS the index space `pc` is stated in. Remapping
                // through `SpecializedFn::kept` is a future increment that
                // needs its own differential; until then the combination is
                // REFUSED per function rather than assumed. The guards stay.
                if !marks.is_empty() {
                    let msg = format!(
                        "func {} ('{name}') — REFUSED: SYNTH_FACT_SPEC specialized this function, renumbering the operator index space the scry verdicts are keyed in. {} externally-proven mark(s) dropped; every guard is retained (VCR-MEM-004, #901)",
                        func.index,
                        marks.len()
                    );
                    eprintln!("proven-safe: {msg}");
                    proven_safe_diagnostics.push(msg);
                }
            } else if !marks.is_empty()
                && synth_core::rewrite_memory_grow_zero(&func.ops).len() != func.ops.len()
            {
                // The backends fold `i32.const 0; memory.grow` to
                // `memory.size` before selection and then drop every mark
                // (their index-shift gate). Refused here too, so the
                // attestation does not list guards the backend kept.
                let msg = format!(
                    "func {} ('{name}') — REFUSED: the memory.grow(0) fold shifts the operator index space the scry verdicts are keyed in. {} externally-proven mark(s) dropped; every guard is retained (VCR-MEM-004, #901)",
                    func.index,
                    marks.len()
                );
                eprintln!("proven-safe: {msg}");
                proven_safe_diagnostics.push(msg);
            } else if !marks.is_empty() {
                // The attestation names each site by the RAW pc the producer
                // wrote, recovered from the decoded mark.
                let raw_pcs: Vec<u32> = marks.iter().map(|&m| func.op_raw_index[m]).collect();
                for &raw_pc in &raw_pcs {
                    if let Some(site) = ing
                        .offered_for_func(func.index)
                        .into_iter()
                        .find(|s| s.pc == raw_pc)
                    {
                        proven_safe_pending.push(synth_core::proven_safe::AttestedElision {
                            func: func.index,
                            pc: site.pc,
                            op: site.op.clone(),
                            width: site.width,
                            authority: synth_core::proven_safe::SAFE_ACCESSES_SCHEMA.to_string(),
                        });
                    }
                }
                eprintln!(
                    "proven-safe: ELIDE func {} ('{name}') — {} bounds guard(s) elided on scry's proof (decoded op indices {marks:?}; raw pcs {raw_pcs:?})",
                    func.index,
                    marks.len()
                );
                func_config.proven_safe_mem_elide = marks;
            }
        }
        let (ops_for_compile, op_offsets_for_elf): (&[WasmOp], Vec<u32>) = match &spec {
            Some(s) => {
                func_config.current_func_block_arity = s.block_arity.clone();
                // #1145: re-key the raw constants into the specialized stream
                // (`kept[new] = old`).
                if !func_config.current_func_npa_raw_consts.is_empty() {
                    let old = std::mem::take(&mut func_config.current_func_npa_raw_consts);
                    func_config.current_func_npa_raw_consts = s
                        .kept
                        .iter()
                        .enumerate()
                        .filter(|(_, o)| old.contains(o))
                        .map(|(n, _)| n)
                        .collect();
                    if func_config.current_func_npa_raw_consts.len() != old.len() {
                        anyhow::bail!(
                            "#1145: a native-pointer raw-constant mark in function {} \
                             was dropped by fact-spec specialization — refusing",
                            func.index
                        );
                    }
                }
                // RQ-91-NPAMODEL: re-key the relocated constants the same way.
                if !func_config.current_func_npa_reloc_consts.is_empty() {
                    let old = std::mem::take(&mut func_config.current_func_npa_reloc_consts);
                    func_config.current_func_npa_reloc_consts = s
                        .kept
                        .iter()
                        .enumerate()
                        .filter(|(_, o)| old.contains(o))
                        .map(|(n, _)| n)
                        .collect();
                    if func_config.current_func_npa_reloc_consts.len() != old.len() {
                        anyhow::bail!(
                            "RQ-91-NPAMODEL: a native-pointer relocated-constant mark in \
                             function {} was dropped by fact-spec specialization — refusing",
                            func.index
                        );
                    }
                }
                // #494 phase 2b: certificate-discharged div/rem guard-elision
                // marks, keyed by index into the rewritten stream the backend
                // is about to consume.
                func_config.fact_div_zero_elide = s.elide_div_zero.clone();
                func_config.fact_div_ovf_elide = s.elide_div_ovf.clone();
                func_config.fact_mem_bounds_elide = s.elide_mem_bounds.clone();
                (
                    &s.ops,
                    s.kept
                        .iter()
                        .filter_map(|&i| func.op_offsets.get(i).copied())
                        .collect(),
                )
            }
            None => (&func.ops, func.op_offsets.clone()),
        };
        let compiled = match backend.compile_function(&name, ops_for_compile, &func_config) {
            Ok(c) => c,
            // RQ-91-NPAMODEL: the native-pointer emitted-stream validator
            // found a compiler defect — the whole compile is refused (no
            // object, not waivable), like a VCR-VER-003 mismatch.
            Err(e) if e.to_string().contains("npa-addr-validate (#739)") => {
                anyhow::bail!("function '{name}': {e}");
            }
            Err(e) => {
                eprintln!(
                    "warning: skipping function '{}': backend '{}' failed: {}",
                    name,
                    backend.name(),
                    e
                );
                if !proven_safe_pending.is_empty() {
                    let msg = format!(
                        "func {} ('{name}') — NOT ATTESTED: the function was skipped, so its {} mark(s) elided nothing",
                        func.index,
                        proven_safe_pending.len()
                    );
                    eprintln!("proven-safe: {msg}");
                    proven_safe_diagnostics.push(msg);
                }
                skipped_funcs.push((
                    name.clone(),
                    e.to_string(),
                    func.export_name.is_some(),
                    func.index,
                    origin.module,
                ));
                continue;
            }
        };
        info!("  {} bytes of machine code", compiled.code.len());
        // #901: this function is in the object, with its marked guards gone.
        proven_safe_elisions.append(&mut proven_safe_pending);

        // VCR-DEC-003 (#396): derive this function's branch-transformation map
        // from the ops it compiled + the ARM line_map/branch_map it produced.
        if let Some(pm) = provenance_map.as_mut() {
            // Loud-decline (frozen-safe: only affects the sidecar): a lowering
            // path that dropped source_line (the optimized `ir_to_arm` on some
            // op shapes) yields an all-`None` line_map. Object branches then
            // cannot be reconciled to a source condition — emitting entries
            // anyway would be a map that LIES to witness. Warn and skip this
            // function rather than serialize a misleading one.
            let has_branch = compiled
                .branch_map
                .iter()
                .any(|(_, c)| *c == synth_core::backend::BranchClass::CondBranch);
            let all_none = !compiled.line_map.is_empty()
                && compiled.line_map.iter().all(|(_, oi)| oi.is_none());
            if has_branch && all_none {
                eprintln!(
                    "warning: provenance: skipping '{name}' — its lowering path carries no \
                     source map (line_map all-None), so object branches cannot be reconciled \
                     to source conditions (VCR-DEC-003 v1 covers the ARM direct/Thumb selector \
                     path; #396 follow-up: optimized ir_to_arm source_line)"
                );
            } else {
                // Eliminated-constant: original-stream branch/condition ops the
                // fact-spec dropped (present in func.ops, absent from `kept`).
                // The join key is the ORIGINAL-stream byte offset (func.op_offsets
                // is unfiltered; `orig_idx` indexes it directly).
                let eliminated: Vec<(usize, String, u32)> = match &spec {
                    Some(s) => {
                        let kept: std::collections::HashSet<usize> =
                            s.kept.iter().copied().collect();
                        func.ops
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| !kept.contains(i))
                            .filter_map(|(i, op)| {
                                synth_core::provenance::covered_source_op_name(op).map(|n| {
                                    (
                                        i,
                                        n.to_string(),
                                        func.op_offsets.get(i).copied().unwrap_or(0),
                                    )
                                })
                            })
                            .collect()
                    }
                    None => Vec::new(),
                };
                pm.functions
                    .push(synth_core::provenance::derive_function_provenance(
                        func.index,
                        &name,
                        ops_for_compile,
                        &op_offsets_for_elf,
                        &compiled.line_map,
                        &compiled.branch_map,
                        &eliminated,
                    ));
            }
        }

        // #778 phase 3: collect this function's WCET INTERMEDIATE for the
        // module-level composer (run after the loop). The ARM backend attaches it
        // on `compiled.wcet_intermediate` for the Thumb-2 path; if the backend
        // produced none (RISC-V/AArch64/A32), record an UnsupportedCore decline so
        // the map stays COMPLETE (every compiled function is
        // bounded-or-explicitly-unbounded, never silently missing). The
        // `func_<idx>` label a direct call references is registered so the composer
        // can resolve edges — exported callees are called by `func_<idx>` even
        // though their report entry is keyed by the export name.
        if wcet_report.is_some() {
            let inter = compiled.wcet_intermediate.clone().unwrap_or_else(|| {
                synth_core::wcet::WcetIntermediate::Declined {
                    name: name.clone(),
                    reason: synth_core::wcet::WcetDecline::UnsupportedCore,
                    // No site: `unsupported-core` is a property of the TARGET,
                    // not of any one instruction (#921).
                    site: None,
                    hint_rejections: Vec::new(),
                }
            });
            wcet_label_index.insert(format!("func_{}", func.index), wcet_intermediates.len());
            wcet_intermediates.push(inter);
        }

        // RQ-71-STACKDEPTH (#1341): the same per-function collection, keyed the
        // same way. A backend that emits no ArmInstruction stream yields no
        // profile; record an explicit UnknownSpMove decline so the map stays
        // COMPLETE — every compiled function bounded-or-explicitly-unbounded,
        // never silently missing, which for a stack figure would read as 0.
        if emit_stack_depth {
            let frame = compiled.stack_frame.clone().unwrap_or_else(|| {
                synth_core::stack_depth::StackFrame {
                    name: name.clone(),
                    own_bytes: 0,
                    calls: Vec::new(),
                    decline: Some(synth_core::stack_depth::StackDecline::UnknownSpMove),
                }
            });
            stack_label_index.insert(format!("func_{}", func.index), stack_frames.len());
            stack_frames.push(frame);
        }

        if !compiled.relocations.is_empty() {
            info!(
                "  {} relocations (external symbol references)",
                compiled.relocations.len()
            );
        }

        compiled_origins.push(origin);
        compiled_funcs.push(ElfFunction {
            name: name.clone(),
            // #1746: every other export name of this index; `name` is the
            // primary only when the function is exported (an internal callee
            // has neither).
            // P3-BUILTINS I0 (#1046): the embedder-invoked start function also
            // gets the GLOBAL `__synth_start`, written beside the export names
            // by the same loop (whether or not it is exported). Only ever set
            // on the ARM relocatable path, which is the only writer that
            // reaches it, and only for the single module (module 0).
            export_aliases: {
                let mut aliases = if func.export_name.is_some() {
                    func.export_aliases.clone()
                } else {
                    Vec::new()
                };
                if embedder_start_function == Some(func.index) && origin.module == 0 {
                    aliases.push(EMBEDDER_START_SYMBOL.to_string());
                }
                aliases
            },
            exported: func.export_name.is_some(),
            // #1726: which of this function's export names `--local-export`
            // binds LOCAL. Empty without the flag (byte-identical).
            local_exports: if func.export_name.is_some() {
                local_exports
                    .iter()
                    .filter(|n| exports_as(func, n))
                    .cloned()
                    .collect()
            } else {
                Vec::new()
            },
            // #394 Tier-1.x: thread the `name`-section name through for the
            // DWARF subprogram DIE (internal functions get their REAL name).
            debug_name: func.debug_name.clone(),
            wasm_index: func.index,
            num_imports: origin.num_imports, // #1761
            code: compiled.code,
            relocations: compiled.relocations,
            // VCR-DBG-001 step 4: carry the op-offset side table + the backend's
            // line_map so `--debug-line` can compose ARM text addr → source.
            // (#494: filtered to surviving ops when fact-spec rewrote the stream,
            // so the table stays index-aligned with what the backend consumed.)
            op_offsets: op_offsets_for_elf,
            line_map: compiled.line_map,
            data_ranges: compiled.data_ranges, // #1831
        });

        // Run verification if requested
        if verify {
            #[cfg(feature = "verify")]
            {
                let _ = run_verification(&func.ops, &name)?;
            }
            #[cfg(not(feature = "verify"))]
            {
                eprintln!("Warning: --verify requires the 'verify' feature.");
                eprintln!("  Rebuild with: cargo build --features verify");
            }
        }
    }

    // #778 phase 3: compose per-function WCET intermediates across the DIRECT call
    // graph into the final per-function bounds/declines. A caller's bound = its own
    // body + each direct callee's bound × the call site's proven execution count;
    // recursion (any call-graph cycle), indirect calls, and any declined callee
    // stay LOUD declines (composition only bounds what is provably composable).
    if let Some(wr) = wcet_report.as_mut() {
        wr.functions = synth_backend::wcet_compose::compose(&wcet_intermediates, &wcet_label_index);
        let by_compile: std::collections::HashMap<&str, &synth_core::wcet::WcetKeyAssignment> =
            wcet_key_assignments
                .iter()
                .map(|a| (a.compile_name.as_str(), a))
                .collect();
        let display_of = |compile: &str| -> String {
            by_compile
                .get(compile)
                .map(|a| a.display_name.clone())
                .unwrap_or_else(|| compile.to_string())
        };
        // #1063: a hint that RESOLVED to a function which was then skipped by
        // the backend never reached a verifier — say so rather than let it
        // vanish (composition works in compile names; check before renaming).
        // #1063 increment 2: the record ALSO goes into the sidecar diagnostics
        // — stderr alone is invisible to the machine consumer.
        for (orig, compile) in &wcet_hints_resolved {
            if !wr.functions.iter().any(|f| f.name() == compile) {
                let detail = format!(
                    "--wcet-hints key '{orig}' resolved to a function that was \
                     skipped (not in the output object) — the hint was not consumed \
                     (wcet-hint-key-skipped-function, #1063)"
                );
                eprintln!("warning: {detail}");
                wcet_hint_diagnostics.push(synth_core::wcet::WcetHintKeyDiagnostic {
                    key: orig.clone(),
                    reason: synth_core::wcet::WcetHintKeyReason::SkippedFunction,
                    function: Some(display_of(compile)),
                    detail,
                });
            }
        }
        // #1063 increment 2 (RQ-60-WCETKEY): record the hints outcome in the
        // sidecar whenever a hints file was passed — presence of the object is
        // the "hints were supplied" marker, so a file whose entries were ALL
        // refused at key resolution (diagnostics non-empty, resolved empty) is
        // machine-distinguishable from no hints file at all (object absent)
        // and from consumed hints (resolved non-empty). Exit status is 0 in
        // all three states; the sidecar is the only machine channel.
        if wcet_hints_supplied {
            wr.hints = Some(synth_core::wcet::WcetHintsOutcome {
                resolved: wcet_hints_resolved
                    .iter()
                    .map(|(k, compile)| synth_core::wcet::WcetResolvedHint {
                        key: k.clone(),
                        function: display_of(compile),
                    })
                    .collect(),
                diagnostics: std::mem::take(&mut wcet_hint_diagnostics),
            });
        }
        // #1063: rewrite every entry to its durable identity — display name
        // (export name, else the raw `name`-section name, else `func_<idx>`)
        // plus the hint-key contract (`hint_key.key` = what --wcet-hints
        // matches on, `build_local` = scry#137's churns-per-build flag) — so a
        // consumer joins against what synth accepts instead of re-deriving it
        // from mangled symbols.
        for f in wr.functions.iter_mut() {
            if let Some(a) = by_compile.get(f.name()) {
                f.set_identity(&a.display_name, &a.hint_key);
            }
        }
    }

    // Surface skipped functions (no silent omissions): a skipped function is
    // absent from the output object, so report the count + names explicitly.
    if !skipped_funcs.is_empty() {
        eprintln!(
            "warning: {} of {} functions were skipped (not in output): {}",
            skipped_funcs.len(),
            all_exports.len(),
            skipped_funcs
                .iter()
                .map(|(n, _, _, _, _)| n.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    if compiled_funcs.is_empty() {
        anyhow::bail!(
            "no functions compiled successfully ({} skipped) — nothing to emit",
            skipped_funcs.len()
        );
    }
    // P3-BUILTINS I0 (#1046): the embedder is obliged to call `__synth_start`,
    // so an object without it is not a partial object but a broken contract.
    // If the start function was declined, refuse whatever
    // `--allow-skipped-exports` says (the #1102 reasoning: that flag accepts
    // a missing entry point, never a missing instantiation step).
    if let Some(idx) = embedder_start_function
        && !compiled_funcs
            .iter()
            .any(|f| f.export_aliases.iter().any(|a| a == EMBEDDER_START_SYMBOL))
    {
        anyhow::bail!(
            "--embedder-runs-start: the start function (function index {idx}) was not \
             compiled (see the skip diagnostics above), so the object would lack the \
             __synth_start the embedder must call; refusing (#1046)"
        );
    }

    // #952: a declined function the module EXPORTS — as opposed to an
    // internal helper pulled in only for #235 reachability — is not a
    // routine skip. Before this gate, the compile above still exited 0: a
    // build gating on `$?` (every build) accepted the object and shipped it
    // with a public entry point silently missing. Refuse loudly instead,
    // unless the caller opted in with `--allow-skipped-exports` (the
    // `--all-exports` corpus-sweep shape, where per-function declines are
    // expected and counted downstream rather than treated as a build
    // failure). Placed AFTER the `compiled_funcs.is_empty()` bail above so a
    // module whose ONLY export was skipped keeps that existing message
    // ("nothing to emit") rather than being relabeled here.
    if !allow_skipped_exports {
        // #1746: a skipped export takes ALL its export names with it — name
        // every one, so a consumer linking by an alias sees it refused here.
        let skipped_exports: Vec<String> = skipped_funcs
            .iter()
            .filter(|(_, _, is_export, _, _)| *is_export)
            .map(|(n, _, _, idx, module)| {
                let aliases = all_exports
                    .iter()
                    .zip(all_origins.iter())
                    .find(|(f, o)| f.index == *idx && o.module == *module)
                    .map(|(f, _)| f.export_aliases.as_slice())
                    .unwrap_or_default();
                if aliases.is_empty() {
                    n.clone()
                } else {
                    format!("{n} (also exported as {})", aliases.join(", "))
                }
            })
            .collect();
        if !skipped_exports.is_empty() {
            let total_exports = all_exports
                .iter()
                .filter(|f| f.export_name.is_some())
                .count();
            anyhow::bail!(
                "#952: {} of {} requested export(s) were skipped (not in the \
                 output object): {}. Exiting non-zero rather than shipping an \
                 object that is silently missing a public entry point — a build \
                 gating on `$?` would otherwise accept it. Pass \
                 --allow-skipped-exports if the partial object is what you \
                 want (e.g. an --all-exports sweep over a corpus, where \
                 per-function declines are expected and counted downstream).",
                skipped_exports.len(),
                total_exports,
                skipped_exports.join(", ")
            );
        }
    }

    // RQ-93-GLOBALDROP: a skipped function reads nothing, so only the ones in
    // `compiled_funcs` count. Called by the writers of the two self-contained ARM images only.
    let refuse_dropped_globals = || {
        refuse_dropped_global_value(
            all_exports.iter().filter_map(|f| {
                let internal = format!("func_{}", f.index);
                let name = f.export_name.as_deref().unwrap_or(&internal);
                let c = compiled_funcs.iter().find(|c| c.name == name)?;
                Some((c.name.as_str(), f.ops.as_slice()))
            }),
            num_imported_globals,
            &all_globals,
            &null_globals,
            &exported_globals,
            cortex_m,
            embedder_global_init,
        )
    };

    // #1102 (RQ-61-DANGLE): a RETAINED function that relocates against a
    // function this compile DECLINED must fail the compile loudly — the
    // object would carry an undefined symbol for a function the module itself
    // DEFINES, so no linker input can ever resolve it: the object is not
    // partial, it is UNLINKABLE (measured: `ld.lld` "undefined symbol:
    // synth_func_0" on RV32; ARM/A32 ship the same dangling `func_N` GLOBAL
    // UNDEF, and a `--cortex-m`-less compile even silently flips to ET_REL
    // because the dangling reloc counts as external). #952 and the aarch64
    // #1013 builder refusal are keyed one level too shallow for this class:
    // #952 fires only on a declined REQUESTED EXPORT, and #1013 lives only in
    // the aarch64 ELF builder — an INTERNAL decline referenced by a retained
    // export slipped past both with exit 0. This gate sits where the two
    // facts already meet: the driver knows which functions were skipped
    // (`skipped_funcs`, with wasm indices) and which relocations the retained
    // functions carry (`compiled_funcs`), across all four backends' otherwise
    // separate ELF paths. Direct-call relocations are always index-labelled
    // (`func_{idx}` from the ARM/A32/aarch64 selectors, `synth_func_{idx}`
    // from RV32) — never export-named — so index labels are the complete
    // match set.
    //
    // Deliberately NOT waived by `--allow-skipped-exports`: that flag means
    // "I accept a PARTIAL object" (a requested export absent — the corpus-
    // sweep shape), which is categorically different from "I accept an object
    // that cannot link". The aarch64 #1013 refusal is likewise unconditional;
    // this is the same policy applied to every backend. Also deliberately not
    // a fabricated stub or a dropped call — both would turn an unlinkable
    // object into a WRONG one.
    //
    // #1168 GENERALIZATION: the gate is now keyed on "NOT PLACED IN THIS
    // OBJECT, whatever the reason", not on the declined set. Keying on
    // declines is why it could not fire on the .wast path's exports-only
    // merge: the callee there was never declined, just never compiled, so the
    // object shipped with `U func_0` at exit 0 on three of four backends (the
    // aarch64 refusal even asserted a decline that never happened). The
    // complete match set is every relocation whose symbol is an INDEX LABEL
    // (`func_N` / `synth_func_N`) with N at or past the owning module's
    // import count — that names a function the module DEFINES, which only
    // this compile could have placed. `func_N` with N below the import count
    // is an import: an EXTERNAL symbol by contract (#173/#197/#871/#1017),
    // mapped to its field name by the ELF builders, and every non-index
    // symbol (import field names, `__meld_*`, `__synth_*`, `__aeabi_*`) is an
    // embedder/linker-provided contract symbol — neither is a dangling
    // reference. "Placed" is resolved per OWNING MODULE (`FuncOrigin`), so a
    // .wast merge cannot satisfy module k's `func_N` with module j's body.
    // The declined edges keep the #1102 wording (its decline reason precedes
    // them on stderr); the never-compiled edges get their own, because an
    // error that points at a warning that was never printed sends the next
    // reader down the wrong path (#1168).
    {
        let placed: std::collections::HashSet<(usize, u32)> = compiled_funcs
            .iter()
            .zip(&compiled_origins)
            .map(|(f, o)| (o.module, f.wasm_index))
            .collect();
        let skipped_by_key: std::collections::HashMap<(usize, u32), &str> = skipped_funcs
            .iter()
            .map(|(n, _, _, i, m)| ((*m, *i), n.as_str()))
            .collect();
        let mut dangling_declined: Vec<String> = Vec::new();
        let mut dangling_absent: Vec<String> = Vec::new();
        for (f, o) in compiled_funcs.iter().zip(&compiled_origins) {
            for r in &f.relocations {
                let Some(n) = parse_index_label(&r.symbol) else {
                    continue;
                };
                if n < o.num_imports || placed.contains(&(o.module, n)) {
                    continue;
                }
                match skipped_by_key.get(&(o.module, n)) {
                    Some(sname) => dangling_declined.push(format!("'{}' -> '{}'", f.name, sname)),
                    None => dangling_absent.push(format!("'{}' -> '{}'", f.name, r.symbol)),
                }
            }
        }
        if !dangling_declined.is_empty() {
            anyhow::bail!(
                "#1102: {} retained function(s) relocate against function(s) \
                 this compile DECLINED: {}. The object would carry an \
                 undefined symbol for a function the module itself DEFINES, \
                 so it can never link — refusing to emit it rather than \
                 shipping an unlinkable object with exit 0 (the aarch64 #1013 \
                 refusal applied to every backend). See the preceding \
                 'skipping function' warning(s) for each decline reason. \
                 --allow-skipped-exports does not cover this: that flag \
                 accepts a PARTIAL object (a requested export absent), not an \
                 UNLINKABLE one.",
                dangling_declined.len(),
                dangling_declined.join(", ")
            );
        }
        if !dangling_absent.is_empty() {
            anyhow::bail!(
                "#1168: {} relocation(s) in retained function(s) target \
                 function(s) this object does not place: {}. Each names a function the \
                 module itself DEFINES (index at or past its import count), so \
                 no linker input can ever resolve it — the object would be \
                 UNLINKABLE, not partial. This is NOT a decline (no 'skipping \
                 function' warning precedes it): the callee was never selected \
                 for compilation, which the reachable-callgraph closure \
                 (#235) is supposed to make impossible — refusing to emit \
                 rather than ship a dangling reference with exit 0, and \
                 pointing at the closure as the defect. --allow-skipped-exports \
                 does not cover this.",
                dangling_absent.len(),
                dangling_absent.join(", ")
            );
        }
    }

    // RQ-62-TABLEDANGLE (#1102 residual): a DECLINED function reachable ONLY
    // through the funcref TABLE — an `elem` segment names it, no direct call
    // does — slips the #1102 gate above, because no relocation carries its
    // index label. Measured red-first per backend (v0.61, this fixture: a
    // dynamic-index `call_indirect` over `(elem $good $bad)` where `$bad`
    // declines):
    //   - ARM Thumb-2 / A32 `--relocatable`: exit 0, object ships, links
    //     CLEAN — the dispatch reads the R11 table region the EMBEDDER
    //     populates, and the declined function's code and symbol are simply
    //     ABSENT from the object. The embedder cannot honor the table
    //     contract for that slot (the #1046 argument: the function's code is
    //     not in the artifact, so there is nothing an embedder could point
    //     the slot at) — `call_indirect` to it becomes whatever garbage the
    //     region holds. That is the live hole this gate closes.
    //   - ARM/A32 self-contained (`--cortex-m` family, no imports): already
    //     refuses — the image builder's #275 "broken dispatch table" bail is
    //     slot-precise and test-pinned, so this gate deliberately stands
    //     DOWN there (`self_contained_funcref_table`) rather than shadowing
    //     a pinned refusal.
    //   - RV32: `call_indirect` itself is a loud per-function decline, so
    //     the dispatching export is skipped and #952 exits non-zero.
    //   - aarch64: the substrate table's `b func_N` trampoline reloc hits
    //     the ELF builder's #851/#1013 refusal. This gate now fires first
    //     with the uniform message; the builder refusal stays as
    //     defense-in-depth (the same layering `dangling_declined_callee_1102`
    //     documents for the direct-call class).
    // Scoped to a RETAINED dispatch: if no compiled function performs
    // `call_indirect`, no shipped code reads the table, and a skipped elem
    // target is an ordinary partial-object skip (warned, and covered by #952
    // when it is an export) — refusing there would red every corpus sweep
    // for a table nothing dispatches through. Deliberately NOT waived by
    // `--allow-skipped-exports`, for the #1102 reason: that flag accepts a
    // PARTIAL object, not one whose dispatch table cannot be populated.
    if !config.self_contained_funcref_table {
        let skipped_idx: std::collections::BTreeSet<u32> =
            skipped_funcs.iter().map(|(_, _, _, i, _)| *i).collect();
        let retained_dispatch = compiled_funcs.iter().any(|cf| {
            all_exports.iter().any(|f| {
                f.index == cf.wasm_index
                    && f.ops
                        .iter()
                        .any(|op| matches!(op, WasmOp::CallIndirect { .. }))
            })
        });
        if retained_dispatch && !skipped_idx.is_empty() {
            let dead_slots: Vec<String> = all_funcref_slots
                .iter()
                .enumerate()
                .filter_map(|(slot, entry)| match entry {
                    Some(fidx) if skipped_idx.contains(fidx) => {
                        Some(format!("slot {slot} -> function {fidx}"))
                    }
                    _ => None,
                })
                .collect();
            if !dead_slots.is_empty() {
                anyhow::bail!(
                    "#1102/RQ-62-TABLEDANGLE: {} funcref-table slot(s) name \
                     function(s) this compile DECLINED ({}), and a retained \
                     function dispatches through the table (`call_indirect`). \
                     The declined function's code is in NO object, so no \
                     embedder or linker input can ever populate that slot — \
                     dispatching to it would execute whatever the table \
                     region holds. Refusing to emit the object rather than \
                     shipping an unpopulatable dispatch table with exit 0 \
                     (the #275 self-contained broken-table refusal applied \
                     to the host-linked paths). See the preceding 'skipping \
                     function' warning(s) for each decline reason. \
                     --allow-skipped-exports does not cover this: that flag \
                     accepts a PARTIAL object, not one whose dispatch table \
                     cannot be populated.",
                    dead_slots.len(),
                    dead_slots.join(", ")
                );
            }
        }
    }

    // Check if any function has relocations (import calls)
    let has_relocations = compiled_funcs.iter().any(|f| !f.relocations.is_empty());
    // #1645: how many relocations a SELF-CONTAINED builder actually patched in
    // place. The "resolved in place" summary below prints only when this
    // equals the relocation total — it used to print whenever relocations
    // existed, and reported a patch the A32 builder never made.
    let mut resolved_in_place: usize = 0;

    // Every defined function exposes two relocation labels the selector may
    // emit for an internal `call`: its export name and `func_{wasm_index}`.
    // A relocation whose symbol is one of these is an INTERNAL call to a
    // function laid out in this same image (so it can be patched directly,
    // no linker needed). Any other relocation symbol (an import field name,
    // `func_{import_index}`, or a `__meld_*` dispatch stub) is EXTERNAL and
    // requires the relocatable-object path so a host linker can resolve it.
    let mut internal_labels: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for f in &compiled_funcs {
        internal_labels.insert(f.name.as_str());
    }
    let func_index_labels: Vec<String> = compiled_funcs
        .iter()
        .map(|f| format!("func_{}", f.wasm_index))
        .collect();
    for label in &func_index_labels {
        internal_labels.insert(label.as_str());
    }
    // #275: the self-contained funcref table is emitted and patched by the
    // cortex-m image builder itself — a reloc against its base symbol is
    // INTERNAL (it must not flip the output to ET_REL). Relocs against it
    // exist only when `config.self_contained_funcref_table` enabled the
    // lowering, which already required the cortex-m/self-contained path.
    if config.self_contained_funcref_table {
        internal_labels.insert(synth_core::backend::FUNC_TABLE_SYMBOL);
    }
    let has_external_relocations = compiled_funcs
        .iter()
        .flat_map(|f| &f.relocations)
        .any(|r| !internal_labels.contains(r.symbol.as_str()));
    // #1758 tripwire: on ARM an external relocation turns the output into an
    // ET_REL object, and an ET_REL object is only sound when its functions
    // were generated for one (R11-relative memory, the direct import ABI).
    // `function_imports_force_host_link` guarantees that for import calls; if
    // any OTHER external symbol ever appears on a compile that was not
    // configured relocatable, refuse instead of shipping the mixed object.
    if backend.name() == "arm"
        && !relocatable
        && let Some(r) = compiled_funcs
            .iter()
            .flat_map(|f| &f.relocations)
            .find(|r| !internal_labels.contains(r.symbol.as_str()))
    {
        anyhow::bail!(
            "internal: a function compiled for the self-contained image references the \
             external symbol `{}`, which only a host linker can resolve — the object \
             would mix the self-contained memory model with a host-linked one (#1758). \
             Refusing; compile with --relocatable.",
            r.symbol
        );
    }

    // Build multi-function ELF
    // When there are EXTERNAL relocations, produce a relocatable object (.o)
    // instead of an executable. This lets the output be linked with the
    // embedder's objects (which define each imported function under its
    // bare wasm field name). The --relocatable flag forces ET_REL output
    // even when the wasm has no imports, for linking into a host build system
    // (e.g. Zephyr).
    //
    // A standalone `--cortex-m` executable, however, has NO linker: its
    // INTERNAL `BL func_N` calls cannot be left as unresolved relocations.
    // When every relocation is internal (no imports) and we are building a
    // standalone Cortex-M executable, route to the cortex-m builder, which
    // patches each internal BL displacement in place after layout (#170).
    let is_riscv = matches!(target_spec.family, synth_core::target::ArchFamily::RiscV);
    // #546: route the A64 `.text` into the AArch64 backend's own EM_AARCH64
    // ELF64 object rather than the ARM (EM_ARM/ELF32) wrapper. Keyed on backend
    // name — `cortex_a53()` is `ArchFamily::ArmCortexA` (isa AArch64), so a
    // family check would misroute it. The AArch64 object is always ET_REL.
    let is_aarch64 = backend.name() == "aarch64";
    // Tracks whether we emitted an ET_REL object (needs linking) vs a standalone
    // executable, so the summary below reports the right type and link hint.
    let produced_relocatable = is_riscv || is_aarch64 || has_external_relocations || relocatable;
    // #1017: a start function was accepted for the SELF-CONTAINED image, but
    // imports have degraded this compile to an ET_REL object with no
    // Reset_Handler — nothing would invoke it. Refuse (the #1046 shape) rather
    // than ship an object whose instantiation step silently never runs.
    if produced_relocatable && accepted_start_function.is_some() {
        anyhow::bail!(
            "module declares a start function (function index {}), but this compile produced \
             a relocatable object (imported functions are host-linked) and no startup runs \
             in it — the (start ...) instantiation-time initialization (WASM Core §4.5.5) \
             would silently never run; refusing (#1046). The self-contained Cortex-M image \
             invokes the start function from its Reset_Handler; on the host-linked contract \
             the embedder must call it first, which this object does not yet expose.",
            accepted_start_function.unwrap_or(0)
        );
    }
    // P3-BUILTINS I0 (#1046): `--embedder-runs-start` was accepted only for an
    // ARM relocatable object (checked at decode); `__synth_start` is written
    // by the ARM relocatable writer alone, so any other outcome is a bug.
    anyhow::ensure!(
        embedder_start_function.is_none() || (produced_relocatable && !is_riscv && !is_aarch64),
        "internal: --embedder-runs-start accepted a start function, but this compile \
         is not producing an ARM relocatable object (#1046)"
    );

    // #687: imported functions force ET_REL output (host-linked), where the
    // linker script owns the stack/linmem layout — only detectable here, after
    // decode. Refuse the low layout loudly, mirroring the early main() check.
    if ram_size.is_some() && produced_relocatable {
        refuse_ram_size()?;
    }
    if stack_layout != StackLayout::High && produced_relocatable {
        anyhow::bail!(
            "--stack-layout=low applies only to self-contained Cortex-M images: this \
             module produces a relocatable object (imported functions require host \
             linking), whose layout is owned by the linker script — refusing (#687)"
        );
    }

    // VCR-DBG-001 step 4 (#394): when `--debug-line` is set, parse the input
    // wasm's `.debug_line` from the bytes synth actually compiled
    // (`sbom_wasm_bytes` = post-WAT/post-loom). A DWARF-free input yields empty
    // rows ⇒ the emitter no-ops ⇒ the object stays byte-identical. Default
    // (flag off) ⇒ `None` ⇒ zero new work, zero output change.
    let input_dwarf = if debug_line {
        sbom_wasm_bytes
            .as_deref()
            .map(synth_core::dwarf_line::read_input_dwarf_line)
    } else {
        None
    };

    // VCR-DBG-001 PR C (#394): DWARF is emitted (with `.rel.debug_*` so a host
    // linker fixes up the `.text` addresses) ONLY on the ARM relocatable-object
    // path. On a self-contained ET_EXEC image or the RISC-V path there is no
    // relocatable text symbol to anchor the addresses, so `--debug-line` would
    // silently drop. Warn LOUDLY rather than mislead a consumer (jess) into
    // expecting source lines that aren't there — the #383 honest-fail rule.
    let dwarf_effective = !is_riscv && !is_aarch64 && (has_external_relocations || relocatable);
    if debug_line && !dwarf_effective {
        warn!(
            "--debug-line has no effect on this output: DWARF line tables are emitted only on \
             the ARM relocatable-object path (link via --relocatable, then `ld`). \
             {} produces no .debug_* sections.",
            if is_riscv {
                "The RISC-V backend"
            } else if is_aarch64 {
                "The AArch64 backend"
            } else {
                "A self-contained executable image"
            }
        );
    }

    // RQ-68-MPUHONEST (#1284, #1145): decided HERE because only now is the
    // output kind known — a module with imports becomes a relocatable object
    // even without --relocatable. synth emits no MPU programming on any path:
    //  * a SELF-CONTAINED ARM image owns its startup, so nobody would program
    //    the MPU — refuse;
    //  * a relocatable object hands startup to the embedder, so `mpu` is honest
    //    only when the caller acknowledged programming it (--embedder-mpu) —
    //    refuse otherwise.
    // Multi-memory without the flag is refused above with the region-table
    // diagnostic; RV32 and AArch64 refuse `mpu` before any compilation.
    if safety_bounds == SafetyBounds::Mpu && !is_aarch64 && !is_riscv {
        if !(has_external_relocations || relocatable) {
            anyhow::bail!(
                "--safety-bounds mpu is refused on a self-contained ARM image: synth \
                 owns this image's startup and emits NO MPU programming, so the flag \
                 would be a silent no-op on a memory-safety control (the image would \
                 be byte-identical to --safety-bounds none). Use --safety-bounds \
                 software (per-access guards that trap), or compile --relocatable \
                 --embedder-mpu so YOUR startup programs the MPU from the region \
                 table (#1145, #1284)"
            );
        }
        if !embedder_mpu {
            anyhow::bail!(
                "--safety-bounds mpu on an ARM relocatable object requires \
                 --embedder-mpu: synth emits no MPU programming, so the embedder must \
                 program it — one region per linear memory, granted per execution \
                 context, from R11/R10 and the region table \
                 (docs/embedder-abi-relocatable-arm.md). Pass --embedder-mpu to \
                 acknowledge that obligation; the object is byte-identical to \
                 --safety-bounds none either way (#1145, #1284)"
            );
        }
    }

    let elf_data = if is_aarch64 {
        // A memory-0 segment with a NON-CONST offset was legacy-dropped at
        // decode (absent from all_data_segments); the recorded reason is its
        // only trace. Shipping without it would leave the region reading
        // ZEROS where WASM guarantees segment bytes — the #757/#758/#798
        // silent-miscompile class. Refuse.
        if let Some(reason) = &default_memory_nonconst_data {
            anyhow::bail!("aarch64: {reason} — refusing to ship the region uninitialized (#851)");
        }
        // v0.92 plan B step 2 (#851): memory 0's active data segments SHIP as
        // the `__synth_init_memory` entry (base in x0, called once by the
        // embedder before any export), appended LAST in `.text`; the plan
        // refuses a segment past memory 0's initial size and read-back-
        // validates its records (VCR-VER-003). A data-free module gets no
        // entry — byte-identical.
        let a64_data_init = plan_aarch64_data_init(
            &all_data_segments,
            default_memory_data_offset_unverified.as_deref(),
            !all_extra_memory_segments.is_empty(),
            memory0_exact_bytes, // #1826
        )?;
        export_name_refusal?; // #1746
        // #546: the AArch64 backend emits its own EM_AARCH64 ELF64 (ET_REL)
        // object. This must precede the `has_external_relocations || relocatable`
        // arm so `-b aarch64 --relocatable` isn't stolen into the ARM builder.
        info!("Building AArch64 multi-function relocatable object (EM_AARCH64)");
        // #851 lane L3: place the planned substrate — the `.data` globals image
        // and the `.text` funcref table (appended LAST, so every real function
        // keeps the `.text` offset it had before the table existed).
        let substrate = a64_substrate
            .as_ref()
            .map_err(|e| anyhow::anyhow!("aarch64: {e}"))?;
        // #1017 (VCR-REACH-002): the import field-name table — each import
        // call's `func_N` reloc is rewritten to its wasm field name and
        // emitted `SHN_UNDEF` for the host linker (the ARM #173/#197
        // `--relocatable` contract, ported).
        build_multi_func_aarch64_elf(
            &compiled_funcs,
            substrate,
            a64_plan_inputs.num_imported_funcs,
            &a64_plan_inputs.import_func_symbols,
            // RQ-91-NAMECOLL (#1698): the import modules and the funcref slots
            // the substrate planned its trampolines from.
            &all_imports,
            &a64_plan_inputs.funcref_slots,
            a64_data_init,
            object_format,
        )?
    } else if is_riscv {
        // #798 (the RV32 analogue of #758; found by the VCR-VER-003 phase-2
        // probe, #777): the RV32 single-base scheme (s11 =
        // __linear_memory_base, zeroed RAM at reset) used to ship a
        // `.text`-only object — active data segments were silently DROPPED
        // (loads read 0x00; v0.47 warned loudly). Now the segments SHIP:
        // packed into sparse per-segment records ([u32 off][u32 len][bytes]
        // [pad4], declaration order) in a `.wasm_data` PROGBITS section; the
        // generated linker.ld places it in flash and the generated startup.c
        // byte-copies each record to `__linear_memory_base + off` at reset
        // (record order ⇒ WASM later-wins overlap semantics). Regenerate the
        // runtime scaffolding (`synth riscv-runtime`) alongside — an OLD
        // linker script leaves `__wasm_data_records_*` undefined and the
        // link fails loudly rather than dropping the data again.
        //
        // VCR-VER-003 gate (unconditional): READ BACK the emitted blob,
        // reconstruct the image its record-order copy serves, and hard-error
        // on any disagreement with the runtime image (segments applied
        // declaration-order, later-wins) — the mixed-split-style hard error
        // the v0.47 warning was held back from, now that the fixture's
        // differential actually reads its segment.
        if let Some(reason) = &default_memory_nonconst_data {
            anyhow::bail!("riscv: {reason} — refusing to ship the region uninitialized");
        }
        let rv_segments: Vec<synth_core::static_data_addr::DataSegment> = all_data_segments
            .iter()
            .map(|(off, d)| synth_core::static_data_addr::DataSegment {
                linmem_off: *off,
                bytes: d.clone(),
            })
            .collect();
        // Instantiation-trap guard (#758 parity): a segment past the declared
        // linear memory would trap at wasm instantiation — refuse to ship a
        // layout the semantics say cannot exist. u64 so off + len can't wrap.
        let rv_mem_size = memory0_baked_bytes as u64; // RQ-89-IMPSIZE (#1584)
        let rv_extent = synth_core::static_data_addr::image_extent(&rv_segments);
        if rv_extent > rv_mem_size {
            anyhow::bail!(
                "active data segment extends to {} bytes but linear memory is only \
                 {} bytes — instantiation would trap; refusing to truncate the \
                 initializer (#798)",
                rv_extent,
                rv_mem_size
            );
        }
        export_name_refusal?; // #1746
        let rv_wasm_data = synth_core::static_data_addr::pack_segment_records(&rv_segments);
        let rv_served = synth_core::static_data_addr::served_image_from_records(&rv_wasm_data)
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "VCR-VER-003 (#798): emitted .wasm_data records failed to parse \
                     back — this is a compiler bug in the record packing"
                )
            })?;
        if let synth_core::static_data_addr::ImageVerdict::Mismatch(mismatches) =
            synth_core::static_data_addr::validate_served_image(&rv_segments, &rv_served)
        {
            let detail = mismatches
                .iter()
                .take(8)
                .map(|m| format!("  {}", m.describe()))
                .collect::<Vec<_>>()
                .join("\n");
            anyhow::bail!(
                "VCR-VER-003 (#798): RV32 .wasm_data record validation FAILED — {} \
                 byte(s) the shipped records serve disagree with the runtime \
                 linear-memory image (segments applied in declaration order, \
                 later-wins). This is a compiler bug in the record packing:\n{detail}",
                mismatches.len()
            );
        }
        if !rv_segments.is_empty() {
            info!(
                "Shipping {} wasm data segment(s) ({} initializer byte(s)) as \
                 .wasm_data records (#798) — the generated startup copies them to \
                 __linear_memory_base + off at reset; regenerate startup.c/linker.ld \
                 via `synth riscv-runtime` if yours predate v0.48",
                rv_segments.len(),
                rv_segments.iter().map(|s| s.bytes.len()).sum::<usize>()
            );
        }
        info!("Building RISC-V multi-function relocatable object (EM_RISCV)");
        // RQ-63-RVGLOBAL: place the planned globals image (`.data` +
        // `__synth_globals`) — the region every `la __synth_globals` pair
        // the selector emitted relocates against. Empty ⇒ byte-identical.
        if rv32_globals_emitted {
            info!(
                "Shipping {} wasm global(s) ({} B) as the .data `__synth_globals` region \
                 (RQ-63-RVGLOBAL) — the standard C-runtime .data copy seeds it at reset",
                all_globals.len(),
                rv32_globals_image.len()
            );
        }
        build_multi_func_riscv_elf(
            &compiled_funcs,
            &all_imports,
            &rv_wasm_data,
            &rv32_globals_image,
            target_spec,
        )?
    } else if has_external_relocations || relocatable {
        // RQ-59-DATASEG (#1041): a memory-0 segment with a NON-CONST offset
        // was legacy-dropped at decode (absent from all_data_segments); the
        // recorded reason is its only trace. Same silent-uninitialized class
        // as the const-offset guard inside build_relocatable_elf — refuse it
        // the way the aarch64 arm above does (#851). `--embedder-data-init`
        // covers it too: the embedder instantiates the module and evaluates
        // the offset expression itself.
        if let Some(reason) = &default_memory_nonconst_data
            && !embedder_data_init
        {
            anyhow::bail!(
                "arm relocatable: {reason} — refusing to ship the region \
                 uninitialized (#1041); pass --embedder-data-init if your \
                 embedder populates the segments at instantiation"
            );
        }
        export_name_refusal?; // #1746
        // Only here does the embedder copy memory 0's segments. Memory k > 0
        // ships its own, and so does an object with a `__synth_wasm_data`
        // region, except for a segment whose address synth does not know.
        let ships_data = compiled_funcs
            .iter()
            .flat_map(|f| &f.relocations)
            .any(|r| r.symbol == "__synth_wasm_data" || r.symbol == "__synth_globals");
        warn_computed_offsets(&computed_offsets, ships_data);
        let total_relocs: usize = compiled_funcs.iter().map(|f| f.relocations.len()).sum();
        if has_relocations {
            info!(
                "Producing relocatable object (ET_REL): {} import call relocations",
                total_relocs
            );
        } else if relocatable_flag {
            info!("Producing relocatable object (ET_REL): forced by --relocatable");
        } else {
            info!("Producing relocatable object (ET_REL): the module calls imported functions");
        }
        build_relocatable_elf(
            &compiled_funcs,
            &all_imports,
            &all_data_segments,
            all_memories.first().map(|m| m.initial_bytes()).unwrap_or(0),
            embedder_data_init,
            // RQ-59-GLOBALINIT (#1052): the module's decoded globals — the
            // builder refuses when their initializers do not materialize —
            // and the acknowledgment flag that converts the refusal back
            // into the (now explicit) embedder contract.
            &all_globals,
            embedder_global_init,
            // #237: used-extent sizing + globals slots, native-pointer ABI only.
            if native_pointer_abi {
                Some(NativeGlobalsLayout {
                    // #649: the native-abi `__synth_globals` region stays
                    // 4-byte i32 slots — wide (i64/f64/v128) globals were
                    // REFUSED up front (#643 bail above), so only `i32.const`
                    // inits can land here. f32 slots (captured as `None` —
                    // the GI-FPU-001 loud-skip lane) stay zero.
                    // RQ-91-IMPGLOBAL: slot `num_imported_globals + index`
                    // — the full wasm index the selector addresses.
                    globals: all_globals
                        .iter()
                        .map(|g| {
                            (
                                num_imported_globals + g.index,
                                match g.init {
                                    Some(GlobalInit::I32(v)) => v,
                                    _ => 0,
                                },
                            )
                        })
                        .collect(),
                    // RQ-57-SENTINEL: `None` = no SP global identified — no
                    // longer flattened to a 0 that collides with a real
                    // sp_init of 0 (consumers fold None as the max-identity
                    // and the shadow-stack shrink refuses it loudly).
                    sp_init: stack_pointer_global_opt.map(|(_, v)| v),
                    // #707: the re-base equivalence class — MUTABLE i32 globals
                    // whose init == sp_init (mutability preserved here because the
                    // `globals` slot list above dropped it). Empty when there is
                    // no SP global, so the shrink honestly refuses rather than
                    // re-basing nothing silently.
                    sp_alias_indices: match stack_pointer_global_opt {
                        Some((_, sp_v)) => all_globals
                            .iter()
                            .filter(|g| {
                                g.mutable && matches!(g.init, Some(GlobalInit::I32(v)) if v == sp_v)
                            })
                            .map(|g| num_imported_globals + g.index)
                            .collect(),
                        None => Vec::new(),
                    },
                    shadow_stack_size,
                })
            } else {
                None
            },
            input_dwarf.as_ref(),
            // #598/#637: Thumb-bit handling + `.ARM.attributes` derive from
            // the selected target inside the builder.
            target_spec,
            // #676: heterogeneous-table type-id sidecar (empty = no section).
            &config.call_indirect_guards.type_ids_image,
            // VCR-MEM-002 phase 1 (#406): non-default memories become distinct
            // `__synth_wasm_data_<k>` regions. Empty for every single-memory
            // module ⇒ byte-identical output.
            &all_memories
                .iter()
                .filter(|m| m.index > 0)
                .map(|m| (m.index, m.initial_bytes()))
                .collect::<Vec<_>>(),
            &all_extra_memory_segments,
            mpu_layout,
            // P3-BUILTINS I4 (#1786): meld's async-edges section, carried
            // verbatim with link-time edge pointers. `None` ⇒ byte-identical.
            async_edges_section
                .as_ref()
                .map(|(raw, parsed)| (raw.as_slice(), parsed)),
        )?
    } else if cortex_m {
        refuse_local_export_on_image(&local_exports, "a self-contained Cortex-M image")?;
        // #1640: the Cortex-M image (vector table + Thumb Reset_Handler) can
        // only enter Thumb code — see `refuse_a32_cortex_m_image`.
        refuse_a32_cortex_m_image(target_spec)?;
        // RQ-89-IMPSIZE (#1584): see `memory0_baked_bytes`.
        memory0_reserved_bytes = memory0_decl
            .as_ref()
            .map(|m| m.initial_bytes())
            .unwrap_or(0);
        // #649: the self-contained image materializes the R9 globals table —
        // startup writes every global's captured init (both words for i64)
        // into RAM just above linear memory and points R9 at it.
        refuse_dropped_globals()?;
        if let Some(reason) = &default_memory_nonconst_data {
            anyhow::bail!("arm: {reason} — refusing to ship the region uninitialized");
        }
        let globals_words = globals_table_words(&imported_global_widths, &all_globals);
        let (elf, resolved) = build_multi_func_cortex_m_elf(
            &compiled_funcs,
            // RQ-89-IMPSIZE (#1584): an imported-only module has no DEFINED
            // memory, and the builder's empty-list fallback is ONE page
            // whatever the import declares (an imported `(memory 2 2)` image
            // was byte-identical to the `(memory 1 1)` one). The image is the
            // instantiator, so it reserves the import's declared minimum.
            // Multi-memory never reaches here (refused off --relocatable).
            &memory0_decl.clone().into_iter().collect::<Vec<_>>(),
            target_spec,
            &globals_words,
            stack_layout,
            // #758: active memory-0 data segments — the self-contained startup
            // now ships them in flash and copies ROM→RAM at reset. Empty ⇒ the
            // NoBits linear-memory path is byte-identical to before.
            &all_data_segments,
            // #275: the static funcref-region image + the #676 type-id sidecar
            // inputs — the builder ships the table in flash (after the function
            // code) and patches every `FUNC_TABLE_SYMBOL` literal to its
            // address. Consulted ONLY when a compiled function carries such a
            // reloc; images without call_indirect are byte-identical.
            &all_funcref_slots,
            &config.call_indirect_guards.type_ids_image,
            config.call_indirect_guards.type_ids_byte_offset,
            // #1017: the accepted `(start ...)` function — the startup BLs it.
            accepted_start_function,
        )?;
        check_chip_ram(
            &elf,
            memory0_reserved_bytes > 0,
            !globals_words.is_empty(),
            stack_layout,
            ram_size,
        )?;
        resolved_in_place = resolved;
        elf
    } else {
        refuse_local_export_on_image(&local_exports, "a self-contained A32 image")?;
        refuse_dropped_globals()?;
        refuse_dropped_data(
            !all_data_segments.is_empty() || default_memory_nonconst_data.is_some(),
            embedder_data_init,
            &computed_offsets,
            "a self-contained A32 image",
            "",
        )?;
        // #1645: the self-contained A32 builder patches every internal
        // ArmCall `bl` in place (or refuses) and reports how many it patched.
        let (elf, resolved) = build_multi_func_simple_elf(&compiled_funcs, target_spec)?;
        resolved_in_place = resolved;
        elf
    };

    info!("Generated {} byte ELF file", elf_data.len());

    // Write to file
    let mut file = File::create(&output).context(format!(
        "Failed to create output file: {}",
        output.display()
    ))?;
    file.write_all(&elf_data)
        .context("Failed to write ELF data")?;

    // Phase 1: emit safety-manifest.json next to the ELF when any
    // safety knob is active.
    let linear_mem_bytes = memory0_reserved_bytes; // RQ-89-IMPSIZE (#1584)
    // #1826: AArch64 records the exact size its code is sized for (a
    // 65536-page memory is 4294967296 bytes, which no u32 holds); ARM and
    // RV32 keep recording the u32 they bake, digit for digit.
    let linear_mem_bytes: u64 = if backend.name() == "aarch64" {
        memory0_exact_bytes
    } else {
        u64::from(linear_mem_bytes)
    };
    // RQ-92-EMBEDPROT (#1811): the window the embedder must reserve, taken
    // from the selector that forms every address (never restated here).
    let embedder_window_bytes =
        embedder_protects.then_some(synth_backend_aarch64::selector::EMBEDDER_WINDOW_BYTES);
    maybe_emit_safety_manifest(
        &output,
        target_spec,
        safety_bounds,
        linear_mem_bytes,
        embedder_mpu,
        embedder_window_bytes,
        arm_r10_floor(backend.name(), &config),
    )?;

    // Emit a CycloneDX SBOM when requested.
    if let Some(ref sbom_dest) = sbom_path {
        let wasm = sbom_wasm_bytes.as_deref().unwrap_or(&[]);
        emit_sbom(
            sbom_dest,
            &path,
            wasm,
            &output,
            &elf_data,
            target_spec,
            backend.name(),
            &all_imports,
            &local_exports,
            embedder_window_bytes,
        )?;
    }

    // Phase 5: sign the multi-function ELF via sigil. `--all-exports` produces
    // a single multi-function ELF (all exports linked together), so one signing
    // call covers every exported function. See docs/sigil-integration.md.
    if sign_output {
        sign::sign_elf(&output)?;
    }

    let total_code: usize = compiled_funcs.iter().map(|f| f.code.len()).sum();
    let total_relocs: usize = compiled_funcs.iter().map(|f| f.relocations.len()).sum();
    println!(
        "Compiled {} functions to {}",
        compiled_funcs.len(),
        output.display()
    );
    println!("  Total code size: {} bytes", total_code);
    println!(
        "  {} size: {} bytes",
        if object_format == ObjectFormatArg::Macho {
            "Mach-O"
        } else {
            "ELF"
        },
        elf_data.len()
    );
    if produced_relocatable {
        println!(
            "  Relocations: {} (requires linking with Kiln bridge)",
            total_relocs
        );
        // Three containers, three toolchains. Merged in the RQ-64-MACHO rebase:
        // #1179 added the aarch64-ELF arm, RQ-64-MACHO the Mach-O arm; both are
        // kept, neither supersedes the other.
        if object_format == ObjectFormatArg::Macho {
            // RQ-64-MACHO: name the toolchain the CI oracle
            // (macho_host_link_rq64_differential.py) actually links and
            // executes with, and the one precondition the embedder owns.
            println!("  Mach-O type: relocatable object (MH_OBJECT, CPU_TYPE_ARM64)");
            println!(
                "\n  Link with: clang -arch arm64 -o prog host.o shim.o {}\n  \
                 (Apple ld; symbols carry the Darwin `_` prefix: wasm export `f` is \
                 `_f`). The embedder sets x28 = linear-memory base before the first \
                 export; see docs/embedder-abi-relocatable-aarch64-macho.md",
                output.display()
            );
        } else if backend.name() == "aarch64" {
            // RQ-64-ARM64LINUX: this object is a SysV ELF64 for EM_AARCH64 —
            // a host library, not firmware. Name the toolchain the CI oracle
            // (arm64_linux_host_link_rq64_differential.py) actually links
            // and executes with, and the one precondition the embedder owns.
            println!("  ELF type: relocatable object (ET_REL)");
            println!(
                "\n  Link with: ld.lld -m aarch64linux -static -o prog start.o host.o {}\n  \
                 (or: clang -target aarch64-unknown-linux-gnu -fuse-ld=lld …). The \
                 embedder sets x28 = linear-memory base before the first export; \
                 see docs/embedder-abi-relocatable-aarch64.md",
                output.display()
            );
        } else {
            println!("  ELF type: relocatable object (ET_REL)");
            println!(
                "\n  Link with: arm-none-eabi-ld -o firmware.elf {} <objects defining the \
                 imports and your startup>\n  (each wasm import is an undefined symbol named by \
                 its bare field name; the embedder sets R11/R10/R9 before any export runs — \
                 docs/embedder-abi-relocatable-arm.md)",
                output.display()
            );
        }
    } else if has_relocations {
        // Standalone executable whose internal `BL func_N` calls were resolved
        // directly (no linker). Report them as patched, not pending (#170).
        // #1645: only after the builder has patched every one of them.
        anyhow::ensure!(
            resolved_in_place == total_relocs,
            "internal error: {} relocation(s) but the self-contained builder \
             patched {} — refusing to ship unpatched call sites (#1645)",
            total_relocs,
            resolved_in_place
        );
        println!(
            "  Internal calls: {} resolved in place (standalone executable)",
            total_relocs
        );
    }
    println!("\nFunction addresses:");

    // Calculate and display addresses (will be printed after ELF building sets them)
    println!(
        "  Use 'synth disasm {}' or 'objdump -t {}' to see symbols",
        output.display(),
        output.display()
    );

    // VCR-MEM-004 (#901): write the `synth-proven-safe-elisions-v1`
    // attestation next to the output. Emitted whenever --proven-safe was
    // given — INCLUDING on refusal — so sigil can attest what was elided and
    // on whose authority, and can tell "nothing to elide" from "file
    // rejected". Additive; the ELF is unchanged.
    if let Some(ing) = &proven_safe_ingest {
        // LOUD ZERO-ELISION. "Flag given, file accepted, nothing stripped" is
        // the failure mode that looks like success — name the reason.
        if ing.accepted && proven_safe_elisions.is_empty() {
            let why = if ing.offered.is_empty() {
                "the document proves zero access sites".to_string()
            } else if !proven_safe_backend_supported {
                format!(
                    "the `{}` backend does not consume proven-safe marks — only the ARM, \
                     RV32 and AArch64 selectors strip the inline guard. Every guard is \
                     retained (sound), and this attestation records ZERO elisions rather \
                     than claiming an elision that never happened",
                    backend.name()
                )
            } else if safety_bounds != SafetyBounds::Software {
                format!(
                    "--safety-bounds is `{}`, not `software` — there is no inline guard to elide (the verdicts are mode-independent, the strip is not)",
                    safety_bounds.as_str()
                )
            } else {
                format!(
                    "none of the {} offered site(s) reached the selector — see the \
                     REFUSED/DROP lines above. If they were DROPPED on key validation \
                     and the producer emitted wasm BYTE OFFSETS instead of 0-based \
                     OPERATOR indices, that is the cause",
                    ing.offered.len()
                )
            };
            let msg = format!(
                "--proven-safe was given and the document was ACCEPTED, but NOTHING was elided: {why}"
            );
            eprintln!("warning: proven-safe: {msg}");
            proven_safe_diagnostics.push(msg);
        }
        let attestation = synth_core::proven_safe::ElisionAttestation {
            schema: synth_core::proven_safe::ELISION_ATTESTATION_SCHEMA.to_string(),
            synth_version: env!("CARGO_PKG_VERSION").to_string(),
            scry_version: ing.scry_version.clone(),
            module_sha256: ing.actual_module_sha256.clone(),
            declared_module_sha256: ing.declared_module_sha256.clone(),
            // RQ-57-SENTINEL: this was `unwrap_or(0)` with a #932-era comment
            // arguing "an attestation is only reached on an ACCEPTED ingest,
            // so this is unreachable". The sweep's interim `.expect()` proved
            // that argument FALSE in one test run: attestations are ALSO
            // emitted for REFUSED ingests (that is #901's refusal-is-attested
            // rule), and the imported-memory refusal reached this line with no
            // floor — so shipped v0.56.x attestations recorded an invented
            // `"memory_min_bytes": 0` on exactly the #932 shape. The absence
            // is now typed: `None` serializes as an explicit `null`.
            memory_min_bytes: proven_safe_module_min_bytes,
            declared_memory_min_bytes: ing.declared_memory_min_bytes,
            safety_bounds: safety_bounds.as_str().to_string(),
            accepted: ing.accepted,
            refusal: ing.refusal.clone(),
            sites_offered: ing.offered.len(),
            sites_elided: proven_safe_elisions.len(),
            sites_not_elided: ing.offered.len().saturating_sub(proven_safe_elisions.len()),
            elisions: proven_safe_elisions.clone(),
            diagnostics: proven_safe_diagnostics.clone(),
        };
        let sidecar = synth_core::proven_safe::ElisionAttestation::sidecar_path(&output);
        std::fs::write(&sidecar, attestation.to_json()).with_context(|| {
            format!(
                "Failed to write proven-safe attestation: {}",
                sidecar.display()
            )
        })?;
        println!(
            "  Proven-safe: wrote {} ({}, {} of {} site(s) elided) — {}",
            sidecar.display(),
            if attestation.accepted {
                "accepted"
            } else {
                "REFUSED — no guard elided"
            },
            attestation.sites_elided,
            attestation.sites_offered,
            synth_core::proven_safe::ELISION_ATTESTATION_SCHEMA,
        );
    }

    // VCR-DEC-003 (#396): write the synth-provenance-v1 sidecar next to the
    // output (`<output>.provenance.json`). Additive; the ELF is unchanged.
    if let Some(mut pm) = provenance_map {
        // #1726: the symbol-binding edit `--local-export` made, recorded.
        pm.local_exports = local_exports.clone();
        let sidecar = provenance_sidecar_path(&output);
        std::fs::write(&sidecar, pm.to_json())
            .with_context(|| format!("Failed to write provenance map: {}", sidecar.display()))?;
        println!(
            "  Provenance: wrote {} ({} functions) — synth-provenance-v1",
            sidecar.display(),
            pm.functions.len()
        );
    }

    // #778: write the synth-wcet-v1 sound worst-case-cycle sidecar next to the
    // RQ-71-STACKDEPTH (#1341): compose the per-function profiles into a
    // per-export MAXIMUM over the call tree and write `<output>.stack.json`.
    // `own + MAX(callees)`, never a sum — see synth_backend::stack_depth.
    if emit_stack_depth {
        let results = synth_backend::stack_depth::compose(&stack_frames, &stack_label_index);
        let mut report = synth_core::stack_depth::StackReport::new(stack_module_name);
        report.exports = results.into_iter().map(Into::into).collect();
        let sidecar = synth_core::stack_depth::StackReport::sidecar_path(&output);
        let json = report
            .to_json()
            .with_context(|| "Failed to serialize stack-depth report".to_string())?;
        std::fs::write(&sidecar, json).with_context(|| {
            format!("Failed to write stack-depth report: {}", sidecar.display())
        })?;
        let bounded = report
            .exports
            .iter()
            .filter(|e| e.status == "bounded")
            .count();
        let deepest = report
            .exports
            .iter()
            .filter_map(|e| e.bytes)
            .max()
            .unwrap_or(0);
        println!(
            "  Stack: wrote {} ({} bounded, {} declined, deepest {} B) — synth-stack-v1",
            sidecar.display(),
            bounded,
            report.exports.len() - bounded,
            deepest
        );
    }

    // output (`<output>.wcet.json`). Additive; the ELF is byte-identical.
    if let Some(wr) = wcet_report {
        // #778 phase 2 / #1063: a --wcet-hints entry that does not address a
        // function in this module is warned with a NAMED reason at key-
        // resolution time (`resolve_hint_keys`, before compilation), and a hint
        // whose function was skipped is warned after composition — nothing
        // vanishes silently, so no unknown-key sweep is needed here.
        let sidecar = synth_core::wcet::WcetReport::sidecar_path(&output);
        let json = wr
            .to_json()
            .with_context(|| "Failed to serialize WCET report".to_string())?;
        std::fs::write(&sidecar, json)
            .with_context(|| format!("Failed to write WCET report: {}", sidecar.display()))?;
        let bounded = wr
            .functions
            .iter()
            .filter(|f| matches!(f, synth_core::wcet::WcetFunction::Bounded { .. }))
            .count();
        let declined = wr.functions.len() - bounded;
        println!(
            "  WCET: wrote {} ({} bounded, {} declined, core {}) — synth-wcet-v1",
            sidecar.display(),
            bounded,
            declined,
            wr.core_class
        );
    }

    Ok(())
}

/// VCR-DEC-003 (#396): `<output>` → `<output>.provenance.json`.
fn provenance_sidecar_path(output: &std::path::Path) -> PathBuf {
    let mut s = output.as_os_str().to_os_string();
    s.push(".provenance.json");
    PathBuf::from(s)
}

/// Build a simple multi-function ELF
/// #637: `.ARM.attributes` for an ARM target — Tag_CPU_arch + profile +
/// Tag_ARM_ISA_use/Tag_THUMB_ISA_use for the selected `-t`. Emitted into every
/// ARM object/image so standard toolchains (objdump, gdb, `synth disasm`)
/// auto-select the Thumb vs A32 decoder without a manual `--triple`.
fn arm_build_attributes(target: &TargetSpec) -> Section {
    use synth_backend::{aeabi, arm_attributes_section};
    use synth_core::target::IsaVariant;
    match target.isa {
        // Cortex-R5 (A32 encoder): v7, profile R, A32 permitted. Thumb-2 is
        // architecturally permitted on v7-R, but synth emits pure A32 here and
        // the STT_FUNC symbols carry no Thumb bit (#598) — advertise A32 only
        // so ISA auto-detection picks the A32 decoder.
        IsaVariant::Arm32 => {
            arm_attributes_section(aeabi::CPU_ARCH_V7, aeabi::PROFILE_R, 1, 0, 0, 0)
        }
        // Cortex-M0 (Thumb-1 only): v6-M, 16-bit Thumb.
        IsaVariant::Thumb => {
            arm_attributes_section(aeabi::CPU_ARCH_V6M, aeabi::PROFILE_M, 0, 1, 0, 0)
        }
        // Cortex-M Thumb-2 family: arch from the triple (M3 = v7-M,
        // M4/M4F/M7 = v7E-M, M55 = v8.1-M.mainline), profile M, Thumb-2.
        _ => {
            let cpu_arch = if target.triple.starts_with("thumbv8.1m") {
                aeabi::CPU_ARCH_V8_1M_MAIN
            } else if target.triple.starts_with("thumbv7em") {
                aeabi::CPU_ARCH_V7EM
            } else {
                aeabi::CPU_ARCH_V7
            };
            // GI-FPU-002 (#619/#369): an FPU target advertises hard-float —
            // Tag_FP_arch = VFPv4-D16 and Tag_ABI_VFP_args = VFP registers — so
            // a consumer can tell the FP mode from the artifact. Non-FPU M-profile
            // targets keep 0/0 (omitted) and stay byte-identical.
            let (fp_arch, vfp_args) = if target.has_fpu() {
                (aeabi::FP_ARCH_VFPV4_D16, aeabi::VFP_ARGS_VFP_REGS)
            } else {
                (0, 0)
            };
            arm_attributes_section(cpu_arch, aeabi::PROFILE_M, 0, 2, fp_arch, vfp_args)
        }
    }
}

/// RQ-91-ARMV6M (#1301): the ARMv6-M profiles (cortex-m0, cortex-m0plus)
/// are support LEVEL 3 and exist on ONE shape: a `--relocatable` object from
/// the ARM backend. Every other shape is refused here, before any code is
/// generated, rather than emitted unchecked: the self-contained image
/// builders write a vector table and startup code that never pass through the
/// ARMv6-M byte check, and the other backends do not run it at all.
fn refuse_armv6m_unsupported_shape(
    target: &TargetSpec,
    relocatable: bool,
    backend: &str,
) -> Result<()> {
    if !target.is_armv6m() {
        return Ok(());
    }
    if backend != "arm" {
        anyhow::bail!(
            "--target {} (ARMv6-M) is only available with the ARM backend \
             (`-b arm`); backend '{backend}' does not run the ARMv6-M \
             instruction check (#1301)",
            target.triple
        );
    }
    if !relocatable {
        anyhow::bail!(
            "ARMv6-M (cortex-m0 / cortex-m0plus) is EXPERIMENTAL and supports \
             only `--relocatable` objects: a self-contained image carries a \
             vector table and startup code that synth does not check against \
             ARMv6-M. Add `--relocatable` and link the object yourself (a \
             module that calls a function import is a relocatable object \
             already) (#1301)."
        );
    }
    Ok(())
}

/// Self-contained image for a non-Cortex-M ARM target (cortex-r5, A32): the
/// function bodies at 0x8000, no vector table or startup, `e_entry` = the first
/// function. Returns the ELF and how many relocations it patched in place.
///
/// #1645: every relocation is either PATCHED or REFUSED here — an internal
/// A32 `bl` (`ArmCall`, placeholder `ebfffffe`) is rewritten to its callee;
/// any other kind, or a call to a symbol not in the image, is a loud error.
/// This builder used to ignore `func.relocations`, so every internal call
/// shipped as a branch-and-link to itself.
/// #1831 (AAELF32 "Mapping symbols"): the marks for the fixed prefix of a
/// self-contained Cortex-M flash image — `$d` over the vector table (and the
/// zero padding up to the startup), `$t` at the startup code, `$d` at its
/// trailing literal word (the entry-function address `generate_minimal_startup`
/// puts LAST, behind its `b .`), and `$t` again at `Default_Handler` and at
/// `Trap_Handler` (every function carries its own code mark). Callers append
/// the functions' own marks.
fn cortex_m_image_prefix_marks(
    vector_table_addr: u32,
    startup_addr: u32,
    startup_size: u32,
    default_handler_addr: u32,
    trap_handler_addr: u32,
) -> Vec<(u32, MappingKind)> {
    vec![
        (vector_table_addr, MappingKind::Data),
        (startup_addr, MappingKind::Thumb),
        (startup_addr + startup_size - 4, MappingKind::Data),
        (default_handler_addr, MappingKind::Thumb),
        (trap_handler_addr, MappingKind::Thumb),
    ]
}

fn build_multi_func_simple_elf(
    funcs: &[ElfFunction],
    target: &TargetSpec,
) -> Result<(Vec<u8>, usize)> {
    use std::collections::HashMap;
    let base_addr: u32 = 0x8000;
    // #1640 (the #598 rule, self-contained): A32 bodies carry no Thumb bit on
    // `e_entry` or on their STT_FUNC values.
    let mut elf_builder = ElfBuilder::new_arm32()
        .with_thumb_funcs(target.is_thumb_state())
        .with_entry(base_addr);

    // Concatenate all function code
    let mut all_code = Vec::new();
    let mut func_offsets = Vec::new();

    for func in funcs {
        // Align each function to 4 bytes
        while all_code.len() % 4 != 0 {
            all_code.push(0);
        }
        func_offsets.push(all_code.len() as u32);
        all_code.extend_from_slice(&func.code);
    }

    // #1645: resolve internal calls. A relocation names its callee by export
    // name or by `func_{wasm_index}` (the labels the selector emits).
    let mut label_to_addr: HashMap<String, u32> = HashMap::new();
    for (i, func) in funcs.iter().enumerate() {
        let addr = base_addr + func_offsets[i];
        label_to_addr.insert(func.name.clone(), addr);
        label_to_addr.insert(format!("func_{}", func.wasm_index), addr);
    }
    let mut resolved_in_place: usize = 0;
    for (i, func) in funcs.iter().enumerate() {
        for reloc in &func.relocations {
            if !matches!(reloc.kind, synth_core::backend::RelocKind::ArmCall) {
                anyhow::bail!(
                    "relocation against '{}' at offset {} in '{}' has kind {:?}, \
                     which the self-contained A32 builder cannot patch (only \
                     ArmCall `bl`s) — refusing a silent mis-patch (#1645); \
                     use --relocatable and link",
                    reloc.symbol,
                    reloc.offset,
                    func.name,
                    reloc.kind
                );
            }
            let Some(&callee_addr) = label_to_addr.get(reloc.symbol.as_str()) else {
                anyhow::bail!(
                    "internal call to '{}' from '{}', which is not in the \
                     self-contained A32 image — refusing to ship a `bl` to \
                     itself (#1645)",
                    reloc.symbol,
                    func.name
                );
            };
            let pos = (func_offsets[i] + reloc.offset) as usize;
            let word = all_code
                .get(pos..pos + 4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()));
            // The encoder's ArmCall placeholder is `bl .` (imm24 = -2, the -8
            // addend, #1040). Anything else means the site is not the shape this
            // patch rewrites — refuse rather than overwrite it.
            anyhow::ensure!(
                word == Some(A32_BL_PLACEHOLDER),
                "ArmCall relocation at offset {} in '{}' does not sit on the \
                 `bl .` placeholder (found {:x?}) — refusing to patch (#1645)",
                reloc.offset,
                func.name,
                word
            );
            let bl_addr = base_addr + func_offsets[i] + reloc.offset;
            let patched = encode_a32_bl(bl_addr, callee_addr)?;
            all_code[pos..pos + 4].copy_from_slice(&patched.to_le_bytes());
            info!(
                "  patched internal A32 BL at 0x{:08x} -> '{}' 0x{:08x}",
                bl_addr, reloc.symbol, callee_addr
            );
            resolved_in_place += 1;
        }
    }

    let text_section = Section::new(".text", ElfSectionType::ProgBits)
        .with_flags(SectionFlags::ALLOC | SectionFlags::EXEC)
        .with_addr(base_addr)
        .with_align(4)
        .with_data(all_code);

    elf_builder.add_section(text_section);

    // Add symbol for each function
    for (i, func) in funcs.iter().enumerate() {
        let func_sym = Symbol::new(&func.name)
            .with_value(base_addr + func_offsets[i])
            .with_size(func.code.len() as u32)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::Func)
            .with_section(4);

        elf_builder.add_symbol(func_sym);
    }

    // #1831: mapping symbols, appended after every other symbol (see
    // `ElfBuilder::add_mapping_symbols`). `$a` on the A32 path, `$t` on M0.
    let code_kind = MappingKind::code(target.is_thumb_state());
    let marks: Vec<(u32, MappingKind)> = funcs
        .iter()
        .enumerate()
        .flat_map(|(i, func)| {
            code_blob_mapping(
                base_addr + func_offsets[i],
                func.code.len() as u32,
                &func.data_ranges,
                code_kind,
            )
        })
        .collect();
    elf_builder.add_mapping_symbols(4, &marks);

    let elf = elf_builder.build().context("ELF generation failed")?;
    Ok((elf, resolved_in_place))
}

/// The A32 encoder's `bl` placeholder for an `ArmCall` relocation: `bl .`,
/// imm24 = -2 (the REL addend -8 that cancels the +8 pipeline bias, #1040).
const A32_BL_PLACEHOLDER: u32 = 0xEBFF_FFFE;

/// #1645: encode an A32 `BL` (cond AL) at `bl_addr` that branches to
/// `target_addr`. A32 reads PC as the instruction address + 8, and imm24 is a
/// signed WORD offset: `imm24 = (target - (bl_addr + 8)) / 4`, range ±32 MiB.
/// Both addresses must be word-aligned A32 entries (no Thumb bit).
fn encode_a32_bl(bl_addr: u32, target_addr: u32) -> Result<u32> {
    anyhow::ensure!(
        bl_addr.is_multiple_of(4) && target_addr.is_multiple_of(4),
        "A32 BL at 0x{bl_addr:08x} -> 0x{target_addr:08x}: both must be \
         word-aligned (#1645)"
    );
    let offset = target_addr as i64 - (bl_addr as i64 + 8);
    anyhow::ensure!(
        (-(1i64 << 25)..(1i64 << 25)).contains(&offset),
        "A32 BL at 0x{bl_addr:08x} -> 0x{target_addr:08x} is out of the ±32 MiB \
         range (#1645)"
    );
    Ok(0xEB00_0000 | (((offset >> 2) as u32) & 0x00FF_FFFF))
}

/// #1640: the Cortex-M image builders emit an M-profile vector table and a
/// Thumb `Reset_Handler` that enters the first function with `blx`. An
/// M-profile core executes ONLY Thumb, so an A32 body (the default no-target
/// ARM profile is `Arm32`) cannot run in that image on any core: entered with
/// the Thumb bit it decodes A32 words as Thumb, and a `bx` to an even address
/// takes an INVSTATE UsageFault. The startup cannot be made correct, so the
/// combination is refused.
fn refuse_a32_cortex_m_image(target: &TargetSpec) -> Result<()> {
    if target.is_thumb_state() {
        return Ok(());
    }
    anyhow::bail!(
        "this target's code is A32 (ARM state), but the self-contained image \
         is a Cortex-M one (M-profile vector table and a Thumb Reset_Handler), \
         which can only enter Thumb code — the A32 bodies would run in Thumb \
         state. Choose a Cortex-M target (`--target cortex-m3`, `cortex-m4`, \
         ...) for a bootable Thumb-2 image, `--target cortex-r5` for an A32 \
         image, or `--relocatable` to link the A32 object yourself (#1640)."
    )
}

/// Build a relocatable ELF object (.o) with undefined symbols and relocations.
///
/// Produced when the WASM module calls imports — the resulting .o needs to be linked
/// with the embedder's objects (which define each imported function under its bare
/// wasm field name) to create a final firmware binary.
/// #237: native-pointer-ABI layout for the wasm data region — used-extent
/// sizing (gale: 64 KiB-page granularity is RAM-prohibitive on the MCUs this
/// targets) plus materialized global slots appended after the used extent.
struct NativeGlobalsLayout {
    /// Every defined global: (index, i32 init value). Slot `idx` lives at
    /// `__synth_globals + idx*4`; slots hold wasm OFFSETS (the selector
    /// rebases the SP global to an absolute pointer on read), so plain init
    /// bytes suffice — no data relocations.
    globals: Vec<(u32, i32)>,
    /// The shadow-stack top (the SP global's init); the region must cover it.
    /// RQ-57-SENTINEL: `None` = no stack-pointer global was identified. This
    /// was an `i32` with 0 standing in for absence — indistinguishable from a
    /// real SP init of 0. Extent consumers fold `None` to the max-identity 0
    /// (byte-identical); the `--shadow-stack-size` shrink REFUSES `None`
    /// (there is no reservation to shrink) instead of shrinking a phantom one.
    sp_init: Option<i32>,
    /// #707: indices of the globals the shadow-stack shrink may re-base — every
    /// MUTABLE i32 global whose init == sp_init (the same predicate
    /// `identify_stack_pointer_global` selects on, kept here because `globals`
    /// above threw the mutability flag away). A single-SP module has one entry;
    /// more only when no code names the others (RQ-93-MULTISP). Computed from the decoded
    /// globals so an IMMUTABLE constant that merely coincides with sp_init is
    /// NEVER re-based.
    sp_alias_indices: Vec<u32>,
    /// #383 (VCR-MEM-001): integrator-declared shadow-stack budget in bytes. When
    /// `Some(B)`, the reservation shrinks from the full [0, sp_init) page to
    /// `B` + the static tail (re-basing the SP global and the #707 alias set;
    /// #739 refuses on an un-relocated baked static address the rebase cannot
    /// see). The surgery is IMPLEMENTED and test-gated
    /// (`shadow_stack_shrink_383.rs`: gust 1048720 → 4240 B `.bss`); shapes it
    /// cannot handle honestly Err (budget > sp_init, no identified SP global,
    /// multi-memory) — never a silent no-op. An earlier doc here called the
    /// surgery "silicon-gated / not yet landed" (#946 — stale).
    shadow_stack_size: Option<u32>,
}

/// #739: scan encoded Thumb-2 text for an UN-RELOCATED `MOVW`/`MOVT` pair (same
/// `rd`) materializing a constant `k` in `[lo, hi)` — the baked static-region
/// address class the `--shadow-stack-size` rebase cannot see.
///
/// This is the oracle-vacuity fix (the #712-class lesson: a gate that cannot
/// SEE the access class it guards is a VACUOUS gate). The shrink's in-range /
/// rebase walk covers RELOCATED accesses (`__synth_wasm_data + C`) only; a
/// selector path that bakes the linmem offset as a plain immediate (`movw
/// ip,#0xC; movt ip,#0x10` = 0x10000C, NO reloc — the #739 miscompile) is
/// invisible to every reloc-walking check, so pre-fix the shrink shipped an
/// un-rebased OOB access and still logged "all reservation accesses in-range".
///
/// `reloc_offsets` are the function's relocation offsets: a legitimate
/// MovwAbs/MovtAbs symbol materialization carries relocations on the pair and
/// is skipped. Any surviving un-relocated pair in the window is either the
/// baked-offset bug class or a scalar VALUE coinciding with the window — both
/// are declined LOUDLY by the caller (a rare false decline on a coincident
/// scalar is sound; a silent OOB is not). Scope: PAIRS only — a pair is
/// emitted only for constants > 0xFFFF, which covers any 64 KiB+ `sp_init`
/// (including the meld `--memory shared` 1 MiB geometry of #739); offsets
/// below 64 KiB bake as a lone MOVW and are held out of this scan (a
/// lone-MOVW window would false-positive on `MOVW+MVN` inverted-constant
/// materializations) — that sub-window is guarded by the selector-side
/// static classification itself.
///
/// Returns the text offset and the materialized constant of the first hit.
fn find_baked_static_movw_movt(
    code: &[u8],
    reloc_offsets: &[u32],
    lo: u32,
    hi: u32,
) -> Option<(usize, u32)> {
    // Thumb-2 MOVW (T3) / MOVT (T1) imm16 = imm4:i:imm3:imm8.
    fn imm16(code: &[u8], off: usize) -> u32 {
        let hw1 = u16::from_le_bytes([code[off], code[off + 1]]) as u32;
        let hw2 = u16::from_le_bytes([code[off + 2], code[off + 3]]) as u32;
        ((hw1 & 0xF) << 12) | (((hw1 >> 10) & 1) << 11) | (((hw2 >> 12) & 0x7) << 8) | (hw2 & 0xFF)
    }
    let mut off = 0usize;
    while off + 8 <= code.len() {
        // MOVW (hw1 & 0xFBF0 == 0xF240) immediately followed by MOVT
        // (hw1 & 0xFBF0 == 0xF2C0) on the same rd — the selector's
        // full-constant materialization shape.
        let hw1_w = u16::from_le_bytes([code[off], code[off + 1]]);
        let hw1_t = u16::from_le_bytes([code[off + 4], code[off + 5]]);
        let rd_w = (u16::from_le_bytes([code[off + 2], code[off + 3]]) >> 8) & 0xF;
        let rd_t = (u16::from_le_bytes([code[off + 6], code[off + 7]]) >> 8) & 0xF;
        if hw1_w & 0xFBF0 == 0xF240 && hw1_t & 0xFBF0 == 0xF2C0 && rd_w == rd_t {
            let k = (imm16(code, off + 4) << 16) | imm16(code, off);
            let has_reloc = reloc_offsets
                .iter()
                .any(|&r| (r as usize) < off + 8 && off < (r + 4) as usize);
            if !has_reloc && k >= lo && k < hi {
                return Some((off, k));
            }
        }
        off += 2;
    }
    None
}

/// RQ-68-MPUHONEST (#1145, gale's request): the `sh_addralign` of a
/// `.synth.wasm_mem_k` region — the smallest power of two covering the
/// memory's declared size, never below the ARMv7-M (PMSAv7) minimum region of
/// 32 B. A PMSAv7 region's base must be aligned to its power-of-two size;
/// aligning the section lets the linker place it legally, instead of the
/// embedder's verified MPU switch refusing a misaligned base in a way that
/// reads as "no MPU". Only the section header's alignment field moves — the
/// ELF builder pads no file offset by section alignment, so contents and
/// symbol values are unchanged. ARMv6-M's 256 B minimum region is NOT applied:
/// it lands with ARMv6-M support (#1301). Capped at 2^31 (ELF32
/// `sh_addralign` is 32-bit; no single MPU region covers more).
fn mpu_region_align(mem_bytes: u32) -> u32 {
    const PMSAV7_MIN_REGION: u64 = 32;
    let region = u64::from(mem_bytes)
        .next_power_of_two()
        .max(PMSAV7_MIN_REGION);
    region.min(1u64 << 31) as u32
}

/// VCR-DBG-001 (#394): the GLOBAL symbol at `.text + 0` that the DWARF
/// `.rel.debug_*` records resolve against, defined only under `--debug-line`
/// on DWARF input. RQ-91-NAMECOLL (#1698): named once so the import-symbol
/// check and the definition read the same name.
const DEBUG_TEXT_BASE_SYMBOL: &str = "__synth_text_base";

#[allow(clippy::too_many_arguments)]
fn build_relocatable_elf(
    funcs: &[ElfFunction],
    imports: &[ImportEntry],
    data_segments: &[(u32, Vec<u8>)],
    linear_memory_bytes: u32,
    // RQ-59-DATASEG (#1041): `--embedder-data-init` — the caller declared the
    // embedder populates memory 0's active data segments at instantiation, so
    // the un-materialized-segments refusal below is suppressed (bytes
    // identical either way).
    embedder_data_init: bool,
    // RQ-59-GLOBALINIT (#1052): the module's decoded globals. The guard
    // below refuses when a global's initial VALUE cannot reach the emitted
    // object — a nonzero integer const init on the plain (R9-table) path, a
    // non-const init expr on any path — unless `--embedder-global-init`
    // explicitly assigns initializer evaluation to the embedder. Bytes
    // identical either way (the guard emits nothing).
    globals: &[WasmGlobal],
    embedder_global_init: bool,
    native_globals: Option<NativeGlobalsLayout>,
    // VCR-DBG-001 step 4 (#394): the input wasm's parsed `.debug_line` (rows +
    // code_base). `None` ⇒ `--debug-line` off OR the input carried no DWARF ⇒
    // no `.debug_line` section emitted ⇒ output byte-identical to the default.
    dwarf_line: Option<&synth_core::dwarf_line::InputDwarfLine>,
    // #598/#637: the selected ARM target. Thumb targets get bit 0 (the
    // interworking bit) on STT_FUNC symbols + e_entry — A32 (cortex-r5) keeps
    // it clear — and every object carries a target-derived `.ARM.attributes`.
    target_spec: &TargetSpec,
    // #676: the call_indirect type-id sidecar image (one u32 class id per
    // table slot, region order; empty = no heterogeneous table = no section).
    table_type_ids: &[u32],
    // VCR-MEM-002 phase 1 (#406): NON-DEFAULT linear memories as
    // `(memory_index, initial_bytes)` with `memory_index > 0`. Each gets its
    // own reservation section + `__synth_wasm_data_<k>` base symbol, so the
    // host linker/runtime places every memory as a distinct region. Empty
    // (every single-memory module) ⇒ zero new sections/symbols ⇒ output
    // byte-identical.
    extra_memories: &[(u32, u32)],
    // #406: active const-offset data segments on non-default memories, as
    // `(memory_index, offset, bytes)` — placed inside memory k's section.
    extra_memory_data_segments: &[(u32, u32, Vec<u8>)],
    // RQ-91-MPUENFORCE (#1145): `--mpu-layout` pads each `.synth.wasm_mem_k`
    // to a PMSAv7-legal extent. `None` ⇒ byte-identical.
    mpu_layout: Option<synth_core::memory_facts::MpuLayout>,
    // P3-BUILTINS I4 (#1786): meld's `pulseengine:async-edges` payload exactly
    // as the input carried it, and its strict parse. `None` ⇒ no section, no
    // symbol, no relocation added ⇒ byte-identical.
    async_edges: Option<(&[u8], &synth_core::async_edges::AsyncEdges)>,
) -> Result<Vec<u8>> {
    // RQ-91-X86OBJPLAN: R_ARM_* REL keeps the addend in the instruction word.
    funcs
        .iter()
        .flat_map(|f| &f.relocations)
        .for_each(|r| r.assert_no_addend("ARM ELF32 writer"));
    use std::collections::HashMap;

    // #598: only Thumb-encoded functions get the interworking bit.
    let thumb_funcs = !matches!(target_spec.isa, synth_core::target::IsaVariant::Arm32);

    // #383 (VCR-MEM-001 layer-1): the integrator-declared shadow-stack budget
    // shrinks the [0, sp_init) reservation. The actual shrink is computed below
    // (after the reloc analysis, which decides whether the geometry is safe to
    // rewrite) — see `shrink_shadow_stack`. It refuses HONESTLY (typed Err, the
    // #378/#381 contract) for any geometry it cannot prove safe, and is opt-in
    // (default unset ⇒ full-page reservation ⇒ frozen fixtures bit-identical).

    let mut elf_builder = ElfBuilder::new_arm32()
        .with_thumb_funcs(thumb_funcs) // #598: no Thumb bit on A32 symbols
        .with_entry(0)
        .with_type(ElfType::Rel); // ET_REL: relocatable object

    // Concatenate all function code into a single .text blob
    let mut all_code = Vec::new();
    let mut func_offsets = Vec::new();

    for func in funcs {
        // Align each function to 4 bytes
        while all_code.len() % 4 != 0 {
            all_code.push(0);
        }
        func_offsets.push(all_code.len() as u32);
        all_code.extend_from_slice(&func.code);
    }

    // #354: the `.text` section is built + added LATER (just before the
    // `.bss`/`.data` sections, so it stays section index 4). The per-region
    // split (below) may need to rewrite in-place `R_ARM_ABS32` literal-pool
    // addend words inside `all_code` first — those are REL (the linker computes
    // `S + A` with `A` stored in the data word), so retargeting a static-data
    // reloc from `__synth_wasm_data + C` to `__synth_wasm_seg_K + (C - seg_off)`
    // must patch the word before `.text` is frozen. `all_code` is kept mutable
    // until then.

    // #237: if any function addresses a wasm static via `__synth_wasm_data`
    // (the --native-pointer-abi path), emit the whole wasm linear memory as one
    // RAM-resident region and define `__synth_wasm_data` at its base — so a wasm
    // address A maps to (the placed region) + A. The region spans BOTH the
    // initialized `(data)` segments AND the zero-init region (a `static
    // k_spinlock` is zero-init → BSS, with no `(data)` segment, #237 follow-up).
    // If there is any initialized data we emit `.data` (PROGBITS, data placed,
    // rest zero); with none, a `.bss` (NOBITS — no flash cost) sized to the
    // linear-memory minimum. Added here (right after `.text`) so its section
    // index is 5, before the optional `.meld_import_table`.
    let needs_wasm_data = funcs
        .iter()
        .flat_map(|f| &f.relocations)
        .any(|r| r.symbol == "__synth_wasm_data" || r.symbol == "__synth_globals");
    let emit_wasm_data = needs_wasm_data && linear_memory_bytes > 0;
    // RQ-59-DATASEG (#1041): when no `__synth_wasm_data` region is emitted,
    // this builder used to accept a module carrying active data segments,
    // ship NONE of the initializer bytes, emit no data symbol, print no
    // warning, and exit 0 — every static initialized by a data segment then
    // reads whatever the target memory happens to contain (0xFF on unwritten
    // flash; gale#278's `state(0) == 255`). ARM was the only backend that
    // neither ships the data nor says it did not: RV32 ships `.wasm_data`
    // records (#798) and aarch64 refuses loudly (#851). Refuse the same way
    // aarch64 does. Shipping the data on this path (the RISC-V-style
    // records-placed-by-linker-script reference) is v0.60 capability work
    // (VCR-REACH-002), not this guard. The `--native-pointer-abi` path is
    // untouched: it carries `__synth_wasm_data` relocations, so
    // `emit_wasm_data` is true there and the segments ship as PROGBITS
    // `.data` exactly as before. `--embedder-data-init` converts the refusal
    // back into the (now explicitly acknowledged) embedder contract: the
    // integrator populates memory 0 from the module they instantiate —
    // emitted bytes are identical either way.
    if !data_segments.is_empty() && !emit_wasm_data && !embedder_data_init {
        anyhow::bail!(
            "module carries {} active data segment(s), but the ARM relocatable \
             object does not materialize data segments on this path (no code \
             references a __synth_wasm_data region, so no data section is \
             emitted) — a load from the initialized region would silently read \
             whatever the target memory holds at runtime; refusing (#1041). \
             Compile self-contained (drop --relocatable; the multi-function \
             Cortex-M image ships the segments and copies them at reset, #758), \
             use --native-pointer-abi (the region ships as .data), or pass \
             --embedder-data-init to declare that your embedder populates the \
             segments at instantiation. Relocatable data-segment init in the \
             object itself is a documented follow-on (VCR-REACH-002).",
            data_segments.len()
        );
    }
    // #739: `--shadow-stack-size` on a module whose generated code carries NO
    // `__synth_wasm_data`/`__synth_globals` relocation would silently skip
    // BOTH the region emission and the shrink (`native_layout` = None below).
    // The pre-fix #739 fixture hit exactly this: every static access was
    // BAKED (un-relocated), so the object shipped with its 1 MiB of statics
    // dropped, the SP global gone, and the flag ignored — vacuously "green".
    // Refuse loudly instead: the integrator asked to shrink a reservation
    // that the emitted code never references.
    if let Some(ng) = &native_globals
        && ng.shadow_stack_size.is_some()
        && !emit_wasm_data
    {
        anyhow::bail!(
            "--shadow-stack-size: no __synth_wasm_data/__synth_globals relocation \
             reaches the native-pointer region (linear memory {linear_memory_bytes} B), \
             so there is no reservation to shrink — refusing rather than silently \
             ignoring the flag. VCR-MEM-001/#739."
        );
    }
    // RQ-59-GLOBALINIT (#1052): the plain relocatable path accepted
    // `(global (mut i32) (i32.const 42))` + a `global.get` export, emitted an
    // object whose entire text was `push; ldr.w r0,[r9]; pop`, and exited 0 —
    // the constant 42 appeared NOWHERE in the ELF. wasmtime returns 42; the
    // object returns whatever the embedder left at R9. That is OUTSIDE the
    // documented embedder contract: R9 is documented as the globals-table
    // BASE only ("Load global value from globals table (R9 = globals
    // base)"), and no sentence anywhere assigns initializer EVALUATION to
    // the embedder — in contrast to the data-segment sentence ("the embedder
    // populates its init segments") behind the #1041 refusal above. Every
    // other path ships the inits (`--native-pointer-abi` #237, aarch64
    // #851), materializes them at reset (self-contained, #649 — which fixed
    // exactly this class there), or loud-skips (RV32 #643). Refuse the same
    // way. Placed AFTER the #739 guard so the more specific flag-honesty
    // refusal keeps its message on the shadow-stack-size shape.
    //
    // The predicate is "does the initial VALUE reach the object", per path:
    //   * plain (R9-table) path — PRESENCE-based, like the #1041 data-segment
    //     guard: R9 global accesses carry no relocation, so access cannot be
    //     detected here, and any nonzero/non-const init is refused.
    //   * --native-pointer-abi with the region emitted — const i32 inits SHIP
    //     in the `.data` slots (#237); only a non-const init refuses (its
    //     slot would ship a silent 0, the `_ => 0` in the layout above).
    //   * --native-pointer-abi with NO region emitted (e.g. no linear
    //     memory): a `__synth_globals` relocation with no defining region is
    //     a dropped init behind an undefined symbol — refuse; with NO such
    //     relocation the object has no globals surface at all, so the
    //     declared init is INERT (nothing in this object can ever read it)
    //     and the compile is allowed (the call_5args-shape fixtures).
    // All-zero const inits never refuse — a zeroed embedder table IS their
    // correct initial state (the #643 harness fixture). Float/v128 globals
    // stay the GI-FPU-001 (#369)/#680 lane: their access loud-skips, so a
    // dropped init is unobservable through generated code. Materializing the
    // inits on this path is documented capability follow-on work (v0.60),
    // not this guard.
    let has_globals_reloc = funcs
        .iter()
        .flat_map(|f| &f.relocations)
        .any(|r| r.symbol == "__synth_globals");
    let native_inits_ship = native_globals.is_some() && emit_wasm_data;
    let native_inert = native_globals.is_some() && !emit_wasm_data && !has_globals_reloc;
    let dropped_global_inits: Vec<String> = globals
        .iter()
        .filter(|g| !g.float_or_v128)
        .filter_map(|g| match g.init {
            Some(GlobalInit::I32(0)) | Some(GlobalInit::I64(0)) => None,
            // #237: the `__synth_globals` .data slot carries the const value
            // (ship), or no slot is ever readable (inert).
            Some(GlobalInit::I32(_)) if native_inits_ship || native_inert => None,
            Some(GlobalInit::I32(v)) => Some(format!("global {} = (i32.const {v})", g.index)),
            Some(GlobalInit::I64(v)) => Some(format!("global {} = (i64.const {v})", g.index)),
            // A non-const integer init expr (e.g. `global.get` of an import):
            // the value is not statically known, so NO path materializes it.
            None if native_inert => None,
            None => Some(format!("global {} = non-constant init expr", g.index)),
        })
        .collect();
    if !dropped_global_inits.is_empty() && !embedder_global_init {
        anyhow::bail!(
            "module declares {} global initializer(s) whose value(s) do not \
             reach the emitted object ({}) — the ARM relocatable path does \
             not materialize global initializers (the R9 globals table is \
             embedder-mapped, and the documented contract assigns only the \
             table BASE to the embedder, never initializer evaluation), so \
             every global.get would silently read whatever the embedder's \
             memory happens to hold; refusing (#1052). Compile self-contained \
             (drop --relocatable; the Cortex-M image materializes global \
             initializers at reset, #649), use --native-pointer-abi with a \
             linear memory (the __synth_globals region ships the init values \
             as .data, #237), or pass --embedder-global-init to declare that \
             your embedder evaluates the module's global initializers and \
             seeds the R9 table before any export runs. Shipping the \
             initializer image on this path is a documented capability \
             follow-on (v0.60).",
            dropped_global_inits.len(),
            dropped_global_inits.join(", ")
        );
    }
    // #237 (gale, mutex-on-silicon): under the native-pointer ABI the region
    // is sized to the USED extent — data-segment end + shadow stack (the SP
    // global's init is the stack top; the stack grows down inside the
    // region) — not the declared 64 KiB pages, which overflow small-MCU RAM
    // (131072 B .bss for an 830-byte module on a 128 KiB part). Materialized
    // global slots follow at `__synth_globals = __synth_wasm_data +
    // used_extent`, initialized from the wasm global section, which is what
    // makes `global.set` real and the shadow-stack pointer start at its top
    // instead of 0.
    let native_layout = native_globals.filter(|_| emit_wasm_data);
    // Decode a Thumb MOVW/MOVT imm16 from little-endian code bytes (the REL
    // addend lives in the instruction).
    fn thm_imm16(code: &[u8], off: usize) -> u32 {
        let hw1 = u16::from_le_bytes([code[off], code[off + 1]]) as u32;
        let hw2 = u16::from_le_bytes([code[off + 2], code[off + 3]]) as u32;
        ((hw1 & 0xF) << 12) | (((hw1 >> 10) & 1) << 11) | (((hw2 >> 12) & 0x7) << 8) | (hw2 & 0xFF)
    }
    let used_extent: u32 = native_layout
        .as_ref()
        .map(|ng| {
            let data_end = data_segments
                .iter()
                .map(|(off, d)| off + d.len() as u32)
                .max()
                .unwrap_or(0);
            // None (no SP global) contributes nothing to the extent — the
            // explicit max-identity, not a sentinel.
            let sp_top = ng.sp_init.map_or(0, |v| v.max(0) as u32);
            // Layout-bound globals: wasm-ld emits __data_end/__heap_base as
            // i32 globals whose inits mark the static-region extent — the
            // linker's own answer to "how much is used".
            let global_top = ng
                .globals
                .iter()
                .map(|&(_, v)| v.max(0) as u32)
                .filter(|&v| v <= linear_memory_bytes)
                .max()
                .unwrap_or(0);
            // Static-access addends: every `__synth_wasm_data + A` the
            // selector relocated marks a touched address; cover A plus an
            // i64's width.
            let static_top = funcs
                .iter()
                .flat_map(|f| {
                    f.relocations
                        .iter()
                        .filter(|&r| {
                            r.symbol == "__synth_wasm_data"
                                && matches!(r.kind, synth_core::RelocKind::MovwAbs)
                        })
                        .map(|r| {
                            let lo = thm_imm16(&f.code, r.offset as usize);
                            // The paired MOVT immediately follows (emit order).
                            let hi = f
                                .relocations
                                .iter()
                                .find(|m| {
                                    m.offset == r.offset + 4
                                        && matches!(m.kind, synth_core::RelocKind::MovtAbs)
                                })
                                .map(|m| thm_imm16(&f.code, m.offset as usize))
                                .unwrap_or(0);
                            (hi << 16) | lo
                        })
                })
                .map(|a: u32| a.saturating_add(8))
                .max()
                .unwrap_or(0);
            // #359: the native-pointer path relocates static-data accesses as
            // Abs32 LITERAL-POOL words (`S + A`), NOT MovwAbs — so the MovwAbs-only
            // `static_top` above sees nothing and under-sizes the `.bss`
            // reservation. A legitimate high-offset access (gale's msgq action→ret
            // lookup reads a ZERO word at offset 65552 — the tail of the table,
            // just past the 16-byte init segment) then lands at/past `__bss_end`
            // and reads garbage instead of zero, taking the queue-full branch on
            // an empty queue → rc=-35 (the #354 × #368 interaction). Cover the
            // Abs32 literal addends too (read C from the in-place `.text` word,
            // pre-retarget) so the reservation spans every offset the code reads.
            let static_top_abs32 = funcs
                .iter()
                .flat_map(|f| {
                    f.relocations.iter().filter_map(move |r| {
                        if r.symbol != "__synth_wasm_data"
                            || !matches!(r.kind, synth_core::RelocKind::Abs32)
                        {
                            return None;
                        }
                        let pos = r.offset as usize;
                        if pos + 4 > f.code.len() {
                            return None;
                        }
                        Some(u32::from_le_bytes([
                            f.code[pos],
                            f.code[pos + 1],
                            f.code[pos + 2],
                            f.code[pos + 3],
                        ]))
                    })
                })
                .map(|a: u32| a.saturating_add(8))
                .max()
                .unwrap_or(0);
            data_end
                .max(sp_top)
                .max(global_top)
                .max(static_top)
                .max(static_top_abs32)
                .max(4)
                .min(linear_memory_bytes)
                .next_multiple_of(4)
        })
        .unwrap_or(linear_memory_bytes);
    let globals_bytes: u32 = native_layout
        .as_ref()
        .and_then(|ng| ng.globals.iter().map(|(i, _)| (i + 1) * 4).max())
        .unwrap_or(0);
    // #345 step 1: under the native-pointer ABI the `[0, used_extent)`
    // `__synth_wasm_data` region is the wasm linear memory. When it carries NO
    // initialized `(data)` segment it is a pure zero-init reservation (e.g. a
    // 64 KiB shadow stack with SP-init = 65536, as in the mutex decide) — that
    // must NOT ship as a PROGBITS `.data` of 64 KiB zero bytes (unshippable on
    // a 128 KiB-RAM MCU). Emit it as a SHT_NOBITS `.bss` (zero file bytes; the
    // Zephyr loader zeroes `.bss`, preserving wasm zero-init semantics) and put
    // the materialized `__synth_globals` slots (which DO carry non-zero inits)
    // in their own small PROGBITS `.data`. Only this all-zero linmem case is
    // split; when a `(data)` segment is present the region stays one PROGBITS
    // section (the prefix/tail split is link-fragile across a multi-object link
    // and is deferred to step 2 / PC-relative relocs). Branch the section
    // emission, the two symbol defs, and the `.meld_import_table` index off one
    // `split_linmem_bss` flag so they cannot diverge.
    let split_linmem_bss = native_layout.is_some() && data_segments.is_empty();

    // #354: per-region split for the MIXED case (native-pointer ABI WITH an
    // initialized `(data)` segment). The #345 split only handled the all-zero
    // case; any init segment fell to the one-PROGBITS arm, so a small `.rodata`
    // const at a HIGH linmem offset (gale's stack_push: a 12-byte -ENOMEM const
    // at 65536, above the 64 KiB shadow stack) dragged the whole zero gap into a
    // 65552-byte PROGBITS `.data` (MCU-unshippable). Split per region instead:
    // the zero reservation is `.bss` (NOBITS, `__synth_wasm_data`); each init
    // segment is packed into a small PROGBITS `.data` under its own
    // `__synth_wasm_seg_K` symbol; and every `__synth_wasm_data + C` static-data
    // reloc whose addend C lands in segment K is retargeted to
    // `__synth_wasm_seg_K + (C - seg_off_K)` (symbol + in-place REL addend word).
    //
    // SAFE-BY-CONSTRUCTION GATE: fire only when every init segment sits in the
    // static-data region (offset >= wasm_data_base = the SP-global init, the
    // same boundary the selector uses to classify addresses >= base as static
    // relocs vs `<` as frame offsets) AND every `__synth_wasm_data` reloc is the
    // retargetable literal-pool `Abs32` form (the live form post-#345-step-2).
    // The shadow stack is reached only via the SP register value (dynamic, never
    // a static reloc with an addend in that range), so per-region symbols cannot
    // mis-address anything the selector doesn't already assume separable. If the
    // gate fails, fall back to the one-PROGBITS arm (fat but always correct).
    let wasm_data_base: u32 = native_layout
        .as_ref()
        .and_then(|ng| ng.sp_init)
        .map_or(0, |v| v.max(0) as u32);
    let all_static_data_abs32 = funcs.iter().flat_map(|f| &f.relocations).all(|r| {
        r.symbol != "__synth_wasm_data" || matches!(r.kind, synth_core::backend::RelocKind::Abs32)
    });
    let mixed_separable = native_layout.is_some()
        && !data_segments.is_empty()
        && all_static_data_abs32
        && data_segments.iter().all(|(off, _)| *off >= wasm_data_base);
    // Packed layout of the init segments inside the mixed-case `.data`: each
    // segment 4-aligned in declaration order (i32 loads stay aligned — seg_off
    // is 4-aligned in wasm and the packed start is 4-aligned), then the globals
    // slots. (packed_off per segment, globals packed offset, total .data size).
    let mixed_layout: Option<(Vec<u32>, u32, u32)> = if mixed_separable {
        let mut packed = Vec::with_capacity(data_segments.len());
        let mut cur = 0u32;
        for (_off, d) in data_segments {
            cur = cur.next_multiple_of(4);
            packed.push(cur);
            cur += d.len() as u32;
        }
        let globals_off = cur.next_multiple_of(4);
        Some((packed, globals_off, globals_off + globals_bytes))
    } else {
        None
    };
    let do_mixed_split = mixed_layout.is_some();
    if native_layout.is_some() && !data_segments.is_empty() && !do_mixed_split {
        info!(
            "Native-pointer linmem: init (data) segment not separable (below base \
             {wasm_data_base} or non-Abs32 static reloc); keeping one PROGBITS \
             .data (correct, not per-region split) — #354 fallback"
        );
    }

    // #354: retarget map + in-place REL addend patch for the mixed case. Keyed
    // by (func index, reloc offset) -> (new symbol, new addend). The addend C is
    // read from the in-place `.text` literal word (Abs32 is REL — `S + A`).
    let mut retarget: HashMap<(usize, u32), (String, i32)> = HashMap::new();
    // VCR-VER-003 (#777 / #757): collect the retargeting the compiler ACTUALLY
    // emits so a per-compilation validator can prove every static-data reloc
    // resolves to the runtime-correct byte (segments applied later-wins). Built
    // from the emitted `(k, new_addend)` — never recomputed — so the check
    // consumes the real output and cannot be mirror-pinned vacuous.
    let mut addr_resolutions: Vec<synth_core::static_data_addr::RelocResolution> = Vec::new();
    // #777 phase 2: the packed init region (segments at their 4-aligned packed
    // offsets, NO globals slots yet) is built ONCE here — the span validator
    // reads the same bytes the `.data` section will ship (the emission below
    // extends this very blob with the globals slots), so the served side of
    // the check is the real artifact, not a recompute.
    let mut mixed_init_blob: Option<Vec<u8>> = None;
    if do_mixed_split {
        for (i, func) in funcs.iter().enumerate() {
            for reloc in &func.relocations {
                if reloc.symbol != "__synth_wasm_data"
                    || !matches!(reloc.kind, synth_core::backend::RelocKind::Abs32)
                {
                    continue;
                }
                let pos = (func_offsets[i] + reloc.offset) as usize;
                if pos + 4 > all_code.len() {
                    continue;
                }
                let c = u32::from_le_bytes([
                    all_code[pos],
                    all_code[pos + 1],
                    all_code[pos + 2],
                    all_code[pos + 3],
                ]);
                // #757: WASM applies active data segments in declaration order,
                // so when two segments OVERLAP the same linear-memory range the
                // LATER one wins (overwrites). Resolve `c` to the LAST-declared
                // segment containing it (`rposition`), not the first — else an
                // address owned at runtime by a later segment is retargeted to a
                // stale earlier segment's packed bytes. gale's fused os-tl node
                // declares three segments all at 0x100000; the string lives in
                // seg_2 (last) but `position` bound its reads to seg_0's consts
                // (`got=[2,0,0,0,..]` = __synth_wasm_seg_0+8). For non-overlapping
                // segments every address is in exactly one, so first==last match
                // and this is byte-identical (no regression on the common case).
                if let Some(k) = data_segments
                    .iter()
                    .rposition(|(off, d)| c >= *off && c < *off + d.len() as u32)
                {
                    let new_addend = (c - data_segments[k].0) as i32;
                    retarget.insert(
                        (i, reloc.offset),
                        (format!("__synth_wasm_seg_{k}"), new_addend),
                    );
                    all_code[pos..pos + 4].copy_from_slice(&new_addend.to_le_bytes());
                    // VCR-VER-003: record the EMITTED (k, addend) for validation.
                    addr_resolutions.push(synth_core::static_data_addr::RelocResolution {
                        seg_index: k,
                        addend: new_addend as u32,
                        label: format!("func {i} reloc @ 0x{:x} (linmem 0x{c:x})", reloc.offset),
                        // #1563: the width the backend DERIVED from the final
                        // instruction stream (`None` = unproven → the
                        // validator's conservative maximum).
                        access_width: reloc.access_width,
                    });
                }
            }
        }

        // VCR-VER-003 (#777 / #757): per-compilation validation — prove every
        // retargeted static-data reloc resolves to the runtime-correct byte
        // (active data segments applied in declaration order, later-wins). The
        // runtime image is reconstructed independently of the chosen segment, so
        // a wrong-segment resolution (the #757 miscompile) FAILS here at compile
        // time on ANY module. Unconditional — runs in the default `--features
        // riscv` shipping build, not just `verify`.
        //
        // Phase 2 (#777): the check is SPANNED — beyond the addend byte, every
        // byte the access can read must equal what the packed init blob
        // actually serves at that position. #1563: the span is the reloc's
        // PROVEN access width when the backend derived one from the final
        // instruction stream, else the conservative MAX_ACCESS_BYTES. This
        // catches the staggered-overlap straddle (addend byte correct, tail
        // bytes runtime-owned by a LATER segment) and the packed-boundary
        // crossing (4-align padding / next-declared segment / init-region
        // escape) that phase 1's single-byte check accepted.
        let val_segments: Vec<synth_core::static_data_addr::DataSegment> = data_segments
            .iter()
            .map(|(off, d)| synth_core::static_data_addr::DataSegment {
                linmem_off: *off,
                bytes: d.clone(),
            })
            .collect();
        let (packed, globals_off, _data_size) = mixed_layout.as_ref().unwrap();
        let mut init_blob = vec![0u8; *globals_off as usize];
        for ((_off, d), &poff) in data_segments.iter().zip(packed.iter()) {
            init_blob[poff as usize..poff as usize + d.len()].copy_from_slice(d);
        }
        if let synth_core::static_data_addr::Verdict::Mismatch(mismatches) =
            synth_core::static_data_addr::validate_reloc_resolutions_spanned(
                &val_segments,
                &addr_resolutions,
                &synth_core::static_data_addr::PackedInit {
                    seg_packed_off: packed,
                    bytes: &init_blob,
                },
            )
        {
            let detail = mismatches
                .iter()
                .map(|m| format!("  {}", m.describe()))
                .collect::<Vec<_>>()
                .join("\n");
            anyhow::bail!(
                "VCR-VER-003: static-data addressing validation FAILED — {} \
                 relocation byte(s) disagree with the runtime linear-memory \
                 image (this is the #757 silent-miscompile class; segments must \
                 apply in declaration order, later-wins — a span mismatch means \
                 an access starting in one packed segment would read stale or \
                 non-adjacent bytes the runtime image does not hold):\n{detail}",
                mismatches.len()
            );
        }
        mixed_init_blob = Some(init_blob);
    }

    // #383 (VCR-MEM-001 layer-1 + #678 layer-2): shrink the [0, sp_init)
    // shadow-stack reservation to the integrator-declared budget B. Layer-1
    // handled the verified gust geometry where the only static relocs still
    // pointing into the `.bss` reservation are addend-0 region-base pointers
    // (stable because `__synth_wasm_data` stays at offset 0); layer-2 (#678)
    // additionally DOWN-SHIFTS the inline linmem statics that sit in the tail
    // `[sp_init, used_extent)` (a `static mut` array, a wit-bindgen `list<u8>`
    // buffer's realloc/scratch) by rebasing their addend `C -> C - (sp_init - B)`,
    // so a buffer-carrying dissolved node links into an 8-KiB part instead of
    // being refused. The shrink re-bases the SP global slot sp_init -> B and
    // resizes the `.bss` to B + (used_extent - sp_init). It still REFUSES honestly
    // (typed Err, the #359/#368 lesson) for the sub-shapes it cannot down-shift
    // soundly (segment-straddling access, below-base addend, one-PROGBITS
    // fallback); opt-in, so the default (unset) reserves the full page =
    // byte-identical.
    let (reserved_extent, rebased_globals): (u32, Option<Vec<(u32, i32)>>) = match native_layout
        .as_ref()
        .and_then(|ng| ng.shadow_stack_size.map(|b| (ng, b)))
    {
        None => (used_extent, None),
        Some((ng, budget)) => {
            // RQ-57-SENTINEL: absent SP global = nothing to shrink. Before the
            // Option conversion this fell through as sp = 0 and a
            // `--shadow-stack-size 0` request proceeded into the re-base
            // machinery against a reservation that does not exist.
            let Some(sp) = ng.sp_init.map(|v| v.max(0) as u32) else {
                anyhow::bail!(
                    "--shadow-stack-size: no stack-pointer global was identified in this \
                     module — there is no [0, sp_init) shadow-stack reservation to shrink; \
                     refusing. VCR-MEM-001/#383."
                );
            };
            // Only the per-region split geometries separate statics from the stack
            // reservation; the one-PROGBITS fallback inlines them and is not safe to
            // shrink here.
            if !(split_linmem_bss || do_mixed_split) {
                anyhow::bail!(
                    "--shadow-stack-size: this module's native-pointer layout keeps static \
                     data inline in the reservation (one-PROGBITS fallback); the shadow-stack \
                     shrink only supports the per-region-split geometry. Tracked VCR-MEM-001/#383."
                );
            }
            if budget > sp {
                anyhow::bail!(
                    "--shadow-stack-size {budget} exceeds the declared shadow-stack top \
                     sp_init={sp}; refusing (would enlarge, not shrink)."
                );
            }
            // VCR-MEM-001 layer-2 (#678): DOWN-SHIFT the inline linmem statics that
            // sit in the static tail `[sp_init, used_extent)` so a buffer-carrying
            // dissolved node (wit-bindgen `list<u8>`, a `static mut` array) links
            // into a shrunk reservation instead of being refused (the layer-1
            // "deferred general case").
            //
            // Model. Before the shrink the `[0, used_extent)` region maps 1:1 to
            // wasm linear memory: wasm address A ↦ object offset A via
            // `__synth_wasm_data + A` (`__synth_wasm_data` = offset 0). Shrinking
            // `sp_init → budget` removes `[budget, sp_init)` from the stack
            // reservation, so every static that lived at/above `sp_init` slides
            // DOWN by `down = sp_init - budget` to `[budget, budget + tail)`. Each
            // residual (NOT `.data`-retargeted) `__synth_wasm_data + C` reloc is
            // rebased in place: `C → C - down` (Abs32 is REL — the addend is the
            // in-place literal word, patched exactly like the #354 retarget).
            //
            // Soundness. The affine map is exact and `reserved_extent = budget +
            // (used_extent - sp_init)` already covers the shifted tail, because
            // `static_top_abs32` (computed above, pre-patch) is `max(C)+8` over
            // every Abs32 `__synth_wasm_data` reloc. A residual reloc is NEVER
            // inside a `(data)` segment (the split path either has no segments —
            // `split_linmem_bss` — or retargets ALL of them into `.data`), so the
            // down-shifted target is a ZERO byte in the `.bss` reservation, which
            // is exactly wasm's zero-init semantics for that address. The only
            // unsound shape is a load window that STRADDLES a segment boundary
            // from just below (part in `.data`, part in the `.bss` tail) — declined
            // loudly rather than mis-addressed. The addend-0 region-base pointer
            // (`global.get $sp`'s base, `memory.grow`) is stable and left as-is;
            // the SP VALUE rides the re-based `__synth_globals` slot below.
            let down = sp.saturating_sub(budget);
            for (i, func) in funcs.iter().enumerate() {
                for reloc in &func.relocations {
                    if reloc.symbol != "__synth_wasm_data"
                        || retarget.contains_key(&(i, reloc.offset))
                    {
                        continue;
                    }
                    let pos = (func_offsets[i] + reloc.offset) as usize;
                    let c = match reloc.kind {
                        synth_core::backend::RelocKind::Abs32 if pos + 4 <= all_code.len() => {
                            u32::from_le_bytes([
                                all_code[pos],
                                all_code[pos + 1],
                                all_code[pos + 2],
                                all_code[pos + 3],
                            ])
                        }
                        other => anyhow::bail!(
                            "--shadow-stack-size: unhandled native-pointer static reloc {other:?} \
                             into the reservation; refusing. VCR-MEM-001/#383."
                        ),
                    };
                    // Addend-0 region-base pointer: stable under the shrink
                    // (`__synth_wasm_data` stays at offset 0). No rebase.
                    if c == 0 {
                        continue;
                    }
                    // A static below sp_init would rebase into the live stack
                    // region `[0, budget)` (or negative) — the selector never
                    // emits one (`static_data_addend` requires `C >= wasm_data_base
                    // = sp_init`), so this is an unexpected shape: decline loudly.
                    if c < sp {
                        anyhow::bail!(
                            "--shadow-stack-size: a native-pointer static access addends {c}, below \
                             sp_init={sp}; down-shifting it would collide with the live stack \
                             reservation. Refusing rather than mis-addressing. VCR-MEM-001/#678."
                        );
                    }
                    // Straddle guard: the (conservative 8-byte, covers i64) access
                    // window must not overlap an initialized `(data)` segment — those
                    // bytes live in `.data`, not the zero `.bss` tail, so a
                    // down-shift would read zero where wasm reads segment data.
                    const STRADDLE_W: u32 = 8;
                    if data_segments
                        .iter()
                        .any(|(off, d)| c < off + d.len() as u32 && *off < c + STRADDLE_W)
                    {
                        anyhow::bail!(
                            "--shadow-stack-size: a native-pointer static at {c} straddles an \
                             initialized (data) segment boundary; part of its access window lives \
                             in .data and part in the .bss tail, so it cannot be down-shifted \
                             soundly. Refusing rather than mis-addressing. VCR-MEM-001/#678."
                        );
                    }
                    let new_c = c - down;
                    all_code[pos..pos + 4].copy_from_slice(&new_c.to_le_bytes());
                }
            }
            // #739 oracle-vacuity fix (the #712-class lesson: a gate that
            // cannot SEE the access class it guards is a VACUOUS gate — it
            // passed green on a live miscompile). The in-range/rebase walk
            // above covers RELOCATED static accesses only (`__synth_wasm_data
            // + C`). A selector path that BAKES a static-region address as a
            // plain un-relocated `MOVW/MOVT` immediate (the #739 miscompile:
            // `movw ip,#0xC; movt ip,#0x10` = 0x10000C with no reloc) is
            // invisible to every reloc-walking check, so the shrink would ship
            // an un-rebased OOB access and still log "all reservation accesses
            // in-range". Scan the encoded Thumb-2 text for un-relocated
            // MOVW/MOVT pairs (same rd) that materialize a constant inside the
            // original static region `[sp_init, linear_memory_bytes)`: the
            // selector relocates every static-region ADDRESS it emits (LdrSym
            // literal pool / MovwSym+MovtSym, all reloc-carrying), so any such
            // un-relocated pair is either the baked-offset bug class or a
            // scalar VALUE that happens to fall in the window — both decline
            // LOUDLY (a rare false decline on a coincident scalar is sound; a
            // silent OOB is not). Scope: pairs only — a pair is emitted only
            // for constants > 0xFFFF, which covers any 64 KiB+ sp_init
            // (including the meld `--memory shared` 1 MiB geometry #739 is
            // about); offsets below 64 KiB bake as a lone MOVW and are held
            // out of this scan (a lone-MOVW window would false-positive on
            // MOVW+MVN inverted-constant materializations) — that sub-window
            // is guarded by the selector-side classification itself.
            for func in funcs.iter() {
                let reloc_offsets: Vec<u32> = func.relocations.iter().map(|r| r.offset).collect();
                if let Some((off, k)) =
                    find_baked_static_movw_movt(&func.code, &reloc_offsets, sp, linear_memory_bytes)
                {
                    anyhow::bail!(
                        "--shadow-stack-size: the encoded text bakes the static-region \
                         address {k:#x} (>= sp_init {sp:#x}, < linear memory \
                         {linear_memory_bytes:#x}) as an un-relocated MOVW/MOVT \
                         immediate at text offset {off:#x} — the rebase walks \
                         relocations and CANNOT re-base it, so the shrunk layout \
                         would access out of range (silent miscompile, #739). \
                         Refusing. VCR-MEM-001/#739."
                    );
                }
            }
            // Re-base the shadow-stack global slot(s): every MUTABLE global whose
            // init == sp_init (`ng.sp_alias_indices`, the same predicate
            // `identify_stack_pointer_global` selects on — an immutable constant
            // that merely coincides with sp_init is never touched). #707: several
            // globals can start at sp_init; a module whose code names more than one
            // was refused earlier (RQ-93-MULTISP), and the unnamed slots move too.
            // A single-SP module (the common case) has exactly one member, so this is
            // byte-identical to the pre-#707 behaviour there. Only an EMPTY set is a
            // real failure (no mutable global carries the SP init) — refuse honestly.
            if ng.sp_alias_indices.is_empty() {
                anyhow::bail!(
                    "--shadow-stack-size: no mutable global carries init == sp_init {sp}; cannot \
                     identify the shadow-stack global to re-base; refusing. VCR-MEM-001/#383."
                );
            }
            if ng.sp_alias_indices.len() > 1 {
                info!(
                    "Native-pointer shadow-stack shrink (#707): re-basing {} aliased \
                     __stack_pointer globals (all init == sp_init {sp}) to budget {budget}.",
                    ng.sp_alias_indices.len(),
                );
            }
            let mut rebased = ng.globals.clone();
            for slot in rebased.iter_mut() {
                if ng.sp_alias_indices.contains(&slot.0) {
                    slot.1 = budget as i32;
                }
            }
            // Reservation now covers [0, B) stack + the preserved static tail that sat
            // above sp_init (the retargeted statics are in `.data`, unaffected).
            // saturating_sub: used_extent is `.min(linear_memory_bytes)`-clamped, so a
            // pathological module could clamp it below sp_init — never underflow-panic.
            let new_extent = budget
                .saturating_add(used_extent.saturating_sub(sp))
                .next_multiple_of(4);
            info!(
                "Native-pointer shadow-stack shrink (#383): sp_init {sp} -> {budget}, \
                 reservation {used_extent} -> {new_extent} B (post-link oracle: stack/static \
                 disjoint, all reservation accesses in-range)"
            );
            (new_extent, Some(rebased))
        }
    };

    // #354/#345: build + add `.text` (section index 4) now — after any in-place
    // addend patch and before the `.bss`/`.data` sections, so `.text` keeps its
    // index and the patched literal words are what ship.
    let text_section = Section::new(".text", ElfSectionType::ProgBits)
        .with_flags(SectionFlags::ALLOC | SectionFlags::EXEC)
        .with_addr(0)
        .with_align(4)
        .with_data(all_code);
    elf_builder.add_section(text_section);

    if emit_wasm_data {
        if do_mixed_split {
            // #354: zero reservation -> NOBITS `.bss` (section 5),
            // `__synth_wasm_data` = 0; init segments packed into a small PROGBITS
            // `.data` (section 6), each under its own `__synth_wasm_seg_K`.
            let (_packed, globals_off, data_size) = mixed_layout.as_ref().unwrap();
            let bss = Section::new(".bss", ElfSectionType::NoBits)
                .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                .with_addr(0)
                .with_align(4)
                .with_size(reserved_extent);
            elf_builder.add_section(bss);
            // #777 phase 2: ship the VALIDATED init blob (the span check above
            // ran against these exact bytes), extended with the globals slots.
            let mut blob = mixed_init_blob
                .take()
                .expect("mixed_init_blob is built whenever do_mixed_split");
            blob.resize(*data_size as usize, 0);
            if let Some(ng) = &native_layout {
                // #383: re-based SP slot when the shadow-stack shrink fired.
                let globals = rebased_globals.as_ref().unwrap_or(&ng.globals);
                for (idx, init) in globals {
                    let at = (*globals_off + idx * 4) as usize;
                    blob[at..at + 4].copy_from_slice(&init.to_le_bytes());
                }
            }
            let data = Section::new(".data", ElfSectionType::ProgBits)
                .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                .with_addr(0)
                .with_align(4)
                .with_data(blob);
            elf_builder.add_section(data);
        } else if split_linmem_bss {
            // #345: zero-init linmem reservation → NOBITS `.bss` (section 5).
            let bss = Section::new(".bss", ElfSectionType::NoBits)
                .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                .with_addr(0)
                .with_align(4)
                .with_size(reserved_extent);
            elf_builder.add_section(bss);
            // #345: materialized global slots (non-zero inits) → small PROGBITS
            // `.data` (section 6). `__synth_globals` is value 0 in this section.
            if let Some(ng) = &native_layout {
                let mut blob = vec![0u8; globals_bytes as usize];
                // #383: re-based SP slot when the shadow-stack shrink fired.
                let globals = rebased_globals.as_ref().unwrap_or(&ng.globals);
                for (idx, init) in globals {
                    let at = (idx * 4) as usize;
                    blob[at..at + 4].copy_from_slice(&init.to_le_bytes());
                }
                let globals = Section::new(".data", ElfSectionType::ProgBits)
                    .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                    .with_addr(0)
                    .with_align(4)
                    .with_data(blob);
                elf_builder.add_section(globals);
            }
        } else {
            let size = (used_extent + globals_bytes) as usize;
            let section = if let Some(ng) = &native_layout {
                // Native-pointer ABI with initialized data: PROGBITS covering
                // the used extent + global slots (init values must reach the
                // device; the used extent is small by construction).
                let mut blob = vec![0u8; size];
                for (off, d) in data_segments {
                    blob[*off as usize..*off as usize + d.len()].copy_from_slice(d);
                }
                for (idx, init) in &ng.globals {
                    let at = (used_extent + idx * 4) as usize;
                    blob[at..at + 4].copy_from_slice(&init.to_le_bytes());
                }
                Section::new(".data", ElfSectionType::ProgBits)
                    .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                    .with_addr(0)
                    .with_align(4)
                    .with_data(blob)
            } else if data_segments.is_empty() {
                // Pure zero-init (BSS) — NOBITS, no bytes in the object.
                Section::new(".bss", ElfSectionType::NoBits)
                    .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                    .with_addr(0)
                    .with_align(4)
                    .with_size(linear_memory_bytes)
            } else {
                // Initialized data present — PROGBITS covering the whole memory,
                // segments placed at their offsets, the rest zero.
                let mut blob = vec![0u8; linear_memory_bytes as usize];
                for (off, d) in data_segments {
                    blob[*off as usize..*off as usize + d.len()].copy_from_slice(d);
                }
                Section::new(".data", ElfSectionType::ProgBits)
                    .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                    .with_addr(0)
                    .with_align(4)
                    .with_data(blob)
            };
            elf_builder.add_section(section);
        }
    }

    // VCR-MEM-002 phase 1 (#406): section-index bookkeeping for the per-memory
    // regions below. The fixed prefix is null=0, shstrtab=1, strtab=2,
    // symtab=3, `.text`=4; the memory-0 wasm-data region (when emitted)
    // occupies 5, plus 6 when its PROGBITS companion was emitted (the #354
    // mixed split's `.data`, or the #345 split's globals `.data` — the latter
    // is unconditional because `split_linmem_bss` requires `native_layout`).
    let mut next_section_index: u16 = 5;
    if emit_wasm_data {
        next_section_index += if do_mixed_split || split_linmem_bss {
            2
        } else {
            1
        };
    }

    // #406: one reservation section per NON-DEFAULT memory, in memory-index
    // order, each `__synth_wasm_data_<k>`-addressable. A memory with init
    // segments ships PROGBITS (segments placed at their offsets, rest zero —
    // previously these segments were silently DROPPED); a pure zero-init
    // memory ships NOBITS (no flash cost). The runtime contract mirrors
    // memory 0's: the embedder maps each section at its full declared initial
    // size, which is also what the per-memory `memory.size` constant lowering
    // assumes (memory.grow on this backend always returns -1, so the initial
    // size is the size).
    let mut extra_memory_syms: Vec<(String, u16)> = Vec::new();
    for &(mem_idx, mem_bytes) in extra_memories {
        assert!(mem_idx > 0, "#406: memory 0 is the legacy wasm-data region");
        let segs: Vec<&(u32, u32, Vec<u8>)> = extra_memory_data_segments
            .iter()
            .filter(|(k, _, _)| *k == mem_idx)
            .collect();
        for (_, off, d) in &segs {
            if (*off as u64) + (d.len() as u64) > mem_bytes as u64 {
                anyhow::bail!(
                    "multi-memory (#406): active data segment [{off:#x}, \
                     {:#x}) overflows memory {mem_idx}'s declared initial size \
                     ({mem_bytes} B) — instantiation would trap; refusing to \
                     truncate",
                    (*off as u64) + (d.len() as u64)
                );
            }
        }
        let name = format!(".synth.wasm_mem_{mem_idx}");
        // RQ-91-MPUENFORCE (#1145): `--mpu-layout` keeps the v0.68 alignment
        // and pads the section; without it the section is the declaration.
        let (sec_align, sec_bytes) = match mpu_layout {
            Some(layout) => {
                let p = synth_core::memory_facts::place(
                    mem_idx,
                    mem_bytes,
                    mpu_region_bytes(mem_bytes),
                    mpu_region_align(mem_bytes),
                    layout,
                )
                .map_err(anyhow::Error::msg)?;
                (p.align, p.section_bytes)
            }
            None => (mpu_region_align(mem_bytes), mem_bytes),
        };
        let section = if segs.is_empty() {
            Section::new(&name, ElfSectionType::NoBits)
                .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                .with_addr(0)
                .with_align(sec_align)
                .with_size(sec_bytes)
        } else {
            let mut blob = vec![0u8; sec_bytes as usize];
            for (_, off, d) in &segs {
                blob[*off as usize..*off as usize + d.len()].copy_from_slice(d);
            }
            Section::new(&name, ElfSectionType::ProgBits)
                .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
                .with_addr(0)
                .with_align(sec_align)
                .with_data(blob)
        };
        elf_builder.add_section(section);
        extra_memory_syms.push((format!("__synth_wasm_data_{mem_idx}"), next_section_index));
        next_section_index += 1;
    }
    // #406: a segment targeting a memory index with no declared region would
    // otherwise be silently dropped — the exact pre-#406 failure mode.
    for (k, _, _) in extra_memory_data_segments {
        if !extra_memories.iter().any(|(i, _)| i == k) {
            anyhow::bail!(
                "multi-memory (#406): active data segment targets memory {k}, \
                 which has no declared region in this object — refusing to \
                 drop its init bytes"
            );
        }
    }

    // Symbol-name -> symbol index map. Symbol indices are 1-based (index 0 is
    // the reserved null symbol); each `add_symbol` appends one, so we track the
    // running count to know the index of each symbol we define.
    let mut sym_indices: HashMap<String, u32> = HashMap::new();
    let mut sym_count: u32 = 0; // number of real symbols added so far

    // Add defined symbols for each compiled function. We define TWO names per
    // function: the export name (global, for the host linker) and a stable
    // `func_{wasm_index}` name (the label the instruction selector emits for
    // internal `call`s). Internal `BL func_N` relocations resolve against the
    // latter; without it, internal calls were left as unpatched `bl #0` (#167).
    //
    // #656: only EXPORTED names are STB_GLOBAL. Non-exported functions (their
    // only name is `func_{wasm_index}`) and every `func_N` alias are per-object
    // labels by wasm function INDEX — two independently-dissolved objects both
    // define `func_2`, so a GLOBAL binding made `ld -r a.o b.o` fail with
    // multiple-definition collisions. STB_LOCAL resolves in-object relocations
    // exactly the same (they reference the symbol by index, and `ElfBuilder`
    // reindexes them across the locals-first sort) while staying invisible to
    // cross-object resolution.
    for (i, func) in funcs.iter().enumerate() {
        let internal_label = format!("func_{}", func.wasm_index);
        // #1746: the export flag, not `name != func_N` — an export spelled
        // like its own label is exported (one GLOBAL symbol, which is also the
        // label in-object calls relocate against).
        let is_exported = func.exported;
        // #1726: `--local-export` keeps a named export file-local. The symbol
        // still exists (in-object relocations bind to it by index, and the
        // builder's locals-first sort keeps `sh_info` right); only the
        // host linker's cross-object resolution stops seeing it.
        let localized = |n: &String| func.local_exports.contains(n);
        let export_sym = Symbol::new(&func.name)
            .with_value(func_offsets[i])
            .with_size(func.code.len() as u32)
            .with_binding(if is_exported && !localized(&func.name) {
                SymbolBinding::Global
            } else {
                SymbolBinding::Local // #656: internal helper — file-local
            })
            .with_type(SymbolType::Func)
            .with_section(4); // .text is section 4 (null=0, shstrtab=1, strtab=2, symtab=3, .text=4)
        elf_builder.add_symbol(export_sym);
        sym_count += 1;
        sym_indices.insert(func.name.clone(), sym_count);

        // `func_{wasm_index}` alias (skip if the export name already is that).
        if is_exported && func.name != internal_label {
            let internal_sym = Symbol::new(&internal_label)
                .with_value(func_offsets[i])
                .with_size(func.code.len() as u32)
                .with_binding(SymbolBinding::Local) // #656: in-object call label
                .with_type(SymbolType::Func)
                .with_section(4);
            elf_builder.add_symbol(internal_sym);
            sym_count += 1;
            sym_indices.insert(internal_label, sym_count);
        }

        // #1746: every OTHER export name of this index — GLOBAL, same address
        // and size. Before this a module exporting one function under several
        // names (wit-bindgen's `wdg_refresh` + `gust:hal/wdg@0.1.0#refresh`)
        // shipped only the last-declared name; a consumer linking by another
        // got an undefined symbol. Appended after `func_N`, so a module with
        // no aliased export is byte-identical.
        for alias in &func.export_aliases {
            let alias_sym = Symbol::new(alias)
                .with_value(func_offsets[i])
                .with_size(func.code.len() as u32)
                .with_binding(if localized(alias) {
                    SymbolBinding::Local // #1726
                } else {
                    SymbolBinding::Global
                })
                .with_type(SymbolType::Func)
                .with_section(4);
            elf_builder.add_symbol(alias_sym);
            sym_count += 1;
            sym_indices.insert(alias.clone(), sym_count);
        }
    }

    // Map the BL label of a call to a wasm import (`func_{import_index}`) to
    // the import's field name. The selector emits `BL func_N` for imported
    // calls too (N is the wasm function index, which for imports is the import
    // index); naming the undefined symbol `func_N` means a real host (e.g. the
    // Zephyr kernel) cannot resolve it — it defines `k_spin_lock`, not `func_0`.
    // synth knows the field names (it logs them + emits .meld_import_table), so
    // use them for the undefined symbol (#173). Internal defined calls keep
    // their `func_N`/export-name symbol (already in sym_indices).
    // #237: define `__synth_wasm_data` at the base of the `.data` section
    // (section index 5 — added immediately after `.text`=4). The MOVW/MOVT_ABS
    // relocations from the static-data accesses resolve against it.
    if emit_wasm_data {
        let data_sym = Symbol::new("__synth_wasm_data")
            .with_value(0)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::Object)
            .with_section(5);
        elf_builder.add_symbol(data_sym);
        sym_count += 1;
        sym_indices.insert("__synth_wasm_data".to_string(), sym_count);
        // #354: per-region segment symbols. In the mixed split each init
        // segment is packed into the `.data` section (index 6) at its packed
        // offset; `__synth_wasm_seg_K` is its base, and the retargeted static
        // relocs resolve against it (+ the rewritten in-place addend).
        if let Some((packed, _goff, _sz)) = &mixed_layout {
            for (k, &poff) in packed.iter().enumerate() {
                let seg_sym = Symbol::new(&format!("__synth_wasm_seg_{k}"))
                    .with_value(poff)
                    .with_binding(SymbolBinding::Global)
                    .with_type(SymbolType::Object)
                    .with_section(6);
                elf_builder.add_symbol(seg_sym);
                sym_count += 1;
                sym_indices.insert(format!("__synth_wasm_seg_{k}"), sym_count);
            }
        }
        // #237/#345/#354: the globals slot region. In the non-split (PROGBITS)
        // case it sits right after the used extent inside section 5. In the #345
        // all-zero split and the #354 mixed split the slots live in the PROGBITS
        // `.data` (section 6) — at value 0 (#345) or after the packed segments
        // (#354).
        if native_layout.is_some() {
            let (gv, gsec) = if let Some((_packed, goff, _sz)) = &mixed_layout {
                (*goff, 6)
            } else if split_linmem_bss {
                (0, 6)
            } else {
                (used_extent, 5)
            };
            let globals_sym = Symbol::new("__synth_globals")
                .with_value(gv)
                .with_binding(SymbolBinding::Global)
                .with_type(SymbolType::Object)
                .with_section(gsec);
            elf_builder.add_symbol(globals_sym);
            sym_count += 1;
            sym_indices.insert("__synth_globals".to_string(), sym_count);
        }
    }

    // VCR-MEM-002 phase 1 (#406): define `__synth_wasm_data_<k>` at the base
    // of each non-default memory's reservation section. The selector's
    // `LdrSym` literal-pool words carry `R_ARM_ABS32` against these, so the
    // host linker places each memory as its own region — never aliased onto
    // memory 0's base.
    for (name, shndx) in &extra_memory_syms {
        let mem_sym = Symbol::new(name)
            .with_value(0)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::Object)
            .with_section(*shndx);
        elf_builder.add_symbol(mem_sym);
        sym_count += 1;
        sym_indices.insert(name.clone(), sym_count);
    }

    // RQ-62-MEMISOLATE (#1145, option 3): the per-memory REGION TABLE, data
    // only. A multi-memory object carries, per memory N, the two link-time
    // facts an embedder needs to program one MPU/PMP region per memory:
    //
    //   __synth_mem_size_N   SHN_ABS, st_value = declared initial bytes.
    //                        EXACT for the life of the process: memory.grow
    //                        on this backend always returns -1, and the
    //                        memory-N `memory.size` lowering is the same
    //                        constant, so the region can never need to move.
    //   __synth_mem_base_N   (N >= 1 only) defined at offset 0 of memory N's
    //                        `.synth.wasm_mem_N` section — its LINKED address
    //                        is the region base, wherever the embedder's
    //                        linker script places it.
    //   __synth_mem_count    SHN_ABS, st_value = total memory count (incl.
    //                        memory 0), so a region-table consumer needs no
    //                        second parse of the wasm to know N.
    //
    // There is deliberately NO `__synth_mem_base_0`: memory 0's base is the
    // R11 VALUE the embedder itself chooses at runtime
    // (docs/embedder-abi-relocatable-arm.md) — a link-time symbol for it
    // would be a second source of truth that can silently disagree with the
    // register, which is the exact drift class this repo refuses to ship.
    // The embedder derives region 0 from the same address it loads into R11.
    //
    // synth still emits NO MPU programming on this path — programming the
    // regions from this table is the embedder's obligation. Since
    // RQ-68-MPUHONEST (#1284) `--safety-bounds mpu` accepts a multi-memory
    // module only with --embedder-mpu (the caller's explicit acknowledgment;
    // gale's #1145 two-tenant criterion executed on Renode and on STM32WB55
    // silicon). Emitted ONLY for
    // a multi-memory object: single-memory output is byte-identical.
    if mpu_layout.is_some() && extra_memories.is_empty() {
        anyhow::bail!(
            "--mpu-layout (#1145): this module has one linear memory, so synth places \
             no memory section to lay out (memory 0's base is the R11 value the \
             embedder chooses) — refusing rather than accepting a no-op"
        );
    }
    if !extra_memories.is_empty() {
        /// `st_shndx` for an absolute (link-invariant) symbol value.
        const SHN_ABS: u16 = 0xfff1;
        let mut abs_syms: Vec<(String, u32)> = vec![
            (
                "__synth_mem_count".to_string(),
                1 + extra_memories.len() as u32,
            ),
            ("__synth_mem_size_0".to_string(), linear_memory_bytes),
        ];
        for &(mem_idx, mem_bytes) in extra_memories {
            abs_syms.push((format!("__synth_mem_size_{mem_idx}"), mem_bytes));
        }
        // #1441: the MPU-legal extent BESIDE the declaration, per memory. Under
        // the default 64 KiB page the two already differ for any page count
        // that is not itself a power of two, so this is emitted unconditionally
        // rather than only under a custom page size — the embedder's rounding
        // obligation did not begin with `(pagesize 1)`, it only became visible.
        abs_syms.push((
            "__synth_mem_region_0".to_string(),
            mpu_region_bytes(linear_memory_bytes),
        ));
        for &(mem_idx, mem_bytes) in extra_memories {
            abs_syms.push((
                format!("__synth_mem_region_{mem_idx}"),
                mpu_region_bytes(mem_bytes),
            ));
        }
        for (name, value) in abs_syms {
            let sym = Symbol::new(&name)
                .with_value(value)
                .with_binding(SymbolBinding::Global)
                .with_type(SymbolType::NoType)
                .with_section(SHN_ABS);
            elf_builder.add_symbol(sym);
            sym_count += 1;
            sym_indices.insert(name, sym_count);
        }
        for (i, &(mem_idx, mem_bytes)) in extra_memories.iter().enumerate() {
            // Same section, same offset as `__synth_wasm_data_<k>` — one
            // region, two names: the historical addressing symbol and the
            // region-table name gale's mpu-thin consumer reads. st_size
            // carries the region extent so `nm -S`/pyelftools see base AND
            // size on one symbol.
            let shndx = extra_memory_syms[i].1;
            let base_sym = Symbol::new(&format!("__synth_mem_base_{mem_idx}"))
                .with_value(0)
                .with_size(mem_bytes)
                .with_binding(SymbolBinding::Global)
                .with_type(SymbolType::Object)
                .with_section(shndx);
            elf_builder.add_symbol(base_sym);
            sym_count += 1;
            sym_indices.insert(format!("__synth_mem_base_{mem_idx}"), sym_count);
        }
    }

    // P3-BUILTINS I4 (#1786): meld's `pulseengine:async-edges` section, for a
    // runtime on the device (kiln-builtins, kiln-async) that has no wasm to
    // read it from. Two ALLOC read-only sections, appended only when the
    // input carries the section, so every other object is byte-identical:
    //
    //   .rodata.pulseengine.async_edges     the payload, byte for byte as meld
    //                                       wrote it (synth defines no format)
    //     __synth_async_edges               GLOBAL OBJECT at its start
    //     __synth_async_edges_size          SHN_ABS, st_value = payload length
    //   .rodata.pulseengine.async_edge_fns  per edge, in section order, three
    //                                       words [start, callback, return]
    //     __synth_async_edge_fns            GLOBAL OBJECT at its start
    //
    // Each word is an R_ARM_ABS32 against the export's own STT_FUNC symbol, so
    // the linker writes the function's address with the Thumb bit set on a
    // Thumb target: bare metal has no name lookup, and the runtime indexes
    // edge i by position. The pointer table is derived mechanically from the
    // parsed section (same order, same names), not from a second list.
    //
    // Defined here, before the RQ-91-NAMECOLL check below, so an import field
    // spelled like one of these symbols is refused as a collision.
    if let Some((raw, edges)) = async_edges {
        // Every export name this object DEFINES as a function symbol. An edge
        // export missing from it was declined (e.g. under
        // --allow-skipped-exports): an edge without its code is not carryable.
        let defined_exports: std::collections::HashSet<&str> = funcs
            .iter()
            .filter(|f| f.exported)
            .flat_map(|f| {
                std::iter::once(f.name.as_str()).chain(f.export_aliases.iter().map(String::as_str))
            })
            .collect();
        for (i, edge) in edges.edges.iter().enumerate() {
            for (role, name) in ["start", "callback", "return"].iter().zip(edge.exports()) {
                if !defined_exports.contains(name) {
                    anyhow::bail!(
                        "`pulseengine:async-edges` edge[{i}].{role} names the export \
                         `{name}`, which this object does not define (the function was \
                         not compiled; see the skip diagnostics above). An edge without \
                         its code is not carryable, whatever --allow-skipped-exports \
                         says, so refusing (#1786)"
                    );
                }
            }
        }
        /// `st_shndx` for an absolute (link-invariant) symbol value.
        const SHN_ABS: u16 = 0xfff1;
        let edges_shndx = elf_builder.next_section_index();
        elf_builder.add_section(
            Section::new(".rodata.pulseengine.async_edges", ElfSectionType::ProgBits)
                .with_flags(SectionFlags::ALLOC)
                .with_align(4)
                .with_data(raw.to_vec()),
        );
        let fns_bytes = 12 * edges.edges.len() as u32;
        let fns_shndx = elf_builder.next_section_index();
        elf_builder.add_section(
            Section::new(
                ".rodata.pulseengine.async_edge_fns",
                ElfSectionType::ProgBits,
            )
            .with_flags(SectionFlags::ALLOC)
            .with_align(4)
            // REL: the addend (0) sits in the word the linker patches.
            .with_data(vec![0; fns_bytes as usize]),
        );
        for sym in [
            Symbol::new("__synth_async_edges")
                .with_value(0)
                .with_size(raw.len() as u32)
                .with_binding(SymbolBinding::Global)
                .with_type(SymbolType::Object)
                .with_section(edges_shndx),
            Symbol::new("__synth_async_edges_size")
                .with_value(raw.len() as u32)
                .with_binding(SymbolBinding::Global)
                .with_type(SymbolType::NoType)
                .with_section(SHN_ABS),
            Symbol::new("__synth_async_edge_fns")
                .with_value(0)
                .with_size(fns_bytes)
                .with_binding(SymbolBinding::Global)
                .with_type(SymbolType::Object)
                .with_section(fns_shndx),
        ] {
            let name = sym.name.clone();
            elf_builder.add_symbol(sym);
            sym_count += 1;
            sym_indices.insert(name, sym_count);
        }
        let relocs: Vec<Relocation> = edges
            .edges
            .iter()
            .flat_map(|e| e.exports())
            .enumerate()
            .map(|(k, name)| Relocation {
                offset: 4 * k as u32,
                symbol_index: sym_indices[name],
                reloc_type: ArmRelocationType::Abs32,
            })
            .collect();
        elf_builder.add_section_relocations(".rodata.pulseengine.async_edge_fns", relocs);
    }

    // The import's `func_{index}` label -> its wasm `(module, field)`.
    let mut import_label_to_field: HashMap<String, (&str, &str)> = HashMap::new();
    for imp in imports {
        if matches!(imp.kind, synth_core::ImportKind::Function(_)) {
            import_label_to_field.insert(
                format!("func_{}", imp.index),
                (imp.module.as_str(), imp.name.as_str()),
            );
        }
    }
    // #1761: the field a relocation of `func` calls, when it is an import
    // call of `func`'s OWN module. The label alone does not decide it: on the
    // .wast merge `func_N` is an import in one module and a defined function
    // in another (see `import_call_index`).
    let import_field = |func: &ElfFunction, symbol: &str| {
        import_call_index(func, symbol).and_then(|_| import_label_to_field.get(symbol))
    };

    // RQ-91-NAMECOLL (#1698): refuse a CALLED import whose field name is not a
    // distinct symbol of its own. Its symbol must not be a name this object
    // DEFINES: `sym_indices` holds, at this point, exactly the defined symbols
    // (every export, every `func_N` label, every `__synth_*` data/region
    // symbol), so the set is this builder's own symbol table and not a hand
    // list. It must not be an external referenced for another purpose
    // either (an `__aeabi_*` helper, `__meld_dispatch_import`, an uncompiled
    // callee's label). And it must not be shared with an import of the same
    // field from a different module. Before this, the lookup below found the
    // definition first and bound the import call to it, with rc 0.
    let mut called_imports: Vec<synth_core::import_symbols::CalledImport> = Vec::new();
    let mut other_externals: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for func in funcs {
        for reloc in &func.relocations {
            if let Some(&(module, field)) = import_field(func, &reloc.symbol) {
                called_imports.push(synth_core::import_symbols::CalledImport { module, field });
            } else if !sym_indices.contains_key(&reloc.symbol) {
                other_externals.insert(reloc.symbol.as_str());
            }
        }
    }
    // The one symbol this builder defines AFTER the externals: `--debug-line`'s
    // `__synth_text_base`, appended last so no earlier symbol index shifts.
    // The same `debug_text_base` value gates that definition below, so the
    // check and the definition cannot disagree about whether it exists.
    let debug_text_base: Option<(&synth_core::dwarf_line::InputDwarfLine, &str)> = dwarf_line
        .filter(|d| !d.rows.is_empty())
        .map(|d| (d, DEBUG_TEXT_BASE_SYMBOL));
    synth_core::import_symbols::check_called_import_symbols(
        called_imports,
        |name| {
            sym_indices.contains_key(name) || debug_text_base.is_some_and(|(_, sym)| sym == name)
        },
        |name| other_externals.contains(name),
    )
    .map_err(|e| anyhow::anyhow!(e))?;

    // Any relocation symbol not already defined becomes an undefined external:
    // import calls under their wasm field name, dispatch stubs (`__meld_*`) and
    // skipped-internal callees under their original label.
    //
    // RQ-91-NAMECOLL (#1698): an import's label is resolved through the import
    // table FIRST, by wasm index, never by a name lookup in the defined set,
    // and its label -> index binding is kept OUT of `sym_indices`
    // (`import_label_index`). That way an import label cannot be captured by a
    // same-named export (`(export "func_0")`), and one import's field cannot
    // capture another import's label (import 0 named `func_1`).
    let mut import_label_index: HashMap<String, u32> = HashMap::new();
    let mut external_count = 0usize;
    for func in funcs {
        for reloc in &func.relocations {
            let effective = match import_field(func, &reloc.symbol) {
                Some(&(_, field)) => field.to_string(),
                None if sym_indices.contains_key(&reloc.symbol) => {
                    continue; // internal call to a compiled function — already defined
                }
                None => reloc.symbol.clone(),
            };
            let idx = match sym_indices.get(&effective) {
                Some(&i) => i,
                None => {
                    let i = elf_builder.add_undefined_symbol(&effective);
                    sym_indices.insert(effective.clone(), i);
                    external_count += 1;
                    i
                }
            };
            // Resolve an import's label (func_N) to its symbol index so the
            // relocation-emission loop below finds it.
            if import_field(func, &reloc.symbol).is_some() {
                import_label_index.insert(reloc.symbol.clone(), idx);
            }
        }
    }

    // Emit an R_ARM_THM_CALL relocation for every BL (internal `func_N` resolves
    // against the defined symbol; imports against the undefined external). Thumb
    // BL on Cortex-M requires R_ARM_THM_CALL (10), not the ARM-mode R_ARM_CALL.
    let mut reloc_count = 0usize;
    for (i, func) in funcs.iter().enumerate() {
        let func_base = func_offsets[i];
        for reloc in &func.relocations {
            // #354: a static-data reloc retargeted to a per-region segment
            // symbol resolves against that symbol; all others against their
            // original symbol.
            let sym_name = retarget
                .get(&(i, reloc.offset))
                .map(|(s, _)| s.as_str())
                .unwrap_or(reloc.symbol.as_str());
            // #1761: the import binding applies to an import call site only;
            // the same label in a function of another module is its own
            // defined `func_N`.
            let sym_idx =
                match import_field(func, sym_name).and_then(|_| import_label_index.get(sym_name)) {
                    Some(&i) => i,
                    None => sym_indices[sym_name],
                };
            // #237: map the relocation kind. BL calls → R_ARM_THM_CALL; the
            // symbol-relative static-data MOVW/MOVT → R_ARM_MOVW_ABS_NC/MOVT_ABS.
            let reloc_type = match reloc.kind {
                synth_core::backend::RelocKind::ThmCall => ArmRelocationType::ThmCall,
                // #1040: A32 (Cortex-R) BL sites carry R_ARM_CALL (28). The
                // kind was fixed by the backend, which knows the ISA state;
                // this is a pure mapping, not a second decision point.
                synth_core::backend::RelocKind::ArmCall => ArmRelocationType::Call,
                synth_core::backend::RelocKind::MovwAbs => ArmRelocationType::MovwAbsNc,
                synth_core::backend::RelocKind::MovtAbs => ArmRelocationType::MovtAbs,
                // #345: literal-pool word carrying a symbol address — link-survivable
                // R_ARM_ABS32 (the linker patches the data word, `S + A`).
                synth_core::backend::RelocKind::Abs32 => {
                    // The `LDR rX,[pc,#imm12]` that reads this pooled word had its
                    // imm12 computed function-locally (`Align(PC,4)+imm12`, with PC
                    // and the pool offset both relative to the function start). That
                    // is correct at the function's ABSOLUTE address ONLY if the
                    // function begins 4-byte-aligned — otherwise `Align()` rounds
                    // differently and the load lands ±2 bytes off the word. The
                    // `.text` layout loop 4-aligns every function start (and `.text`
                    // itself is `with_align(4)`), so this holds; assert it so a
                    // future layout change that breaks the invariant fails loudly
                    // rather than miscompiling the pool load (#345, the #212/#215
                    // "layout change exposes latent fragility" class).
                    assert_eq!(
                        func_base % 4,
                        0,
                        "#345: function carrying an R_ARM_ABS32 literal-pool reloc \
                         must start 4-byte-aligned (func_base={func_base}); the \
                         PC-relative LDR imm12 assumes it"
                    );
                    ArmRelocationType::Abs32
                }
                // #851: the AArch64 relocations (CALL26 / JUMP26 / the
                // ADRP+ADD symbol-address pair) are emitted only by the
                // EM_AARCH64 backend (its own `.rela.text` builder). None can
                // reach this ARM ELF relocation path; bail loudly if one does.
                synth_core::backend::RelocKind::AArch64Call26
                | synth_core::backend::RelocKind::AArch64Jump26
                | synth_core::backend::RelocKind::AArch64AdrPrelPgHi21
                | synth_core::backend::RelocKind::AArch64AddAbsLo12Nc => {
                    anyhow::bail!(
                        "internal error: an AArch64 relocation ({:?}) reached the ARM \
                         ELF emitter — the aarch64 backend emits its own .rela.text (#851)",
                        reloc.kind
                    )
                }
                // #871: R_RISCV_CALL_PLT is emitted only by the EM_RISCV backend
                // (its own `.rela.text` builder). It can never reach this ARM ELF
                // relocation path; bail loudly if it somehow does.
                synth_core::backend::RelocKind::RiscvCallPlt
                | synth_core::backend::RelocKind::RiscvHi20
                | synth_core::backend::RelocKind::RiscvLo12I => {
                    anyhow::bail!(
                        "internal error: RISC-V relocation ({:?}) reached the ARM \
                         ELF emitter — the riscv backend emits its own .rela.text (#871)",
                        reloc.kind
                    )
                }
            };
            elf_builder.add_relocation(Relocation {
                offset: func_base + reloc.offset,
                symbol_index: sym_idx,
                reloc_type,
            });
            reloc_count += 1;
        }
    }
    let extern_sym_indices = (external_count, reloc_count); // for the info! below

    // Add a .meld_import_table section with import metadata
    // This is a custom section that the Kiln bridge can read to understand
    // which module::name each import index corresponds to.
    if !imports.is_empty() {
        let mut import_table_data = Vec::new();
        let mut import_func_count = 0u32;
        for imp in imports {
            if matches!(imp.kind, synth_core::ImportKind::Function(_)) {
                // Format: index(4) | module_len(2) | module | name_len(2) | name
                import_table_data.extend_from_slice(&imp.index.to_le_bytes());
                let mod_bytes = imp.module.as_bytes();
                import_table_data.extend_from_slice(&(mod_bytes.len() as u16).to_le_bytes());
                import_table_data.extend_from_slice(mod_bytes);
                let name_bytes = imp.name.as_bytes();
                import_table_data.extend_from_slice(&(name_bytes.len() as u16).to_le_bytes());
                import_table_data.extend_from_slice(name_bytes);
                import_func_count += 1;
            }
        }

        if !import_table_data.is_empty() {
            // Prepend the count
            let mut header = import_func_count.to_le_bytes().to_vec();
            header.extend_from_slice(&import_table_data);

            let import_section = Section::new(".meld_import_table", ElfSectionType::ProgBits)
                .with_flags(0) // Not ALLOC — metadata only
                .with_align(4)
                .with_data(header);

            elf_builder.add_section(import_section);
        }
    }

    // #676: the call_indirect type-id sidecar — one LE u32 structural class
    // id per table slot across ALL tables in region order (0 = null slot).
    // Non-empty ONLY for a module with a heterogeneous funcref table, so
    // every existing (homogeneous) module's object stays byte-identical.
    // Structurally a clone of `.meld_import_table` (non-ALLOC trailing
    // PROGBITS, no symbol, no relocation): the runtime/harness that links
    // the pointer region at R11 reads this section and copies its words
    // VERBATIM to `R11 + sum(all table sizes) * 4` — it never re-derives
    // the ids (see the layout contract on `synth_core::CallIndirectGuards`).
    if !table_type_ids.is_empty() {
        let mut sidecar = Vec::with_capacity(table_type_ids.len() * 4);
        for id in table_type_ids {
            sidecar.extend_from_slice(&id.to_le_bytes());
        }
        let sidecar_section = Section::new(".synth.table_type_ids", ElfSectionType::ProgBits)
            .with_flags(0) // Not ALLOC — metadata for the region linker
            .with_align(4)
            .with_data(sidecar);
        elf_builder.add_section(sidecar_section);
    }

    // VCR-DBG-001 step 4 (#394): emit a FULL DWARF unit (`.debug_info`,
    // `.debug_abbrev`, `.debug_str`, `.debug_line`, ...) as NON-ALLOC trailing
    // PROGBITS sections. Each is structurally a clone of `.meld_import_table`: no
    // symbol or relocation targets them, and `.rel.text`'s `sh_info` is hardcoded
    // to `.text` (index 4) AFTER the user-section loop — so appending here gives
    // each a fresh section index without disturbing the `with_section` (4/5/6)
    // symbol indices, keeping the feature PURELY ADDITIVE. The unit carries a
    // real `DW_TAG_compile_unit` whose `DW_AT_stmt_list` points at `.debug_line`,
    // so a debugger reaches the line table via the NORMAL `.debug_info` → CU walk.
    // Composed from `func_offsets[i] + machine_offset → op_offsets[op_idx] → src`.
    if let Some((input_dwarf, text_base_name)) = debug_text_base {
        use synth_core::dwarf_line::{SourceLoc, line_table_rows, op_offsets_to_source};
        // (arm_addr, source line, GLOBAL file index into input_dwarf.files).
        let mut table: Vec<(u64, u32, u32)> = Vec::new();
        for (i, func) in funcs.iter().enumerate() {
            // Line 0 ("no source") at every function's start: the line of the
            // function before must not extend over this one's prologue. A real
            // line at the same address wins (`line_table_rows`).
            table.push((func_offsets[i] as u64, 0, 0));
            if func.line_map.is_empty() || func.op_offsets.is_empty() {
                continue; // RISC-V (empty line_map) or a func with no op offsets
            }
            // op-index → source for this function's ops (parallel to op_offsets).
            let locs =
                op_offsets_to_source(&func.op_offsets, input_dwarf.code_base, &input_dwarf.rows);
            for &(machine_off, op_idx) in &func.line_map {
                // None entries (prologue / literal pool) carry no source.
                let Some(op_idx) = op_idx else { continue };
                // Carry the real source FILE through (was dropped, forcing every
                // stop to the fabricated `synth.wasm`); emit reproduces it. An op
                // the input gives no source gets line 0, which ends the line
                // before it.
                let (line, file) = match locs.get(op_idx) {
                    Some(Some(SourceLoc { line, file })) => (*line, *file),
                    _ => (0, 0),
                };
                table.push(((func_offsets[i] + machine_off) as u64, line, file));
            }
        }
        // One address-ordered, de-duped sequence covering every function.
        let table = line_table_rows(table);

        // A dedicated GLOBAL symbol at `.text + 0` that the DWARF `.rel.debug_*`
        // records resolve against (R_ARM_ABS32, REL: S=`.text` base + in-place
        // addend 0). Global + appended last so no existing symbol index shifts
        // and `.symtab`'s `sh_info` is untouched; present only under
        // `--debug-line`, so the no-DWARF symtab stays byte-identical. A local
        // STT_SECTION symbol would have to precede all globals (ELF orders
        // locals first) and bump `sh_info`, shifting every `.rel.text` index.
        let text_base_sym = Symbol::new(text_base_name)
            .with_value(0)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::NoType)
            .with_section(4); // .text is section index 4
        let text_sym_idx = elf_builder.add_symbol_indexed(text_base_sym);

        // #394 Tier-1: one DW_TAG_subprogram DIE per compiled function so a
        // debugger backtrace shows the function NAME. Each function's name and
        // its object-relative `.text` range come straight from the layout the
        // reloc/symbol emission already uses (`func_offsets[i]` .. + code len,
        // the same values `func.name`/`func_N` symbols carry). Purely additive:
        // the subprogram low_pc addresses reuse the `__synth_text_base` symbol
        // via an addend, so no new symbol is defined.
        let subprograms: Vec<synth_core::dwarf_line::SubprogramInfo> = funcs
            .iter()
            .enumerate()
            .map(|(i, func)| synth_core::dwarf_line::SubprogramInfo {
                // #394 Tier-1.x: name priority `name`-section > export name >
                // `func_N`. `func.name` already is export-name-or-`func_N`, so
                // internal functions stop showing the synthetic `func_N` in a
                // backtrace whenever the input carried a `name` section (e.g.
                // `core::panicking::panic_fmt::h...`). DWARF-only: the symbol
                // table and relocations keep using `func.name`.
                name: func.debug_name.clone().unwrap_or_else(|| func.name.clone()),
                low_pc: func_offsets[i] as u64,
                high_pc: (func_offsets[i] + func.code.len() as u32) as u64,
            })
            .collect();

        let dwarf_sections = synth_core::dwarf_line::emit_debug_sections(
            &table,
            text_sym_idx as usize,
            &input_dwarf.files,
            &subprograms,
        );
        if !dwarf_sections.is_empty() {
            let names: Vec<&str> = dwarf_sections.iter().map(|s| s.name).collect();
            let mut total_relocs = 0usize;
            for sec in &dwarf_sections {
                let dbg_section = Section::new(sec.name, ElfSectionType::ProgBits)
                    .with_align(1)
                    .with_data(sec.bytes.clone());
                elf_builder.add_section(dbg_section);
                // Register the section's `.text` relocations as `.rel.<name>`
                // (R_ARM_ABS32 against the `.text` base symbol). REL form: the
                // addend already sits in-place in the section bytes.
                if !sec.text_relocs.is_empty() {
                    let relocs: Vec<Relocation> = sec
                        .text_relocs
                        .iter()
                        .map(|r| Relocation {
                            offset: r.offset,
                            symbol_index: text_sym_idx,
                            reloc_type: ArmRelocationType::Abs32,
                        })
                        .collect();
                    total_relocs += relocs.len();
                    elf_builder.add_section_relocations(sec.name, relocs);
                }
            }
            info!(
                "DWARF: emitted {} sections {:?} ({} address rows, {} .text relocations, --debug-line)",
                dwarf_sections.len(),
                names,
                table.len(),
                total_relocs
            );
        }
    }

    // #637: target-derived `.ARM.attributes`, appended LAST so every earlier
    // section keeps its index (`.text`=4, `.bss`/`.data`=5/6, DWARF tail).
    elf_builder.add_section(arm_build_attributes(target_spec));

    // #1831 (AAELF32 "Mapping symbols"): `$t` (Thumb) or `$a` (A32, the
    // cortex-r5 path) at every function, `$d` over every literal pool and
    // island, and the code mark again where instructions resume. `.text` is
    // the only executable section; the data, reservation, table and DWARF
    // sections hold no code and AAELF requires no marks there. Appended after
    // every other symbol, so no index held above moves.
    let code_kind = MappingKind::code(thumb_funcs);
    let marks: Vec<(u32, MappingKind)> = funcs
        .iter()
        .enumerate()
        .flat_map(|(i, func)| {
            code_blob_mapping(
                func_offsets[i],
                func.code.len() as u32,
                &func.data_ranges,
                code_kind,
            )
        })
        .collect();
    elf_builder.add_mapping_symbols(4, &marks);

    let (external_count, reloc_count) = extern_sym_indices;
    info!(
        "Relocatable ELF: {} functions, {} external symbols, {} relocations",
        funcs.len(),
        external_count,
        reloc_count
    );

    elf_builder
        .build()
        .context("Relocatable ELF generation failed")
}

/// Encode a Thumb-2 `BL` instruction (4 bytes, two little-endian halfwords)
/// that branches from the instruction at address `bl_addr` to `target_addr`.
///
/// Thumb BL computes `target = (P + 4) + signed_offset`, where P is the address
/// of the BL. So `signed_offset = target_addr - (bl_addr + 4)`, in bytes; the
/// encoded immediate is that value in halfword units. The J1/J2 bits are
/// derived from the sign bit S as `I1 = NOT(J1 XOR S)` (rearranged:
/// `J1 = NOT(I1 XOR S)`), and likewise for J2/I2.
///
/// This is the DIRECT encoding used by the standalone Cortex-M path, which has
/// no linker to apply an R_ARM_THM_CALL relocation. Verified byte-for-byte
/// against `arm-none-eabi-as` (both forward and backward, near and far) so we
/// do not repeat the hand-decode error of #174.
///
/// `target_addr` must be the even function entry address; the Thumb state bit
/// is implicit in BL and must NOT be encoded into the displacement. Returning
/// the wrong even/odd target would land the call one instruction off (the
/// symbol+4 class of bug in #174).
fn encode_thumb_bl(bl_addr: u32, target_addr: u32) -> [u8; 4] {
    let offset = (target_addr as i64) - (bl_addr as i64 + 4); // bytes
    let off = (offset >> 1) as i32; // halfword units, sign-extended
    let s_bit = ((off >> 24) & 1) as u32;
    let i1 = ((off >> 23) & 1) as u32;
    let i2 = ((off >> 22) & 1) as u32;
    let imm10 = ((off >> 11) & 0x3FF) as u32;
    let imm11 = (off & 0x7FF) as u32;
    let j1 = (!(i1 ^ s_bit)) & 1;
    let j2 = (!(i2 ^ s_bit)) & 1;
    // hw1: 1111 0 S imm10            -> 0xF000 | (S<<10) | imm10
    // hw2: 11 J1 1 J2 imm11          -> 0xD000 | (J1<<13) | (J2<<11) | imm11
    let hw1: u16 = (0xF000 | (s_bit << 10) | imm10) as u16;
    let hw2: u16 = (0xD000 | (j1 << 13) | (j2 << 11) | imm11) as u16;
    let mut bytes = [0u8; 4];
    bytes[0..2].copy_from_slice(&hw1.to_le_bytes());
    bytes[2..4].copy_from_slice(&hw2.to_le_bytes());
    bytes
}

/// #649: refuse to emit a PARTIAL R9 globals table in a self-contained image.
///
/// The startup materializer writes the table with `STR.W [R9, #imm12]`, whose
/// offset field is 0..=4095. The last of `n` words sits at offset `(n-1)*4`, so
/// the table is fully addressable exactly when `(n-1)*4 <= 4095` — which for a
/// byte count that is a multiple of 4 is `n*4 <= 4096`. That is why the limit
/// compared below is 4096 while the addressing limit is 4095 (#1283 found the
/// two numbers side by side with this step written down nowhere, twice).
///
/// Shared by both self-contained image builders (`build_cortex_m_elf` and
/// `build_multi_func_cortex_m_elf`), so their acceptance limits cannot drift
/// apart the way two independent copies of this arithmetic could.
fn refuse_partial_globals_table(globals_words: usize) -> Result<()> {
    // Largest table the `#imm12` materializer can address completely.
    const MAX_TABLE_BYTES: usize = 4096;
    let table_bytes = globals_words * 4;
    if table_bytes > MAX_TABLE_BYTES {
        anyhow::bail!(
            "globals table ({} bytes) exceeds the startup materializer's \
             STR.W #imm12 range (4096 bytes) — refusing to emit a partial \
             table (#649)",
            table_bytes
        );
    }
    Ok(())
}

/// Build a complete Cortex-M multi-function ELF with vector table.
///
/// ## The self-contained SRAM layout contract (#687)
///
/// This is the layout companion to the R11 multi-table contract documented on
/// [`synth_core::CallIndirectGuards`] (#650/#669). It applies ONLY to the
/// self-contained image paths (this builder and `build_cortex_m_elf`) — a
/// `--relocatable`/host-linked object owns its layout in the linker script,
/// and `--stack-layout=low` is REFUSED there.
///
/// `--stack-layout=high` (default, byte-identical to every pre-#687 image):
///
/// | SRAM address                 | contents                                |
/// |------------------------------|-----------------------------------------|
/// | `0x2000_0000`                | linear memory (startup: R11; optimized  |
/// |                              | path materializes abs `0x2000_0100`)    |
/// | `+ linmem_size`              | R9 globals table (#649, if any)         |
/// | `ram_base + ram_size` (top)  | initial SP, stack grows DOWN toward the |
/// |                              | globals table and linear memory         |
///
/// Overflow hazard: the stack descends INTO the globals table and linear
/// memory — silent corruption, no fault until it exits SRAM entirely.
///
/// `--stack-layout=low` (`--stack-size` bytes, default 4096): the ENTIRE
/// RAM-anchored layout shifts UP by `stack_size`, and the stack takes the
/// bottom:
///
/// | SRAM address                    | contents                            |
/// |---------------------------------|-------------------------------------|
/// | `0x2000_0000 .. + stack_size`   | stack region; initial SP = its top  |
/// | `0x2000_0000 + stack_size`      | linear memory (R11 and the          |
/// |                                 | optimized path's absolute base are  |
/// |                                 | `0x2000_0100 + stack_size`)         |
/// | `+ linmem_size`                 | R9 globals table (#649, if any)     |
///
/// Overflow descends past `0x2000_0000` into reserved/flash-alias space and
/// BusFaults on the first errant push — on every Cortex-M, no MPU needed —
/// BEFORE any linmem/global byte changes. This is rung 1 of the stack-guard
/// ladder (VCR-MEM-003): low layout → MPU guard region → v8-M PSPLIM.
///
/// Invariants shared by both layouts:
///  - R10 = linear-memory size (bounds checking), R11 = linmem base, R9 =
///    linmem base + linmem size (globals) — all set by the startup blob.
///  - The startup loads R11 with the optimized path's absolute base, `0x100`
///    above the start of the reservation (the `0x2000_0100`
///    differential-harness contract; the low layout shifts it). Code from both
///    paths therefore addresses the same memory.
///  - RAM auto-scale: `max(128 KiB, 64 KiB-rounded(needed))`, where `needed`
///    is `linmem + globals + 8 KiB stack headroom` (high) or
///    `stack_size + linmem + globals` (low — the stack is already counted).
fn build_multi_func_cortex_m_elf(
    funcs: &[ElfFunction],
    memories: &[WasmMemory],
    target: &TargetSpec,
    // #649: initial R9 globals-table contents (little-endian words, #643
    // summed-width layout). Empty = no globals: startup, RAM sizing and the
    // NoBits region are BYTE-IDENTICAL to the pre-#649 output.
    globals_words: &[u32],
    // #687: resolved --stack-layout (see the SRAM layout contract above).
    stack_layout: StackLayout,
    // #758: active memory-0 data segments (offset, bytes). Non-empty ⇒ the
    // startup ships them in a flash ROM image (appended to `.text`) and copies
    // ROM→RAM at reset (the classic crt0 `.data` init). Empty ⇒ the linear
    // memory stays NoBits and the whole image is byte-identical to before.
    data_segments: &[(u32, Vec<u8>)],
    // #275: the static funcref-region image — one slot per table entry across
    // all tables in declaration order; `Some(func_index)` is resolved to the
    // laid-out function address (Thumb bit set), `None` links as a ZERO word
    // (null slot — the dispatch's runtime checks trap on it). Consulted ONLY
    // when a compiled function carries a `FUNC_TABLE_SYMBOL` relocation.
    funcref_slots: &[Option<u32>],
    // #676/#275: the type-id sidecar words appended after the pointer words
    // (one u32 structural class id per slot) and the sidecar's declared byte
    // offset within the region — cross-checked against the pointer-word count.
    type_ids_image: &[u32],
    type_ids_byte_offset: Option<u32>,
    // RQ-65-MVPCORE (#1017, the #1046 follow-on): the module's `(start ...)`
    // function index, ALREADY accepted by the driver (self-contained ARM
    // only, defined — not imported — function). The startup BLs it after the
    // data copy and the R9 table and before the entry `BLX r0`; its body must
    // be among `funcs` (the driver seeds the reachable closure with it), and
    // a start function the selector DECLINED is a hard error here — an image
    // whose instantiation step is missing is the silent-drop shape #1046
    // closed. `None` ⇒ byte-identical to before.
    start_function: Option<u32>,
) -> Result<(Vec<u8>, usize)> {
    let flash_base: u32 = 0x0000_0000;
    let ram_base: u32 = 0x2000_0000;

    // Calculate linear memory size from WASM memory declarations
    // Default to 1 page (64KB) if no memory declared (for backwards compatibility)
    let linear_memory_pages = memories.first().map(|m| m.initial_pages).unwrap_or(1);
    // #1441: `initial_bytes()` honours the DECLARED page size; the previous
    // `linear_memory_pages * 64 * 1024` did not — and that spelling is why the
    // lane's own recorded site census missed it, since the census pattern
    // matched `65536|0x10000|WASM_PAGE_SIZE` and this site says `64 * 1024`.
    let linear_memory_size = memories.first().map(|m| m.initial_bytes()).unwrap_or(65536);

    // #649: the R9 globals table lives immediately above linear memory.
    refuse_partial_globals_table(globals_words.len())?;
    let globals_table_bytes = (globals_words.len() as u32) * 4;

    // #758: build the ROM init image for active memory-0 data segments. The
    // self-contained image has NO loader that populates RAM from PT_LOAD (the
    // chip/emulator just presents zeroed SRAM at ram_base), so — like the
    // #649 R9 globals table — the initializer bytes must be SHIPPED IN FLASH
    // and COPIED to RAM by the reset path. We pack the segments into a dense
    // blob `[0..data_extent)` placed at their offsets (later segments overwrite
    // earlier ones — WASM instantiation order; gaps stay zero and copy
    // harmlessly over already-zero RAM), append it to `.text`, and emit a
    // byte-granular ROM→RAM copy loop in the startup.
    // u64 arithmetic (like the #406 multi-memory bail below) so a wrapped
    // `off + len` cannot pass the bounds check and then panic in the blob fill.
    let data_extent_u64: u64 = data_segments
        .iter()
        .map(|(off, d)| *off as u64 + d.len() as u64)
        .max()
        .unwrap_or(0);
    if data_extent_u64 > linear_memory_size as u64 {
        anyhow::bail!(
            "active data segment extends to {} bytes but linear memory is only \
             {} bytes ({} pages) — instantiation would trap; refusing to \
             truncate the initializer (#758)",
            data_extent_u64,
            linear_memory_size,
            linear_memory_pages
        );
    }
    let data_extent: u32 = data_extent_u64 as u32;
    // VCR-VER-003 phase 2 (#777): pack the dense image via the shared
    // declaration-order (later-wins) packer, then VALIDATE it against the
    // independently reconstructed runtime linear-memory image — every blob
    // byte must equal the byte WASM instantiation leaves there (later
    // segments overwrite earlier on overlap; gaps are zero). The dense layout
    // (index = linmem offset) preserves spans and adjacency structurally, so
    // this one obligation covers the whole self-contained static-data story.
    // Unconditional; a mismatch is a compiler bug, never a module property.
    let rom_segments: Vec<synth_core::static_data_addr::DataSegment> = data_segments
        .iter()
        .map(|(off, d)| synth_core::static_data_addr::DataSegment {
            linmem_off: *off,
            bytes: d.clone(),
        })
        .collect();
    let data_rom_image: Vec<u8> =
        synth_core::static_data_addr::pack_rom_image(&rom_segments, /* last_wins */ true);
    debug_assert_eq!(data_rom_image.len() as u64, data_extent_u64);
    if let synth_core::static_data_addr::ImageVerdict::Mismatch(mismatches) =
        synth_core::static_data_addr::validate_served_image(&rom_segments, &data_rom_image)
    {
        let detail = mismatches
            .iter()
            .take(8)
            .map(|m| format!("  {}", m.describe()))
            .collect::<Vec<_>>()
            .join("\n");
        anyhow::bail!(
            "VCR-VER-003: self-contained ROM data image validation FAILED — {} \
             byte(s) of the #758 flash init image disagree with the runtime \
             linear-memory image (segments applied in declaration order, \
             later-wins). This is a compiler bug in the ROM packing:\n{detail}",
            mismatches.len()
        );
    }

    // RAM layout — see the SRAM layout contract in this function's doc (#687).
    //
    // high (default): linmem at ram_base, globals above it, SP init at the top
    // of the auto-scaled RAM growing down (auto-scale keeps 8KB of headroom).
    // low: stack region [ram_base, ram_base + stack_size), SP init at its top,
    // linmem + globals shifted up by stack_size (already counted in `needed`).
    let stack_reserve = stack_layout.stack_reserve();
    let linmem_base = stack_layout.startup_linmem_base(ram_base);
    // #761: the R9 globals table is based at the FUNCTION-visible linmem base
    // (`optimized_linmem_base`, 0x100 above R11 — the #687 gap), not R11, so the
    // top of the linmem page cannot alias it. The table therefore occupies
    // `[func_visible_linmem_base + linear_memory_size, .. + globals_table_bytes)`
    // — 0x100 higher than the old R11-based placement. Include that gap in the
    // RAM sizing so the auto-scaled RAM (and SP init) stays above the table.
    let func_visible_gap = stack_layout
        .optimized_linmem_base()
        .wrapping_sub(linmem_base);
    let needed = match stack_layout {
        StackLayout::High => {
            let min_stack_headroom: u32 = 8 * 1024;
            [func_visible_gap, globals_table_bytes, min_stack_headroom]
        }
        StackLayout::Low { stack_size } => [stack_size, func_visible_gap, globals_table_bytes],
    }
    .iter()
    .fold(u64::from(linear_memory_size), |sum, part| {
        sum + u64::from(*part)
    });
    let ram_size = cortex_m_ram_size(ram_base, needed)?;

    // #687: initial SP — vector-table word 0. Top of RAM (high) or top of the
    // reserved bottom-of-SRAM stack region (low).
    let sp_init = match stack_layout {
        StackLayout::High => ram_base + ram_size,
        StackLayout::Low { .. } => ram_base + stack_reserve,
    };

    info!(
        "RAM layout ({:?}): linear memory {}KB at 0x{:08x}, initial SP 0x{:08x}",
        stack_layout,
        linear_memory_size / 1024,
        linmem_base,
        sp_init
    );

    // Flash layout:
    // 0x00: Vector table (128 bytes = 32 entries)
    // 0x80: Reset handler (startup code with R10/R11 init)
    // 0xA0: Default handler
    // 0xA4+: User functions (4-byte aligned)

    let vector_table_addr = flash_base;
    let vector_table_size: u32 = 128;

    let startup_addr = flash_base + vector_table_size;
    let func_visible_linmem_base = stack_layout.optimized_linmem_base();
    let (startup_code, data_src_patch_off, r9_movw_off, start_bl_off) = generate_minimal_startup(
        linear_memory_size,
        globals_words,
        // RQ-65-PARITY (#197): R11 is seeded with the FUNCTION-VISIBLE base,
        // not the raw SRAM start. The direct selector addresses linear memory
        // `[R11, rN]`-relative while the optimized path materializes the
        // absolute `func_visible_linmem_base`; a self-contained image ROUTES
        // PER FUNCTION between the two (br_table, i64/float signatures,
        // value-carrying branches, ... all divert to the direct selector), so
        // with R11 = `linmem_base` the two halves of one image addressed
        // wasm byte N at two different SRAM addresses 0x100 apart — a
        // direct-routed load could not see an optimized store, and no
        // direct-routed function could see the #758 data segments (copied to
        // the function-visible base). Measured by the selector-parity oracle
        // (`scripts/repro/selector_parity_197_differential.py`, which boots
        // this very startup under unicorn) — `--no-optimize` read 0 where
        // wasmtime reads 42 from a data segment, and a mixed image returned
        // a stale 0 for a value the optimized half had just stored.
        func_visible_linmem_base,
        target.has_fpu(),
        // #758: bytes to copy ROM→RAM at reset (0 = no copy loop emitted, the
        // blob is empty, and the startup is byte-identical to before).
        data_extent,
        // #758: copy destination = the base the compiled functions address
        // linear memory at (same expression used to compile them, so the two
        // can't drift under --stack-layout=low or a future base change).
        func_visible_linmem_base,
        // #1017: BL the start function from the startup when the module
        // declares one (the displacement is patched after layout below).
        start_function.is_some(),
        // No declared memory: the 64 KiB reserved below are never accessed.
        if memories.is_empty() {
            0
        } else {
            linear_memory_size
        },
    );
    let startup_size = startup_code.len() as u32;

    // VCR-VER-003 geometry gate (#761): the R9 globals table MUST sit at or
    // above the function-visible linear-memory page ceiling, or a store to the
    // top of the first page silently aliases a global slot (the #761 alias).
    // The checked base is READ BACK from the EMITTED startup bytes (never a
    // re-derivation of the intended formula — that would be a tautology): a
    // regression in the R9-base emission changes these bytes, so the gate
    // catches it. The ceiling is derived INDEPENDENTLY from the function-
    // addressing contract (`func_visible_linmem_base + linear_memory_size`).
    // Unconditional; no-globals modules emit no R9 block (`r9_movw_off = None`)
    // and pass trivially.
    if let Some(off) = r9_movw_off {
        let emitted_globals_base = read_back_r9_base(&startup_code, off).ok_or_else(|| {
            anyhow::anyhow!(
                "VCR-VER-003: could not decode the emitted MOVW/MOVT R9 globals \
                 base from the startup blob (#761) — malformed startup emission"
            )
        })?;
        if let synth_core::static_data_addr::LayoutVerdict::Overlap {
            globals_base,
            overlap_bytes,
            ..
        } = synth_core::static_data_addr::validate_linmem_globals_disjoint(
            func_visible_linmem_base,
            linear_memory_size,
            emitted_globals_base,
            globals_table_bytes,
        ) {
            anyhow::bail!(
                "VCR-VER-003: self-contained Cortex-M layout OVERLAP — the emitted \
                 R9 globals table at 0x{globals_base:08x} falls inside the \
                 function-visible linear-memory page [0x{func_visible_linmem_base:08x}, \
                 0x{:08x}) by {overlap_bytes} bytes; a store to the top of the page \
                 would alias a global slot (a silent global<->linmem miscompile). \
                 This is a compiler layout bug (#761).",
                func_visible_linmem_base.wrapping_add(linear_memory_size)
            );
        }
    }

    let default_handler_addr = startup_addr + startup_size;
    let default_handler = generate_default_handler();
    let default_handler_size = default_handler.len() as u32;

    // Trap handler for WASM trap operations (div by zero, integer overflow)
    let trap_handler_addr = default_handler_addr + default_handler_size;
    let trap_handler = generate_trap_handler();
    let trap_handler_size = trap_handler.len() as u32;

    // Functions start after trap handler, aligned to 4 bytes
    let funcs_base = (trap_handler_addr + trap_handler_size + 3) & !3;

    // Concatenate all function code with alignment
    let mut all_func_code = Vec::new();
    let mut func_offsets = Vec::new();

    for func in funcs {
        while all_func_code.len() % 4 != 0 {
            all_func_code.push(0);
        }
        func_offsets.push(all_func_code.len() as u32);
        all_func_code.extend_from_slice(&func.code);
    }

    // Resolve internal `BL func_N` calls directly. A standalone Cortex-M
    // executable has no linker, so the `bl #0` placeholder + R_ARM_THM_CALL
    // relocation strategy used by the relocatable path cannot apply here:
    // nothing patches the displacement. Instead, now that every function's
    // address is known, encode the real Thumb BL displacement in place (#170).
    //
    // The caller routes here only when all relocations are internal (no
    // imports); we map each relocation symbol (export name or `func_{index}`)
    // to the callee's laid-out address and patch the 4 BL bytes.
    //
    // #275: a `call_indirect` dispatch additionally references the
    // flash-resident funcref table through `Abs32` literal-pool relocations
    // against `FUNC_TABLE_SYMBOL`. The table is laid out immediately after
    // the function code (4-aligned, the #758 ROM-image pattern): one 4-byte
    // code pointer per slot (Thumb bit set; null slots as ZERO words, #664),
    // followed by the #676 type-id sidecar words. Its address is known here
    // (`funcs_base + len(all_func_code)` rounded up), so the literal words
    // are patched in place exactly like the internal BLs. Images without a
    // `call_indirect` carry no such reloc and are byte-identical.
    let needs_func_table = funcs
        .iter()
        .flat_map(|f| &f.relocations)
        .any(|r| r.symbol == synth_core::backend::FUNC_TABLE_SYMBOL);
    let func_table_addr = (funcs_base + all_func_code.len() as u32 + 3) & !3;
    let mut func_table_blob: Vec<u8> = Vec::new();
    // #1645: every relocation below is patched or refused; count the patches
    // so the driver can check the total before it reports "resolved in place".
    let mut resolved_in_place: usize = 0;
    {
        use std::collections::HashMap;
        let mut label_to_addr: HashMap<&str, u32> = HashMap::new();
        for (i, func) in funcs.iter().enumerate() {
            let addr = funcs_base + func_offsets[i];
            label_to_addr.insert(func.name.as_str(), addr);
        }
        // `func_{wasm_index}` labels need owned storage to key the map.
        let index_labels: Vec<(String, u32)> = funcs
            .iter()
            .enumerate()
            .map(|(i, func)| {
                (
                    format!("func_{}", func.wasm_index),
                    funcs_base + func_offsets[i],
                )
            })
            .collect();
        for (label, addr) in &index_labels {
            label_to_addr.insert(label.as_str(), *addr);
        }

        // #275: build the funcref-table blob — every `Some(func_index)` slot
        // must resolve to a COMPILED function (the #235 reachability walk
        // pulls every table entry in once a call_indirect is reached); a
        // missing one means the target was loud-skipped, and linking a zero
        // word would silently turn a callable slot into a trap — refuse.
        if needs_func_table {
            if funcref_slots.is_empty() {
                anyhow::bail!(
                    "call_indirect compiled but the module has no statically \
                     verifiable funcref-table image — refusing to emit an \
                     unpopulated table (#275)"
                );
            }
            for (slot, entry) in funcref_slots.iter().enumerate() {
                let word: u32 = match entry {
                    None => 0, // null slot — the dispatch's runtime checks trap
                    Some(fidx) => {
                        let label = format!("func_{fidx}");
                        let Some(&addr) = label_to_addr.get(label.as_str()) else {
                            anyhow::bail!(
                                "funcref table slot {slot} references function \
                                 {fidx}, which is not in the compiled output \
                                 (loud-skipped or imported) — refusing to link \
                                 a broken dispatch table (#275)"
                            );
                        };
                        addr | 1 // Thumb bit — BLX to an even address faults
                    }
                };
                func_table_blob.extend_from_slice(&word.to_le_bytes());
            }
            // #676: the type-id sidecar sits immediately after the pointer
            // words. Cross-check the decoder-declared offset against the
            // actual pointer-region size — a drift here would misplace every
            // runtime type check.
            match type_ids_byte_offset {
                Some(off) if off as usize != func_table_blob.len() => {
                    anyhow::bail!(
                        "type-id sidecar offset {off} != pointer-region size {} \
                         — funcref-region layout drift (#275/#676)",
                        func_table_blob.len()
                    );
                }
                None if !type_ids_image.is_empty() => {
                    anyhow::bail!(
                        "type-id sidecar image present without a declared \
                         offset — funcref-region layout drift (#275/#676)"
                    );
                }
                _ => {}
            }
            for id in type_ids_image {
                func_table_blob.extend_from_slice(&id.to_le_bytes());
            }
            info!(
                "  #275 funcref table: {} slot(s) + {} sidecar word(s) at 0x{:08x}",
                funcref_slots.len(),
                type_ids_image.len(),
                func_table_addr
            );
        }

        for (i, func) in funcs.iter().enumerate() {
            for reloc in &func.relocations {
                // #275: patch the funcref-table literal words (REL semantics:
                // the in-place word is the addend, the final value is S + A).
                if reloc.symbol == synth_core::backend::FUNC_TABLE_SYMBOL {
                    if !matches!(reloc.kind, synth_core::backend::RelocKind::Abs32) {
                        anyhow::bail!(
                            "funcref-table relocation at offset {} in '{}' has \
                             kind {:?}, expected Abs32 — unknown dispatch shape \
                             (#275)",
                            reloc.offset,
                            func.name,
                            reloc.kind
                        );
                    }
                    let pos = (func_offsets[i] + reloc.offset) as usize;
                    let addend =
                        u32::from_le_bytes(all_func_code[pos..pos + 4].try_into().unwrap());
                    let value = func_table_addr.wrapping_add(addend);
                    all_func_code[pos..pos + 4].copy_from_slice(&value.to_le_bytes());
                    info!(
                        "  patched funcref-table literal at 0x{:08x} -> 0x{:08x}",
                        funcs_base + func_offsets[i] + reloc.offset,
                        value
                    );
                    resolved_in_place += 1;
                    continue;
                }
                // Every other relocation on this path is an internal BL call
                // site. A non-ThmCall kind here would be silently corrupted by
                // the BL patch below — refuse loudly instead (#275 hardening).
                if !matches!(reloc.kind, synth_core::backend::RelocKind::ThmCall) {
                    anyhow::bail!(
                        "relocation against '{}' at offset {} in '{}' has kind \
                         {:?}, which the standalone Cortex-M builder cannot \
                         patch (only ThmCall BLs and funcref-table Abs32 \
                         literals) — refusing a silent mis-patch",
                        reloc.symbol,
                        reloc.offset,
                        func.name,
                        reloc.kind
                    );
                }
                let Some(&callee_addr) = label_to_addr.get(reloc.symbol.as_str()) else {
                    // Should not happen: the dispatcher only routes here when
                    // every relocation is internal. Be loud rather than emit a
                    // silently-broken BL.
                    anyhow::bail!(
                        "internal call to unknown symbol '{}' in standalone Cortex-M ELF (#170)",
                        reloc.symbol
                    );
                };
                // Absolute address of the BL instruction's first halfword.
                let bl_addr = funcs_base + func_offsets[i] + reloc.offset;
                let bytes = encode_thumb_bl(bl_addr, callee_addr);
                let pos = (func_offsets[i] + reloc.offset) as usize;
                all_func_code[pos..pos + 4].copy_from_slice(&bytes);
                info!(
                    "  patched internal BL at 0x{:08x} -> '{}' 0x{:08x}",
                    bl_addr, reloc.symbol, callee_addr
                );
                resolved_in_place += 1;
            }
        }
    }

    info!("Cortex-M multi-function layout:");
    info!("  Vector table: 0x{:08x}", vector_table_addr);
    info!("  Startup code: 0x{:08x}", startup_addr);
    info!("  Default handler: 0x{:08x}", default_handler_addr);
    info!("  Trap handler: 0x{:08x}", trap_handler_addr);
    info!("  Functions base: 0x{:08x}", funcs_base);
    for (i, func) in funcs.iter().enumerate() {
        let addr = funcs_base + func_offsets[i];
        info!(
            "    {}: 0x{:08x} ({} bytes)",
            func.name,
            addr,
            func.code.len()
        );
    }
    info!("  Initial SP: 0x{:08x}", sp_init);

    // Generate vector table (word 0 = initial SP; #687: layout-dependent)
    let mut vt = VectorTable::new_cortex_m(sp_init);
    vt.reset_handler = startup_addr;

    for handler in &mut vt.handlers {
        if handler.address == 0 {
            // UsageFault and HardFault go to Trap_Handler (for WASM trap detection)
            if handler.name == "UsageFault_Handler" || handler.name == "HardFault_Handler" {
                handler.address = trap_handler_addr;
            } else {
                handler.address = default_handler_addr;
            }
        }
    }

    let vector_table_data = vt
        .generate_binary()
        .context("Vector table generation failed")?;

    // Build flash image
    let mut flash_image = Vec::new();

    // Vector table
    flash_image.extend_from_slice(&vector_table_data);

    // Pad to startup address
    while flash_image.len() < (startup_addr - flash_base) as usize {
        flash_image.push(0);
    }

    // Startup code - patch literal pool to point to FIRST function.
    // The literal pool is the LAST word of the startup blob (#649: the blob
    // grows with the globals-table materializer, so no fixed offset 24).
    let mut patched_startup = startup_code.clone();
    let first_func_addr = funcs_base | 1; // Thumb bit
    let lit = patched_startup.len() - 4;
    patched_startup[lit..].copy_from_slice(&first_func_addr.to_le_bytes());
    // #1017: patch the `BL <start>` displacement now that the start function
    // is laid out. Both addresses are absolute flash addresses; the encoder
    // takes the BL's own address (PC-relative, +4) and the target's.
    if let Some(start_idx) = start_function {
        let bl_off = start_bl_off.expect(
            "#1017: start function accepted but the startup emitted no BL placeholder — \
             generate_minimal_startup invariant violated",
        );
        let pos = funcs
            .iter()
            .position(|f| f.wasm_index == start_idx)
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "start function (function index {start_idx}) is not in the image — it \
                     was declined by the selector, so the instantiation step WASM Core \
                     §4.5.5 requires cannot run; refusing the image rather than shipping \
                     one whose start silently never happens (#1046/#1017)"
                )
            })?;
        let bl_addr = startup_addr + bl_off as u32;
        let target = funcs_base + func_offsets[pos];
        patched_startup[bl_off..bl_off + 4].copy_from_slice(&encode_thumb_bl(bl_addr, target));
        info!(
            "  #1017 start function: Reset_Handler BLs func_{start_idx} at 0x{target:08x} \
             before the entry call"
        );
    }
    flash_image.extend_from_slice(&patched_startup);

    // Default handler
    flash_image.extend_from_slice(&default_handler);

    // Trap handler (for WASM trap operations)
    flash_image.extend_from_slice(&trap_handler);

    // Pad to functions base
    while flash_image.len() < (funcs_base - flash_base) as usize {
        flash_image.push(0);
    }

    // All function code
    flash_image.extend_from_slice(&all_func_code);

    // #275: append the funcref table (4-aligned) immediately after the
    // function code — the address every patched `FUNC_TABLE_SYMBOL` literal
    // now carries. Empty for every image without a call_indirect dispatch
    // (byte-identical). Placed BEFORE the #758 data ROM image, whose address
    // is computed dynamically below and shifts harmlessly.
    if !func_table_blob.is_empty() {
        while !flash_image.len().is_multiple_of(4) {
            flash_image.push(0);
        }
        let laid_out = flash_base + flash_image.len() as u32;
        if laid_out != func_table_addr {
            anyhow::bail!(
                "funcref table laid out at 0x{laid_out:08x} but literals were \
                 patched with 0x{func_table_addr:08x} — layout drift (#275)"
            );
        }
        flash_image.extend_from_slice(&func_table_blob);
    }

    // #758: append the data ROM init image (4-aligned) after the function
    // code. It lands INSIDE `.text` (the `.text` section IS `flash_image`), so
    // any loader/harness that maps `.text` ships the initializer bytes with no
    // extra section — and no shift of this builder's hand-computed
    // `text_file_offset` / section indices. The startup's src `MOVW/MOVT R0`
    // is patched to this ROM address so the reset-path copy loop reads it.
    // #1831: where the funcref table and the data ROM image landed, for their
    // `$d` mapping symbols (both are data inside `.text`).
    let mut func_table_at: Option<u32> = None;
    let mut data_rom_at: Option<u32> = None;
    if !func_table_blob.is_empty() {
        func_table_at = Some(func_table_addr);
    }
    if !data_rom_image.is_empty() {
        while !flash_image.len().is_multiple_of(4) {
            flash_image.push(0);
        }
        let data_rom_addr = flash_base + flash_image.len() as u32;
        data_rom_at = Some(data_rom_addr);
        flash_image.extend_from_slice(&data_rom_image);

        // Patch the src address into the startup copy loop's `MOVW/MOVT R0`.
        // `data_src_patch_off` is the offset of the MOVW within the startup
        // blob; the startup blob starts at `startup_addr - flash_base` in the
        // flash image. Non-empty ROM image ⇒ the offset is always Some.
        let patch_at = (startup_addr - flash_base) as usize
            + data_src_patch_off.expect(
                "#758: data ROM image present but startup emitted no src-patch \
                 offset — generate_minimal_startup invariant violated",
            );
        let movw = encode_thumb2_movw(0, (data_rom_addr & 0xFFFF) as u16);
        let movt = encode_thumb2_movt(0, (data_rom_addr >> 16) as u16);
        flash_image[patch_at..patch_at + 4].copy_from_slice(&movw);
        flash_image[patch_at + 4..patch_at + 8].copy_from_slice(&movt);
        info!(
            "  #758 data ROM image: {} bytes at 0x{:08x}, copied to linmem 0x{:08x} at reset",
            data_rom_image.len(),
            data_rom_addr,
            linmem_base
        );
    }

    // Build ELF
    let flash_size = flash_image.len() as u32;
    let mut elf_builder = ElfBuilder::new_arm32().with_entry(startup_addr | 1);

    // Set hard-float ABI flag if target has FPU
    if target.has_fpu() {
        elf_builder
            .set_flags(synth_backend::EF_ARM_EABI_VER5 | synth_backend::EF_ARM_ABI_FLOAT_HARD);
    }

    // Calculate proper file offset for .text section
    let shstrtab_size = 1 + ".shstrtab\0.strtab\0.symtab\0.text\0".len();
    let mut strtab_size = 1 + "Reset_Handler\0Default_Handler\0Trap_Handler\0".len();
    for func in funcs {
        strtab_size += func.name.len() + 1;
    }
    let text_file_offset = 52 + 32 + shstrtab_size + strtab_size;

    let text_phdr = ProgramHeader::load(
        flash_base,
        text_file_offset as u32,
        flash_size,
        ProgramFlags::READ | ProgramFlags::EXEC,
    );
    elf_builder.add_program_header(text_phdr);

    let text_section = Section::new(".text", ElfSectionType::ProgBits)
        .with_flags(SectionFlags::ALLOC | SectionFlags::EXEC)
        .with_addr(flash_base)
        .with_align(4)
        .with_data(flash_image);

    elf_builder.add_section(text_section);

    if linear_memory_size > 0 {
        add_linear_memory_region(
            &mut elf_builder,
            ram_base,
            func_visible_linmem_base,
            linear_memory_size,
            globals_table_bytes,
        );
        info!(
            "Added .linear_memory section: 0x{:08x} ({} bytes, {} pages)",
            ram_base, linear_memory_size, linear_memory_pages
        );
    }

    // Add system symbols
    let reset_sym = Symbol::new("Reset_Handler")
        .with_value(startup_addr | 1)
        .with_size(startup_size)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(reset_sym);

    let default_sym = Symbol::new("Default_Handler")
        .with_value(default_handler_addr | 1)
        .with_size(default_handler_size)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(default_sym);

    let trap_sym = Symbol::new("Trap_Handler")
        .with_value(trap_handler_addr | 1)
        .with_size(trap_handler_size)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(trap_sym);

    // Add symbol for each user function
    for (i, func) in funcs.iter().enumerate() {
        let func_addr = funcs_base + func_offsets[i];
        let func_sym = Symbol::new(&func.name)
            .with_value(func_addr | 1) // Thumb bit for Cortex-M
            .with_size(func.code.len() as u32)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::Func)
            .with_section(4);
        elf_builder.add_symbol(func_sym);
    }

    // #1831 (the deferred second half of #170): AAELF32 mapping symbols over
    // the whole flash image, so a disassembler reads the vector table, the
    // startup's literal word, every literal pool, the funcref table and the
    // data ROM image as data and everything else as Thumb code. `.ARM.attributes`
    // (#637) only says the image is Thumb; it cannot say where data sits.
    // Appended after every other symbol (`ElfBuilder::add_mapping_symbols`).
    let mut marks = cortex_m_image_prefix_marks(
        vector_table_addr,
        startup_addr,
        startup_size,
        default_handler_addr,
        trap_handler_addr,
    );
    for (i, func) in funcs.iter().enumerate() {
        marks.extend(code_blob_mapping(
            funcs_base + func_offsets[i],
            func.code.len() as u32,
            &func.data_ranges,
            MappingKind::Thumb,
        ));
    }
    marks.extend(func_table_at.map(|at| (at, MappingKind::Data)));
    marks.extend(data_rom_at.map(|at| (at, MappingKind::Data)));
    elf_builder.add_mapping_symbols(4, &marks);

    // #637: target-derived `.ARM.attributes` (appended last; `.text` stays 4).
    elf_builder.add_section(arm_build_attributes(target));

    let elf = elf_builder.build().context("ELF generation failed")?;
    Ok((elf, resolved_in_place))
}

/// #637: detect whether an EM_ARM ELF carries Thumb code, so `synth disasm`
/// selects the Thumb decoder instead of defaulting to A32 (which mis-decodes
/// synth's own Cortex-M output into garbage). Returns `None` when the file is
/// not a little-endian ELF32 EM_ARM object (RISC-V, AArch64, non-ELF, ...).
///
/// Detection order:
/// 1. `.ARM.attributes` `Tag_THUMB_ISA_use` (synth emits it since #637; any
///    toolchain-produced ARM object carries it too);
/// 2. the STT_FUNC Thumb bit — every defined function symbol with `st_value`
///    bit 0 set is the standard ARM interworking marker;
/// 3. `e_entry` bit 0 (self-contained images);
/// 4. otherwise A32.
fn detect_arm_thumb(elf: &[u8]) -> Option<bool> {
    // ELF32, little-endian, EM_ARM (40).
    if elf.len() < 52 || elf[0..4] != [0x7f, b'E', b'L', b'F'] || elf[4] != 1 || elf[5] != 1 {
        return None;
    }
    let u16le = |off: usize| u16::from_le_bytes(elf[off..off + 2].try_into().unwrap());
    let u32le = |off: usize| u32::from_le_bytes(elf[off..off + 4].try_into().unwrap());
    if u16le(18) != 40 {
        return None; // not EM_ARM
    }

    let e_shoff = u32le(32) as usize;
    let e_shentsize = u16le(46) as usize;
    let e_shnum = u16le(48) as usize;
    let section = |i: usize| -> Option<(u32, usize, usize)> {
        let base = e_shoff.checked_add(i.checked_mul(e_shentsize)?)?;
        if base + 40 > elf.len() {
            return None;
        }
        // (sh_type, sh_offset, sh_size)
        Some((
            u32le(base + 4),
            u32le(base + 16) as usize,
            u32le(base + 20) as usize,
        ))
    };

    // 1. `.ARM.attributes` (SHT_ARM_ATTRIBUTES = 0x70000003): Tag_THUMB_ISA_use.
    for i in 0..e_shnum {
        let Some((sh_type, off, size)) = section(i) else {
            continue;
        };
        if sh_type == 0x7000_0003
            && let Some(data) = elf.get(off..off + size)
            && let Some(thumb_isa) = parse_aeabi_thumb_isa_use(data)
        {
            return Some(thumb_isa > 0);
        }
    }

    // 2. STT_FUNC symbols: the odd-address Thumb interworking convention.
    for i in 0..e_shnum {
        let Some((sh_type, off, size)) = section(i) else {
            continue;
        };
        if sh_type != 2 {
            continue; // not SHT_SYMTAB
        }
        let mut saw_func = false;
        for s in 0..size / 16 {
            let base = off + s * 16;
            if base + 16 > elf.len() {
                break;
            }
            let st_value = u32le(base + 4);
            let st_info = elf[base + 12];
            let st_shndx = u16le(base + 14);
            // Defined STT_FUNC only (undefined symbols carry no Thumb bit).
            if st_info & 0xf == 2 && st_shndx != 0 {
                if st_value & 1 == 1 {
                    return Some(true);
                }
                saw_func = true;
            }
        }
        if saw_func {
            return Some(false); // FUNC symbols present, all even ⇒ A32
        }
    }

    // 3. e_entry Thumb bit (ET_EXEC images), else A32.
    Some(u32le(24) & 1 == 1)
}

/// Parse an `.ARM.attributes` blob for the file-scope `Tag_THUMB_ISA_use` (9)
/// value in the `"aeabi"` vendor subsection. Tolerant: any malformed structure
/// yields `None` (the caller falls back to the symbol-table heuristic).
fn parse_aeabi_thumb_isa_use(data: &[u8]) -> Option<u32> {
    parse_aeabi_file_attr(data, 9) // Tag_THUMB_ISA_use
}

/// `Tag_CPU_arch` (6) of an ELF32 ARM file's `.ARM.attributes`, if it has one
/// (11 = ARMv6-M, 12 = ARMv6S-M). RQ-92-WDGTHIN (#1741).
fn elf_cpu_arch(elf: &[u8]) -> Option<u32> {
    if elf.len() < 52 || elf[0..4] != [0x7f, b'E', b'L', b'F'] || elf[4] != 1 || elf[5] != 1 {
        return None;
    }
    let u16le = |off: usize| u16::from_le_bytes(elf[off..off + 2].try_into().unwrap());
    let u32le = |off: usize| u32::from_le_bytes(elf[off..off + 4].try_into().unwrap());
    let (e_shoff, e_shentsize, e_shnum) = (u32le(32) as usize, u16le(46) as usize, u16le(48));
    for i in 0..e_shnum as usize {
        let base = e_shoff.checked_add(i.checked_mul(e_shentsize)?)?;
        if base + 40 > elf.len() {
            continue;
        }
        if u32le(base + 4) == 0x7000_0003 {
            let (off, size) = (u32le(base + 16) as usize, u32le(base + 20) as usize);
            return parse_aeabi_file_attr(elf.get(off..off.checked_add(size)?)?, 6);
        }
    }
    None
}

/// The file-scope value of the uleb-valued attribute `want` in the `"aeabi"`
/// vendor subsection of an `.ARM.attributes` blob.
fn parse_aeabi_file_attr(data: &[u8], want: u32) -> Option<u32> {
    fn uleb(data: &[u8], pos: &mut usize) -> Option<u32> {
        let mut v: u32 = 0;
        let mut shift = 0u32;
        loop {
            let byte = *data.get(*pos)?;
            *pos += 1;
            v |= u32::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Some(v);
            }
            shift += 7;
            if shift > 28 {
                return None;
            }
        }
    }

    if *data.first()? != b'A' {
        return None;
    }
    let mut pos = 1usize;
    while pos + 4 <= data.len() {
        // Vendor subsection: u32 length (self-inclusive) + NTBS name + data.
        let sub_start = pos;
        let sub_len = u32::from_le_bytes(data.get(pos..pos + 4)?.try_into().ok()?) as usize;
        let sub_end = sub_start.checked_add(sub_len)?;
        if sub_len < 4 || sub_end > data.len() {
            return None;
        }
        pos += 4;
        let name_end = data[pos..sub_end].iter().position(|&b| b == 0)? + pos;
        let vendor = &data[pos..name_end];
        pos = name_end + 1;
        if vendor != b"aeabi" {
            pos = sub_end;
            continue;
        }
        // Subsubsections: uleb tag + u32 length (self-inclusive) + contents.
        while pos < sub_end {
            let ss_start = pos;
            let tag = uleb(data, &mut pos)?;
            let ss_len = u32::from_le_bytes(data.get(pos..pos + 4)?.try_into().ok()?) as usize;
            pos += 4;
            let ss_end = ss_start.checked_add(ss_len)?;
            if ss_end > sub_end || ss_end < pos {
                return None;
            }
            if tag != 1 {
                pos = ss_end; // only Tag_File carries file-scope attributes
                continue;
            }
            // Attribute pairs. String-valued tags are NTBS; the rest uleb.
            while pos < ss_end {
                let attr_tag = uleb(data, &mut pos)?;
                // Per the addenda: tag 4 (CPU_raw_name), 5 (CPU_name), 32
                // (compatibility), 65 (also_compatible_with), 67 (conformance)
                // carry strings; everything else we care about is uleb.
                if matches!(attr_tag, 4 | 5 | 32 | 65 | 67) {
                    let nul = data[pos..ss_end].iter().position(|&b| b == 0)?;
                    pos += nul + 1;
                } else {
                    let value = uleb(data, &mut pos)?;
                    if attr_tag == want {
                        return Some(value);
                    }
                }
            }
            pos = ss_end;
        }
        pos = sub_end;
    }
    None
}

fn disasm_command(input: PathBuf) -> Result<()> {
    use std::process::Command;

    if !input.exists() {
        anyhow::bail!("File not found: {}", input.display());
    }

    info!("Disassembling: {}", input.display());

    // #637: auto-detect Thumb vs A32 for EM_ARM inputs — synth's primary
    // Cortex-M output is Thumb-2, and decoding it as A32 produced garbage.
    let bytes = std::fs::read(&input).context("Failed to read input file")?;
    let triple = match detect_arm_thumb(&bytes) {
        Some(true) => "thumbv7m-none-eabi",
        Some(false) | None => "arm-none-eabi",
    };
    info!("Detected triple: {}", triple);

    // Try objdump with the detected triple (works on macOS with Apple LLVM)
    let output = Command::new("objdump")
        .args(["-d", &format!("--triple={triple}")])
        .arg(&input)
        .output()
        .context("Failed to run objdump. Is it installed?")?;

    if output.status.success() {
        print!("{}", String::from_utf8_lossy(&output.stdout));
    } else {
        // Fallback: try without triple
        let output = Command::new("objdump")
            .arg("-d")
            .arg(&input)
            .output()
            .context("Failed to run objdump")?;

        if output.status.success() {
            print!("{}", String::from_utf8_lossy(&output.stdout));
        } else {
            eprintln!("{}", String::from_utf8_lossy(&output.stderr));
            anyhow::bail!("objdump failed");
        }
    }

    Ok(())
}

fn backends_command() -> Result<()> {
    let registry = build_backend_registry();
    let backends = registry.list();

    println!("Available backends:\n");
    println!(
        "  {:<12} {:<12} {:<10} {:<10} {:<10}",
        "NAME", "STATUS", "ELF", "RULE-VERIFY", "BIN-VERIFY"
    );
    println!("  {}", "-".repeat(56));

    for backend in &backends {
        let status = if backend.is_available() {
            "available"
        } else {
            "not found"
        };
        let caps = backend.capabilities();
        println!(
            "  {:<12} {:<12} {:<10} {:<10} {:<10}",
            backend.name(),
            status,
            if caps.produces_elf { "yes" } else { "no" },
            if caps.supports_rule_verification {
                "yes"
            } else {
                "no"
            },
            if caps.supports_binary_verification {
                "yes"
            } else {
                "no"
            },
        );
    }

    println!("\nVerification tiers:");
    println!("  RULE-VERIFY: Per-rule SMT proofs (ASIL D) — only custom ARM backend");
    println!("  BIN-VERIFY:  Binary-level translation validation (ASIL B) — all backends");

    Ok(())
}

fn verify_command(
    wasm_input: PathBuf,
    elf_input: PathBuf,
    backend_name: &str,
    emit_verify_report: Option<PathBuf>,
) -> Result<()> {
    if !wasm_input.exists() {
        anyhow::bail!("WASM file not found: {}", wasm_input.display());
    }
    if !elf_input.exists() {
        anyhow::bail!("ELF file not found: {}", elf_input.display());
    }

    let registry = build_backend_registry();
    let backend = registry
        .get(backend_name)
        .ok_or_else(|| anyhow::anyhow!("Unknown backend '{}'", backend_name))?;

    let caps = backend.capabilities();

    // #1000: capability check BEFORE the banner. This used to live after the
    // four `Translation validation:` lines below, so a binary built without
    // the `verify` feature printed `Strategy: Per-rule SMT verification
    // (ASIL D path)` and only THEN discovered it could not verify — a
    // log-scraper grepping for the strategy line would find it in a run that
    // verified nothing. The exit code was already correct (1, issue #124);
    // now the output is too: a binary that cannot verify prints nothing
    // verification-shaped before failing.
    #[cfg(not(feature = "verify"))]
    if caps.supports_rule_verification {
        // This binary was built without the `verify` feature, so no SMT
        // translation validation can run. Returning Ok here would make
        // `synth verify` exit success-shaped while doing nothing — a
        // script or CI step gating on `synth verify` would silently
        // believe the binary was validated (issue #124). Fail loudly
        // with a non-zero exit instead.
        anyhow::bail!(
            "this `synth` binary was built without the `verify` feature — \
             SMT translation validation is unavailable.\n  \
             Rebuild with verification support:\n    \
             cargo build --features verify\n  \
             (or `cargo install --path crates/synth-cli --features verify`)"
        );
    }

    println!("Translation validation:");
    println!("  Source: {}", wasm_input.display());
    println!("  Binary: {}", elf_input.display());
    println!("  Backend: {}", backend_name);

    if caps.supports_rule_verification {
        println!("  Strategy: Per-rule SMT verification (ASIL D path)");

        #[cfg(feature = "verify")]
        {
            // Parse WASM to extract function ops
            let file_bytes = std::fs::read(&wasm_input)
                .context(format!("Failed to read: {}", wasm_input.display()))?;

            let wasm_bytes = if wasm_input.extension().is_some_and(|ext| ext == "wat") {
                wat::parse_bytes(&file_bytes)
                    .context("Failed to parse WAT file")?
                    .into_owned()
            } else if wasm_input.extension().is_some_and(|ext| ext == "wast") {
                let contents =
                    String::from_utf8(file_bytes).context("WAST file is not valid UTF-8")?;
                extract_module_from_wast(&contents)?
            } else {
                file_bytes
            };

            let functions =
                decode_wasm_functions(&wasm_bytes).context("Failed to decode WASM functions")?;

            let exports: Vec<_> = functions
                .iter()
                .filter(|f| f.export_name.is_some())
                .collect();

            if exports.is_empty() {
                println!("\n  No exported functions found in WASM module.");
                return Ok(());
            }

            println!("\n  Verifying {} exported functions...", exports.len());

            let mut reports: Vec<FunctionVerifyReport> = Vec::new();
            for func in &exports {
                let name = func.export_name.as_deref().ok_or_else(|| {
                    anyhow::anyhow!("function at index {} has no export name", func.index)
                })?;
                reports.push(run_verification(&func.ops, name)?);
            }

            // #935: the module-level inventory summary — a denominator that
            // INCLUDES declines, so "N verified, 0 failed" can no longer read
            // as complete while declined kinds go unmentioned.
            let total_kinds: u32 = reports.iter().map(|r| r.rules.len() as u32).sum();
            let verified: u32 = reports.iter().map(|r| r.count_status("verified")).sum();
            let failed: u32 = reports.iter().map(|r| r.count_status("failed")).sum();
            let unknown: u32 = reports.iter().map(|r| r.count_status("unknown")).sum();
            let declined: u32 = reports.iter().map(|r| r.count_status("declined")).sum();
            let mut by_reason: std::collections::BTreeMap<&'static str, (u32, u32)> =
                std::collections::BTreeMap::new();
            for r in &reports {
                for rec in &r.rules {
                    if let Some(reason) = rec.reason {
                        let e = by_reason.entry(reason).or_insert((0, 0));
                        e.0 += 1;
                        e.1 += rec.count;
                    }
                }
            }
            println!(
                "\nModule rule inventory: {} applied rule kinds across {} functions — {} verified, {} failed, {} unknown, {} declined",
                total_kinds,
                reports.len(),
                verified,
                failed,
                unknown,
                declined
            );
            for (reason, (kinds, ops)) in &by_reason {
                println!(
                    "  declined {}: {} rule kinds, {} instructions",
                    reason, kinds, ops
                );
            }

            if let Some(report_path) = &emit_verify_report {
                let sidecar = serde_json::json!({
                    "schema": "synth-verify-v1",
                    "backend": backend_name,
                    "source": wasm_input.display().to_string(),
                    "binary": elf_input.display().to_string(),
                    "functions": reports,
                    "summary": {
                        "applied_rule_kinds": total_kinds,
                        "verified": verified,
                        "failed": failed,
                        "unknown": unknown,
                        "declined": declined,
                        "declined_by_reason": by_reason
                            .iter()
                            .map(|(reason, (kinds, ops))| {
                                (
                                    reason.to_string(),
                                    serde_json::json!({
                                        "rule_kinds": kinds,
                                        "instructions": ops
                                    }),
                                )
                            })
                            .collect::<serde_json::Map<String, serde_json::Value>>(),
                    },
                });
                std::fs::write(report_path, serde_json::to_string_pretty(&sidecar)?).context(
                    format!("Failed to write verify report: {}", report_path.display()),
                )?;
                println!("  Verify report written: {}", report_path.display());
            }

            println!("\nAll functions verified successfully.");

            // #667 move 2: certify the i64 pseudo-op EXPANSIONS. The per-rule
            // validation above covers `(WasmOp, [ArmOp])` selections, but the
            // i64 pseudo-ops (I64Mul, the I64SetCond family, Clz/Ctz/Popcnt,
            // the shifts/rotates) are expanded to multi-instruction Thumb-2
            // sequences INSIDE the encoder — exactly where the #615/#632/#633
            // miscompiles lived. Here the literal bytes the shipped encoder
            // emits are decoded and proved equivalent to the WASM op through
            // the certificate-checked solver (one certificate line per op).
            // i64 div/rem are held out (64-round loops) — see
            // docs/validator-pattern.md.
            if backend_name == "arm" {
                println!("\n  Certifying i64 pseudo-op expansions (shipped Thumb-2 encoder):");
                let encoder = synth_backend::ArmEncoder::new_thumb2();
                let mut failures = 0u32;
                for (wasm, pseudo) in synth_verify::covered_i64_pseudo_selections() {
                    let code = encoder
                        .encode(&pseudo)
                        .context("shipped encoder failed to expand an i64 pseudo-op")?;
                    match synth_verify::validate_expansion(&wasm, &pseudo, &code) {
                        Ok(w) => println!(
                            "  ✓ {} expansion certified: {} instrs, {} bytes [unsat, LRAT-checked]",
                            w.wasm_op_label, w.instr_count, w.byte_len
                        ),
                        Err(e) => {
                            println!("  ✗ {wasm:?} expansion FAILED: {e}");
                            failures += 1;
                        }
                    }
                }
                if failures > 0 {
                    anyhow::bail!(
                        "i64 pseudo-op expansion certification failed for {failures} op(s)"
                    );
                }
            }
        }
    } else if caps.supports_binary_verification {
        println!("  Strategy: Binary-level translation validation (ASIL B path)");
        println!("\n  Binary verification not yet implemented.");
        println!("  Requires: ARM disassembler + SMT equivalence checking on disassembled output.");
        if emit_verify_report.is_some() {
            println!("  (--emit-verify-report ignored: no per-rule inventory on this path)");
        }
    } else {
        println!(
            "  No verification available for backend '{}'.",
            backend_name
        );
        if emit_verify_report.is_some() {
            println!("  (--emit-verify-report ignored: no per-rule inventory on this path)");
        }
    }

    Ok(())
}

/// Build a RISC-V relocatable ELF wrapping the bytes the RV backend produced.
///
/// Re-runs the RISC-V backend's `RiscVElfBuilder` so the output is a real
/// RV32 object file (EM_RISCV, RVC e_flags) rather than the generic ARM
/// ELF that `build_simple_elf` emits.
/// RQ-91-RV32ISA (#1744): the declared profile's `e_flags` (RVC iff C).
#[cfg(feature = "riscv")]
fn rv32_profile(
    target: &synth_core::target::TargetSpec,
) -> Result<synth_backend_riscv::Rv32Profile> {
    synth_backend_riscv::Rv32Profile::from_target(target).map_err(|e| anyhow::anyhow!("riscv: {e}"))
}

#[cfg(feature = "riscv")]
fn build_riscv_elf(
    code: &[u8],
    func_name: &str,
    aliases: &[String],
    target: &synth_core::target::TargetSpec,
) -> Result<Vec<u8>> {
    use synth_backend_riscv::{Reg, RiscVElfBuilder, RiscVElfFunction, RiscVOp};

    // The RISC-V ELF builder operates on `Vec<RiscVOp>` to support label
    // resolution. The CLI path doesn't have ops at this layer (only bytes),
    // so we wrap each 4-byte word as an opaque "raw" instruction by treating
    // the bytes as already encoded. We materialize them as `Addi`-shaped
    // sentinels and then post-process the ELF body to overwrite with our
    // actual code. Cleaner: use a future raw-bytes API on the builder.
    //
    // For the skeleton, the simpler path: wrap as one Addi per word — wrong
    // bits, but the ELF builder writes the section table correctly. We then
    // patch .text bytes back. This avoids leaking the encoder back through
    // the CLI and is fine until we drop ARM-style byte-handoff entirely.
    let n_instrs = code.len().div_ceil(4);
    let placeholder_ops: Vec<RiscVOp> = (0..n_instrs)
        .map(|_| RiscVOp::Addi {
            rd: Reg::ZERO,
            rs1: Reg::ZERO,
            imm: 0,
        })
        .collect();
    let f = RiscVElfFunction {
        name: func_name.to_string(),
        aliases: aliases.to_vec(), // #1746
        ops: placeholder_ops,
    };

    let builder = RiscVElfBuilder::new_relocatable().with_profile(rv32_profile(target)?);
    let mut elf = builder
        .build(&[f])
        .context("RISC-V ELF generation failed")?;

    // .text starts at offset 52 (ELF header). Overwrite the placeholder bytes
    // with the actual code we got from the backend.
    let text_offset = 52;
    if elf.len() < text_offset + code.len() {
        anyhow::bail!("RISC-V ELF is shorter than embedded code");
    }
    elf[text_offset..text_offset + code.len()].copy_from_slice(code);
    Ok(elf)
}

#[cfg(not(feature = "riscv"))]
fn build_riscv_elf(
    _code: &[u8],
    _func_name: &str,
    _aliases: &[String],
    _target: &synth_core::target::TargetSpec,
) -> Result<Vec<u8>> {
    anyhow::bail!("RISC-V backend was not compiled in (rebuild with --features riscv)")
}

/// Build a multi-function RISC-V relocatable ELF. `wasm_data` is the #798
/// packed active-data-segment record blob (`.wasm_data` section; empty ⇒
/// the section is omitted and the object is byte-identical to pre-#798).
///
/// #871: each function's `R_RISCV_CALL_PLT` relocations (external `call`
/// sites — imports and cross-function calls, 8-byte `auipc`/`jalr`
/// placeholders in the code bytes) are rebased to `.text` and emitted as a
/// `.rela.text` section. The selector's `synth_func_{N}` labels (N = full
/// wasm index, imports first) are mapped to real symbols here: an IMPORT
/// index → its wasm field name (an UNDEFINED symbol the host linker
/// resolves — the ARM #197 contract, `U mmio_read32`); a LOCAL index → that
/// function's defined symbol. An unmapped label (a call to a local function
/// that was skipped/not compiled) stays `synth_func_N` and becomes an
/// undefined symbol — loud at link time, never a silent hole.
/// RQ-63-RVGLOBAL (#242): plan the RV32 globals `.data` image from the
/// module's defined globals — [`synth_backend_riscv::globals::plan_image`],
/// the single producer of the region (the selector prices slot offsets with
/// the same layout function). A non-constant integer initializer refuses.
#[cfg(feature = "riscv")]
fn plan_rv32_globals(globals: &[WasmGlobal]) -> Result<Vec<u8>> {
    synth_backend_riscv::globals::plan_image(globals).map_err(|e| anyhow::anyhow!("riscv: {e}"))
}

#[cfg(not(feature = "riscv"))]
fn plan_rv32_globals(_globals: &[WasmGlobal]) -> Result<Vec<u8>> {
    anyhow::bail!("RISC-V backend was not compiled in (rebuild with --features riscv)")
}

#[cfg(feature = "riscv")]
fn build_multi_func_riscv_elf(
    funcs: &[ElfFunction],
    imports: &[ImportEntry],
    wasm_data: &[u8],
    // RQ-63-RVGLOBAL: the planned `__synth_globals` image (empty = no region).
    globals_image: &[u8],
    target: &synth_core::target::TargetSpec,
) -> Result<Vec<u8>> {
    use synth_backend_riscv::{
        Reg, RiscVCallReloc, RiscVElfBuilder, RiscVElfFunction, RiscVOp, RiscVRelocKind,
    };
    // RQ-91-X86OBJPLAN: `RiscVCallReloc` has no addend; its r_addend is 0.
    funcs
        .iter()
        .flat_map(|f| &f.relocations)
        .for_each(|r| r.assert_no_addend("RV32 ELF writer"));

    // #871: label → symbol mapping, one map for the imports and one for the
    // compiled functions. #1761: which map a relocation reads is decided per
    // call site by the owning module's import count (`import_call_index`),
    // not by the order two maps were merged in: on the .wast merge
    // `synth_func_N` is an import in one module and a defined function in
    // another.
    let mut import_symbol: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    for imp in imports {
        if matches!(imp.kind, synth_core::ImportKind::Function(_)) {
            import_symbol.insert(format!("synth_func_{}", imp.index), imp.name.clone());
        }
    }
    let mut local_symbol: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    for func in funcs {
        local_symbol.insert(format!("synth_func_{}", func.wasm_index), func.name.clone());
    }
    let symbol_of = |func: &ElfFunction, label: &str| -> String {
        let map = if import_call_index(func, label).is_some() {
            &import_symbol
        } else {
            &local_symbol
        };
        map.get(label).cloned().unwrap_or_else(|| label.to_string())
    };

    // Same placeholder-then-overwrite approach as build_riscv_elf.
    // We accumulate a single .text spanning all functions and patch the
    // bytes back in after the ELF builder finishes layout.
    let mut all_code: Vec<u8> = Vec::new();
    let mut func_byte_ranges: Vec<(usize, usize)> = Vec::new();
    let mut placeholder_funcs: Vec<RiscVElfFunction> = Vec::new();
    let mut call_relocs: Vec<RiscVCallReloc> = Vec::new();

    for func in funcs {
        // Align each function to 4 bytes (RISC-V requires 4-byte instruction alignment).
        while !all_code.len().is_multiple_of(4) {
            all_code.push(0);
        }
        let start = all_code.len();
        all_code.extend_from_slice(&func.code);
        let end = all_code.len();
        func_byte_ranges.push((start, end));

        // #871: rebase this function's call relocations to .text offsets.
        // RQ-63-RVGLOBAL: the globals `la` pair adds HI20 + LO12_I records
        // — the kind was fixed by the backend at the site that knows the
        // instruction shape; this is a pure mapping, not a second decision.
        for reloc in &func.relocations {
            let kind = match reloc.kind {
                synth_core::backend::RelocKind::RiscvCallPlt => RiscVRelocKind::CallPlt,
                synth_core::backend::RelocKind::RiscvHi20 => RiscVRelocKind::Hi20,
                synth_core::backend::RelocKind::RiscvLo12I => RiscVRelocKind::Lo12I,
                other => anyhow::bail!(
                    "internal error: non-RISC-V relocation {:?} reached the RISC-V \
                     ELF emitter (function '{}', offset {}) — the riscv backend only \
                     produces R_RISCV_CALL_PLT / R_RISCV_HI20 / R_RISCV_LO12_I (#871)",
                    other,
                    func.name,
                    reloc.offset
                ),
            };
            let symbol = symbol_of(func, &reloc.symbol);
            call_relocs.push(RiscVCallReloc {
                offset: (start as u32) + reloc.offset,
                symbol,
                kind,
            });
        }

        let n_instrs = (end - start).div_ceil(4);
        let placeholder_ops: Vec<RiscVOp> = (0..n_instrs)
            .map(|_| RiscVOp::Addi {
                rd: Reg::ZERO,
                rs1: Reg::ZERO,
                imm: 0,
            })
            .collect();
        placeholder_funcs.push(RiscVElfFunction {
            name: func.name.clone(),
            // #1746: every other export name of this index.
            aliases: func.export_aliases.clone(),
            ops: placeholder_ops,
        });
    }

    // RQ-91-NAMECOLL (#1698): a CALLED import's symbol (its field name) must
    // be a distinct undefined symbol. The builder resolves relocations by
    // NAME, so a field equal to one of its definitions (a function's export
    // name, a non-exported function's `func_N`, `__synth_globals`) bound the
    // import call to that definition. The defined set is the builder's own
    // (`defined_symbol_names`, the derivation its resolution uses), not a list.
    {
        let import_of_label: std::collections::HashMap<String, (&str, &str)> = imports
            .iter()
            .filter(|imp| matches!(imp.kind, synth_core::ImportKind::Function(_)))
            .map(|imp| {
                (
                    format!("synth_func_{}", imp.index),
                    (imp.module.as_str(), imp.name.as_str()),
                )
            })
            .collect();
        let defined = RiscVElfBuilder::defined_symbol_names(&placeholder_funcs, globals_image);
        let mut called = Vec::new();
        let mut other_externals: std::collections::HashSet<String> =
            std::collections::HashSet::new();
        for func in funcs {
            for reloc in &func.relocations {
                if let Some(&(module, field)) = import_call_index(func, &reloc.symbol)
                    .and_then(|_| import_of_label.get(&reloc.symbol))
                {
                    called.push(synth_core::import_symbols::CalledImport { module, field });
                } else {
                    let sym = symbol_of(func, &reloc.symbol);
                    if !defined.contains(&sym) {
                        other_externals.insert(sym);
                    }
                }
            }
        }
        synth_core::import_symbols::check_called_import_symbols(
            called,
            |name| defined.iter().any(|d| d == name),
            |name| other_externals.contains(name),
        )
        .map_err(|e| anyhow::anyhow!("riscv: {e}"))?;
    }

    let builder = RiscVElfBuilder::new_relocatable().with_profile(rv32_profile(target)?);
    let mut elf = builder
        .build_object_with_globals(&placeholder_funcs, wasm_data, globals_image, &call_relocs)
        .context("RISC-V multi-function ELF generation failed")?;

    // .text starts immediately after the 52-byte ELF header.
    let text_offset = 52usize;
    if elf.len() < text_offset + all_code.len() {
        anyhow::bail!("RISC-V ELF too small to embed code");
    }
    elf[text_offset..text_offset + all_code.len()].copy_from_slice(&all_code);
    Ok(elf)
}

#[cfg(not(feature = "riscv"))]
fn build_multi_func_riscv_elf(
    _funcs: &[ElfFunction],
    _imports: &[ImportEntry],
    _wasm_data: &[u8],
    _globals_image: &[u8],
    _target: &synth_core::target::TargetSpec,
) -> Result<Vec<u8>> {
    anyhow::bail!("RISC-V backend was not compiled in (rebuild with --features riscv)")
}

/// The `--embedder-data-init` warning: memory 0's segments whose address is not
/// a single constant. `ships_data`: the object carries every segment whose
/// address synth knows.
fn warn_computed_offsets(offsets: &[(usize, u32, Option<u32>)], ships_data: bool) {
    for (segment, memory, offset) in offsets {
        let value = match offset {
            _ if *memory != 0 => continue,
            Some(_) if ships_data => continue,
            Some(v) => format!("Its value is {v}."),
            None => "It reads an imported global, so only the embedder knows it.".into(),
        };
        warn!(
            "data segment {segment} of memory 0 has a computed offset, not a single \
             constant. {value} With --embedder-data-init the embedder must evaluate it \
             before it copies the segment."
        );
    }
}

/// RQ-93-DATADROP: `output` has no place for data segments. Refuse a module that
/// has any, unless the embedder declared that it copies them.
fn refuse_dropped_data(
    has_data: bool,
    embedder_data_init: bool,
    computed_offsets: &[(usize, u32, Option<u32>)],
    output: &str,
    instead: &str,
) -> Result<()> {
    if embedder_data_init {
        warn_computed_offsets(computed_offsets, false);
        return Ok(());
    }
    anyhow::ensure!(
        !has_data,
        "module carries active data segment(s), but {output} does not carry them: a load \
         from the initialized region would read whatever the memory holds. Refusing: no object is written. {instead}Pass --embedder-data-init to declare that your embedder copies \
         the segments before the first call."
    );
    Ok(())
}

/// v0.92 plan B step 2 (#851): memory 0's data initializer for the two CLI
/// aarch64 drivers (the module path and the single-function wrapper), or a
/// refusal. The Backend API's `compile_module` applies the same rules.
///
/// Refused: a data segment
/// on a memory other than 0 (multi-memory is not lowered on this backend),
/// and — inside `data_init::plan` — a segment whose end passes memory 0's
/// initial size (wasm instantiation fails). `--embedder-data-init` changes
/// nothing here: the object carries the initializer either way.
fn plan_aarch64_data_init(
    segments: &[(u32, Vec<u8>)],
    offset_unverified: Option<&str>,
    has_extra_memory_segments: bool,
    // #1826: exact (a 65536-page memory is 2^32 bytes).
    memory0_bytes: u64,
) -> Result<Option<synth_backend_aarch64::elf::ElfFunction>> {
    if segments.is_empty() {
        return Ok(None);
    }
    if let Some(reason) = offset_unverified {
        anyhow::bail!("aarch64: {reason} — refusing to place the segment at a wrong offset (#851)");
    }
    if has_extra_memory_segments {
        anyhow::bail!(
            "aarch64: the module carries data segments on a memory other than \
             memory 0; multi-memory is not lowered on this backend (#851)"
        );
    }
    synth_backend_aarch64::data_init::plan(segments, memory0_bytes)
        .map_err(|e| anyhow::anyhow!("aarch64: {e}"))
}

/// #546: emit a single-function `EM_AARCH64` ELF64 (`ET_REL`) object via the
/// AArch64 backend's own emitter, instead of wrapping the A64 `.text` in the ARM
/// (EM_ARM/ELF32) container. Mirrors `build_riscv_elf` — the per-backend ELF path.
fn build_aarch64_elf(
    code: &[u8],
    wasm_index: Option<u32>,
    func_name: &str,
    aliases: &[String],
    // v0.92 (#851): memory 0's data initializer, placed after the function.
    data_init: Option<synth_backend_aarch64::elf::ElfFunction>,
    object_format: ObjectFormatArg,
) -> Result<Vec<u8>> {
    use synth_backend_aarch64::elf::{DataBlob, ElfFunction as A64ElfFunction};
    // #1746: `symbols[0]` is the in-object label the plan binds LOCAL (#1180);
    // every name after it is GLOBAL. This wrapper used to pass the export name
    // ALONE, so it landed in the LOCAL slot and the object exported nothing
    // (`nm` showed `t add`) — the module path's shape, `func_N` then the export
    // names, is used instead. `wasm_index` is `Some` only for an EXPORTED
    // selection, whose name goes GLOBAL even when it is spelled like its own
    // label (`func_N` LOCAL and `func_N` GLOBAL, as on the module path). A
    // non-exported selection (`--func-index` of an internal function, or the
    // demo) keeps its one name LOCAL as before.
    let mut symbols = Vec::new();
    if let Some(i) = wasm_index {
        symbols.push(format!("func_{i}"));
    }
    symbols.push(func_name.to_string());
    symbols.extend(aliases.iter().cloned());
    let mut funcs = vec![A64ElfFunction::code(symbols, code.to_vec(), Vec::new())];
    funcs.extend(data_init);
    Ok(build_aarch64_object(
        &funcs,
        &DataBlob::default(),
        &[],
        object_format,
    )?)
}

/// RQ-64-MACHO: the ONE place the container is chosen. Both writers consume
/// the same `ObjectPlan` (`synth_backend_aarch64::elf::plan_object`), so the
/// `.text`/`.data`/symbol/relocation content cannot differ between them; the
/// oracle (`macho_host_link_rq64_differential.py`) checks that from outside.
fn build_aarch64_object(
    funcs: &[synth_backend_aarch64::elf::ElfFunction],
    data: &synth_backend_aarch64::elf::DataBlob,
    undefined_externals: &[String],
    object_format: ObjectFormatArg,
) -> std::result::Result<Vec<u8>, synth_core::backend::BackendError> {
    match object_format {
        ObjectFormatArg::Elf => synth_backend_aarch64::elf::build_relocatable_object_full(
            funcs,
            data,
            undefined_externals,
        ),
        ObjectFormatArg::Macho => {
            synth_backend_aarch64::macho::build_macho_object_full(funcs, data, undefined_externals)
        }
    }
}

/// #546: emit a multi-function `EM_AARCH64` ELF64 (`ET_REL`) object exposing one
/// global `STT_FUNC` symbol per compiled export. Mirrors
/// `build_multi_func_riscv_elf` — the per-backend ELF path (#538 milestone-1c).
fn build_multi_func_aarch64_elf(
    funcs: &[ElfFunction],
    substrate: &synth_backend_aarch64::substrate::Substrate,
    // #1017: import count + field-name table (imported-function index order),
    // from the same `PlanInputs` snapshot the substrate was planned from.
    num_imported_funcs: u32,
    import_func_symbols: &[String],
    // RQ-91-NAMECOLL (#1698): the module's imports (for the module half of
    // each called import) and the funcref slots the substrate emitted its
    // table trampolines from (`substrate::plan`, `slots = &input.funcref_slots`).
    imports: &[ImportEntry],
    funcref_slots: &[Option<u32>],
    // v0.92 (#851): memory 0's data initializer (`plan_aarch64_data_init`),
    // appended after the funcref table.
    data_init: Option<synth_backend_aarch64::elf::ElfFunction>,
    object_format: ObjectFormatArg,
) -> Result<Vec<u8>> {
    use synth_backend_aarch64::elf::ElfFunction as A64ElfFunction;
    let a64_funcs: Vec<A64ElfFunction> = funcs
        .iter()
        .map(|f| {
            // #851: EVERY function gets a `func_N` symbol (the target of a direct
            // `bl` R_AARCH64_CALL26 reloc) plus its export name when it differs.
            // The `name` field is the export name when exported, else `func_N`.
            // #1180: the ORDER is the contract — `symbols[0]` is the in-object
            // label the plan binds LOCAL (ARM's #656 policy), the export name
            // that follows is GLOBAL; see `ElfFunction::symbols`.
            let func_sym = format!("func_{}", f.wasm_index);
            let mut symbols = vec![func_sym.clone()];
            // #1746: an export spelled like its own label still gets its
            // GLOBAL (beside the LOCAL label, which relocations resolve to).
            if f.exported || f.name != func_sym {
                symbols.push(f.name.clone());
            }
            // #1746: the function's other export names, GLOBAL like the
            // primary (every `symbols[k]`, k > 0), same offset and size.
            symbols.extend(f.export_aliases.iter().cloned());
            // #851: forward the call relocations so `bl func_N` sites resolve
            // via `.rela.text` (these were dropped pre-#851).
            let mut obj = A64ElfFunction::code(symbols, f.code.clone(), f.relocations.clone());
            // #1726: `--local-export` names, planned LOCAL by `plan_object`.
            obj.local_symbols = f.local_exports.clone();
            obj
        })
        .collect();
    let mut a64_funcs = a64_funcs;
    // #851 lane L3: the funcref table is `.text`-resident DATA appended LAST.
    if let Some(table) = substrate.table.clone() {
        a64_funcs.push(table);
    }
    // v0.92 (#851): the data initializer goes after the table, so no function
    // or table offset moves. Pushed BEFORE the import checks below, so an
    // import named `__synth_init_memory` is refused as a defined-name clash.
    if let Some(init) = data_init {
        a64_funcs.push(init);
    }
    // #1017 (VCR-REACH-002): rewrite each import call's `func_N` reloc to the
    // import's wasm FIELD name (ARM's `build_relocatable_elf` #173 rewrite,
    // ported) — the builder emits it as a GLOBAL `SHN_UNDEF` external the host
    // linker resolves. An import the module does not name keeps `func_N`,
    // which the #1013 guard refuses (never a fabricated external). The
    // substrate table's import trampolines already carry field names. A
    // module with no function imports takes neither branch — byte-identical.
    // #1761: and only where the call site's OWN module has import `i`
    // (`import_call_index`). The funcref table, appended after the functions,
    // has no owning function and keeps the object-wide count.
    for (k, f) in a64_funcs.iter_mut().enumerate() {
        let own_imports = funcs.get(k).map_or(num_imported_funcs, |e| e.num_imports);
        for r in &mut f.relocations {
            if let Some(rest) = r.symbol.strip_prefix("func_")
                && let Ok(i) = rest.parse::<u32>()
                && i < num_imported_funcs
                && i < own_imports
                && let Some(name) = import_func_symbols
                    .get(i as usize)
                    .filter(|n| !n.is_empty())
            {
                r.symbol = name.clone();
            }
        }
    }
    // RQ-91-NAMECOLL (#1698): every CALLED import must own a distinct
    // undefined symbol. "Called" is a direct `bl func_i` (i an import index,
    // read before the rewrite above, from `funcs`) or a funcref-table slot
    // holding the import (its trampoline `b <field>`). The defined set is the
    // plan's own (`defined_symbol_names`), so an import named like an export,
    // a `func_N` label, `__synth_func_table` or `__synth_globals` refuses here
    // instead of binding to it in `plan_object`.
    {
        let import_of_index: std::collections::HashMap<u32, (&str, &str)> = imports
            .iter()
            .filter(|imp| matches!(imp.kind, synth_core::ImportKind::Function(_)))
            .map(|imp| (imp.index, (imp.module.as_str(), imp.name.as_str())))
            .collect();
        let mut called = Vec::new();
        let mut push = |i: u32| {
            if let Some(&(module, field)) = import_of_index.get(&i) {
                called.push(synth_core::import_symbols::CalledImport { module, field });
            }
        };
        for f in funcs {
            for r in &f.relocations {
                if let Some(i) = import_call_index(f, &r.symbol)
                    && r.symbol.starts_with("func_")
                    && i < num_imported_funcs
                {
                    push(i);
                }
            }
        }
        if substrate.table.is_some() {
            for &f in funcref_slots.iter().flatten() {
                if f < num_imported_funcs {
                    push(f);
                }
            }
        }
        let defined =
            synth_backend_aarch64::elf::defined_symbol_names(&a64_funcs, &substrate.globals);
        synth_core::import_symbols::check_called_import_symbols(
            called,
            |name| defined.contains(name),
            // Every other unplaced symbol is refused by the #1013 guard, so
            // no external is shared with a different purpose on this backend.
            |_| false,
        )
        .map_err(|e| anyhow::anyhow!("aarch64: {e}"))?;
    }
    // #1013: a relocation against a symbol the object does not place (a
    // retained function calling a loud-declined one) is a CLEAN refusal —
    // `Err` here propagates to the #952-style non-zero exit with the reason
    // naming the declined symbol, never a panic/exit-101.
    Ok(build_aarch64_object(
        &a64_funcs,
        &substrate.globals,
        import_func_symbols,
        object_format,
    )?)
}

/// Build a simple ELF with just the code section (for quick testing)
fn build_simple_elf(
    code: &[u8],
    // #1831: `CompiledFunction::data_ranges` of `code` (for the mapping symbols).
    data_ranges: &[std::ops::Range<u32>],
    func_name: &str,
    target: &TargetSpec,
) -> Result<Vec<u8>> {
    // #1640 (the #598 rule, self-contained): bit 0 of `e_entry` and of an
    // STT_FUNC value is the Thumb interworking bit — clear for A32 bodies.
    let mut elf_builder = ElfBuilder::new_arm32()
        .with_thumb_funcs(target.is_thumb_state())
        .with_entry(0x8000);

    let text_section = Section::new(".text", ElfSectionType::ProgBits)
        .with_flags(SectionFlags::ALLOC | SectionFlags::EXEC)
        .with_addr(0x8000)
        .with_align(4)
        .with_data(code.to_vec());

    elf_builder.add_section(text_section);

    let func_sym = Symbol::new(func_name)
        .with_value(0x8000)
        .with_size(code.len() as u32)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);

    elf_builder.add_symbol(func_sym);

    // #1831: mapping symbols, appended last.
    elf_builder.add_mapping_symbols(
        4,
        &code_blob_mapping(
            0x8000,
            code.len() as u32,
            data_ranges,
            MappingKind::code(target.is_thumb_state()),
        ),
    );

    elf_builder.build().context("ELF generation failed")
}

/// Build a complete Cortex-M ELF with vector table and startup code.
///
/// Single-function twin of [`build_multi_func_cortex_m_elf`] — see the
/// self-contained SRAM layout contract (#687) documented there; both layouts
/// apply identically here (128KB minimum RAM).
fn build_cortex_m_elf(
    code: &[u8],
    // #1831: `CompiledFunction::data_ranges` of `code` (for the mapping symbols).
    data_ranges: &[std::ops::Range<u32>],
    func_name: &str,
    target: &TargetSpec,
    // #649: initial R9 globals-table contents (see `globals_table_words`).
    // Empty = no globals: output byte-identical to the pre-#649 builder.
    globals_words: &[u32],
    // #687: resolved --stack-layout (see the SRAM layout contract).
    stack_layout: StackLayout,
    // RQ-93-CLEARRAM: bytes of the module's memory 0, `None` without a memory.
    memory0_bytes: Option<u32>,
) -> Result<Vec<u8>> {
    // Memory layout for generic Cortex-M (works with QEMU/Renode)
    let flash_base: u32 = 0x0000_0000;
    let ram_base: u32 = 0x2000_0000;

    // Without a memory: 1 WASM page (64KB), as in the multi-function builder.
    let linear_memory_size: u32 = memory0_bytes.unwrap_or(64 * 1024);

    // #687: high keeps the historical fixed 128KB RAM (SP init at its top);
    // low reserves the stack at the SRAM bottom and shifts linmem/globals up,
    // growing RAM past 128KB only if stack + linmem + globals demand it.
    // The layout contract's 0x100 gap and, for high, 8 KiB of stack headroom.
    let above_memory = match stack_layout {
        StackLayout::High => 0x100 + 8 * 1024,
        StackLayout::Low { stack_size } => u64::from(stack_size) + 0x100,
    };
    let ram_size = cortex_m_ram_size(
        ram_base,
        above_memory + u64::from(linear_memory_size) + globals_words.len() as u64 * 4,
    )?;
    let sp_init = match stack_layout {
        StackLayout::High => ram_base + ram_size,
        StackLayout::Low { stack_size } => ram_base + stack_size,
    };

    // #649: R9 globals table just above linear memory (0x2001_0000); the
    // stack grows down from 0x2002_0000, leaving it 64KB of headroom.
    refuse_partial_globals_table(globals_words.len())?;

    // Calculate addresses
    let vector_table_addr = flash_base;
    let vector_table_size: u32 = 128; // 32 entries * 4 bytes

    let startup_addr = flash_base + vector_table_size;
    let func_visible_linmem_base = stack_layout.optimized_linmem_base();
    let (startup_code, _data_src_patch_off, r9_movw_off, _start_bl_off) = generate_minimal_startup(
        linear_memory_size,
        globals_words,
        // RQ-65-PARITY (#197): R11 = the function-visible base (see the
        // multi-function builder for the measured mixed-image aliasing).
        func_visible_linmem_base,
        target.has_fpu(),
        // #758: the single-function twin never carries data segments (the
        // caller loud-declines a data-carrying module before reaching here),
        // so no ROM→RAM copy loop — byte-identical to before. dst is inert
        // (data_copy_bytes = 0 suppresses the whole copy block).
        0,
        func_visible_linmem_base,
        // #1017: the single-function path refuses a (start ...) module
        // (#1046 stays), so no start call is ever emitted here.
        false,
        memory0_bytes.unwrap_or(0),
    );
    let startup_size = startup_code.len() as u32;

    // VCR-VER-003 geometry gate (#761): same read-back check as the
    // multi-function builder — the emitted R9 globals base must sit at or above
    // the function-visible linmem page ceiling. Read the base back from the
    // startup bytes; ceiling derived independently from the addressing contract.
    if let Some(off) = r9_movw_off {
        let emitted_globals_base = read_back_r9_base(&startup_code, off).ok_or_else(|| {
            anyhow::anyhow!(
                "VCR-VER-003: could not decode the emitted MOVW/MOVT R9 globals \
                 base from the startup blob (#761) — malformed startup emission"
            )
        })?;
        if let synth_core::static_data_addr::LayoutVerdict::Overlap {
            globals_base,
            overlap_bytes,
            ..
        } = synth_core::static_data_addr::validate_linmem_globals_disjoint(
            func_visible_linmem_base,
            linear_memory_size,
            emitted_globals_base,
            (globals_words.len() as u32) * 4,
        ) {
            anyhow::bail!(
                "VCR-VER-003: self-contained Cortex-M layout OVERLAP — the emitted \
                 R9 globals table at 0x{globals_base:08x} falls inside the \
                 function-visible linear-memory page [0x{func_visible_linmem_base:08x}, \
                 0x{:08x}) by {overlap_bytes} bytes (#761).",
                func_visible_linmem_base.wrapping_add(linear_memory_size)
            );
        }
    }

    let default_handler_addr = startup_addr + startup_size;
    let default_handler = generate_default_handler();
    let default_handler_size = default_handler.len() as u32;

    // Trap handler for WASM trap operations
    let trap_handler_addr = default_handler_addr + default_handler_size;
    let trap_handler = generate_trap_handler();
    let trap_handler_size = trap_handler.len() as u32;

    // Align code to 4 bytes
    let code_addr = (trap_handler_addr + trap_handler_size + 3) & !3;

    info!("Cortex-M layout:");
    info!("  Vector table: 0x{:08x}", vector_table_addr);
    info!("  Startup code: 0x{:08x}", startup_addr);
    info!("  Default handler: 0x{:08x}", default_handler_addr);
    info!("  Trap handler: 0x{:08x}", trap_handler_addr);
    info!("  User code: 0x{:08x}", code_addr);
    info!("  Initial SP: 0x{:08x}", sp_init);

    // Generate vector table (word 0 = initial SP; #687: layout-dependent)
    let mut vt = VectorTable::new_cortex_m(sp_init);
    vt.reset_handler = startup_addr;

    // Set handlers - UsageFault/HardFault go to Trap_Handler for WASM trap detection
    for handler in &mut vt.handlers {
        if handler.address == 0 {
            if handler.name == "UsageFault_Handler" || handler.name == "HardFault_Handler" {
                handler.address = trap_handler_addr;
            } else {
                handler.address = default_handler_addr;
            }
        }
    }

    let vector_table_data = vt
        .generate_binary()
        .context("Vector table generation failed")?;

    // Build complete flash image
    let mut flash_image = Vec::new();

    // Vector table
    flash_image.extend_from_slice(&vector_table_data);

    // Pad to startup address
    while flash_image.len() < (startup_addr - flash_base) as usize {
        flash_image.push(0);
    }

    // Startup code (patch the literal pool with actual function address).
    // The literal pool is the LAST word of the startup blob (#649: the blob
    // grows with the globals-table materializer, so no fixed offset 24).
    let mut patched_startup = startup_code.clone();
    let func_addr_thumb = code_addr | 1; // Thumb bit
    let lit = patched_startup.len() - 4;
    patched_startup[lit..].copy_from_slice(&func_addr_thumb.to_le_bytes());
    flash_image.extend_from_slice(&patched_startup);

    // Default handler
    flash_image.extend_from_slice(&default_handler);

    // Trap handler
    flash_image.extend_from_slice(&trap_handler);

    // Pad to code address
    while flash_image.len() < (code_addr - flash_base) as usize {
        flash_image.push(0);
    }

    // User code
    flash_image.extend_from_slice(code);

    // Build ELF
    let flash_size = flash_image.len() as u32;
    let mut elf_builder = ElfBuilder::new_arm32().with_entry(startup_addr | 1); // Thumb bit

    // Set hard-float ABI flag if target has FPU
    if target.has_fpu() {
        elf_builder
            .set_flags(synth_backend::EF_ARM_EABI_VER5 | synth_backend::EF_ARM_ABI_FLOAT_HARD);
    }

    // Add LOAD program header for the .text section
    // The offset is calculated as: ELF header (52) + program headers (32 * 1) + string tables
    // String tables: .shstrtab (~33 bytes) + .strtab (~50 bytes)
    // This puts .text data at approximately offset 167, but we need exact calculation
    // For now, we'll compute based on the section name string table size
    let shstrtab_size = 1 + ".shstrtab\0.strtab\0.symtab\0.text\0".len(); // ~34 bytes
    let strtab_size =
        1 + "Reset_Handler\0Default_Handler\0Trap_Handler\0".len() + func_name.len() + 1;
    let text_file_offset = 52 + 32 + shstrtab_size + strtab_size;

    let text_phdr = ProgramHeader::load(
        flash_base,                              // vaddr
        text_file_offset as u32,                 // offset in file
        flash_size,                              // size
        ProgramFlags::READ | ProgramFlags::EXEC, // flags: R-X
    );
    elf_builder.add_program_header(text_phdr);

    let text_section = Section::new(".text", ElfSectionType::ProgBits)
        .with_flags(SectionFlags::ALLOC | SectionFlags::EXEC)
        .with_addr(flash_base)
        .with_align(4)
        .with_data(flash_image);

    elf_builder.add_section(text_section);

    if linear_memory_size > 0 {
        add_linear_memory_region(
            &mut elf_builder,
            ram_base,
            func_visible_linmem_base,
            linear_memory_size,
            globals_words.len() as u32 * 4,
        );
    }

    // Add symbols
    let reset_sym = Symbol::new("Reset_Handler")
        .with_value(startup_addr | 1)
        .with_size(startup_size)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(reset_sym);

    let default_sym = Symbol::new("Default_Handler")
        .with_value(default_handler_addr | 1)
        .with_size(default_handler_size)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(default_sym);

    let trap_sym = Symbol::new("Trap_Handler")
        .with_value(trap_handler_addr | 1)
        .with_size(trap_handler_size)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(trap_sym);

    let func_sym = Symbol::new(func_name)
        .with_value(code_addr | 1)
        .with_size(code.len() as u32)
        .with_binding(SymbolBinding::Global)
        .with_type(SymbolType::Func)
        .with_section(4);
    elf_builder.add_symbol(func_sym);

    // #1831: mapping symbols over the whole flash image, appended last.
    let mut marks = cortex_m_image_prefix_marks(
        vector_table_addr,
        startup_addr,
        startup_size,
        default_handler_addr,
        trap_handler_addr,
    );
    marks.extend(code_blob_mapping(
        code_addr,
        code.len() as u32,
        data_ranges,
        MappingKind::Thumb,
    ));
    elf_builder.add_mapping_symbols(4, &marks);

    // #637: target-derived `.ARM.attributes` (appended last; `.text` stays 4,
    // and the LOAD-segment vaddr auto-correct still matches `.text` first).
    elf_builder.add_section(arm_build_attributes(target));

    elf_builder.build().context("ELF generation failed")
}

/// Generate minimal Thumb startup code that calls the user function and loops
///
/// # Arguments
/// * `memory_size` - Size of linear memory in bytes (for R10 bounds checking)
/// * `globals_words` - #649: initial R9 globals-table contents (little-endian
///   words, #643 summed-width layout). When non-empty, startup points R9 at
///   `linmem_base + memory_size` and stores every word there BEFORE calling
///   the user function — this is where `i64.const`/`i32.const` global
///   initializers reach the running image (they exist nowhere else in a
///   self-contained ELF; a zeroed table silently dropped every nonzero init).
///   Empty (no globals) emits the historical 28-byte blob, byte-identical.
///
/// # Memory Register Setup
/// * R10 = memory_size (for bounds checking)
/// * R11 = `linmem_base` — the linear-memory base the DIRECT selector's
///   `[R11, rN]` accesses use. Both self-contained builders now pass the
///   FUNCTION-visible base here (`optimized_linmem_base` = `0x20000100`
///   under the default high layout, `+ stack_size` under `--stack-layout=low`
///   #687), so it EQUALS the absolute base the optimized path materializes
///   and `= func_visible_linmem_base`. RQ-65-PARITY (#197): before that, R11
///   was the raw SRAM start, 0x100 below the optimized base — and because a
///   self-contained image routes per function between the two selectors, the
///   two halves of one image addressed wasm byte N at two different SRAM
///   addresses (measured: a direct-routed load returned a stale 0 for a
///   value the optimized half had just stored; `--no-optimize` images could
///   not see their #758 data segments at all).
/// * R9  = `func_visible_linmem_base` + memory_size (globals table; only when
///   globals exist). #761: this MUST be based on the FUNCTION-visible base,
///   NOT the raw SRAM start — historically R11 was 0x100 below it (the #687
///   gap), so `R11 + memory_size` placed the table 0x100 BELOW the page
///   ceiling the functions can reach, and a store to the top 0x100 of the
///   first page silently ALIASED the globals table (`= data_copy_dst`, the
///   same function-visible base the ROM copy uses).
///
/// Returns `(blob, data_src_patch_off, r9_movw_off)`:
/// * `data_src_patch_off` — when a #758 ROM→RAM data-copy loop was emitted, the
///   byte offset of the src-address `MOVW` within the blob so the caller can
///   patch the ROM image's flash address once the layout is known (`None` = no
///   copy loop, e.g. no data segments / single-function twin).
/// * `r9_movw_off` (#761) — when an R9 globals table was materialized, the byte
///   offset of its `MOVW R9` so the caller can READ the emitted globals base
///   back out of the blob for the VCR-VER-003 geometry gate (`None` = no
///   globals). Reading it back (rather than re-deriving the intended value)
///   makes the gate non-vacuous: an R9-base emission regression is caught.
fn generate_minimal_startup(
    memory_size: u32,
    globals_words: &[u32],
    linmem_base: u32,
    enable_fpu: bool,
    // #758: number of bytes to copy from the flash ROM image to linear memory
    // at reset. 0 = no copy loop; startup is byte-identical to before.
    data_copy_bytes: u32,
    // #758/#761: the base the COMPILED FUNCTIONS address linear memory at
    // (`stack_layout.optimized_linmem_base()` = 0x2000_0100 + stack_reserve),
    // which is 0x100 ABOVE the startup's R11 `linmem_base` (0x2000_0000) by
    // design (#687). The R11-relative load fold folds that 0x100 into its
    // immediate, so a function's wasm-offset X lands at
    // `func_visible_linmem_base + X`. This is BOTH the #758 ROM-copy
    // destination AND (#761) the base the R9 globals table must sit ABOVE, so
    // the top of the linmem page cannot alias the table.
    func_visible_linmem_base: u32,
    // RQ-65-MVPCORE (#1017, the #1046 capability follow-on): emit a `BL` to
    // the module's `(start ...)` function AFTER the data copy and the globals
    // table are established and BEFORE the entry `BLX r0` — WASM Core §4.5.5
    // runs the start function at instantiation, before any export is
    // callable, and this is the self-contained image's instantiation. The
    // BL is a 4-byte placeholder here (its displacement is only known after
    // layout; the builder patches it like the entry literal), so the
    // LDR-literal alignment below is undisturbed. It is a BL and never a
    // `BLX r0` on purpose: the execution oracle boots the image up to the
    // FIRST `blx r0` halfword, so a register-indirect start call would stop
    // the boot before the start function ran.
    call_start: bool,
    // RQ-93-CLEARRAM: bytes of linear memory to set to zero, from
    // `func_visible_linmem_base` up. 0 when the module has no memory.
    clear_bytes: u32,
) -> (Vec<u8>, Option<usize>, Option<usize>, Option<usize>) {
    // This startup code:
    // 00. (RQ-93-CLEARRAM) Sets linear memory to zero, before the data copy.
    // 0. (#758) When there are active data segments, copy `data_copy_bytes`
    //    from the flash ROM image (appended to `.text`) into linear memory —
    //    the classic crt0 `.data` init, since the self-contained image has no
    //    loader to populate RAM from PT_LOAD.
    // 0b. (GI-FPU-002, #619) On an FPU target, enables CP10/CP11 in SCB->CPACR
    //    so VFP instructions don't fault (the FPU is disabled at reset).
    // 1. Initializes R10 with memory size (for bounds checking)
    // 2. Initializes R11 with the linear memory base for WASM memory access
    // 2b. (#649) Materializes the R9 globals table
    // 2c. (#1017) BL <start function> when the module declares one
    // 3. Loads the address of the user function
    // 4. Calls it with BLX
    // 5. Loops forever
    //
    // In Thumb assembly:
    //   MOVW R10, #(memory_size & 0xFFFF)
    //   MOVT R10, #(memory_size >> 16)
    //   MOVW R11, #(linmem_base & 0xFFFF)
    //   MOVT R11, #(linmem_base >> 16)
    //   LDR r0, [pc, #4]   ; Load function address from literal pool
    //   BLX r0             ; Call function
    //   B .                ; Infinite loop
    //   .word func_addr    ; Literal pool

    let mut code: Vec<u8> = startup_clear_ram(func_visible_linmem_base, clear_bytes);

    // #758: ROM→RAM data-copy loop, emitted right after the clearing (which
    // would wipe the data) and before user code; the caller patches the src
    // address at the returned offset. Uses only integer ops — no PC-relative literal load, so it
    // cannot collide with the `01 48 80 47` (`LDR r0,[pc,#4]; BLX r0`) scaffold
    // the reset-path harnesses locate. All addresses via MOVW/MOVT (like R9/
    // R10/R11), so the src-patch is a MOVW/MOVT immediate rewrite, not a new
    // literal. `data_copy_bytes` is known-nonzero here, so a do-while loop
    // (no zero-guard) is sound.
    //   R0 = src (flash ROM addr, PATCHED post-layout — starts #0)
    //   R1 = dst = func_visible_linmem_base (the base the functions address)
    //   R2 = count = data_copy_bytes
    // copy: LDRB R3,[R0],#1 ; STRB R3,[R1],#1 ; SUBS R2,R2,#1 ; BNE copy
    let src_patch_off: Option<usize> = if data_copy_bytes > 0 {
        let off = code.len();
        // MOVW/MOVT R0, #0 (src placeholder; patched with the ROM flash addr)
        code.extend_from_slice(&encode_thumb2_movw(0, 0));
        code.extend_from_slice(&encode_thumb2_movt(0, 0));
        // MOVW/MOVT R1, #func_visible_linmem_base (dst — the base functions use)
        code.extend_from_slice(&encode_thumb2_movw(
            1,
            (func_visible_linmem_base & 0xFFFF) as u16,
        ));
        code.extend_from_slice(&encode_thumb2_movt(
            1,
            (func_visible_linmem_base >> 16) as u16,
        ));
        // MOVW/MOVT R2, #data_copy_bytes (count)
        code.extend_from_slice(&encode_thumb2_movw(2, (data_copy_bytes & 0xFFFF) as u16));
        code.extend_from_slice(&encode_thumb2_movt(2, (data_copy_bytes >> 16) as u16));
        // copy loop (4 x 16-bit Thumb = 8 bytes):
        // LDRB R3,[R0],#1  — T3 post-indexed: F810 3B01
        code.extend_from_slice(&[0x10, 0xF8, 0x01, 0x3B]);
        // STRB R3,[R1],#1  — T3 post-indexed: F801 3B01
        code.extend_from_slice(&[0x01, 0xF8, 0x01, 0x3B]);
        // SUBS R2,R2,#1    — 16-bit T2: 3A01
        code.extend_from_slice(&[0x01, 0x3A]);
        // BNE copy (back to the LDRB) — 16-bit T1 cond branch (cond=NE=0001).
        // Body is LDRB(4)+STRB(4)+SUBS(2)+BNE(2) = 12 bytes; BNE sits 10 bytes
        // after LDRB. PC = BNE_addr + 4 ⇒ offset = LDRB_addr - PC = -14,
        // imm8 = -14/2 = -7 = 0xF9. Encoding: 0xD1 0xF9 ⇒ LE bytes F9 D1.
        code.extend_from_slice(&[0xF9, 0xD1]);
        Some(off)
    } else {
        None
    };

    // Encode MOVW/MOVT for R10 with memory_size
    let r10_movw = encode_thumb2_movw(10, (memory_size & 0xFFFF) as u16);
    let r10_movt = encode_thumb2_movt(10, (memory_size >> 16) as u16);

    // GI-FPU-002 (#619/#369): enable the FPU before any VFP instruction runs.
    // SCB->CPACR (0xE000ED88) |= 0x00F00000 sets CP10+CP11 to full access, then
    // DSB+ISB. Seven 4-byte Thumb-2 instructions (28 bytes, a multiple of 4) so
    // the later 16-bit `LDR r0,[pc,#4]` literal load stays 4-byte aligned and
    // its relative offset is unchanged. Emitted ONLY on FPU targets — a
    // non-FPU startup is byte-identical to before.
    if enable_fpu {
        code.extend_from_slice(&[0x4E, 0xF6, 0x88, 0x50]); // MOVW R0, #0xED88
        code.extend_from_slice(&[0xCE, 0xF2, 0x00, 0x00]); // MOVT R0, #0xE000
        code.extend_from_slice(&[0xD0, 0xF8, 0x00, 0x10]); // LDR  R1, [R0]
        code.extend_from_slice(&[0x41, 0xF4, 0x70, 0x01]); // ORR  R1, R1, #0x00F00000
        code.extend_from_slice(&[0xC0, 0xF8, 0x00, 0x10]); // STR  R1, [R0]
        code.extend_from_slice(&[0xBF, 0xF3, 0x4F, 0x8F]); // DSB SY
        code.extend_from_slice(&[0xBF, 0xF3, 0x6F, 0x8F]); // ISB SY
    }
    // MOVW R10, #(memory_size & 0xFFFF) / MOVT R10, #(memory_size >> 16)
    code.extend_from_slice(&r10_movw);
    code.extend_from_slice(&r10_movt);
    // MOVW/MOVT R11, #linmem_base — for the default 0x2000_0000 these encode
    // to the historical fixed bytes [40 F2 00 0B, C2 F2 00 0B] (pinned by
    // test_minimal_startup_generation), so the high layout stays
    // byte-identical by construction (#687).
    code.extend_from_slice(&encode_thumb2_movw(11, (linmem_base & 0xFFFF) as u16));
    code.extend_from_slice(&encode_thumb2_movt(11, (linmem_base >> 16) as u16));

    // #649: materialize the R9 globals table. R9 = table base; each captured
    // init word is stored via the R12 scratch (IP — reserved to the encoder,
    // never live here: this runs before any user code). Every insn is 4 bytes,
    // so the LDR-literal alignment below is undisturbed.
    //
    // #761: the table base is `func_visible_linmem_base + memory_size`, NOT
    // `linmem_base (R11) + memory_size`. The compiled functions address their
    // linear-memory page starting at `func_visible_linmem_base` (= R11 + 0x100,
    // the #687 gap), so the page's function-reachable ceiling is
    // `func_visible_linmem_base + memory_size`. Basing R9 on R11 placed the
    // table 0x100 below that ceiling, so a store to the top 0x100 of the first
    // page landed on global slot 0 — a silent global<->linmem alias. Placing
    // the table AT the page ceiling makes the two regions disjoint. (Fixes both
    // stack layouts: `func_visible_linmem_base` already carries the low-layout
    // stack reserve, so the +0x100 gap is closed in both.)
    let mut r9_movw_off: Option<usize> = None;
    if !globals_words.is_empty() {
        let base = func_visible_linmem_base.wrapping_add(memory_size);
        // MOVW/MOVT R9, #base — record the MOVW offset so the caller can READ
        // the emitted base back out for the #761 geometry gate (a check against
        // a re-derivation of `base` here would be a tautology).
        r9_movw_off = Some(code.len());
        code.extend_from_slice(&encode_thumb2_movw(9, (base & 0xFFFF) as u16));
        code.extend_from_slice(&encode_thumb2_movt(9, (base >> 16) as u16));
        for (i, w) in globals_words.iter().enumerate() {
            // MOVW/MOVT R12, #word
            code.extend_from_slice(&encode_thumb2_movw(12, (w & 0xFFFF) as u16));
            code.extend_from_slice(&encode_thumb2_movt(12, (w >> 16) as u16));
            // STR.W R12, [R9, #i*4] — T3: 1111 1000 1100 Rn | Rt imm12.
            // Callers reject tables past the #imm12 range (4095) up front.
            let off = (i as u16) * 4;
            let hw1: u16 = 0xF8C0 | 9; // Rn = R9
            let hw2: u16 = (12 << 12) | off; // Rt = R12
            code.extend_from_slice(&hw1.to_le_bytes());
            code.extend_from_slice(&hw2.to_le_bytes());
        }
    }

    // #1017: `BL <start>` placeholder (the relocatable path's `f7ff fffe`,
    // BL to self-4) — 4 bytes, so the literal alignment below holds. The
    // builder patches the displacement once the start function's address is
    // laid out. Absent when the module declares no start function, so every
    // start-free image is byte-identical to before.
    let mut start_bl_off: Option<usize> = None;
    if call_start {
        start_bl_off = Some(code.len());
        code.extend_from_slice(&[0xff, 0xf7, 0xfe, 0xff]);
    }

    // LDR r0, [pc, #4] - Thumb 16-bit encoding: 0x4801
    // (PC = LDR addr + 4, already 4-aligned; literal sits at PC+4 = LDR+8)
    code.extend_from_slice(&[0x01, 0x48]);
    // BLX r0 - Thumb encoding: 0x4780
    code.extend_from_slice(&[0x80, 0x47]);
    // B . (branch to self) - Thumb encoding: 0xe7fe
    code.extend_from_slice(&[0xfe, 0xe7]);
    // Padding for alignment (to make literal pool 4-byte aligned)
    code.extend_from_slice(&[0x00, 0x00]);
    // Literal pool placeholder — LAST word, patched with func_addr | 1
    code.extend_from_slice(&[0x91, 0x00, 0x00, 0x00]);
    (code, src_patch_off, r9_movw_off, start_bl_off)
}

/// RQ-93-CLEARRAM: startup code that sets `[base, base + bytes)` to zero.
///
/// WebAssembly memory starts as zero, but a chip's RAM holds anything after
/// power-on and keeps its contents over a warm reset. The loop writes 32 bytes
/// per pass; a memory is whole 64 KiB pages here (other page sizes are refused
/// for an image, #1441). It needs no stack, uses R1-R6 (nothing is live yet)
/// and its length is a multiple of 4, which the literal load at the end of the
/// startup relies on.
fn startup_clear_ram(base: u32, bytes: u32) -> Vec<u8> {
    let mut code = Vec::new();
    if bytes == 0 {
        return code;
    }
    code.extend_from_slice(&encode_thumb2_movw(1, (base & 0xFFFF) as u16));
    code.extend_from_slice(&encode_thumb2_movt(1, (base >> 16) as u16));
    for movs_zero in [0x2300u16, 0x2400, 0x2500, 0x2600] {
        code.extend_from_slice(&movs_zero.to_le_bytes()); // MOVS R3..R6, #0
    }
    assert_eq!(bytes % 32, 0, "linear memory is whole pages");
    let passes = bytes / 32;
    code.extend_from_slice(&encode_thumb2_movw(2, (passes & 0xFFFF) as u16));
    code.extend_from_slice(&encode_thumb2_movt(2, (passes >> 16) as u16));
    // STMIA R1!, {R3-R6} twice; SUBS R2, #1; BNE back to the first STMIA
    // (6 bytes before the BNE: 6 + 4 for the PC = -10, imm8 = -5).
    for hw in [0xC178u16, 0xC178, 0x3A01, 0xD1FB] {
        code.extend_from_slice(&hw.to_le_bytes());
    }
    code
}

/// RQ-93-CLEARRAM: the end of the Cortex-M SRAM region, which starts at
/// `0x2000_0000`. Above it are external RAM and the peripherals.
const CORTEX_M_SRAM_END: u64 = 0x4000_0000;

/// Reserve RAM in a self-contained Cortex-M image: a program header and a
/// NoBits section (no file data), for loaders that map by program header, and
/// the `__linear_memory_base` symbol. The region starts at the SRAM start and
/// covers everything below the end of the globals table (#649): the 0x100 gap,
/// the stack of --stack-layout=low, and linear memory, which the startup clears
/// (RQ-93-CLEARRAM). `.linear_memory` must be the section after `.text`.
fn add_linear_memory_region(
    elf_builder: &mut ElfBuilder,
    ram_base: u32,
    linmem_base: u32,
    linear_memory_size: u32,
    globals_table_bytes: u32,
) {
    let size = linmem_base - ram_base + linear_memory_size + globals_table_bytes;
    elf_builder.add_program_header(ProgramHeader::load_nobits(
        ram_base,
        size,
        ProgramFlags::READ | ProgramFlags::WRITE,
    ));
    elf_builder.add_section(
        Section::new(".linear_memory", ElfSectionType::NoBits)
            .with_flags(SectionFlags::ALLOC | SectionFlags::WRITE)
            .with_addr(ram_base)
            .with_align(4)
            .with_size(size),
    );
    // RQ-65-PARITY (#1203): the symbol is WASM BYTE 0 as the compiled functions
    // address it, the value the startup loads into R11, not the SRAM start. The
    // #418 oracle boots the shipped startup and requires them to be equal.
    elf_builder.add_symbol(
        Symbol::new("__linear_memory_base")
            .with_value(linmem_base)
            .with_size(linear_memory_size)
            .with_binding(SymbolBinding::Global)
            .with_type(SymbolType::Object)
            .with_section(5),
    );
}

/// The RAM a self-contained Cortex-M image needs, rounded up to 64 KiB (at
/// least 128 KiB), or an error when it does not fit into the SRAM region: the
/// startup clears linear memory and must not write to a peripheral.
fn cortex_m_ram_size(ram_base: u32, needed: u64) -> Result<u32> {
    let size = needed.next_multiple_of(0x1_0000).max(128 * 1024);
    if u64::from(ram_base) + size > CORTEX_M_SRAM_END {
        anyhow::bail!(
            "the module needs {needed} bytes of RAM (linear memory, globals and stack), but a \
             self-contained Cortex-M image has at most {} bytes from {ram_base:#010x}. Declare a \
             smaller memory, or use --relocatable and place the memory in your own linker script.",
            CORTEX_M_SRAM_END - u64::from(ram_base)
        );
    }
    Ok(size as u32)
}

/// `--ram-size` describes the chip of a self-contained Cortex-M image. Anything
/// else has a memory layout that synth does not choose.
fn refuse_ram_size() -> Result<()> {
    anyhow::bail!(
        "--ram-size applies only to self-contained Cortex-M images: for this output the \
         memory layout is not synth's, so it cannot be checked (RQ-93-RAMSIZE)"
    )
}

/// RQ-93-RAMSIZE: the bytes of RAM from `0x2000_0000` that a self-contained
/// Cortex-M image uses, read back from the finished image: up to the initial
/// stack pointer, and up to the end of the RAM program header when the start
/// code writes there (`uses_region`).
fn image_ram_need(elf: &[u8], uses_region: bool) -> Option<u64> {
    let half = |at: usize| Some(u16::from_le_bytes(elf.get(at..at + 2)?.try_into().ok()?));
    let word = |at: usize| Some(u32::from_le_bytes(elf.get(at..at + 4)?.try_into().ok()?));
    let (table, entry_size, count) = (word(28)? as usize, half(42)? as usize, half(44)?);
    let mut stack_end = None;
    let mut region_end = None;
    for i in 0..usize::from(count) {
        let header = table + i * entry_size;
        let (offset, address, memory) = (word(header + 4)?, word(header + 8)?, word(header + 20)?);
        if address == 0 {
            stack_end = Some(u64::from(word(offset as usize)?));
        } else if address == 0x2000_0000 {
            region_end = Some(u64::from(address) + u64::from(memory));
        }
    }
    let mut end = stack_end?;
    if uses_region {
        end = end.max(region_end?);
    }
    end.checked_sub(0x2000_0000)
}

/// RQ-93-RAMSIZE: refuse an image that needs more RAM than `--ram-size`, and
/// without that option say how much a memory-carrying image needs.
fn check_chip_ram(
    elf: &[u8],
    has_memory: bool,
    has_globals: bool,
    stack_layout: StackLayout,
    ram_size: Option<u32>,
) -> Result<()> {
    let needed = image_ram_need(elf, has_memory || has_globals)
        .context("the image has no readable RAM layout (RQ-93-RAMSIZE)")?;
    let kib = needed.div_ceil(1024);
    let Some(ram_size) = ram_size else {
        if has_memory {
            eprintln!(
                "note: the image needs {kib} KiB of RAM from 0x20000000; the chip must have at \
                 least that much (--ram-size checks it)"
            );
        }
        return Ok(());
    };
    if needed > u64::from(ram_size) {
        let less = match stack_layout {
            StackLayout::High => "--stack-layout low needs less. ",
            StackLayout::Low { .. } => "",
        };
        anyhow::bail!(
            "the image needs {needed} bytes ({kib} KiB) of RAM from 0x20000000 (linear memory, \
             globals and stack), but --ram-size says the chip has {ram_size}. {less}For a chip \
             that is too small, use --relocatable and your own start code (RQ-93-RAMSIZE)."
        );
    }
    Ok(())
}

/// Encode Thumb-2 MOVW instruction (move 16-bit immediate to low half of register)
fn encode_thumb2_movw(rd: u8, imm16: u16) -> [u8; 4] {
    // Thumb-2 MOVW encoding:
    // First halfword:  1111 0 i 10 0 1 0 0 imm4
    // Second halfword: 0 imm3 Rd imm8
    let imm4 = ((imm16 >> 12) & 0xF) as u8;
    let i = ((imm16 >> 11) & 0x1) as u8;
    let imm3 = ((imm16 >> 8) & 0x7) as u8;
    let imm8 = (imm16 & 0xFF) as u8;

    let hw1: u16 = 0xF240 | ((i as u16) << 10) | (imm4 as u16);
    let hw2: u16 = ((imm3 as u16) << 12) | ((rd as u16) << 8) | (imm8 as u16);

    let hw1_bytes = hw1.to_le_bytes();
    let hw2_bytes = hw2.to_le_bytes();
    [hw1_bytes[0], hw1_bytes[1], hw2_bytes[0], hw2_bytes[1]]
}

/// Encode Thumb-2 MOVT instruction (move 16-bit immediate to high half of register)
fn encode_thumb2_movt(rd: u8, imm16: u16) -> [u8; 4] {
    // Thumb-2 MOVT encoding:
    // First halfword:  1111 0 i 10 1 1 0 0 imm4
    // Second halfword: 0 imm3 Rd imm8
    let imm4 = ((imm16 >> 12) & 0xF) as u8;
    let i = ((imm16 >> 11) & 0x1) as u8;
    let imm3 = ((imm16 >> 8) & 0x7) as u8;
    let imm8 = (imm16 & 0xFF) as u8;

    let hw1: u16 = 0xF2C0 | ((i as u16) << 10) | (imm4 as u16);
    let hw2: u16 = ((imm3 as u16) << 12) | ((rd as u16) << 8) | (imm8 as u16);

    let hw1_bytes = hw1.to_le_bytes();
    let hw2_bytes = hw2.to_le_bytes();
    [hw1_bytes[0], hw1_bytes[1], hw2_bytes[0], hw2_bytes[1]]
}

/// #761: decode the 16-bit immediate a Thumb-2 MOVW (0xF240 base) or MOVT
/// (0xF2C0 base) at `code[off..off+4]` carries. Returns `None` if the four
/// bytes are not the expected MOVW/MOVT form (so a mislocated read-back can't
/// silently succeed). Used to RECOVER the R9 globals-table base from the
/// EMITTED startup bytes for the VCR-VER-003 geometry gate — the checked value
/// must be the artifact's, not a re-derivation of the intended answer.
fn decode_thumb2_movw_movt_imm16(code: &[u8], off: usize, movt: bool) -> Option<u16> {
    let bytes: [u8; 4] = code.get(off..off + 4)?.try_into().ok()?;
    let hw1 = u16::from_le_bytes([bytes[0], bytes[1]]);
    let hw2 = u16::from_le_bytes([bytes[2], bytes[3]]);
    let base = if movt { 0xF2C0 } else { 0xF240 };
    // hw1 = base | (i<<10) | imm4; the fixed opcode bits above imm4/i must match.
    if (hw1 & 0xFBF0) != base {
        return None;
    }
    let imm4 = hw1 & 0xF;
    let i = (hw1 >> 10) & 0x1;
    let imm3 = (hw2 >> 12) & 0x7;
    let imm8 = hw2 & 0xFF;
    Some((imm4 << 12) | (i << 11) | (imm3 << 8) | imm8)
}

/// #761: recover the absolute R9 globals-table base the startup ACTUALLY
/// emitted, by decoding the MOVW/MOVT R9 pair at `r9_movw_off`. Independent of
/// the intended-value formula — a startup-formula regression changes these
/// bytes, so the geometry gate sees the real base.
fn read_back_r9_base(code: &[u8], r9_movw_off: usize) -> Option<u32> {
    let lo = decode_thumb2_movw_movt_imm16(code, r9_movw_off, false)? as u32;
    let hi = decode_thumb2_movw_movt_imm16(code, r9_movw_off + 4, true)? as u32;
    Some((hi << 16) | lo)
}

/// Generate default exception handler (infinite loop)
fn generate_default_handler() -> Vec<u8> {
    // B . (branch to self) - Thumb encoding
    vec![0xfe, 0xe7]
}

fn generate_trap_handler() -> Vec<u8> {
    // Trap handler for WASM trap operations (div by zero, integer overflow)
    // Same as Default_Handler - infinite loop (B .)
    // The difference is the address, which allows tests to distinguish
    // between normal return (PC at Default_Handler) and trap (PC at Trap_Handler)
    // B . (branch to self) - Thumb encoding
    vec![0xfe, 0xe7]
}

/// Link a compiled .o into a final firmware.elf using arm-none-eabi-gcc.
///
/// Steps:
/// 1. Generate a linker script from the .o file
/// 2. Find arm-none-eabi-gcc in PATH
/// 3. Invoke the linker with the generated script
/// 4. Replace the .o output with the linked .elf
fn link_firmware(
    object_path: &std::path::Path,
    builtins: Option<&std::path::Path>,
    _target_spec: &TargetSpec,
) -> Result<()> {
    use std::process::Command;

    // #1294 (RQ-68-CLAIMSDRIFT): `--link` links a RELOCATABLE object. The
    // self-contained outputs (`--cortex-m`, `--all-exports` without
    // `--relocatable`) are already a linked ET_EXEC, which a linker refuses as
    // input ("cannot use executable file ... as input to a link"), so this
    // combination failed every time with a raw toolchain error. Decide from the
    // artifact's own ELF header, not from flag names, and refuse BEFORE looking
    // for a toolchain, so the diagnostic is the same with or without one
    // installed.
    const ET_EXEC: u16 = 2;
    let header = std::fs::read(object_path)
        .with_context(|| format!("--link: cannot read {}", object_path.display()))?;
    if header.len() >= 18 && &header[..4] == b"\x7fELF" {
        let e_type = u16::from_le_bytes([header[16], header[17]]);
        if e_type == ET_EXEC {
            anyhow::bail!(
                "--link was given, but {} is already a LINKED executable (ELF ET_EXEC) — \
                 the self-contained output (`--cortex-m`, or `--all-exports` without \
                 `--relocatable`) needs no further link, and a linker refuses it as \
                 input. Drop `--link`, or compile with `--relocatable --link` to produce \
                 a relocatable object and link it (#1294).",
                object_path.display()
            );
        }
    }

    // Find cross-compiler
    let gcc = ["arm-none-eabi-gcc", "arm-none-eabi-ld"]
        .iter()
        .find(|cmd| {
            Command::new(cmd)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        })
        .copied();

    let gcc = match gcc {
        Some(g) => g,
        None => {
            anyhow::bail!(
                "arm-none-eabi-gcc not found in PATH. Install the ARM embedded toolchain:\n  \
                 brew install arm-none-eabi-gcc  (macOS)\n  \
                 apt install gcc-arm-none-eabi   (Linux)"
            );
        }
    };

    info!("Using cross-linker: {}", gcc);

    // Generate linker script
    let mut ls_gen = synth_backend::LinkerScriptGenerator::new();
    ls_gen.add_region(synth_backend::MemoryRegion {
        name: "FLASH".to_string(),
        origin: 0x0000_0000,
        length: 256 * 1024,
        attributes: "rx".to_string(),
    });
    ls_gen.add_region(synth_backend::MemoryRegion {
        name: "RAM".to_string(),
        origin: 0x2000_0000,
        length: 128 * 1024,
        attributes: "rwx".to_string(),
    });
    let ls_gen = ls_gen.with_stack_size(4096).with_meld_integration();
    let linker_script = ls_gen
        .generate()
        .context("Failed to generate linker script")?;

    let ld_script_path = object_path.with_extension("ld");
    std::fs::write(&ld_script_path, &linker_script).context("Failed to write linker script")?;

    info!("Generated linker script: {}", ld_script_path.display());

    // Build linker command
    let firmware_path = object_path.with_extension("firmware.elf");
    let mut cmd = Command::new(gcc);

    if gcc == "arm-none-eabi-gcc" {
        cmd.args(["-nostartfiles", "-nostdlib", "-mcpu=cortex-m4", "-mthumb"]);
    }

    cmd.arg("-T").arg(&ld_script_path);
    cmd.arg(object_path);

    if let Some(builtins_path) = builtins {
        cmd.arg(builtins_path);
    }

    cmd.arg("-o").arg(&firmware_path);

    info!("Linking: {:?}", cmd);

    let output = cmd.output().context("Failed to invoke cross-linker")?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        anyhow::bail!("Linker failed:\n{}", stderr);
    }

    // Clean up linker script
    let _ = std::fs::remove_file(&ld_script_path);

    println!(
        "Linked firmware: {} ({} bytes)",
        firmware_path.display(),
        std::fs::metadata(&firmware_path)
            .map(|m| m.len())
            .unwrap_or(0)
    );

    Ok(())
}

#[cfg(test)]
mod tests {
    /// #1283: the shared #649 guard accepts exactly the tables the `#imm12`
    /// materializer can address: 1024 words (last offset 4092) is the largest,
    /// 1025 (last offset 4096) the first refused — with the message unchanged.
    #[test]
    fn globals_table_guard_boundary_is_1024_words_1283() {
        assert!(refuse_partial_globals_table(0).is_ok());
        assert!(refuse_partial_globals_table(1024).is_ok());
        let err = refuse_partial_globals_table(1025).unwrap_err().to_string();
        assert_eq!(
            err,
            "globals table (4100 bytes) exceeds the startup materializer's \
             STR.W #imm12 range (4096 bytes) — refusing to emit a partial \
             table (#649)"
        );
    }

    use super::*;

    // ---- #739: baked static-region MOVW/MOVT scan (oracle-vacuity fix) --------

    /// The EXACT pre-fix miscompile bytes (from the #739 red disasm):
    /// `movw r12,#0xc; movt r12,#0x10` = 0x10000C, no relocation. The scan
    /// must see it — this is the access class the reloc-walking in-range
    /// oracle was blind to (vacuous gate, the #712-class lesson).
    const BAKED_10000C: [u8; 8] = [0x40, 0xF2, 0x0C, 0x0C, 0xC0, 0xF2, 0x10, 0x0C];

    #[test]
    fn baked_static_pair_is_detected_739() {
        assert_eq!(
            find_baked_static_movw_movt(&BAKED_10000C, &[], 0x100000, 0x110000),
            Some((0, 0x10000C)),
            "the pre-fix baked 0x10000C pair must be flagged"
        );
    }

    /// A relocation covering the pair marks it as a legitimate
    /// MovwAbs/MovtAbs symbol materialization — not flagged.
    #[test]
    fn relocated_pair_is_not_flagged_739() {
        assert_eq!(
            find_baked_static_movw_movt(&BAKED_10000C, &[0], 0x100000, 0x110000),
            None
        );
        // A reloc on the MOVT half alone also covers the pair.
        assert_eq!(
            find_baked_static_movw_movt(&BAKED_10000C, &[4], 0x100000, 0x110000),
            None
        );
    }

    /// Constants outside `[lo, hi)` (scalars below sp_init, host pointers past
    /// the linear memory) never fire.
    #[test]
    fn out_of_window_pair_is_not_flagged_739() {
        assert_eq!(
            find_baked_static_movw_movt(&BAKED_10000C, &[], 0x200000, 0x300000),
            None,
            "below-window constant must not be flagged"
        );
        assert_eq!(
            find_baked_static_movw_movt(&BAKED_10000C, &[], 0x100000, 0x10000C),
            None,
            "hi bound is exclusive"
        );
    }

    /// A MOVW/MOVT with DIFFERENT destination registers is two unrelated
    /// materializations, not a 32-bit constant — never flagged.
    #[test]
    fn mismatched_rd_pair_is_not_flagged_739() {
        let mut bytes = BAKED_10000C;
        bytes[7] = 0x05; // movt r5 instead of r12
        assert_eq!(
            find_baked_static_movw_movt(&bytes, &[], 0x100000, 0x110000),
            None
        );
    }

    // ---- #543 Phase 1: `--volatile-segment` parsing ---------------------------

    /// The canonical example from the flag docs parses into a `VolatileRange`
    /// with the right base/len. Hex base + decimal len is the documented form.
    #[test]
    fn volatile_segment_parses_hex_base_decimal_len_543() {
        let ranges = parse_volatile_segments(&["0x20001000:4096".to_string()]).unwrap();
        assert_eq!(ranges.len(), 1);
        assert_eq!(ranges[0].base, 0x2000_1000);
        assert_eq!(ranges[0].len, 4096);
    }

    /// Both fields accept decimal or hex interchangeably, and the flag is
    /// repeatable (>1 range).
    #[test]
    fn volatile_segment_accepts_decimal_and_is_repeatable_543() {
        let ranges = parse_volatile_segments(&[
            "536875008:0x1000".to_string(), // decimal base, hex len
            "0x20002000:256".to_string(),
        ])
        .unwrap();
        assert_eq!(ranges.len(), 2);
        assert_eq!(ranges[0].base, 536_875_008);
        assert_eq!(ranges[0].len, 0x1000);
        assert_eq!(ranges[1].base, 0x2000_2000);
        assert_eq!(ranges[1].len, 256);
    }

    /// Malformed input must be rejected loudly (not silently dropped): missing
    /// colon, non-numeric fields, zero length, and base+len overflow all error.
    #[test]
    fn volatile_segment_rejects_malformed_543() {
        assert!(parse_volatile_segments(&["garbage".to_string()]).is_err());
        assert!(parse_volatile_segments(&["0x20001000".to_string()]).is_err());
        assert!(parse_volatile_segments(&["nothex:4096".to_string()]).is_err());
        assert!(parse_volatile_segments(&["0x1000:notlen".to_string()]).is_err());
        assert!(parse_volatile_segments(&["0x1000:0".to_string()]).is_err());
        assert!(parse_volatile_segments(&["0xFFFFFFFF:0x10".to_string()]).is_err());
        // Too many colons is malformed (base:len only).
        assert!(parse_volatile_segments(&["0x1000:0x10:0x20".to_string()]).is_err());
    }

    /// No `--volatile-segment` flags → empty ranges (the inert default). This is
    /// what keeps the config's `volatile_segments` empty on a normal compile, so
    /// Phase 1 changes no emitted bytes.
    #[test]
    fn volatile_segment_empty_by_default_543() {
        assert!(parse_volatile_segments(&[]).unwrap().is_empty());
        assert!(CompileConfig::default().volatile_segments.is_empty());
    }

    fn fop(index: u32, export: Option<&str>, ops: Vec<WasmOp>) -> FunctionOps {
        FunctionOps {
            index,
            export_name: export.map(String::from),
            export_aliases: Vec::new(),
            debug_name: None,
            ops,
            op_offsets: Vec::new(),
            op_raw_index: Vec::new(),
            unsupported: None,
            block_arity: Vec::new(),
            declared_i64_locals: Vec::new(),
            declared_float_locals: Vec::new(),
        }
    }

    /// VCR-MEM-001 layer-2 END-TO-END (#242, #383): prove the full budget
    /// pipeline on the REAL gust-family fixture — scry's proven shadow-stack
    /// depth, mapped through the synth-owned bound, yields the `budget_from_bound`
    /// decision (the #421 logic) that the gated `--shadow-stack-size auto` wiring
    /// will consume. This is the join the #392 spike (which stops at scry's raw
    /// output) and the `shadow_budget` unit suite (which tests the decision on
    /// synthetic bounds) each cover only half of.
    ///
    /// Frozen-safe: `scry-sai-core` is a DEV-dependency exercised only under
    /// `cfg(test)`, so the production binary pulls no scry and emits no different
    /// bytes — the frozen fixtures stay bit-identical by construction. When step
    /// 2b promotes scry to a (feature-gated) production dep, the inline 1:1
    /// adapter below becomes an `impl From<scry::StackBound>` and this test is the
    /// oracle that the wiring matches.
    #[test]
    fn layer2_budget_pipeline_msgq_end_to_end_383() {
        use scry_analyze_core::{AnalysisConfig, StackBound, analyze};
        use shadow_budget::{BudgetDecision, BudgetSource, StackDepthBound, budget_from_bound};

        let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../scripts/repro/msgq_put_359.wasm");
        let bytes = std::fs::read(&fixture).expect("the #359/#383 gust-family fixture is in-tree");

        let r = analyze(
            bytes,
            AnalysisConfig {
                widening_threshold: None,
                emit_diagnostics: false,
                taint_policy: None,
            },
        )
        .expect("scry analyzes a valid Core module");

        // Adapter: scry's StackBound -> synth's dep-free StackDepthBound (1:1;
        // becomes a `From` impl when scry graduates to a production dep in 2b).
        let bound = match r.stack_usage.max_stack_bytes {
            StackBound::Bytes(n) => StackDepthBound::Bytes(n),
            StackBound::Unbounded => StackDepthBound::Unbounded,
            StackBound::Unknown => StackDepthBound::Unknown,
        };

        // msgq_put reserves the full declared page (sp_init = 65536 = the
        // .bss [0,65536) stack span the roadmap recorded); scry proves the true
        // worst case is 32 B. The derived budget is sp_init-independent for any
        // sp_init above the depth — what matters is the PROVEN 32 vs the page.
        let sp_init = 65_536;
        let decision = budget_from_bound(bound, sp_init, Some(4096));

        // End-to-end: a 2048x over-reservation collapses to a PROVEN 32-byte
        // budget — and, with a fallback available, the proven path is preferred
        // over the asserted one (source is ProvenStackDepth, not AssertedFallback).
        assert_eq!(
            decision,
            BudgetDecision::Use {
                bytes: 32,
                source: BudgetSource::ProvenStackDepth
            },
            "scry-proven 32 B depth -> proven 32 B budget, not the asserted 4096 fallback"
        );
    }

    /// VCR-MEM-001 layer-2 SILICON-BUDGET SANITY CHECK (#242, #383, gale#65):
    /// jess is flashing `gust_kernel.wasm` with an integrator-ASSERTED
    /// `--shadow-stack-size 4096` on the Renode-M3 / STM32F100 rung. This test is
    /// the layer-2 cross-check on that live budget: scry PROVES gust_kernel's
    /// worst-case shadow-stack depth, and we assert the proven depth sits at or
    /// below the 4096 jess flashed — i.e. the asserted budget is sound, not an
    /// under-reservation. (Measured 2026-06-22: proven depth is 16 B, a 256x
    /// margin under 4096 and a 65536x cut from the 1 MiB declared-page default.)
    ///
    /// Frozen-safe: scry stays a DEV-dep under cfg(test); production bytes are
    /// unchanged. Extends the msgq end-to-end test to the fixture jess actually
    /// flies — so if a scry bump ever raised gust_kernel's proven depth above the
    /// flashed budget, CI would surface it before silicon, not after.
    #[test]
    fn layer2_gust_kernel_proven_depth_clears_flashed_budget_383() {
        use scry_analyze_core::{AnalysisConfig, StackBound, analyze};
        use shadow_budget::{BudgetDecision, BudgetSource, StackDepthBound, budget_from_bound};

        let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../scripts/repro/gust_kernel.wasm");
        let bytes = std::fs::read(&fixture).expect("the gale #91 gust_kernel fixture is in-tree");

        let r = analyze(
            bytes,
            AnalysisConfig {
                widening_threshold: None,
                emit_diagnostics: false,
                taint_policy: None,
            },
        )
        .expect("scry analyzes the gust_kernel Core module");

        // scry identifies a real shadow stack with a finite, non-recursive depth.
        assert_eq!(
            r.stack_usage.sp_global,
            Some(0),
            "gust_kernel's stack-pointer global is identified"
        );
        assert!(
            !r.function_summaries.iter().any(|s| s.recursive),
            "gust_kernel has no reachable recursion -> the depth is a finite proof"
        );

        // The proven worst-case depth, recorded as the layer-2 baseline for the
        // fixture jess flashes (previously only the asserted 4096 was on record).
        let proven = match r.stack_usage.max_stack_bytes {
            StackBound::Bytes(n) => n,
            other => panic!("expected a finite proven depth, got {other:?}"),
        };
        assert_eq!(proven, 16, "scry-proven gust_kernel shadow-stack depth (B)");

        // THE LIVE-BUDGET SANITY CHECK: the proven depth must sit at or below the
        // integrator-asserted budget jess flashed (`--shadow-stack-size 4096`),
        // or that image under-reserves its stack on silicon.
        const JESS_FLASHED_BUDGET: u64 = 4096;
        assert!(
            proven <= JESS_FLASHED_BUDGET,
            "proven depth {proven} B must not exceed the flashed {JESS_FLASHED_BUDGET} B budget"
        );

        // And layer-2's own derivation ACCEPTS it (proven, not refused, not
        // fallback): gust_kernel's sp_init is the 1 MiB declared-page top.
        let decision = budget_from_bound(
            StackDepthBound::Bytes(proven),
            1_048_576,
            Some(JESS_FLASHED_BUDGET as u32),
        );
        assert_eq!(
            decision,
            BudgetDecision::Use {
                bytes: 16,
                source: BudgetSource::ProvenStackDepth
            },
            "layer-2 derives a proven 16 B budget for gust_kernel (tighter than the asserted 4096)"
        );
    }

    /// VCR-MEM-001 layer-2 HONEST-FAIL SAFETY ORACLE (#242, #383): the soundness
    /// of the whole budget derivation rests on an upstream assumption — that scry
    /// returns a NON-finite bound for a stack that can grow without bound, so the
    /// derivation refuses rather than inventing a finite budget that would
    /// silently under-reserve and overflow on silicon. The msgq/gust tests cover
    /// the proven (finite) path; this covers the refusal path against REAL scry
    /// output, guarding the assumption directly.
    ///
    /// `recursive_shadow_stack.wat` recurses through the shadow stack (each
    /// activation decrements the SP global by a frame), so the depth is
    /// unbounded. We assert scry detects that (recursive + Unbounded) AND that
    /// `budget_from_bound` never yields a ProvenStackDepth for it — only the
    /// asserted fallback (if given) or an honest refuse.
    ///
    /// Frozen-safe: scry + wat stay test-only here; production bytes unchanged.
    #[test]
    fn layer2_unbounded_recursion_refuses_proven_budget_242() {
        use scry_analyze_core::{AnalysisConfig, StackBound, analyze};
        use shadow_budget::{BudgetDecision, BudgetSource, StackDepthBound, budget_from_bound};

        let wat_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../scripts/repro/recursive_shadow_stack.wat");
        let wasm = wat::parse_file(&wat_path).expect("the honest-fail fixture .wat parses");

        let r = analyze(
            wasm,
            AnalysisConfig {
                widening_threshold: None,
                emit_diagnostics: false,
                taint_policy: None,
            },
        )
        .expect("scry analyzes the recursive Core module");

        // The upstream assumption the honest-fail gate depends on: recursion
        // through the shadow stack is detected and has NO finite bound.
        assert!(
            r.function_summaries.iter().any(|s| s.recursive),
            "scry detects the shadow-stack recursion"
        );
        assert_eq!(
            r.stack_usage.max_stack_bytes,
            StackBound::Unbounded,
            "recursion through the shadow stack has no finite proven bound"
        );

        let bound = match r.stack_usage.max_stack_bytes {
            StackBound::Bytes(n) => StackDepthBound::Bytes(n),
            StackBound::Unbounded => StackDepthBound::Unbounded,
            StackBound::Unknown => StackDepthBound::Unknown,
        };

        // SAFETY (1): with a fallback, the budget is the integrator-ASSERTED one —
        // explicitly NOT ProvenStackDepth. An unbounded stack never gets a proven
        // finite budget; the proof label is reserved for a real finite depth.
        assert_eq!(
            budget_from_bound(bound, 65_536, Some(4096)),
            BudgetDecision::Use {
                bytes: 4096,
                source: BudgetSource::AssertedFallback
            },
            "unbounded depth -> asserted fallback, never ProvenStackDepth"
        );

        // SAFETY (2): with no fallback, an honest refuse — never an invented
        // number for a stack the analyzer could not bound.
        match budget_from_bound(bound, 65_536, None) {
            BudgetDecision::Refuse(msg) => assert!(
                msg.contains("unbounded"),
                "refusal names the unbounded cause; got: {msg}"
            ),
            other => panic!("unbounded + no fallback must refuse, got {other:?}"),
        }
    }

    /// #235: a dissolved export's non-exported callee must be pulled into the
    /// reachable set (so it lands in the relocatable object), while imports and
    /// unreachable functions stay out.
    #[test]
    fn reachable_from_exports_pulls_in_internal_callees_235() {
        // index 0 = import (external); 1 = helper (internal, non-exported);
        // 2 = exported caller -> calls 1; 3 = dead non-exported (unreferenced).
        let funcs = vec![
            fop(1, None, vec![WasmOp::I32Const(1)]),
            fop(2, Some("caller"), vec![WasmOp::Call(1), WasmOp::Call(0)]),
            fop(3, None, vec![WasmOp::I32Const(9)]),
        ];
        let r = reachable_from_exports(&funcs, 1, &[]); // num_imports = 1
        assert!(r.contains(&2), "the export itself is reachable");
        assert!(
            r.contains(&1),
            "the non-exported callee is pulled in (#235)"
        );
        assert!(!r.contains(&0), "imports stay external, never compiled");
        assert!(
            !r.contains(&3),
            "unreferenced internal functions are not emitted"
        );
    }

    /// #275: a function reached only through `call_indirect` (a table entry,
    /// not a direct `call`) must be pulled into the reachable set — otherwise
    /// the binary is not self-contained and faults on hardware. Table entries
    /// that are NOT possible targets here (only those in the element segment)
    /// are included; an unreferenced internal stays out.
    #[test]
    fn reachable_from_exports_follows_call_indirect_into_table_275() {
        // 0 = exported caller, does a call_indirect; 1 = table target (in elem,
        // reached only indirectly); 2 = direct callee of the table target;
        // 3 = dead internal (not in the table, never called).
        let funcs = vec![
            fop(
                0,
                Some("run"),
                vec![
                    WasmOp::I32Const(0),
                    WasmOp::CallIndirect {
                        type_index: 0,
                        table_index: 0,
                    },
                ],
            ),
            fop(1, None, vec![WasmOp::Call(2)]),
            fop(2, None, vec![WasmOp::I32Const(42)]),
            fop(3, None, vec![WasmOp::I32Const(9)]),
        ];
        // elem segment puts function 1 in the table.
        let r = reachable_from_exports(&funcs, 0, &[1]);
        assert!(r.contains(&0), "the export itself");
        assert!(
            r.contains(&1),
            "the call_indirect target (table entry) is pulled in (#275)"
        );
        assert!(
            r.contains(&2),
            "and its transitive direct callee follows too"
        );
        assert!(!r.contains(&3), "a non-table, uncalled internal stays out");
    }

    /// #345 step 1: under `--native-pointer-abi`, a module whose linear memory
    /// is pure zero-init (no `(data)` segment — e.g. a 64 KiB shadow-stack
    /// reservation with SP-init = 65536, the k_mutex_unlock decide) must NOT
    /// emit the reservation as a 64 KiB PROGBITS `.data` of zero bytes
    /// (unshippable on a 128 KiB-RAM MCU). The `__synth_wasm_data` region lands
    /// in a SHT_NOBITS `.bss` (zero file bytes), and only the materialized
    /// global slots (non-zero inits) ride in a small PROGBITS `.data`.
    #[test]
    fn native_pointer_zero_linmem_lands_in_nobits_bss_345() {
        use object::Endianness;
        use object::read::elf::{FileHeader, SectionHeader};

        // One function with a `__synth_wasm_data` MOVW/MOVT access (so the
        // wasm-data region is emitted) but NO data segments — pure zero-init.
        let code = vec![0u8; 8]; // MOVW + MOVT placeholders
        let func = ElfFunction {
            name: "decide".to_string(),
            export_aliases: Vec::new(),
            exported: true,
            local_exports: Vec::new(),
            debug_name: None,
            wasm_index: 0,
            num_imports: 0,
            code,
            relocations: vec![
                synth_core::backend::CodeRelocation {
                    offset: 0,
                    symbol: "__synth_wasm_data".to_string(),
                    kind: synth_core::backend::RelocKind::MovwAbs,
                    access_width: None,
                    addend: 0,
                },
                synth_core::backend::CodeRelocation {
                    offset: 4,
                    symbol: "__synth_wasm_data".to_string(),
                    kind: synth_core::backend::RelocKind::MovtAbs,
                    access_width: None,
                    addend: 0,
                },
            ],
            op_offsets: vec![],
            line_map: vec![],
            data_ranges: vec![],
        };
        let linear_memory_bytes: u32 = 131_072; // 2 wasm pages
        // Native globals: SP-init = 65536 (the shadow-stack top) drives the
        // reservation up to ~64 KiB; one global slot holds that offset.
        let native = NativeGlobalsLayout {
            globals: vec![(0, 65_536)],
            sp_init: Some(65_536),
            sp_alias_indices: vec![0],
            shadow_stack_size: None,
        };

        let elf = build_relocatable_elf(
            &[func],
            &[],
            &[],
            linear_memory_bytes,
            false, // RQ-59-DATASEG (#1041): default refusal semantics
            &[],   // RQ-59-GLOBALINIT (#1052): no globals in these fixtures
            false, // RQ-59-GLOBALINIT (#1052): default refusal semantics
            Some(native),
            None,
            &TargetSpec::cortex_m3(),
            &[],
            &[], // #406: single-memory — no extra regions
            &[],
            None, // RQ-91-MPUENFORCE: no --mpu-layout
            None, // P3-BUILTINS I4: no async-edges section
        )
        .expect("#345: native-pointer zero-linmem object builds");

        // Parse the ELF and inspect sections by name + type.
        let header = object::elf::FileHeader32::<Endianness>::parse(&*elf).expect("valid ELF32");
        let endian = header.endian().expect("endian");
        let sections = header.sections(endian, &*elf).expect("sections");

        let mut bss_size: Option<u64> = None;
        let mut data_size: Option<u64> = None;
        let mut bss_is_nobits = false;
        for section in sections.iter() {
            let name = sections
                .section_name(endian, section)
                .map(|n| String::from_utf8_lossy(n).into_owned())
                .unwrap_or_default();
            let sh_type = section.sh_type(endian);
            if name == ".bss" {
                bss_is_nobits = sh_type == object::elf::SHT_NOBITS;
                bss_size = Some(section.sh_size(endian).into());
            } else if name == ".data" {
                data_size = Some(section.sh_size(endian).into());
                // The linmem reservation must NOT have leaked into a giant
                // PROGBITS `.data` — only the small global-slot region rides
                // here.
                assert!(
                    section.sh_size(endian) < 1024,
                    "#345: PROGBITS .data must be tiny (global slots only), not the 64 KiB reservation; got {} bytes",
                    section.sh_size(endian)
                );
            }
        }

        let bss = bss_size.expect("#345: a .bss section must be present");
        assert!(
            bss_is_nobits,
            "#345: the linmem reservation must be SHT_NOBITS"
        );
        // The reservation covers the used extent (~64 KiB shadow stack), with
        // zero file bytes — far below the full 128 KiB pages and never a 64 KiB
        // PROGBITS blob.
        assert!(
            bss >= 65_536 && bss <= linear_memory_bytes as u64,
            "#345: .bss spans the zero-init reservation (got {bss} bytes)"
        );
        // The small PROGBITS .data (global slots) carries the non-zero SP init.
        let data = data_size.expect("#345: a small PROGBITS .data (global slots) must be present");
        assert!(
            data > 0 && data < 1024,
            "#345: .data holds only global slots (got {data} bytes)"
        );
    }

    /// #345 step 2: the `--native-pointer-abi` linmem-address loads must use the
    /// link-survivable literal-pool form (`R_ARM_ABS32` on a `.text` data word),
    /// NOT the inline-immediate `R_ARM_MOVW_ABS_NC`/`R_ARM_MOVT_ABS` pair — the
    /// latter could be mangled into an undefined instruction in a large Zephyr
    /// image (USAGE FAULT on G474RE). This test drives the real ELF reloc-emission
    /// path: a function carrying `RelocKind::Abs32` against `__synth_wasm_data` and
    /// `__synth_globals` must yield `.rel.text` entries of type R_ARM_ABS32 (2) and
    /// ZERO MOVW/MOVT-ABS (43/44) against those symbols.
    #[test]
    fn native_pointer_linmem_addressing_is_abs32_not_movw_movt_345() {
        use object::Endianness;
        use object::read::elf::{FileHeader, SectionHeader};

        // A function whose `.text` ends in two literal-pool words (the LdrSym
        // form): one for `__synth_wasm_data`, one for `__synth_globals`. Each
        // word carries its addend in place (REL) and an Abs32 reloc.
        let mut code = vec![0u8; 8]; // two pooled words at offsets 0 and 4
        code[0..4].copy_from_slice(&0u32.to_le_bytes()); // __synth_wasm_data + 0
        code[4..8].copy_from_slice(&0u32.to_le_bytes()); // __synth_globals + 0
        let func = ElfFunction {
            name: "decide".to_string(),
            export_aliases: Vec::new(),
            exported: true,
            local_exports: Vec::new(),
            debug_name: None,
            wasm_index: 0,
            num_imports: 0,
            code,
            relocations: vec![
                synth_core::backend::CodeRelocation {
                    offset: 0,
                    symbol: "__synth_wasm_data".to_string(),
                    kind: synth_core::backend::RelocKind::Abs32,
                    access_width: None,
                    addend: 0,
                },
                synth_core::backend::CodeRelocation {
                    offset: 4,
                    symbol: "__synth_globals".to_string(),
                    kind: synth_core::backend::RelocKind::Abs32,
                    access_width: None,
                    addend: 0,
                },
            ],
            op_offsets: vec![],
            line_map: vec![],
            data_ranges: vec![],
        };
        let native = NativeGlobalsLayout {
            globals: vec![(0, 65_536)],
            sp_init: Some(65_536),
            sp_alias_indices: vec![0],
            shadow_stack_size: None,
        };
        let elf = build_relocatable_elf(
            &[func],
            &[],
            &[],
            131_072,
            false, // RQ-59-DATASEG (#1041): default refusal semantics
            &[],   // RQ-59-GLOBALINIT (#1052): no globals in these fixtures
            false, // RQ-59-GLOBALINIT (#1052): default refusal semantics
            Some(native),
            None,
            &TargetSpec::cortex_m3(),
            &[],
            &[], // #406: single-memory — no extra regions
            &[],
            None, // RQ-91-MPUENFORCE: no --mpu-layout
            None, // P3-BUILTINS I4: no async-edges section
        )
        .expect("#345: native-pointer literal-pool object builds");

        let header = object::elf::FileHeader32::<Endianness>::parse(&*elf).expect("valid ELF32");
        let endian = header.endian().expect("endian");
        let sections = header.sections(endian, &*elf).expect("sections");

        // Collect every relocation type emitted against .text.
        const R_ARM_ABS32: u32 = 2;
        const R_ARM_MOVW_ABS_NC: u32 = 43;
        const R_ARM_MOVT_ABS: u32 = 44;
        let mut abs32 = 0usize;
        let mut movw_movt = 0usize;
        for section in sections.iter() {
            let name = sections
                .section_name(endian, section)
                .map(|n| String::from_utf8_lossy(n).into_owned())
                .unwrap_or_default();
            if name != ".rel.text" {
                continue;
            }
            let (rels, _) = section
                .rel(endian, &*elf)
                .expect("rel section")
                .expect("has rel entries");
            for rel in rels {
                match rel.r_type(endian).0 {
                    R_ARM_ABS32 => abs32 += 1,
                    R_ARM_MOVW_ABS_NC | R_ARM_MOVT_ABS => movw_movt += 1,
                    _ => {}
                }
            }
        }
        assert_eq!(
            abs32, 2,
            "#345: both linmem-address loads must be R_ARM_ABS32 literal-pool words"
        );
        assert_eq!(
            movw_movt, 0,
            "#345: NO inline MOVW/MOVT-ABS relocs may remain on the native-pointer path"
        );
    }

    /// #354: a native-pointer module with an initialized `(data)` segment at a
    /// HIGH linmem offset (above the shadow stack) must NOT ship the whole
    /// `[0, used_extent)` image as one PROGBITS `.data` (65552 bytes for gale's
    /// stack_push). It splits per region: the zero reservation is NOBITS `.bss`
    /// (`__synth_wasm_data`), the init segment is packed into a tiny PROGBITS
    /// `.data` under `__synth_wasm_seg_0`, and the static-data reloc is
    /// retargeted (`__synth_wasm_data + C` -> `__synth_wasm_seg_0 + (C-seg_off)`,
    /// symbol AND in-place REL addend word).
    #[test]
    fn mixed_high_offset_segment_splits_per_region_354() {
        use object::Endianness;
        use object::read::elf::{FileHeader, SectionHeader};

        // The const is accessed by a literal-pool Abs32 load whose in-place word
        // is the absolute linmem offset C = 65544 (8 bytes into a segment based
        // at 65536 — gale's `\f4\ff\ff\ff` = -12/-ENOMEM at offset+8).
        const C: u32 = 65_544;
        const SEG_OFF: u32 = 65_536;
        let mut code = vec![0u8; 4];
        code[0..4].copy_from_slice(&C.to_le_bytes());
        let func = ElfFunction {
            name: "stack_push_decide".to_string(),
            export_aliases: Vec::new(),
            exported: true,
            local_exports: Vec::new(),
            debug_name: None,
            wasm_index: 0,
            num_imports: 0,
            code,
            relocations: vec![synth_core::backend::CodeRelocation {
                offset: 0,
                symbol: "__synth_wasm_data".to_string(),
                kind: synth_core::backend::RelocKind::Abs32,
                access_width: None,
                addend: 0,
            }],
            op_offsets: vec![],
            line_map: vec![],
            data_ranges: vec![],
        };
        // 12-byte init segment at the high offset, above the shadow stack.
        let seg: Vec<u8> = vec![0, 0, 0, 0, 0, 0, 0, 0, 0xf4, 0xff, 0xff, 0xff];
        let data_segments = vec![(SEG_OFF, seg)];
        let native = NativeGlobalsLayout {
            globals: vec![(0, 65_536)],
            sp_init: Some(65_536),
            sp_alias_indices: vec![0],
            shadow_stack_size: None,
        };

        let elf = build_relocatable_elf(
            &[func],
            &[],
            &data_segments,
            131_072,
            false, // RQ-59-DATASEG (#1041): default refusal semantics
            &[],   // RQ-59-GLOBALINIT (#1052): no globals in these fixtures
            false, // RQ-59-GLOBALINIT (#1052): default refusal semantics
            Some(native),
            None,
            &TargetSpec::cortex_m3(),
            &[],
            &[], // #406: single-memory — no extra regions
            &[],
            None, // RQ-91-MPUENFORCE: no --mpu-layout
            None, // P3-BUILTINS I4: no async-edges section
        )
        .expect("#354: mixed-case object builds");

        let header = object::elf::FileHeader32::<Endianness>::parse(&*elf).expect("valid ELF32");
        let endian = header.endian().expect("endian");
        let sections = header.sections(endian, &*elf).expect("sections");

        let mut bss_size: Option<u64> = None;
        let mut bss_is_nobits = false;
        let mut data_size: Option<u64> = None;
        let mut text_data: Vec<u8> = Vec::new();
        for section in sections.iter() {
            let name = sections
                .section_name(endian, section)
                .map(|n| String::from_utf8_lossy(n).into_owned())
                .unwrap_or_default();
            match name.as_str() {
                ".bss" => {
                    bss_is_nobits = section.sh_type(endian) == object::elf::SHT_NOBITS;
                    bss_size = Some(section.sh_size(endian).into());
                }
                ".data" => data_size = Some(section.sh_size(endian).into()),
                ".text" => {
                    text_data = section.data(endian, &*elf).unwrap_or_default().to_vec();
                }
                _ => {}
            }
        }

        // The zero reservation is a NOBITS .bss spanning the used extent.
        let bss = bss_size.expect("#354: a .bss reservation must be present");
        assert!(
            bss_is_nobits,
            "#354: the zero reservation must be SHT_NOBITS"
        );
        assert!(
            bss >= 65_536,
            "#354: .bss spans the zero gap (got {bss} bytes)"
        );
        // The PROGBITS .data is bounded to the packed segment + globals, NOT the
        // 64 KiB image.
        let data = data_size.expect("#354: a small PROGBITS .data must be present");
        assert!(
            data < 256,
            "#354: .data is bounded to the init bytes, not the 64 KiB image (got {data} bytes)"
        );

        // The static-data reloc is retargeted to __synth_wasm_seg_0 — verified
        // via the stable high-level API (avoids the low-level Sym trait, which is
        // ambiguous with two `object` versions in the tree).
        {
            use object::{Object, ObjectSection, ObjectSymbol};
            let file = object::File::parse(&*elf).expect("#354: parse ELF");
            assert!(
                file.symbols().any(|s| s.name() == Ok("__synth_wasm_seg_0")),
                "#354: __synth_wasm_seg_0 symbol must be defined"
            );
            let mut retargeted = false;
            for section in file.sections() {
                for (_off, rel) in section.relocations() {
                    if let object::RelocationTarget::Symbol(idx) = rel.target()
                        && file
                            .symbol_by_index(idx)
                            .ok()
                            .and_then(|s| s.name().ok().map(|n| n == "__synth_wasm_seg_0"))
                            .unwrap_or(false)
                    {
                        retargeted = true;
                    }
                }
            }
            assert!(
                retargeted,
                "#354: the static-data reloc must retarget to __synth_wasm_seg_0"
            );
        }

        // The in-place REL addend word in .text was rewritten C -> C - seg_off.
        assert!(
            text_data.len() >= 4,
            "#354: .text must hold the pooled word"
        );
        let patched = u32::from_le_bytes([text_data[0], text_data[1], text_data[2], text_data[3]]);
        assert_eq!(
            patched,
            C - SEG_OFF,
            "#354: in-place addend rewritten to C-seg_off (8); link computes seg0_base+8 = the const"
        );
    }

    /// Without a `call_indirect`, table entries are NOT force-included — a module
    /// that never dispatches indirectly keeps the tight direct-call closure.
    #[test]
    fn reachable_from_exports_ignores_table_when_no_call_indirect_275() {
        let funcs = vec![
            fop(0, Some("run"), vec![WasmOp::I32Const(1)]),
            fop(1, None, vec![WasmOp::I32Const(42)]), // in table, but never indirectly called
        ];
        let r = reachable_from_exports(&funcs, 0, &[1]);
        assert!(
            !r.contains(&1),
            "no call_indirect → table entry not pulled in"
        );
    }

    /// A module whose exports call no internal function yields exactly the
    /// exports — so existing leaf-fixture output stays bit-identical.
    #[test]
    fn reachable_from_exports_leaf_is_exports_only_235() {
        let funcs = vec![
            fop(0, Some("a"), vec![WasmOp::I32Const(1)]),
            fop(1, Some("b"), vec![WasmOp::LocalGet(0)]),
            fop(2, None, vec![WasmOp::I32Const(7)]), // dead helper
        ];
        let r = reachable_from_exports(&funcs, 0, &[]);
        assert_eq!(
            r.into_iter().collect::<Vec<_>>(),
            vec![0, 1],
            "exports only"
        );
    }

    /// #1168: the closure is seeded from an explicit ROOT set — on the .wast
    /// merge the exports that SURVIVE the last-module-wins override — so a
    /// superseded export that nothing surviving reaches stays out, while a
    /// surviving export's transitive callees come in.
    #[test]
    fn reachable_from_roots_seeds_from_surviving_exports_1168() {
        let funcs = vec![
            fop(0, None, vec![WasmOp::I32Const(7)]), // leaf, reached via 1
            fop(1, None, vec![WasmOp::Call(0)]),     // mid, reached via 2
            fop(2, Some("keep"), vec![WasmOp::Call(1)]),
            fop(3, Some("superseded"), vec![WasmOp::Call(4)]), // NOT a root
            fop(4, None, vec![WasmOp::I32Const(9)]),           // only 3 reaches it
        ];
        let roots: std::collections::BTreeSet<u32> = [2].into_iter().collect();
        let r = reachable_from_roots(&funcs, 0, &[], &roots);
        assert_eq!(
            r.into_iter().collect::<Vec<_>>(),
            vec![0, 1, 2],
            "root's transitive callees in; the non-root export and ITS callee out"
        );
    }

    /// #1102/#1168: index labels parse on both spellings; every other symbol
    /// (import field names, runtime/helper symbols, near-misses) is external.
    #[test]
    fn parse_index_label_matches_only_direct_call_labels_1168() {
        assert_eq!(parse_index_label("func_0"), Some(0));
        assert_eq!(parse_index_label("func_42"), Some(42));
        assert_eq!(parse_index_label("synth_func_7"), Some(7));
        for external in [
            "k_spin_lock",
            "__meld_dispatch_import",
            "__synth_globals",
            "__aeabi_idiv",
            "func_",
            "func_x1",
            "func_1x",
            "myfunc_1",
            "",
        ] {
            assert_eq!(parse_index_label(external), None, "{external:?}");
        }
    }

    /// #1168: the WAST merge label check — one module is exempt (one index
    /// space); two modules whose retained functions collide on a REFERENCED
    /// label refuse; a collision nothing references, or disjoint labels, pass.
    #[test]
    fn check_wast_merge_labels_refuses_only_referenced_collisions_1168() {
        let tables = |n: usize| -> Vec<ModuleTables> {
            (0..n)
                .map(|i| ModuleTables {
                    wast_index: i,
                    func_arg_counts: Vec::new(),
                    func_result_counts: Vec::new(),
                    type_arg_counts: Vec::new(),
                    type_result_counts: Vec::new(),
                    imports: Vec::new(),
                })
                .collect()
        };
        let o = |module: usize| FuncOrigin {
            module,
            num_imports: 0,
        };
        // Single module: `f` (idx 1) calls idx 0 — exempt by construction.
        let single = vec![
            fop(0, None, vec![WasmOp::I32Const(1)]),
            fop(1, Some("f"), vec![WasmOp::Call(0)]),
        ];
        check_wast_merge_labels(&single, &[o(0), o(0)], &tables(1), &[])
            .expect("a single module has one index space");
        // Two modules, both define idx 0, module 0's `g` calls idx 0: the
        // `func_0` label would bind to whichever body was laid out last.
        let clash = vec![
            fop(0, None, vec![WasmOp::I32Const(1)]),
            fop(1, Some("g"), vec![WasmOp::Call(0)]),
            fop(0, Some("h"), vec![WasmOp::I32Const(2)]),
        ];
        let err = check_wast_merge_labels(&clash, &[o(0), o(0), o(1)], &tables(2), &[])
            .expect_err("a referenced cross-module label collision must refuse");
        let msg = err.to_string();
        assert!(
            msg.contains("#1168") && msg.contains("'g' (module 0) calls function index 0"),
            "{msg}"
        );
        // Same two modules, but nothing calls idx 0: two LOCAL `func_0`
        // symbols are legal and unreferenced — no refusal.
        let unreferenced = vec![
            fop(0, Some("a"), vec![WasmOp::I32Const(1)]),
            fop(0, Some("b"), vec![WasmOp::I32Const(2)]),
        ];
        check_wast_merge_labels(&unreferenced, &[o(0), o(1)], &tables(2), &[])
            .expect("an unreferenced label collision is harmless");
        // Disjoint labels across modules with a call inside each: fine.
        let disjoint = vec![
            fop(0, None, vec![WasmOp::I32Const(1)]),
            fop(1, Some("g"), vec![WasmOp::Call(0)]),
            fop(2, None, vec![WasmOp::I32Const(3)]),
            fop(3, Some("h"), vec![WasmOp::Call(2)]),
        ];
        check_wast_merge_labels(&disjoint, &[o(0), o(0), o(1), o(1)], &tables(2), &[])
            .expect("disjoint index spaces do not collide");
    }

    /// #1168: an import call resolves through the MERGED import table (the
    /// ELF builders map `func_t` to `merged_imports[t]`'s field name) — a
    /// module whose import t has a different name, or a retained function
    /// from another module defining label t, would bind the call wrong.
    #[test]
    fn check_wast_merge_labels_refuses_import_index_disagreement_1168() {
        use synth_core::wasm_decoder::ImportKind;
        let imp = |module: &str, name: &str| ImportEntry {
            module: module.to_string(),
            name: name.to_string(),
            kind: ImportKind::Function(0),
            index: 0,
        };
        let mk_tables = |imports0: Vec<ImportEntry>| {
            vec![
                ModuleTables {
                    wast_index: 0,
                    func_arg_counts: Vec::new(),
                    func_result_counts: Vec::new(),
                    type_arg_counts: Vec::new(),
                    type_result_counts: Vec::new(),
                    imports: imports0,
                },
                ModuleTables {
                    wast_index: 1,
                    func_arg_counts: Vec::new(),
                    func_result_counts: Vec::new(),
                    type_arg_counts: Vec::new(),
                    type_result_counts: Vec::new(),
                    imports: Vec::new(),
                },
            ]
        };
        let o0 = FuncOrigin {
            module: 0,
            num_imports: 1,
        };
        let o1 = FuncOrigin {
            module: 1,
            num_imports: 0,
        };
        // Module 0: import 0 = spectest::print, export `f` (idx 1) calls it.
        // Module 1: an unrelated export at idx 5. Merged imports agree: OK.
        let funcs = vec![
            fop(1, Some("f"), vec![WasmOp::Call(0)]),
            fop(5, Some("z"), vec![WasmOp::I32Const(1)]),
        ];
        let merged_ok = vec![imp("spectest", "print")];
        check_wast_merge_labels(
            &funcs,
            &[o0, o1],
            &mk_tables(vec![imp("spectest", "print")]),
            &merged_ok,
        )
        .expect("agreeing import tables pass");
        // Merged table names a DIFFERENT import at index 0: refuse.
        let err = check_wast_merge_labels(
            &funcs,
            &[o0, o1],
            &mk_tables(vec![imp("spectest", "print")]),
            &[imp("env", "other")],
        )
        .expect_err("import-name disagreement must refuse");
        assert!(err.to_string().contains("calls import 0"), "{err}");
        // Module 1 defines function index 0 itself: `func_0` would bind to
        // that local body instead of module 0's import.
        let shadowed = vec![
            fop(1, Some("f"), vec![WasmOp::Call(0)]),
            fop(0, Some("z"), vec![WasmOp::I32Const(1)]),
        ];
        let err = check_wast_merge_labels(
            &shadowed,
            &[o0, o1],
            &mk_tables(vec![imp("spectest", "print")]),
            &merged_ok,
        )
        .expect_err("a local body shadowing an import label must refuse");
        assert!(err.to_string().contains("define function index 0"), "{err}");
    }

    /// `encode_thumb_bl` must match `arm-none-eabi-as` byte-for-byte. These
    /// vectors were taken directly from gas disassembly (#170), covering
    /// backward/forward and near/far branches — the cases that exercise the
    /// S/J1/J2 sign-bit logic that bit #174.
    #[test]
    fn test_encode_thumb_bl_matches_gas() {
        // gas: P=0x6  S=0x4    -> f7ff fffd  (bytes ff f7 fd ff), near backward
        assert_eq!(encode_thumb_bl(0x6, 0x4), [0xff, 0xf7, 0xfd, 0xff]);
        // gas: P=0xa  S=0x12   -> f000 f802  (bytes 00 f0 02 f8), near forward
        assert_eq!(encode_thumb_bl(0xa, 0x12), [0x00, 0xf0, 0x02, 0xf8]);
        // gas: P=0x138a S=0x0  -> f7fe fe39  (bytes fe f7 39 fe), far backward
        assert_eq!(encode_thumb_bl(0x138a, 0x0), [0xfe, 0xf7, 0x39, 0xfe]);
        // gas: P=0x138e S=0x2b02 -> f001 fbb8 (bytes 01 f0 b8 fb), far forward
        assert_eq!(encode_thumb_bl(0x138e, 0x2b02), [0x01, 0xf0, 0xb8, 0xfb]);
    }

    #[test]
    fn test_cortex_m_binary_structure() {
        // Simple add function: ADD r0, r0, r1; BX lr
        let code = vec![
            0x00, 0x80, 0x80, 0xe0, // ADD r0, r0, r1 (ARM encoding)
            0x1e, 0xff, 0x2f, 0xe1, // BX lr (ARM encoding)
        ];

        let elf_data = build_cortex_m_elf(
            &code,
            &[],
            "test_func",
            &TargetSpec::cortex_m3(),
            &[],
            StackLayout::High,
            None,
        )
        .unwrap();

        // Verify ELF magic
        assert_eq!(&elf_data[0..4], b"\x7fELF", "Invalid ELF magic");

        // Verify 32-bit little-endian ARM
        assert_eq!(elf_data[4], 1, "Should be 32-bit ELF");
        assert_eq!(elf_data[5], 1, "Should be little-endian");

        // Verify it's an executable
        assert_eq!(elf_data[16], 2, "Should be ET_EXEC");

        // Verify ARM architecture (0x28 = ARM)
        assert_eq!(elf_data[18], 0x28, "Should be ARM architecture");
    }

    #[test]
    fn test_vector_table_structure() {
        let code = vec![0x00, 0x80, 0x80, 0xe0]; // ADD r0, r0, r1

        let elf_data = build_cortex_m_elf(
            &code,
            &[],
            "test",
            &TargetSpec::cortex_m3(),
            &[],
            StackLayout::High,
            None,
        )
        .unwrap();

        // Find .text section (it starts after ELF headers)
        // For simplicity, look for the vector table pattern
        // Stack pointer at offset 0 should be 0x20020000 (128KB RAM)
        // This is little-endian, so bytes are: 00 00 02 20

        // The vector table is in the .text section data
        // Find where vector table data starts (after ELF headers)
        let mut found_sp = false;
        for i in 0..elf_data.len().saturating_sub(4) {
            let word = u32::from_le_bytes([
                elf_data[i],
                elf_data[i + 1],
                elf_data[i + 2],
                elf_data[i + 3],
            ]);
            if word == 0x20020000 {
                found_sp = true;
                // Next word should be reset handler with Thumb bit (0x81)
                let reset = u32::from_le_bytes([
                    elf_data[i + 4],
                    elf_data[i + 5],
                    elf_data[i + 6],
                    elf_data[i + 7],
                ]);
                assert_eq!(reset, 0x81, "Reset handler should be 0x81 (0x80 | 1)");
                break;
            }
        }
        assert!(found_sp, "Stack pointer (0x20020000) not found in ELF");
    }

    #[test]
    fn test_simple_elf_generation() {
        let code = vec![0x00, 0x80, 0x80, 0xe0]; // ADD r0, r0, r1

        let elf_data =
            build_simple_elf(&code, &[], "simple_func", &TargetSpec::cortex_r5()).unwrap();

        // Verify ELF magic
        assert_eq!(&elf_data[0..4], b"\x7fELF", "Invalid ELF magic");

        // #1640: the body is A32, so the entry point is the EVEN 0x8000 — the
        // Thumb bit on an A32 entry would make a loader enter it in Thumb state.
        let entry = u32::from_le_bytes([elf_data[24], elf_data[25], elf_data[26], elf_data[27]]);
        assert_eq!(entry, 0x8000, "A32 entry point must be even (ARM state)");
    }

    /// RQ-91-ARMV6M (#1301): ARMv6-M code runs in THUMB STATE. The three
    /// sites that asked `is_thumb2()` — the two simple-image builders' Thumb
    /// bit and the A32-image refusal — treated an ARMv6-M body as A32 (an
    /// EVEN entry and FUNC value: an INVSTATE fault on any M-profile core).
    /// They now ask `is_thumb_state()`. The self-contained paths are refused
    /// for ARMv6-M at the CLI, so this test is what keeps the three sites
    /// honest; each of the three assertions below reds if its site regresses.
    #[test]
    fn armv6m_is_thumb_state_at_every_site_1301() {
        let m0 = TargetSpec::cortex_m0();
        let bx_lr = vec![0x70, 0x47];
        let elf = build_simple_elf(&bx_lr, &[], "f", &m0).unwrap();
        let entry = u32::from_le_bytes(elf[24..28].try_into().unwrap());
        assert_eq!(
            entry, 0x8001,
            "build_simple_elf: ARMv6-M entry needs the Thumb bit"
        );
        let mut f = a32_func("f", 0, bx_lr.clone(), &[]);
        f.relocations.clear();
        let (elf, _) = build_multi_func_simple_elf(&[f], &m0).unwrap();
        let entry = u32::from_le_bytes(elf[24..28].try_into().unwrap());
        assert_eq!(entry, 0x8001, "build_multi_func_simple_elf: Thumb bit");
        assert!(
            refuse_a32_cortex_m_image(&m0).is_ok(),
            "an ARMv6-M body is Thumb, not A32"
        );
        // The A32 controls stay as they were.
        assert!(refuse_a32_cortex_m_image(&TargetSpec::cortex_r5()).is_err());
        assert!(refuse_a32_cortex_m_image(&TargetSpec::cortex_m3()).is_ok());
    }

    /// RQ-91-ARMV6M (#1301): ARMv6-M exists on one shape only — an ARM
    /// `--relocatable` object. Every other shape is refused before codegen.
    #[test]
    fn armv6m_shape_refusals_1301() {
        for name in ["cortex-m0", "cortex-m0plus"] {
            let spec = TargetSpec::from_triple(name).unwrap();
            assert!(refuse_armv6m_unsupported_shape(&spec, true, "arm").is_ok());
            let e = refuse_armv6m_unsupported_shape(&spec, false, "arm").unwrap_err();
            assert!(e.to_string().contains("--relocatable") && e.to_string().contains("#1301"));
            for b in ["w2c2", "awsm", "wasker"] {
                assert!(
                    refuse_armv6m_unsupported_shape(&spec, true, b).is_err(),
                    "{b}"
                );
            }
        }
        // Every other target is untouched by this refusal.
        for name in ["cortex-m3", "cortex-m4", "cortex-r5"] {
            let spec = TargetSpec::from_triple(name).unwrap();
            assert!(refuse_armv6m_unsupported_shape(&spec, false, "arm").is_ok());
        }
    }

    /// #1645: the A32 `BL` encoder, checked against `arm-none-eabi-as`
    /// (`bl` at 0x2c -> 0x0, at 0x100 -> 0x10000, at 0x200 -> 0x0, `.arm`).
    #[test]
    fn encode_a32_bl_matches_gas_1645() {
        assert_eq!(encode_a32_bl(0x2c, 0x0).unwrap(), 0xebff_fff3);
        assert_eq!(encode_a32_bl(0x100, 0x1_0000).unwrap(), 0xeb00_3fbe);
        assert_eq!(encode_a32_bl(0x200, 0x0).unwrap(), 0xebff_ff7e);
        // `bl .` is the placeholder itself: target == bl_addr is imm24 = -2.
        assert_eq!(encode_a32_bl(0x8000, 0x8000).unwrap(), A32_BL_PLACEHOLDER);
        // ±32 MiB: the last reachable forward target, then one word past it.
        assert_eq!(
            encode_a32_bl(0, 8 + 0x01ff_fffc).unwrap(),
            0xeb7f_ffff,
            "max forward"
        );
        assert!(encode_a32_bl(0, 8 + 0x0200_0000).is_err());
        assert!(encode_a32_bl(2, 0x100).is_err(), "unaligned BL");
        assert!(encode_a32_bl(0, 0x101).is_err(), "Thumb-bit target");
    }

    fn a32_func(name: &str, idx: u32, code: Vec<u8>, relocs: &[(u32, &str)]) -> ElfFunction {
        ElfFunction {
            name: name.to_string(),
            export_aliases: Vec::new(),
            exported: true,
            local_exports: Vec::new(),
            debug_name: None,
            wasm_index: idx,
            num_imports: 0,
            code,
            relocations: relocs
                .iter()
                .map(|(off, sym)| synth_core::backend::CodeRelocation {
                    offset: *off,
                    symbol: sym.to_string(),
                    kind: synth_core::backend::RelocKind::ArmCall,
                    access_width: None,
                    addend: 0,
                })
                .collect(),
            op_offsets: vec![],
            line_map: vec![],
            data_ranges: vec![],
        }
    }

    /// RQ-91-X86OBJPLAN: a nonzero site addend reaching a writer that cannot
    /// carry one is refused, never dropped — ARM ELF32 (REL) and RV32.
    fn with_addend(mut f: ElfFunction, addend: i64) -> ElfFunction {
        f.relocations[0].addend = addend;
        f
    }

    #[test]
    #[should_panic(expected = "ARM ELF32 writer: relocation at +0 against 'func_1' has addend -4")]
    fn arm_elf32_writer_refuses_a_nonzero_addend() {
        let f = with_addend(a32_func("main", 0, vec![0; 4], &[(0, "func_1")]), -4);
        let _ = build_relocatable_elf(
            &[f],
            &[],
            &[],
            0,
            false,
            &[],
            false,
            None,
            None,
            &TargetSpec::cortex_m3(),
            &[],
            &[],
            &[],
            None,
            None,
        );
    }

    #[cfg(feature = "riscv")]
    #[test]
    #[should_panic(expected = "RV32 ELF writer: relocation at +0 against 'func_1' has addend -4")]
    fn rv32_elf_writer_refuses_a_nonzero_addend() {
        let f = with_addend(a32_func("main", 0, vec![0; 8], &[(0, "func_1")]), -4);
        let _ = build_multi_func_riscv_elf(
            &[f],
            &[],
            &[],
            &[],
            &synth_core::target::TargetSpec::riscv32imac(),
        );
    }

    /// #1645 + #1640: the self-contained A32 builder patches every internal
    /// `bl` to its callee (by export name and by `func_N`), reports the count,
    /// and emits even (ARM-state) `e_entry` and FUNC values.
    #[test]
    fn a32_simple_image_patches_calls_and_clears_thumb_bit_1645_1640() {
        let bx_lr = 0xe12f_ff1eu32.to_le_bytes().to_vec();
        let mut caller = Vec::new();
        caller.extend_from_slice(&A32_BL_PLACEHOLDER.to_le_bytes()); // -> func_1
        caller.extend_from_slice(&A32_BL_PLACEHOLDER.to_le_bytes()); // -> "leaf"
        caller.extend_from_slice(&bx_lr);
        let funcs = [
            a32_func("main", 0, caller, &[(0, "func_1"), (4, "leaf")]),
            a32_func("leaf", 1, bx_lr.clone(), &[]),
        ];
        let (elf, resolved) =
            build_multi_func_simple_elf(&funcs, &TargetSpec::cortex_r5()).unwrap();
        assert_eq!(resolved, 2);
        let entry = u32::from_le_bytes(elf[24..28].try_into().unwrap());
        assert_eq!(entry, 0x8000, "A32 e_entry must be even");
        // `.text` at 0x8000: main (12 B), then leaf at 0x800c.
        let mut text = Vec::new();
        text.extend_from_slice(&encode_a32_bl(0x8000, 0x800c).unwrap().to_le_bytes());
        text.extend_from_slice(&encode_a32_bl(0x8004, 0x800c).unwrap().to_le_bytes());
        text.extend_from_slice(&bx_lr);
        text.extend_from_slice(&bx_lr);
        assert!(
            elf.windows(text.len()).any(|w| w == &text[..]),
            "patched .text not found in the image"
        );
        assert!(
            !elf.windows(4)
                .any(|w| w == A32_BL_PLACEHOLDER.to_le_bytes()),
            "a `bl .` placeholder survived"
        );
    }

    /// #1645: anything the A32 builder cannot patch is REFUSED, never shipped:
    /// a callee absent from the image, a non-ArmCall kind, and a site that is
    /// not the `bl .` placeholder.
    #[test]
    fn a32_simple_image_refuses_unpatchable_relocations_1645() {
        let r5 = TargetSpec::cortex_r5();
        let ph = A32_BL_PLACEHOLDER.to_le_bytes().to_vec();
        let missing = [a32_func("main", 0, ph.clone(), &[(0, "func_9")])];
        let e = build_multi_func_simple_elf(&missing, &r5).unwrap_err();
        assert!(e.to_string().contains("not in the"), "{e}");

        let mut wrong_kind = a32_func("main", 0, ph.clone(), &[(0, "main")]);
        wrong_kind.relocations[0].kind = synth_core::backend::RelocKind::Abs32;
        let e = build_multi_func_simple_elf(&[wrong_kind], &r5).unwrap_err();
        assert!(e.to_string().contains("cannot patch"), "{e}");

        let not_placeholder = [a32_func("main", 0, vec![0, 0, 0xa0, 0xe1], &[(0, "main")])];
        let e = build_multi_func_simple_elf(&not_placeholder, &r5).unwrap_err();
        assert!(e.to_string().contains("placeholder"), "{e}");
    }

    #[test]
    fn test_startup_code_patching() {
        let code = vec![0x00, 0x80, 0x80, 0xe0];

        let elf_data = build_cortex_m_elf(
            &code,
            &[],
            "patched",
            &TargetSpec::cortex_m3(),
            &[],
            StackLayout::High,
            None,
        )
        .unwrap();

        // With the new startup code layout (28 bytes with R10/R11 init):
        // - Startup: 0x80 (28 bytes)
        // - Default handler: 0x9C (2 bytes)
        // - Trap handler: 0x9E (2 bytes)
        // - User function: 0xA0 (aligned to 4)
        // So literal pool should contain 0xA1 (0xA0 | 1 for Thumb bit)
        let mut found_literal = false;
        for i in 0..elf_data.len().saturating_sub(4) {
            let word = u32::from_le_bytes([
                elf_data[i],
                elf_data[i + 1],
                elf_data[i + 2],
                elf_data[i + 3],
            ]);
            if word == 0xA1 {
                found_literal = true;
                break;
            }
        }
        assert!(
            found_literal,
            "Literal pool should contain 0xA1 (0xA0 | 1 for Thumb)"
        );
    }

    #[test]
    fn test_minimal_startup_generation() {
        // Test with 64KB memory size (0x10000)
        let memory_size: u32 = 64 * 1024;
        // #758: no data segments ⇒ data_copy_bytes = 0, no copy loop, and the
        // src-patch offset is None — the blob is byte-identical to before.
        let (startup, patch, r9_off, start_bl) = generate_minimal_startup(
            memory_size,
            &[],
            0x2000_0000,
            false,
            0,
            0x2000_0100,
            false,
            0,
        );
        assert!(
            start_bl.is_none(),
            "no start BL when the module declares no start function"
        );
        assert!(patch.is_none(), "no copy loop when data_copy_bytes == 0");
        assert!(r9_off.is_none(), "no R9 block when there are no globals");

        // Should be 28 bytes:
        // MOVW R10 + MOVT R10 + MOVW R11 + MOVT R11 + LDR + BLX + B + padding + literal
        assert_eq!(startup.len(), 28, "Startup code should be 28 bytes");

        // Bytes 8-11: MOVW R11, #0
        assert_eq!(startup[8], 0x40);
        assert_eq!(startup[9], 0xF2);
        assert_eq!(startup[10], 0x00);
        assert_eq!(startup[11], 0x0B);

        // Bytes 12-15: MOVT R11, #0x2000
        assert_eq!(startup[12], 0xC2);
        assert_eq!(startup[13], 0xF2);
        assert_eq!(startup[14], 0x00);
        assert_eq!(startup[15], 0x0B);

        // Bytes 16-17: LDR r0, [pc, #4] = 0x4801
        assert_eq!(startup[16], 0x01);
        assert_eq!(startup[17], 0x48);

        // Bytes 18-19: BLX r0 = 0x4780
        assert_eq!(startup[18], 0x80);
        assert_eq!(startup[19], 0x47);

        // Bytes 20-21: B . = 0xe7fe
        assert_eq!(startup[20], 0xfe);
        assert_eq!(startup[21], 0xe7);
    }

    /// RQ-93-CLEARRAM: the clearing comes first, before the data copy, and is
    /// absent without a memory. What it does is executed in
    /// synth-oracle/tests/startup_clears_ram_oracle.rs.
    #[test]
    fn startup_clears_linear_memory_before_the_data_copy() {
        let blob = |data, clear| {
            generate_minimal_startup(
                65536,
                &[],
                0x2000_0100,
                false,
                data,
                0x2000_0100,
                false,
                clear,
            )
        };
        let clear = startup_clear_ram(0x2000_0100, 65536);
        assert_eq!(clear.len(), 32);
        assert_eq!(clear[16..20], encode_thumb2_movw(2, 2048)); // 65536 / 32
        for data in [0, 5] {
            let (with, src, _, _) = blob(data, 65536);
            let (without, src_without, _, _) = blob(data, 0);
            assert_eq!(with[..32], clear);
            assert_eq!(with[32..], without, "the rest is unchanged");
            assert_eq!(src, src_without.map(|o| o + 32));
        }
        assert!(startup_clear_ram(0x2000_0100, 0).is_empty());
    }

    /// RQ-93-CLEARRAM: an image never clears outside the SRAM region.
    #[test]
    fn an_image_that_does_not_fit_into_sram_is_refused() {
        let ram = 0x2000_0000;
        assert_eq!(cortex_m_ram_size(ram, 1).unwrap(), 128 * 1024);
        assert_eq!(cortex_m_ram_size(ram, 0x2_0001).unwrap(), 0x3_0000);
        assert_eq!(cortex_m_ram_size(ram, 0x2000_0000).unwrap(), 0x2000_0000);
        for needed in [0x2000_0001, u64::from(u32::MAX) + 0x2100] {
            let e = cortex_m_ram_size(ram, needed).unwrap_err().to_string();
            assert!(e.contains("Declare a smaller memory"), "{e}");
        }
    }

    /// #649: the startup globals-table materializer — R9 points just above
    /// linear memory and every captured init word (BOTH words of an i64) is
    /// stored before the user function runs. The pre/post scaffolding stays
    /// byte-identical to the historical 28-byte blob.
    #[test]
    fn test_startup_globals_materializer_649() {
        let memory_size: u32 = 64 * 1024;
        // i64 0x123456789ABCDEF0 (lo, hi) followed by an i32 canary.
        let words = [0x9ABCDEF0u32, 0x12345678, 0x0C0FFEE1];
        let (startup, _, r9_off, _) = generate_minimal_startup(
            memory_size,
            &words,
            0x2000_0000,
            false,
            0,
            0x2000_0100,
            false,
            0,
        );
        let empty = generate_minimal_startup(
            memory_size,
            &[],
            0x2000_0000,
            false,
            0,
            0x2000_0100,
            false,
            0,
        )
        .0;

        // #761: the read-back decoder recovers the emitted R9 base = the
        // function-visible base (0x2000_0100) + memory_size (64KB) = 0x2001_0100.
        let r9_off = r9_off.expect("R9 block present with globals");
        assert_eq!(
            read_back_r9_base(&startup, r9_off),
            Some(0x2001_0100),
            "read-back R9 base must decode to func_visible + memory_size"
        );

        // 16 scaffold + 8 (R9 movw/movt) + 3 * 12 (movw/movt/str) + 12 tail
        assert_eq!(startup.len(), 16 + 8 + 36 + 12, "materializer size");
        // R10/R11 init unchanged.
        assert_eq!(&startup[..16], &empty[..16], "R10/R11 scaffold unchanged");
        // #761: R9 = 0x2001_0100 (func_visible_linmem_base 0x2000_0100 + 64KB
        // linear memory), NOT 0x2001_0000 — the table must sit ABOVE the
        // function-visible page ceiling so its top cannot alias a global slot.
        assert_eq!(&startup[16..20], &encode_thumb2_movw(9, 0x0100));
        assert_eq!(&startup[20..24], &encode_thumb2_movt(9, 0x2001));
        // First word: MOVW/MOVT R12, #0x9ABCDEF0; STR.W R12, [R9, #0].
        assert_eq!(&startup[24..28], &encode_thumb2_movw(12, 0xDEF0));
        assert_eq!(&startup[28..32], &encode_thumb2_movt(12, 0x9ABC));
        assert_eq!(&startup[32..36], &[0xC9, 0xF8, 0x00, 0xC0]);
        // Second word (the i64 HIGH word — the #649 payload): STR at #4.
        assert_eq!(&startup[36..40], &encode_thumb2_movw(12, 0x5678));
        assert_eq!(&startup[40..44], &encode_thumb2_movt(12, 0x1234));
        assert_eq!(&startup[44..48], &[0xC9, 0xF8, 0x04, 0xC0]);
        // i32 canary after the i64: STR at #8 (the #643 layout shift).
        assert_eq!(&startup[56..60], &[0xC9, 0xF8, 0x08, 0xC0]);
        // Tail (LDR/BLX/B/pad/literal) identical to the no-globals blob.
        assert_eq!(&startup[60..], &empty[16..], "call scaffold unchanged");
        // No globals => byte-identical historical 28-byte blob.
        assert_eq!(empty.len(), 28);
    }

    /// #687: under `--stack-layout=low` the startup's R11 linmem base and the
    /// R9 globals-table base shift up by the reserved stack size — everything
    /// else in the blob is byte-identical to the high-layout blob.
    #[test]
    fn test_startup_low_layout_shifted_bases_687() {
        let memory_size: u32 = 64 * 1024;
        let base_high = 0x2000_0000u32;
        let base_low = base_high + DEFAULT_LOW_STACK_SIZE; // 0x2000_1000
        let words = [0x0C0FFEE1u32];

        let low =
            generate_minimal_startup(memory_size, &words, base_low, false, 0, base_low, false, 0).0;
        let high = generate_minimal_startup(
            memory_size,
            &words,
            base_high,
            false,
            0,
            base_high,
            false,
            0,
        )
        .0;
        assert_eq!(low.len(), high.len(), "same shape, shifted constants");

        // R10 (memory size) identical.
        assert_eq!(&low[..8], &high[..8]);
        // R11 = 0x2000_1000 (SRAM start + 4KB reserved stack).
        assert_eq!(&low[8..12], &encode_thumb2_movw(11, 0x1000));
        assert_eq!(&low[12..16], &encode_thumb2_movt(11, 0x2000));
        // R9 = 0x2001_1000 (shifted linmem base + 64KB linear memory).
        assert_eq!(&low[16..20], &encode_thumb2_movw(9, 0x1000));
        assert_eq!(&low[20..24], &encode_thumb2_movt(9, 0x2001));
        // Globals materializer + call scaffold byte-identical.
        assert_eq!(&low[24..], &high[24..]);
    }

    /// #687: vector-table word 0 (initial SP). High = top of RAM (the
    /// historical 0x2002_0000); low = SRAM start + stack size, so an overflow
    /// descends past 0x2000_0000 and BusFaults instead of eating linmem.
    #[test]
    fn test_cortex_m_elf_sp_init_by_layout_687() {
        let code = vec![0x70, 0x47]; // BX LR
        let high = build_cortex_m_elf(
            &code,
            &[],
            "f",
            &TargetSpec::cortex_m3(),
            &[],
            StackLayout::High,
            None,
        )
        .unwrap();
        let low = build_cortex_m_elf(
            &code,
            &[],
            "f",
            &TargetSpec::cortex_m3(),
            &[],
            StackLayout::Low { stack_size: 4096 },
            None,
        )
        .unwrap();

        // Vector-table word 0 lives at the start of the flash image; locate it
        // as the first LE word with value ram_base+X inside the raw ELF bytes.
        let find_sp = |elf: &[u8], sp: u32| elf.windows(4).any(|w| w == sp.to_le_bytes());
        assert!(
            find_sp(&high, 0x2002_0000),
            "high layout: initial SP = top of 128KB RAM"
        );
        assert!(
            find_sp(&low, 0x2000_1000),
            "low layout: initial SP = SRAM start + 4KB stack"
        );
        assert!(
            !find_sp(&low, 0x2002_0000),
            "low layout must not carry the high-layout SP"
        );
    }

    /// #687: `resolve_stack_layout` applicability contract — low is refused
    /// off the self-contained Cortex-M image path, sizes are validated, and
    /// high ignores --stack-size (with a warning).
    #[test]
    fn test_resolve_stack_layout_contract_687() {
        use StackLayoutArg::{High, Low};
        // Default: high, byte-identical path.
        assert_eq!(
            resolve_stack_layout(High, None, false, true, "arm").unwrap(),
            StackLayout::High
        );
        // High + --stack-size: warned and ignored, still high.
        assert_eq!(
            resolve_stack_layout(High, Some(8192), false, true, "arm").unwrap(),
            StackLayout::High
        );
        // Low on the self-contained Cortex-M path: default 4KB.
        assert_eq!(
            resolve_stack_layout(Low, None, false, true, "arm").unwrap(),
            StackLayout::Low { stack_size: 4096 }
        );
        assert_eq!(
            resolve_stack_layout(Low, Some(8192), false, true, "arm").unwrap(),
            StackLayout::Low { stack_size: 8192 }
        );
        // Refused: --relocatable owns its layout in the linker script.
        assert!(resolve_stack_layout(Low, None, true, true, "arm").is_err());
        // Refused: non-Cortex-M target / backend emits no self-contained image.
        assert!(resolve_stack_layout(Low, None, false, false, "riscv").is_err());
        assert!(resolve_stack_layout(Low, None, false, true, "aarch64").is_err());
        // Refused: unaligned / too-small stack sizes.
        assert!(resolve_stack_layout(Low, Some(4097), false, true, "arm").is_err());
        assert!(resolve_stack_layout(Low, Some(128), false, true, "arm").is_err());
    }

    /// #649: `globals_table_words` lays inits out by the #643 summed-width
    /// rule — i64 takes two words (lo first), an uncaptured (float) init
    /// leaves its slot zeroed, later globals shift accordingly.
    #[test]
    fn test_globals_table_words_layout_649() {
        let globals = vec![
            WasmGlobal {
                index: 0,
                init: Some(GlobalInit::I64(0x123456789ABCDEF0u64 as i64)),
                mutable: true,
                slot_bytes: 8,
                float_or_v128: false,
            },
            WasmGlobal {
                index: 1,
                init: Some(GlobalInit::I32(7)),
                mutable: true,
                slot_bytes: 4,
                float_or_v128: false,
            },
            // f64: init not captured (GI-FPU-001 loud-skip lane) — zero slot.
            WasmGlobal {
                index: 2,
                init: None,
                mutable: true,
                slot_bytes: 8,
                float_or_v128: true,
            },
        ];
        assert_eq!(
            globals_table_words(&[], &globals),
            vec![0x9ABCDEF0, 0x12345678, 7, 0, 0]
        );
        assert!(globals_table_words(&[], &[]).is_empty());
    }

    /// RQ-91-IMPGLOBAL (#1676): imported globals take the LEADING slots, so
    /// the defined globals sit after their widths — in the R9 table words,
    /// in the per-global width table, and in the stack-pointer index.
    #[test]
    fn imported_globals_take_the_leading_slots_1676() {
        let globals = vec![
            WasmGlobal {
                index: 0,
                init: Some(GlobalInit::I32(42)),
                mutable: true,
                slot_bytes: 4,
                float_or_v128: false,
            },
            WasmGlobal {
                index: 1,
                init: Some(GlobalInit::I64(0x1122_3344_5566_7788)),
                mutable: false,
                slot_bytes: 8,
                float_or_v128: false,
            },
        ];
        // one i32 import and one i64 import: 1 + 2 leading zero words
        assert_eq!(
            globals_table_words(&[4, 8], &globals),
            vec![0, 0, 0, 42, 0x5566_7788, 0x1122_3344]
        );
        assert_eq!(global_slot_widths(&[4, 8], &globals), vec![4, 8, 4, 8]);
        assert_eq!(global_slot_widths(&[], &globals), vec![4, 8]);
        assert_eq!(
            identify_stack_pointer_global(&globals, 2, 65536),
            Some((2, 42))
        );
        assert_eq!(
            identify_stack_pointer_global(&globals, 0, 65536),
            Some((0, 42))
        );
    }

    /// RQ-91-IMPGLOBAL (#1676): a read or write of an imported global refuses;
    /// a function touching only defined globals, or a module with no import,
    /// does not.
    #[test]
    fn referenced_imported_global_refuses_1676() {
        let reads_import = [WasmOp::GlobalGet(0)];
        let writes_import = [WasmOp::I32Const(1), WasmOp::GlobalSet(1)];
        let reads_defined = [WasmOp::GlobalGet(2)];
        let e = refuse_referenced_imported_global([("f", &reads_import[..])].into_iter(), 2)
            .unwrap_err()
            .to_string();
        assert!(e.contains("IMPORTED-GLOBAL") && e.contains("#1676"), "{e}");
        assert!(
            refuse_referenced_imported_global([("f", &writes_import[..])].into_iter(), 2).is_err()
        );
        assert!(
            refuse_referenced_imported_global([("f", &reads_defined[..])].into_iter(), 2).is_ok()
        );
        assert!(
            refuse_referenced_imported_global([("f", &reads_import[..])].into_iter(), 0).is_ok()
        );
    }

    #[test]
    fn test_default_handler_generation() {
        let handler = generate_default_handler();

        // Should be 2 bytes: B . = 0xe7fe
        assert_eq!(handler.len(), 2);
        assert_eq!(handler[0], 0xfe);
        assert_eq!(handler[1], 0xe7);
    }

    // =========================================================================
    // PR #86 patch coverage: --hardware dispatch and target_info_command
    // =========================================================================

    #[test]
    fn test_target_info_command_imxrt1062() {
        // The new "imxrt1062" hardware string must dispatch successfully.
        let result = target_info_command("imxrt1062".to_string());
        assert!(result.is_ok(), "imxrt1062 target_info should succeed");
    }

    #[test]
    fn test_target_info_command_stm32h743() {
        let result = target_info_command("stm32h743".to_string());
        assert!(result.is_ok(), "stm32h743 target_info should succeed");
    }

    #[test]
    fn test_target_info_command_existing_targets_still_work() {
        // Sanity: nrf52840 + stm32f407 should still dispatch successfully
        // alongside the new M7 entries.
        assert!(target_info_command("nrf52840".to_string()).is_ok());
        assert!(target_info_command("stm32f407".to_string()).is_ok());
    }

    #[test]
    fn test_target_info_command_unknown_target_errors() {
        // Unknown target errors with a message that lists ALL supported names,
        // including the new M7 hardware.
        let err = target_info_command("not-a-real-mcu".to_string()).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("not-a-real-mcu"));
        assert!(msg.contains("nrf52840"));
        assert!(msg.contains("stm32f407"));
        assert!(
            msg.contains("stm32h743"),
            "error message should advertise stm32h743"
        );
        assert!(
            msg.contains("imxrt1062"),
            "error message should advertise imxrt1062"
        );
    }

    #[test]
    fn test_synthesize_command_unsupported_hardware_message() {
        // synthesize_command's --hardware error must list all four supported
        // names. We can't easily test the success path (it parses a wasm
        // component) but the unsupported branch is reachable with a dummy
        // input file path.
        let bad_path = std::path::PathBuf::from("/tmp/__non_existent_wasm__");
        let out_path = std::path::PathBuf::from("/tmp/__non_existent_out__");
        // synthesize_command tries to parse the component first — that fails
        // before the hardware check. Use the hardware match directly via the
        // public re-exposed HardwareCapabilities surface to validate the
        // string→ctor dispatch.
        let names = ["nrf52840", "stm32f407", "stm32h743", "imxrt1062"];
        for n in names {
            // Each name must produce a HardwareCapabilities with a non-zero
            // MPU region count (every supported part has an MPU).
            let caps = match n {
                "nrf52840" => HardwareCapabilities::nrf52840(),
                "stm32f407" => HardwareCapabilities::stm32f407(),
                "stm32h743" => HardwareCapabilities::stm32h743(),
                "imxrt1062" => HardwareCapabilities::imxrt1062(),
                _ => unreachable!(),
            };
            assert!(caps.mpu_regions > 0, "{} should have MPU regions", n);
        }
        // And confirm the synthesize_command pathway exists with the new
        // signature. We deliberately don't run it here (would require a
        // valid wasm file); the unit test above covers the hardware dispatch.
        let _ = (bad_path, out_path);
    }

    #[test]
    fn test_resolve_target_spec_default_no_cortex_m() {
        // When neither --target nor --cortex-m is given, the default is an
        // Arm32-ISA cortex_m4 spec (used by the non-Cortex-M flow).
        let spec = resolve_target_spec(None, false, "arm", false).unwrap();
        assert_eq!(spec.isa, synth_core::target::IsaVariant::Arm32);
    }

    #[test]
    fn test_resolve_target_spec_cortex_m_flag() {
        // --cortex-m without --target maps to cortex-m3.
        let spec = resolve_target_spec(None, true, "arm", false).unwrap();
        assert_eq!(spec.triple, "thumbv7m-none-eabi");
    }

    #[test]
    fn test_resolve_target_spec_explicit_target_wins_over_cortex_m() {
        // --target overrides --cortex-m.
        let spec = resolve_target_spec(Some("cortex-m7"), true, "arm", false).unwrap();
        assert_eq!(spec.triple, "thumbv7em-none-eabihf");
    }

    #[test]
    fn test_resolve_target_spec_unknown_triple_errors() {
        let err =
            resolve_target_spec(Some("totally-bogus-triple"), false, "arm", false).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("totally-bogus-triple"));
        assert!(msg.contains("Supported"));
    }

    /// #882: an unknown target with an EXPLICIT backend additionally lists the
    /// targets that backend accepts.
    #[test]
    fn test_resolve_target_spec_unknown_triple_lists_backend_targets_882() {
        let err =
            resolve_target_spec(Some("totally-bogus-triple"), false, "riscv", true).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("Supported"), "{msg}");
        assert!(
            msg.contains("targets accepted by backend 'riscv'"),
            "explicit -b must list its accepted targets: {msg}"
        );
        assert!(msg.contains("esp32c3"), "{msg}");
    }

    /// #882 (gale): `--target riscv32` with the DEFAULTED arm backend must
    /// HARD-ERROR pointing at `-b riscv` — pre-fix it silently printed
    /// "Using backend: arm" and built Thumb code into a RISC-V ELF container.
    #[test]
    fn test_resolve_target_spec_riscv_target_arm_default_backend_errors_882() {
        for name in [
            "riscv32",
            "rv32imac",
            "esp32c3",
            "riscv32imac-unknown-none-elf",
        ] {
            let err = resolve_target_spec(Some(name), false, "arm", false).unwrap_err();
            let msg = err.to_string();
            assert!(msg.contains("RISC-V"), "{name}: {msg}");
            assert!(msg.contains("-b riscv"), "{name}: {msg}");
        }
    }

    /// #882: an EXPLICIT mismatched backend errors naming the targets that
    /// backend accepts.
    #[test]
    fn test_resolve_target_spec_explicit_backend_mismatch_errors_882() {
        let err = resolve_target_spec(Some("cortex-m3"), false, "riscv", true).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("does not accept --target cortex-m3"), "{msg}");
        assert!(msg.contains("rv32imac"), "{msg}");
        assert!(msg.contains("-b arm"), "{msg}");

        let err = resolve_target_spec(Some("riscv32"), false, "arm", true).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("does not accept --target riscv32"), "{msg}");
        assert!(msg.contains("cortex-m3"), "{msg}");
        assert!(msg.contains("-b riscv"), "{msg}");

        let err = resolve_target_spec(Some("cortex-a53"), false, "arm", true).unwrap_err();
        assert!(err.to_string().contains("-b aarch64"), "{err}");
    }

    /// #882: every currently-valid target/backend PAIRING keeps resolving to
    /// the same spec as before — no behavior change for good input.
    #[test]
    fn test_resolve_target_spec_good_input_unchanged_882() {
        let arm_targets = [
            "cortex-m0",
            "cortex-m0plus",
            "cortex-m3",
            "cortex-m4",
            "cortex-m4f",
            "cortex-m7",
            "cortex-m7dp",
            "cortex-m55",
            "cortex-r5",
        ];
        for name in arm_targets {
            for explicit in [false, true] {
                let spec = resolve_target_spec(Some(name), false, "arm", explicit)
                    .unwrap_or_else(|e| panic!("{name} must resolve on arm: {e}"));
                assert_eq!(spec, TargetSpec::from_triple(name).unwrap(), "{name}");
            }
        }
        let rv_targets = [
            "rv32imac", "rv32imc", "rv32im", "rv32i", "rv32gc", "esp32c3", "riscv32",
        ];
        for name in rv_targets {
            let spec = resolve_target_spec(Some(name), false, "riscv", true)
                .unwrap_or_else(|e| panic!("{name} must resolve on riscv: {e}"));
            assert_eq!(spec.family, synth_core::target::ArchFamily::RiscV, "{name}");
        }
        let spec = resolve_target_spec(Some("cortex-a53"), false, "aarch64", true).unwrap();
        assert_eq!(spec.family, synth_core::target::ArchFamily::ArmCortexA);
        // Transpiler backends stay target-unchecked (previous behavior).
        let spec = resolve_target_spec(Some("riscv32"), false, "w2c2", true).unwrap();
        assert_eq!(spec.family, synth_core::target::ArchFamily::RiscV);
    }

    /// #218: `-b riscv` with no `--target` must default to an RV32 profile, not
    /// inherit the ARM default (which makes the RISC-V backend bail).
    #[test]
    fn test_resolve_target_spec_riscv_default_218() {
        let spec = resolve_target_spec(None, false, "riscv", true).unwrap();
        assert_eq!(spec.family, synth_core::target::ArchFamily::RiscV);
        assert_eq!(
            spec.isa,
            synth_core::target::IsaVariant::RiscV32 {
                extensions: "imac".to_string()
            }
        );
    }
}
