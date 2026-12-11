//! Synth Backend - Code generation and binary emission
//!
//! Generic scaffolding (ELF builder, linker scripts, memory layout) is always
//! available. ARM-specific modules are behind the `arm-cortex-m` feature.

// === Always available (generic embedded scaffolding) ===
pub mod elf_builder;
pub mod linker_script;
pub mod memory_layout;
pub mod mpu;
pub mod mpu_allocator;
pub mod w2c2_wrapper;

pub use elf_builder::{
    ArmRelocationType, EF_ARM_ABI_FLOAT_HARD, EF_ARM_ABI_FLOAT_SOFT, EF_ARM_EABI_VER5, ElfBuilder,
    ElfClass, ElfData, ElfMachine, ElfType, MappingKind, ProgramFlags, ProgramHeader, ProgramType,
    Relocation, Section, SectionFlags, SectionType as ElfSectionType, Symbol, SymbolBinding,
    SymbolType, aeabi, arm_attributes_section, code_blob_mapping,
};
pub use linker_script::{LinkerScriptGenerator, MemoryRegion};
pub use memory_layout::{MemoryLayout, MemoryLayoutAnalyzer, MemorySection, SectionType};
pub use mpu::{MPUAttributes, MPUPermissions, MPURegion, MPUSize};
pub use mpu_allocator::{MPUAllocationRequest, MPUAllocator};
pub use w2c2_wrapper::{TranspileOptions, TranspileResult, W2C2Backend, W2C2Transpiler};

// === ARM Cortex-M specific (behind feature gate) ===
#[cfg(feature = "arm-cortex-m")]
pub mod arm_backend;
#[cfg(feature = "arm-cortex-m")]
pub mod arm_encoder;
/// RQ-91-ARMV6M (#1301): the ARMv6-M instruction check over encoded bytes.
pub mod armv6m;
/// RQ-91-M0I32 (#1301): the ARMv6-M lowering of the i32 core.
pub mod armv6m_lower;
/// RQ-91-M0FLAGS (#1301): NZCV liveness over encoded Thumb bytes.
pub mod nzcv;

#[cfg(feature = "arm-cortex-m")]
pub mod arm_startup;
#[cfg(feature = "arm-cortex-m")]
pub mod cortex_m;
#[cfg(feature = "arm-cortex-m")]
pub mod reset_handler;
pub mod stack_depth;
#[cfg(feature = "arm-cortex-m")]
pub mod vector_table;
pub mod wcet;
pub mod wcet_compose;
pub(crate) mod wcet_loops;
mod wcet_recursion;

#[cfg(feature = "arm-cortex-m")]
pub use arm_backend::ArmBackend;
#[cfg(feature = "arm-cortex-m")]
pub use arm_encoder::ArmEncoder;
#[cfg(feature = "arm-cortex-m")]
pub use arm_startup::ARMStartupGenerator;
#[cfg(feature = "arm-cortex-m")]
pub use reset_handler::ResetHandlerGenerator;
#[cfg(feature = "arm-cortex-m")]
pub use vector_table::{VectorEntry, VectorTable};
