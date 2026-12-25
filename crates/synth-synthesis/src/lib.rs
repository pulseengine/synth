//! Synth Synthesis - Code synthesis engine

pub mod abi_contract;
pub mod const_remat;
pub mod contracts;
pub mod control_flow;
pub mod frame_check;
pub mod graph_alloc;
pub mod home_alias;
pub mod instruction_selector;
pub mod liveness;
pub mod optimizer_bridge;
pub mod parallel_move;
pub mod pattern_matcher;
pub mod peephole;
pub mod reg_contract;
pub mod rules;
pub mod sel_dsl;
pub mod wasm_decoder;

pub use control_flow::{
    BlockType, BranchableInstruction, ControlBlock, ControlFlowManager, Label, PendingBranch,
    resolve_branches,
};
pub use instruction_selector::{
    ArmInstruction, BoundsCheckConfig, InstructionSelector, JOIN_STATE_MOVED, RegisterState,
    SelectionStats, function_i64_locals, infer_i64_locals, read_before_write_locals,
    validate_instructions, validate_instructions_with_helium,
};
pub use optimizer_bridge::{
    OptimizationConfig, OptimizationStats, OptimizerBridge, StackTopDecline, estimate_arm_byte_size,
};
pub use pattern_matcher::{
    ApplyStats, Bindings, MatchResult, MatchValue, PatternMatcher, RuleApplicator,
};
pub use peephole::{OptimizationStats as PeepholeStats, PeepholeOptimizer};
pub use rules::{
    ArmOp, Condition, Cost, MemAddr, MveSize, Operand2, Pattern, QReg, Reg, Replacement,
    RuleDatabase, ShiftType, SynthesisRule, VfpReg, WasmOp,
};
pub use wasm_decoder::{
    DecodedModule, FunctionOps, GlobalInit, WasmGlobal, WasmMemory, decode_wasm_functions,
    decode_wasm_module,
};

// Stub for PoC
pub struct SynthesisEngine;
