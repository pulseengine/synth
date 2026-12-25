<div align="center">

# Synth

<sup>WebAssembly-to-native AOT compiler (ARM Cortex-M/R &middot; RISC-V &middot; AArch64) with mechanized correctness proofs</sup>

&nbsp;

[![CI](https://github.com/pulseengine/synth/actions/workflows/ci.yml/badge.svg)](https://github.com/pulseengine/synth/actions/workflows/ci.yml)
[![Rust-test line coverage](https://codecov.io/gh/pulseengine/synth/graph/badge.svg)](https://codecov.io/gh/pulseengine/synth)
![Rust](https://img.shields.io/badge/Rust-CE422B?style=flat-square&logo=rust&logoColor=white&labelColor=1a1b27)
![WebAssembly](https://img.shields.io/badge/WebAssembly-654FF0?style=flat-square&logo=webassembly&logoColor=white&labelColor=1a1b27)
![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue?style=flat-square&labelColor=1a1b27)

[![Rocq Qed](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fraw.githubusercontent.com%2Fpulseengine%2Fsynth%2Fmain%2Fartifacts%2Fstatus.json&query=%24.rocq_qed&label=Rocq%20Qed&color=blueviolet&style=flat-square&labelColor=1a1b27)](coq/STATUS.md)
[![Rocq Admitted](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fraw.githubusercontent.com%2Fpulseengine%2Fsynth%2Fmain%2Fartifacts%2Fstatus.json&query=%24.rocq_admitted&label=Admitted&color=orange&style=flat-square&labelColor=1a1b27)](coq/STATUS.md)
[![Verified selector rules](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fraw.githubusercontent.com%2Fpulseengine%2Fsynth%2Fmain%2Fartifacts%2Fstatus.json&query=%24.sel_dsl_rules&label=verified%20selector%20rules&color=blue&style=flat-square&labelColor=1a1b27)](artifacts/status.json)

<sub>Badge numbers are machine-derived into [`artifacts/status.json`](artifacts/status.json) and CI-staleness-gated — never hand-typed.</sub>

<sub>The coverage badge is <b>Rust-test line coverage only</b> — it cannot see the execution differentials, which run the compiler as a separate uninstrumented process from other CI jobs. It understates the testing that exists and is not a completeness measure; the differential population is counted separately in <a href="scripts/repro/ORACLE_WIRING.md">executed checks</a> (#910).</sub>

&nbsp;

<h6>
  <a href="https://github.com/pulseengine/meld">Meld</a>
  &middot;
  <a href="https://github.com/pulseengine/loom">Loom</a>
  &middot;
  <a href="https://github.com/pulseengine/synth">Synth</a>
  &middot;
  <a href="https://github.com/pulseengine/kiln">Kiln</a>
  &middot;
  <a href="https://github.com/pulseengine/sigil">Sigil</a>
</h6>

</div>

&nbsp;

Synth is an ahead-of-time compiler from WebAssembly to ARM Cortex-M machine code, with additional backends for ARM Cortex-R5 (A32, `--target cortex-r5`), RISC-V RV32IMAC (qemu_riscv32 / ESP32-C3), and AArch64 (host-native, `-b aarch64`). It produces bare-metal ELF binaries targeting embedded microcontrollers. The compiler handles i32, i64 (via register pairs), scalar f32/f64 via VFP on FPU targets (f32 complete v0.41, f64 complete v0.43 — #369 closed; the falcon `--relocatable cortex-m7dp` VFP-exhaustion tail closed in v0.53 via register-file spilling, #881; the remaining float residuals are `f32.{ceil,floor,trunc,nearest}`, which loud-decline on every ARM target pending a real `VRINT.F32` lowering (v0.54 — the legacy pseudo-op was unsound via a saturating `VCVT`), and `i64.trunc_sat_f32_*` declining on single-precision FPUs, which needs the f64 promote), control flow, and memory operations; any construct without a lowering declines loudly rather than miscompiling (the #369/#554 gate class). Mechanized correctness proofs in [Rocq](https://rocq-prover.org/) cover the i32 and i64 instruction selection with result-correspondence (T1) proofs; float/SIMD selection has existence-only (T2) proofs.

**This is pre-release software.** Generated code is validated by unit tests, Renode/QEMU emulation, execution differentials against wasmtime, and — for specific fixtures — cycle- and correctness-gated runs on real Cortex-M silicon (NUCLEO-G474RE, STM32F100, via the gale test loop). Broad hardware validation is still missing. Use at your own risk.

Part of [PulseEngine](https://github.com/pulseengine) -- a WebAssembly toolchain for safety-critical embedded systems:

| Project | Role |
|---------|------|
| [**Synth**](https://github.com/pulseengine/synth) | WASM-to-ARM AOT compiler with Rocq proofs |
| [**Loom**](https://github.com/pulseengine/loom) | WASM optimizer with Z3 verification |
| [**Meld**](https://github.com/pulseengine/meld) | WASM Component Model static fuser |
| [**Kiln**](https://github.com/pulseengine/kiln) | WASM runtime for safety-critical systems |
| [**Sigil**](https://github.com/pulseengine/sigil) | Supply chain attestation and signing |

## Customer narrative

Synth's pitch is that **functional safety is a certification problem, not a
processor problem**: the right unit of evidence is verifiable code
generation from a small, well-defined source language (WASM) to a small,
well-defined target ISA (Thumb-2 / RV32), not a verified silicon core.
Synth contributes the codegen half of that workflow: a compiler whose
lowering steps come with mechanized proofs and, for the Thumb-2 and RV32
backends, an explicit
[Spectre / speculative-execution policy](docs/spectre-policy.md) per
lowering rule. The A32 and AArch64 backends have not been analysed yet; the
policy says why AArch64 is the one where it matters.

## Installation

### From source (Cargo)

Requires Rust 1.88+ (edition 2024).

```bash
git clone https://github.com/pulseengine/synth.git
cd synth
cargo build --release -p synth-cli
```

The binary is at `target/release/synth`. Add it to your PATH or invoke directly.

### With Bazel

Bazel 8.x builds Rust, Rocq proofs, and Renode emulation tests hermetically via Nix.

```bash
bazel build //crates:synth
```

## Quick Start

```bash
# Compile a WAT file to a Cortex-M ELF binary
synth compile examples/wat/simple_add.wat --cortex-m -o firmware.elf

# Disassemble the result
synth disasm firmware.elf
```

Translation validation (`synth verify`, `--verify`) is feature-gated in the CLI. Since v0.27.0 the default verification engine is [ordeal](https://github.com/pulseengine/ordeal), a pure-Rust QF_BV solver — `synth-verify` itself no longer needs a C++ toolchain. Building with `--features verify` costs **no Z3 and no C++ toolchain** — it enables
`synth-verify` with its default (ordeal) engine only. The Z3 differential oracle is a
separate opt-in (`--features verify,synth-verify/z3-solver` plus `SYNTH_SOLVER_DIFF=1`)
and links the *system* libz3 rather than bundling it (#553):

```bash
cargo build --release -p synth-cli --features verify
synth verify examples/wat/simple_add.wat firmware.elf
```

## Features

| Category | Status | Notes |
|----------|--------|-------|
| i32 arithmetic, bitwise, comparison, shift/rotate | **Tested** | Full Rocq T1 proofs, Renode execution tests |
| i64 (register pairs): arithmetic, shifts, rotates, div/rem, compare | **Tested** | full pair lowering — right shifts fixed v0.28.0 (#599), rot/div/rem v0.30.1 (#610), A32 completeness v0.30.2 (#615); differential vs wasmtime |
| Scalar f32/f64 via VFP on FPU targets | **Implemented** | f32 (v0.41) + f64 (v0.43, #369 closed) incl. AAPCS-VFP marshalling; execution differentials vs wasmtime; non-FPU targets loud-reject; residuals, each a LOUD decline: `f32.{min,max}` and `f32.{ceil,floor,trunc,nearest}` on every ARM target (no WASM-correct lowering yet; the f64 twins do lower — measured on cortex-m4f and cortex-m7dp, #1285), and `i64.trunc_sat_f32_*` on single-precision FPUs (needs the f64 promote). This row said "Complete f32" until v0.68. The falcon `--relocatable cortex-m7dp` D-register-pressure + RA tail closed in v0.53 (#881); `trunc_sat` shipped v0.49 (#782) |
| WASM SIMD via ARM Helium MVE | Experimental | Cortex-M55 only; encoding untested on hardware |
| Control flow (block, loop, if/else, br, br_table) | **Tested** | Renode execution tests, complex test suite |
| Function calls (direct, indirect) | Implemented | `call_indirect` traps per WASM §4.4.8 (OOB index, type mismatch, null slot); self-contained `--cortex-m` dispatch via a PC-relative flash funcref table since v0.47 (#275), execution-differential-gated vs wasmtime |
| Memory (load/store, sub-word, size/grow) | Implemented | memory.grow returns -1 on embedded (fixed memory) |
| Globals, select | Implemented | R9-based globals; unit tests only |
| ELF output with vector table | Implemented | Thumb bit set on symbols; not linked on real hardware |
| Linker scripts (STM32, nRF52840, generic) | Implemented | Generated, not tested with real boards |
| Cross-compilation (`--link` flag) | Implemented — `--relocatable` output only | Requires `arm-none-eabi-gcc` (or `arm-none-eabi-ld`) in PATH; the link itself is not CI-tested. `--link` on an already-linked self-contained image (`--cortex-m`, or `--all-exports` without `--relocatable`) is REFUSED with a diagnostic, and that refusal IS tested; before v0.68 it was accepted and failed every time with a raw linker error (#1294) |
| Rocq mechanized proofs | CI-derived (badges above) | i32 + i64 T1 correctness proofs; the selector-DSL rule theorems are stated directly about the GENERATED model (VCR-ISA-001 #667 — `rule_X := Gen.rule_X`, single source `VcrSelRulesGenerated.v`); all four i32 div/rem trap guards discharged against the branch-taking executor (#73); counts re-derived into `artifacts/status.json` on every commit |
| SMT translation validation | ordeal (pure-Rust QF_BV) default | v0.27.0 (#553); Z3 demoted to feature-gated differential oracle — 141/141 agreement |
| WebAssembly spec test suite | Compile census gated in CI (`Spec Suite` workflow → `scripts/spec_compile_census.py`, #1095) | All 257 top-level .wast files compiled per backend, declines counted separately from errors: full-module compile 16 ARM / 10 RV32 / 25 AArch64, at-least-one-export 43 / 39 / 42, panics 0 / 0 / 0; ARM with an FPU (#1609 — the ARM leg above is `--cortex-m` = cortex-m3, which declines every f32/f64 function): full-module compile 19 cortex-m4f / 27 cortex-m7dp, at-least-one-export 47 / 50, panics 0 / 0 — every count exact-pinned, an empty/missing suite is RED; measured on the single-module path (a one-module .wast compiles to exactly the bytes its module compiles to alone, byte-identity gated in the same workflow, #1225) with the multi-module merge refusing what it cannot represent; compilation only — not executed on emulator |

### What doesn't work yet

- **Narrow hardware coverage** — silicon validation is fixture-scoped (gale's NUCLEO-G474RE / STM32F100 cycle and correctness gates); there is no broad board matrix
- **Multi-memory is phase 1** — N memories lower to N distinct native base regions on ARM `--relocatable` (v0.43, #749); fused-component paths beyond that still need single-memory mode
- **No WASI on embedded** — kiln-builtins crate doesn't exist yet
- **No component model execution** — components compile but can't run without kiln-builtins; `cabi_realloc` binds natively (synthesized in-module arena allocator) on self-contained dissolves since v0.47 (#418 closed)
- **Spill-on-exhaustion is opt-in** — Belady spilling is default-on (v0.24.0, VCR-RA-001), but replacing the register-exhaustion decline with allocation-time spilling (`SYNTH_SPILL_ON_EXHAUST`, #580) is held for silicon numbers
- **No tail call optimization** — return_call compiles but doesn't optimize the call frame
- **SIMD/Helium is untested** — MVE instruction encoding implemented but never run on M55 silicon or emulator

## Usage

### Compile WASM/WAT to ARM ELF

```bash
# Compile a WAT file to an A32 (ARM-state) ELF image for Cortex-R5
synth compile examples/wat/simple_add.wat --target cortex-r5 -o add.elf

# Compile with a built-in demo (add, mul, calc, calc-ext)
synth compile --demo add --target cortex-r5 -o demo.elf

# Compile a complete Cortex-M binary (vector table, startup code)
synth compile examples/wat/simple_add.wat --cortex-m -o firmware.elf

# Compile all exported functions
synth compile input.wat --target cortex-r5 --all-exports -o multi.elf

# Compile and formally verify the translation
synth compile input.wat --target cortex-r5 --verify -o verified.elf
```

With no `--target` (and no `--cortex-m`), ARM code is A32 and a self-contained
image is refused (#1640): the image builder for that profile is a Cortex-M one,
whose Thumb startup cannot enter A32 code. Pick a Cortex-M target for a
bootable Thumb-2 image, `--target cortex-r5` for an A32 image, or
`--relocatable` to link the A32 object yourself.

### Disassemble

```bash
synth disasm add.elf
```

### Translation validation

```bash
# Standalone verification: check that an ELF faithfully preserves WASM semantics
synth verify input.wat output.elf
```

### List backends

```bash
synth backends
```

## Compilation Pipeline

```mermaid
graph LR
    A["WAT / WASM"] --> B["Parse &<br/>Decode"]
    B --> C["Instruction<br/>Selection"]
    C --> D["Peephole<br/>Optimizer"]
    D --> E["ARM<br/>Encoder"]
    E --> F["ELF<br/>Builder"]
    F --> G["ARM ELF<br/>Binary"]

    style A fill:#654FF0,color:#fff
    style G fill:#CE422B,color:#fff
```

**Pipeline stages:**

1. **Parse** -- decode WASM binary or WAT text via `wasmparser`/`wat` crates
2. **Instruction selection** -- pattern-match WASM ops to ARM instruction sequences (i32, i64, f32, f64, SIMD)
3. **Peephole optimization** -- redundant-op elimination, NOP removal, instruction fusion, constant propagation (0-25% code reduction)
4. **ARM encoding** -- emit 32-bit ARM / Thumb-2 machine code
5. **ELF builder** -- produce ELF32 with `.text`, `.isr_vector`, `.data`, `.bss`, symbol table; optional vector table and reset handler for Cortex-M

## Formal Verification

### Verification status

Per the [PulseEngine Verification Guide](https://pulseengine.eu/guides/VERIFICATION-GUIDE.md), projects target multi-track verification. Current status:

| Track | Status | Coverage |
|-------|--------|----------|
| **Rocq** | Partial | i32 + i64 T1 result-correspondence; float/SIMD T2; selector-DSL rule theorems stated directly about the GENERATED model (VCR-ISA-001 #667); all four i32 div/rem trap guards discharged (#73). Counts: `artifacts/status.json` (CI-re-derived; badges above) |
| **Kani** | Starting | Bounded model checking harnesses for the ARM encoder (count: `artifacts/status.json`) |
| **Verus** | Starting — **not run** | Spec functions in `synth-synthesis/src/contracts.rs` (count: `artifacts/status.json`) — a count of spec DECLARATIONS, not a verification result. The `//crates:verify_contracts` target is run by no CI job, and cannot currently run: the pinned `rules_verus` toolchain fails to load its verifier (`librustc_driver` hash mismatch on darwin-arm64, rules_verus#18; linux-x86_64, rules_verus#25). Measured #1281. |
| **Lean** | Not started | — |

See `artifacts/verification-gaps.yaml` for the detailed gap analysis (VG-001 through VG-008).

### Rocq proof suite

Mechanized proofs in Rocq 9 show that `compile_wasm_to_arm` preserves WASM semantics for each operation. The proof suite lives in `coq/Synth/` and covers ARM instruction semantics, WASM stack-machine semantics, and per-operation correctness theorems.

```
Qed/Admitted counts: artifacts/status.json — machine-derived and CI-gated
(claims.yaml + scripts/claim_check.py); surfaced by the badges at the top.
  T1 result-correspondence (ARM output = WASM result): all i32 ops and all
     i64 ops — i64 T1 parity since v0.11.0, 0 i64 admits (coq/STATUS.md)
  T2 existence-only: f32/f64 and remaining categories
  T3 admitted: 2 ArmRefinement.v
     (0 division admits — all four i32 div/rem trap guards discharged against
     exec_program_br, #73 closed at i32; #166 discharged the 2 Compilation.v
     example admits via vm_compute; #933 closed the former CorrectnessSimple.v
     i32_const_correct modeling-gap T3 by normalizing I32Const at the WASM
     model boundary — the MOVW+MOVT reconstruction Qed now discharge it; the
     2 ArmRefinement.v admits are opaque-sail_exec_instr-
     axiom placeholders superseded by SailArmBridge.v)
  incl. the selector-DSL rule theorems (Synth/VcrSelRules.v — every manifest
     rule has a 1:1 Qed correctness theorem, count-same CI-gated against
     coq/vcr_sel_rules.manifest) — stated directly about the GENERATED model
     (VCR-ISA-001 #667: rule_X := Gen.rule_X, single source
     Synth/VcrSelRulesGenerated.v emitted from the shipped sel_dsl::RULES, so
     a selector-table change breaks the matching Qed), the VCR-SEL-001
     pilot lemmas (Synth/VcrSelPilot.v, #386), and the Sail/ASL bridge
     lemmas (ARM/SailArmBridge.v, VCR-ISA-001)
```

i32 and i64 operations have full T1 (result-correspondence) proofs; i64 parity landed in v0.11.0. The four i32 div/rem trap-guard proofs are discharged against the branch-taking executor `exec_program_br` (#73). The f32, f64, and SIMD instruction selection has T2 existence proofs but not T1 result-correspondence.

Build the proofs:

```bash
# Hermetic build via Bazel + Nix
bazel test //coq:verify_proofs

# Or locally with Rocq 9
cd coq && make proofs
```

See [coq/STATUS.md](coq/STATUS.md) for the per-file coverage matrix.

### SMT translation validation (ordeal, with Z3 as differential oracle)

The `synth-verify` crate encodes WASM and ARM semantics as QF_BV formulas and checks per-rule equivalence. Since v0.27.0 (#553/#595) the default engine is [ordeal](https://github.com/pulseengine/ordeal), a pure-Rust QF_BV solver (139/139 validator tests, ~2 s; no C++ toolchain required); Z3 is demoted to a feature-gated (`z3-solver`) differential oracle — 141/141 cases, zero disagreements with ordeal. The `--verify` CLI flag invokes validation after compilation; `synth verify` provides standalone validation.

## Roadmap — North Star

**Replace synth's patch-accreting code generator with foundationally-verified,
allocator-robust infrastructure — correctness from construction, not an
ever-growing pile of locally-correct patches.** In one sentence: moving from
*"we patched every bug we found"* to *"the structure makes the bug
unrepresentable."*

That is the means. The end it buys: **match native code generation, and beat it
where a verified compiler can do something an unverified one cannot.**

Measured on the optimizing path (`artifacts/parity-benchmark.md`, regenerable),
which needs `--optimize` and is not trusted yet: code is **1.64×–3.48× larger**
than native C/Rust at `-Os`. Supplied with a *proven
premise* as a certificate, the same kernels reach **0.54×** on the clamp shape —
below `gcc -Os`, within two bytes of the LLVM floor — and **1.00×** on software
bounds, where the guarded build equals the *unguarded* one and the guard tax is
gone entirely.

LLVM cannot do the second. It cannot elide a check it cannot prove redundant,
and it has no way to accept a proof from outside. That asymmetry is the
programme: verification is not a tax paid for safety, it is the mechanism that
lets this compiler go somewhere an unverified one cannot follow.

**Cycles are not measured.** Every `cycles` cell in the benchmark reads
`OPEN — gale silicon (DWT)`. The size story is real; the speed story is
unproven, and this line stays until that changes.

### Where the North Star actually lives

[**Epic #242**](https://github.com/pulseengine/synth/issues/242) is the source of
truth — tracks, per-item status, done-criteria and the open gaps.
This section is a **pointer, on purpose**: it used to restate the roadmap, and
restating it is exactly how three of its status claims drifted out of date while
the machine-derived badges above stayed correct.

| looking for | read |
|---|---|
| the roadmap and each item's status | [epic #242](https://github.com/pulseengine/synth/issues/242) · [`artifacts/verified-codegen-roadmap.yaml`](artifacts/verified-codegen-roadmap.yaml) |
| the numbers behind the claims above | [`artifacts/parity-benchmark.md`](artifacts/parity-benchmark.md) |
| proof coverage, per file and tier | [`coq/STATUS.md`](coq/STATUS.md) |
| the exact op surface and every decline | [`docs/status/FEATURE_MATRIX.md`](docs/status/FEATURE_MATRIX.md) |
| what shipped in which release | [`CHANGELOG.md`](CHANGELOG.md) |
| release scope as a live query | `artifacts/release-v*.yaml` (rivet `release:` + `status:`) |

## Crate Map

| Crate | Purpose |
|-------|---------|
| `synth-cli` | CLI entry point (`synth compile`, `synth verify`, `synth disasm`) |
| `synth-core` | Shared types, error handling, `Backend` trait, WASM decoder |
| `synth-frontend` | WASM Component Model parser and validator |
| `synth-backend` | ARM Thumb-2 (Cortex-M) + A32 (Cortex-R5) encoder, ELF builder, vector table, linker scripts, MPU |
| `synth-backend-riscv` | RISC-V RV32IMAC backend (selector, encoder, relocatable ELF) — qemu_riscv32 / ESP32-C3 |
| `synth-backend-aarch64` | AArch64 (A64) host-native backend, `-b aarch64` — i32/i64 integer core, the **complete scalar f32/f64 surface** (v0.54), bounds-checked linear memory, globals, `call_indirect` with all three §4.4.8 trap guards, direct calls, and full control flow. **`--relocatable` links into a normal arm64-Linux static library** (v0.64, RQ-64-ARM64LINUX): the SysV `ET_REL` is linked by `ld.lld -m aarch64linux` against a C harness and EXECUTED against wasmtime in CI — natively on an arm64-Linux runner, under qemu-user, and under unicorn; the embedder contract (set `x28` = linear-memory base once; no startup emitted) is in [`docs/embedder-abi-relocatable-aarch64.md`](docs/embedder-abi-relocatable-aarch64.md). See the [feature matrix](docs/status/FEATURE_MATRIX.md) for the exact op surface and the mechanically-enumerated declines |
| `synth-backend-x86_64` | x86-64 (SysV AMD64) host-native backend, `-b x86_64` — **lanes X1-X5** (VCR-X86-001, #1741): i32/i64 integer code in leaf functions (`local.get`/`set`/`tee` on parameters and zero-initialised locals, `const`, add/sub/mul/and/or/xor, shifts and rotates, compares and `eqz`, extensions and `wrap`, `div`/`rem` with wasm's traps as guarded `ud2`, `clz`/`ctz`/`popcnt` from baseline instructions, `select`, `drop`, `return`, and structured control flow — `block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table` of at most 16 targets, `unreachable` as `ud2`, every branch `rel32`) into a SysV ELF64 `ET_REL` with `.note.GNU-stack`; every function has an `rbp` frame, parameters are homed to it, and an operand stack deeper than six temporaries spills to it. Everything else — calls, memory, globals, floats, block parameters and multi-value blocks, a frame above one page — is refused loudly by name. Encodings are byte-checked against `llvm-mc` and decoded by iced-x86 inside the baseline ISA level; execution is checked against kiln under unicorn pinned to the baseline CPU model. Support level L3; at most L2 is reachable (no sound cycle model, no vendor x86 semantics in Rocq) |
| `synth-backend-awsm` | aWsm backend integration (WASM-to-native via aWsm) |
| `synth-backend-wasker` | Wasker backend integration (WASM-to-Rust transpiler) |
| `synth-synthesis` | WASM-to-ARM instruction selection, peephole optimizer, pattern matcher |
| `synth-cfg` | Control flow graph construction and analysis |
| `synth-opt` | IR-level optimization passes (CSE, constant folding, DCE) |
| `synth-verify` | SMT translation validation — ordeal (pure-Rust QF_BV) default, Z3 feature-gated differential oracle |
| `synth-analysis` | SSA, control flow analysis, call graph — **library only**: not linked into the `synth` binary and not published (#1277) |
| `synth-abi` | WebAssembly Component Model ABI (lift/lower) — **library only**: not linked into the `synth` binary and not published (#1277) |
| `synth-memory` | Portable memory abstraction (Zephyr, Linux, bare-metal) — **library only**: not linked into the `synth` binary and not published (#1277) |
| `synth-qemu` | QEMU integration for testing |
| `synth-test` | WAST-to-Robot Framework test generator for Renode |
| `synth-wit` | WIT (WebAssembly Interface Types) parser — **library only**: not linked into the `synth` binary and not published (#1277) |

## Testing

```bash
# Run all Rust tests
cargo test --workspace

# Lint
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --check

# Bazel: Rocq proofs + Renode ARM Cortex-M4 emulation tests
bazel test //coq:verify_proofs
bazel test //tests/...
```

## Documentation

- [Architecture](ARCHITECTURE.md) -- compilation pipeline, components, binary emission
- [Synth & Loom](docs/architecture/SYNTH_LOOM_RELATIONSHIP.md) -- two-tier architecture
- [Feature Matrix](docs/status/FEATURE_MATRIX.md) -- what works, what doesn't (generated; numbers from `artifacts/status.json`)
- [Status (machine-derived)](artifacts/status.json) -- CI-re-derived counts: proofs, verified rules, backend coverage
- [Requirements](docs/requirements/REQUIREMENTS.md) -- functional and non-functional requirements
- [Research](docs/research/) -- literature review, formal methods, Sail/ARM analysis
- [Roadmap](artifacts/verified-codegen-roadmap.yaml) -- the VCR-* program (single source of truth for roadmap status; see also the [North Star section](#roadmap--north-star) and [Changelog](CHANGELOG.md))
- [Contributing](CONTRIBUTING.md) -- how to contribute

## License

Apache-2.0 -- see [LICENSE](LICENSE).

---

<div align="center">

<sub>Part of <a href="https://github.com/pulseengine">PulseEngine</a> &mdash; a WebAssembly Component Model engine for safety-critical systems</sub>

</div>
