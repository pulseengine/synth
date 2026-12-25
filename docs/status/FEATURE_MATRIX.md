# Feature Matrix — Current State

> **GENERATED — do not hand-edit.** Rendered from
> `scripts/templates/feature_matrix.md.tmpl` with machine-derived counts by
> `python3 scripts/claim_check.py claims.yaml --emit-status`.
> The `claim-check` CI job regenerates it and fails if this committed copy is
> stale. All numbers come from [`artifacts/status.json`](../../artifacts/status.json),
> which is re-derived from source on every run — never hand-edited.

**Workspace version:** 0.92.2

---

## Legend

| Symbol | Meaning |
|--------|---------|
| Y | Working — implemented and oracle/CI-gated |
| P | Partial — implemented with named, tracked gaps |
| D | Declined loudly — compile fails with a machine reason, never silent wrong code |
| R | Research/experimental |

The project-wide honesty rule: an unsupported construct must **loud-decline**
(the #369/#554/#615 class of silent drops is gated against in CI), so "D" is a
soundness feature, not an absence.

---

## Backends

| Backend | Crate | Targets | Coverage |
|---------|-------|---------|----------|
| ARM Thumb-2 (primary) | `synth-backend` | `cortex-m3`, `cortex-m4`, `cortex-m4f`, `cortex-m7`, `cortex-m7dp` (+ `cortex-m55` experimental MVE) | i32 + i64 (register pairs) complete; scalar f32/f64 via VFP on FPU targets; control flow (block/loop/if/br/br_table); memory incl. sub-word; direct calls; `call_indirect` in both relocatable and self-contained `--cortex-m` images (v0.47, #275) |
| ARM A32 | `synth-backend` | `cortex-r5` | i32 + i64 integer family (233-variant no-wildcard tripwire, #615); self-contained `call_indirect` declines loudly (no flash-table builder) |
| RISC-V RV32 (I/IM/IMC/IMAC profiles) | `synth-backend-riscv` | `rv32imac` (default; = `riscv32`), `rv32imc` (= `esp32c3`), `rv32im`, `rv32i`, `rv32gc` | **the `--target` profile is ENFORCED** (v0.91, RQ-91-RV32ISA, #1744): every emitted instruction lies inside the declared extension set, checked on the emitted stream; `rv32i` has no M, so it REFUSES, loudly and per function, any function lowering to `mul`/`div`/`rem` (`i32.mul`, `i32.div_*`/`rem_*`, `i64.mul`, `i64.popcnt`); no profile emits an A (atomic) or C (compressed) instruction, and every wasm atomic is declined on every profile; `e_flags` carry RVC iff the profile has C (clear for `rv32i`/`rv32im`); a profile changes refusal and `e_flags` only, never the emitted code; i32 + i64 integer ops, except that `i32.clz`/`i32.ctz`/`i32.popcnt` decline loudly (the `i64.clz`/`i64.ctz`/`i64.popcnt` forms lower), control flow, direct calls (a call inside a block/if/loop with values pending beneath its arguments keeps them across the call by frame save/reload — v0.92, #1724), memory loads/stores at any memarg offset (an offset past the signed load/store immediate is materialized into the address under `none`/`software`/`mask` — v0.92, #1254; both execution-checked against kiln with memory compared byte for byte, `crates/synth-oracle/tests/rv32_reach_oracle.rs`); **`call_indirect` is REFUSED on RV32** (the function declines loudly, `unsupported wasm op … CallIndirect`; there is no RV32 funcref-table dispatch); a function that READS an i64 parameter declines loudly (an unread i64 parameter is accepted); relocatable ELF; import/external calls emit `R_RISCV_CALL_PLT` relocations (`.rela.text`, undefined import symbols — #871) with exact-arity marshalling from the module signature tables; **WASM globals** (v0.63, RQ-63-RVGLOBAL) — `global.get`/`global.set` for i32/i64: every defined global gets a dense width-summed slot in a synth-EMITTED `.data` region (`__synth_globals`, carrying its decoded constant initializer) reached via a `lui`+`addi` pair with `R_RISCV_HI20`/`R_RISCV_LO12_I` relocations the host linker resolves — the aarch64 design ported, so NO globals base register and no embedder precondition beside `s11` (the standard C-runtime `.data` copy seeds it; `synth riscv-runtime`'s startup does); execution-verified by a full-boot unicorn differential vs wasmtime (`scripts/repro/rv32_globals_1163_boot_differential.py`, red-first); an IMPORTED global, a defined integer global with a NON-CONSTANT initializer, and a component declaring globals in more than one nested core module decline loudly by name; >8-arg / i64-arg / multi-value calls decline loudly; floats decline loudly |
| AArch64 (A64, host-native) | `synth-backend-aarch64` | `cortex-a53` (host-linkable ET_REL, `-b aarch64`) | 187 of 198 probed WASM op shapes lower (the op-level surface is DERIVED by running the real selector — `artifacts/aarch64-op-surface.json`, not a hand list): i32 + i64 integer core incl. `div_s/div_u/rem_s/rem_u` (with the ÷0 + INT_MIN/−1 WASM trap guards), `popcnt`, `select` (branchless `CSEL`/`FCSEL`, all four value types), `drop`/`nop`, `i32.wrap_i64`, `i64.extend_i32_{s,u}`, and the five `extend8/16/32_s` sign extensions (#851 v0.53); scalar f32/f64 incl. domain-guarded trapping float→int truncations, IEEE 754-2019 min/max, copysign, and f64↔i64 reinterpret (#538 milestone 4, #851); full control flow — `block`/`loop`/`if`/`else`/`br`/`br_if`/`return` (#538 cf + #851), plus **`br_table`** as a compare-and-branch chain (`cbz` / `cmp`+`b.eq` per arm, then the default `b`; the index is compared in the W view, so an out-of-range index — including the "negative" i32s that denote huge unsigned values — reaches the DEFAULT exactly as WASM requires, and one table may MIX a backward loop header with forward block ends) and **VALUE-CARRYING `block`/`loop`/`if`** (a reserved reconciliation register per frame that every incoming edge deposits into — `br`/`br_if` at the branch, the then-arm at `else`, the fall-through at `end` — so the frame's result is in ONE register on every path; i32/i64 through `mov x`, f32/f64 through `fmov d`. A `br` to a LOOP label carries the loop's PARAMETERS, not its results, so a `loop (result T)` back-edge reconciles nothing) (VCR-A64-CF-001, #851 — execution-verified against wasmtime over the index lattice and both join edges); non-param locals — zero-init stack slots with copy-semantics get/set/tee (#856); linear-memory `i32`/`i64` load/store incl. all sub-word sign/zero forms, **BOUNDS-CHECKED by default** — an out-of-bounds access traps (`brk`) exactly where wasmtime traps, and `--safety-bounds` selects the strategy (`software` = the enforcing default, `none` = explicit opt-out; `mask`/`mpu` hard-error rather than silently degrading), and `--embedder-protects` hands the trap to the embedder (no per-access check; the embedder's host page protection over the window above `x28` stated in `docs/embedder-abi-relocatable-aarch64.md` is the enforcement; the safety manifest, `--sbom` and `--emit-provenance` record `embedder-protects`, never `none`; RQ-92-EMBEDPROT, #1811) (#851, #865 — execution-verified against the OOB table); fixed-memory `memory.size`/`memory.grow` (declared-min page count; `grow(0)` ≡ size, `grow(n>0)` → −1 — growth failure is spec-permitted and keeps the static bounds limit sound); direct calls (AAPCS64 + `R_AARCH64_CALL26`, #851) — and since v0.63 **values sitting BELOW a call's arguments on the value stack survive the call**: every value-stack entry is a caller-saved temp (`x9..x15`/`v16..v23`), so a `call`/`call_indirect` with anything beneath its args used to loud-decline (`value stack holds N entries but needs exactly M` — the modal per-function decline behind 77 of the 197 aarch64 declines in RQ-62-REACH's census, i.e. every `(binop a (call ..))`, `(call g a (call f ..))`, `(store addr (call ..))` a real compiler emits); the entries below the args are now spilled to a stack-aligned SP area around the `bl`/`blr` and reloaded into the SAME registers before the result move, both register files (RQ-63-A64STACK — execution-verified under unicorn against wasmtime with a callee that overwrites every temp and canaried non-contract registers, `aarch64_call_valstack_rq63_differential.py`; the exact-args shape is byte-identical to before); **WASM globals** — `global.get`/`global.set` for i32/i64, i.e. every defined global gets an 8-byte slot in a synth-EMITTED `.data` region (`__synth_globals`) carrying its decoded constant initializer (#851 lane L3); **`call_indirect`** — a synth-EMITTED `.text`-resident funcref table (`__synth_func_table`, one `[u32 structural-class-id][b func_N]` record per slot across all tables, null slots `[0][brk #0]`) with all THREE WASM §4.4.8 trap guards emitted inline: out-of-range index (UNSIGNED bounds compare), null slot, and signature mismatch — compared on STRUCTURAL type class, so duplicate-but-identical types stay interchangeable (#851 lane L3, execution-verified against wasmtime incl. every trap); param HOMING (incoming argument registers are stored to stack slots at the prologue, so a param survives a call) — for non-leaf functions that READ a param, and since #971 for ANY function that WRITES one, so `local.set`/`local.tee` on a parameter lowers in leaf functions too. **PRECONDITIONS — exactly ONE, and it is not new:** memory-using functions expect `x28` = linear-memory base on entry, and synth emits NO startup or prologue that establishes it (no linker script); the embedder/harness must set it. **The default memory's active data segments ship** (v0.92, #851): the object carries them as records inside a synth-emitted `__synth_init_memory(base)` entry (base in x0, no relocation) that the embedder calls once on zero-filled memory before any export, applying the segments in declaration order (later wins); the emitted records are read back at compile time (VCR-VER-003), a segment past that memory's initial size is REFUSED, and execution is checked against kiln over every load width at every segment boundary (`aarch64_data_segments_kiln_oracle.rs`). (v0.53 to v0.91 refused every data-carrying module; before v0.53 the segments were silently dropped.) The globals region and the funcref table are explicitly **NOT** preconditions: synth EMITS both into the object with their contents, and code reaches them via an `adrp` + `add :lo12:` pair that the linker resolves — there is no globals base register and no table base register, so no second ambient input and nothing that can collide with the linear-memory base (the #275/#717 class). **HOST LIBRARY, arm64-Linux (v0.64, RQ-64-ARM64LINUX):** the `--relocatable` object links with a stock host linker (`ld.lld -m aarch64linux`) into a normal static arm64-Linux program and the linked code EXECUTES with results matching wasmtime — proven per commit by `scripts/repro/arm64_linux_host_link_rq64_differential.py`, which generates a freestanding C harness (the import defined in C, `x28` set once in `_start`, `-ffixed-x28`), links it with the object, checks the image (ET_EXEC/EM_AARCH64/SYSV, zero undefined symbols, zero relocation sections left) and runs it NATIVELY on an arm64-Linux runner, under qemu-user, and under unicorn, with the wrong-ISA / wrong-emulation / missing-import links pinned as linker REFUSALS and a mutated image pinned as a reported mismatch; the embedder contract is `docs/embedder-abi-relocatable-aarch64.md` (set `x28` before the first export and leave it; no startup is emitted; the bounds limit is a baked immediate, so the region must be at least the declared size; traps are `brk #0` = SIGTRAP on Linux, deliberately not exercised by this oracle). **Two synth aarch64 objects link into one program unaided** (v0.65, RQ-65-FUNCN, #1180): every name synth invents — the `func_N` call labels, `__synth_globals`, `__synth_func_table` — is `STB_LOCAL` (Mach-O: non-`N_EXT`), decided ONCE in the shared `ObjectPlan` (`PlannedSymbol::binding`) and ordered locals-first by the same `synth_core::backend::locals_first` the ARM builder has used since #656, so ELF and Mach-O cannot disagree on it; the oracle co-links the fixture with a second module (`colink_second_rq65.wat`) that defines all three names itself, with no objcopy step, and EXECUTES the pair (every case of both objects vs wasmtime, in one combined harness) under unicorn, natively on arm64-Linux, and natively on arm64-macOS via Apple `ld`, with the collision proven to RETURN when `func_N` is re-globalized. (v0.64 pinned the opposite — `duplicate symbol: func_N` — as a documented limitation; the pin moved with the doc.) Loud declines, OP-LEVEL — 11 of the 198 probed shapes, SUBSTITUTED from the derived artifact so this list cannot go stale: `multi-memory memory.copy`, `multi-memory wrapper`, `simd (grouped)`, `v128.and`, `v128.andnot`, `v128.const`, `v128.load`, `v128.not`, `v128.or`, `v128.store`, `v128.xor`. Loud declines, MODULE- and SHAPE-LEVEL — **hand-written prose, and explicitly UNCHECKED** (RQ-58-MIRRORS): these are not a function of the op alone, so no derivation covers them; they were verified by compiling one probe module each at v0.58 (18/18 declined) but nothing re-checks them per commit: import calls, `>8` args, float-result callees; the three NAMED residuals of the v0.55 control-flow increment — a `br_table` past 16 targets (the chain is O(n); PC-relative jump-table dispatch is a follow-up), a `br_table` whose targets are VALUE-CARRYING (the flat chain has no per-path edge to deposit a result on), and a block type with PARAMETERS or MULTI-VALUE results (the reconciliation slot is one register); and — rather than guess — an imported global, a global with no decoded constant initializer (float/v128/non-const init expr), a FLOAT param in any function that homes (the slot model is single-register-file), a growable imported table, an element segment that is not statically verifiable, and a table slot holding an imported function |
| x86-64 (host-native, skeleton) | `synth-backend-x86_64` | `x86_64` (SysV ELF64 ET_REL, `-b x86_64`) | Lanes X1-X5 of VCR-X86-001 (#1741): 84 of 198 probed WASM op shapes lower (DERIVED by running the real selector — `artifacts/x86_64-op-surface.json`): i32/i64 integer code in leaf functions (`local.get`/`set`/`tee` on parameters and zero-initialised locals, `const`, add/sub/mul/and/or/xor, shifts and rotates, compares and `eqz`, extensions and `wrap`, `div`/`rem` whose traps are explicit guards ending in `ud2` (x86 `div` itself faults, and is never run on a zero divisor or on `INT_MIN / -1`), `clz`/`ctz`/`popcnt` from baseline instructions, `select`, `drop`, `return`) and structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table` of at most 16 targets, `unreachable` as `ud2`; block types of zero or one i32/i64 result; every branch `rel32`), with at most six i32/i64 parameters and at most one i32/i64 result. Every function has an `rbp` frame of at most one page: parameters are homed to it and an operand stack deeper than six temporaries spills to it. Everything else is refused loudly by name — calls, floats, block parameters and multi-value blocks, a larger frame — at op level (the artifact) and at module level (any float or reference signature, imports, memory, tables, globals, data, start: `tests/decline_skeleton.rs`). The object carries `.note.GNU-stack`. Encodings are checked against `llvm-mc` and decoded by iced-x86 inside the baseline ISA level; execution is checked against kiln under unicorn with the CPU model pinned to the baseline. |

---

## Support levels

Each backend carries a **support level**. The name is deliberate: T1/T2/T3
are the Rocq proof tiers, so a backend's level is never called a tier.
Levels are cumulative: L1 must also meet L2.

- **L1 verified**: Rocq proofs for the covered ops; a wasmtime execution
  differential in a REQUIRED check; a WCET gate; an acceptance-ladder rung
  that measures this backend.
- **L2 execution-tested**: CI-wired execution differentials (against
  wasmtime, or against the kiln interpreter in the Rust oracles of
  `crates/synth-oracle`), and unsupported shapes decline loudly. The gate checks that the named
  decline tripwires exist and run. It cannot check "every unsupported
  shape"; the AArch64 row above lists module- and shape-level declines that
  are explicitly unchecked.
- **L3 experimental**: no correctness claim. A backend with code builds and
  has tests; a requested backend with no code yet also starts here.

The level of each row, and the evidence named in it, are held by
`support_levels:` in `claims.yaml` and re-derived by
`scripts/support_level_check.py` in the `Claim Check` job. A differential
that stops being wired, leaves its required check, or stops invoking its
backend reds that check: that is a demotion. A level edited here without
the ledger, or the ledger without evidence that passes, is also red. The
acceptance figures live in [`ACCEPTANCE_LADDER.md`](ACCEPTANCE_LADDER.md)
with their measurement date and commit, and are cited from there, never
copied here (#1286).

| Backend | Level | Evidence, per criterion |
|---------|-------|-------------------------|
| Cortex-M Thumb-2 (`--cortex-m`, `--target cortex-m*`) | L1 verified (ladder criterion not met) | **Rocq:** `coq/Synth/Synth/VcrSelRules.v`, compiled by `bazel test //coq:verify_proofs` in the required `Bazel Build & Proofs` check. **Required differential:** `spec_exec_1636_differential.py` (cortex-m4 and cortex-m7dp legs vs wasmtime) in the required `spec-suite execution (#1636)` check; also `call_indirect_642_differential.py`. **WCET:** `wcet_bound_gate` in the required `Test` check. **Loud declines:** `call_indirect_275_selfcontained.rs`, `i64_call_arg_decline_929.rs`. **Ladder: not met.** The `arm` row of `ACCEPTANCE_LADDER.md` is measured by `partial_census_1017.py` as `-b arm --relocatable` with no `--target`, which selects the A32 encoder, not Thumb-2. No rung measures Thumb-2 yet; the gate reds once the census selects a Cortex-M target and this note is still here. |
| RISC-V RV32 (`-b riscv`) | L2 execution-tested | **Differentials:** `rv32_br_table_882_differential.py`, `rv32_globals_1163_boot_differential.py`. **Loud declines:** `param_block_decline_1093.rs` (RV32). |
| AArch64 (`-b aarch64`) | L2 execution-tested | **Differentials:** `aarch64_call_valstack_rq63_differential.py`, `arm64_linux_host_link_rq64_differential.py`. **Loud declines:** `aarch64_m2_decline_538.py`, `aarch64_f32_loudskip_554.rs`. |
| Cortex-R5 `--relocatable` (`--target cortex-r5 --relocatable`) | L2 execution-tested | **Differentials:** `a32_control_flow_1639_differential.py`, `a32_i64_615_differential.py`. **Loud declines:** `a32_no_silent_nop_615.rs`, the no-wildcard A32 encoder tripwire. |
| Cortex-R5 self-contained image (`--target cortex-r5`) | L3 experimental | The image has no start code: it carries no data segments and no global start values, and sets neither the stack pointer nor R9, R10 and R11. A module with an active data segment, or a function that reads a global with a start value other than zero, is refused unless `--embedder-data-init` or `--embedder-global-init` says that the embedder writes them (RQ-93-DATADROP, RQ-93-GLOBALDROP). `a32_image_1645_1640_differential.py` executes it against wasmtime, but no correctness claim is made until the image builder places that data (RQ-91-R5DATAINIT). |
| x86-64 (`-b x86_64`) | L3 experimental | Requested by a downstream user and relayed by the maintainer; in scope by the maintainer's decision recorded in VCR-X86-001. Lanes X1-X5 lower i32/i64 integer code in leaf functions, with locals, guarded division and bit counts, and structured control flow, and refuse everything else by name: no calls, globals or memory yet (RQ-91-X86SKEL, RQ-91-X86ALU, RQ-91-X86FRAME, RQ-91-X86CTRL). Its encoder, decode, decline and execution oracles run in CI, but no level is claimed: it is promoted only through the same gate as every other backend, and x86-64 can reach at most L2 (no sound cycle model and no vendor x86 semantics in Rocq). |
| Cortex-M0/M0+ (ARMv6-M, `--target cortex-m0`, `cortex-m0plus`) | L2 execution-tested | **Differentials:** `armv6m_i32_oracle.rs` (the i32 core and structured control flow) and `armv6m_call_oracle.rs` (direct calls to functions of the module and to function imports, linked against host stubs): Rust oracles that run synth's code on unicorn's Cortex-M0 model against the kiln interpreter, in the `Oracle (kiln)` workflow, which is not a required check. That model faults on a wide (two-halfword) ARMv7-M encoding but executes IT and CBZ/CBNZ, so both oracles also decode every emitted halfword against an LLVM-derived ARMv6-M table. Also `armv6m_1301_differential.py`, which executes call-free accepted code against wasmtime. **Loud declines:** `armv6m_decline_1741.rs`. Relocatable objects only (#1301): a module that calls a function import is one without `--relocatable`, and a self-contained image is refused. Lowered: i32 arithmetic, constants, compares, select, structured control flow, and direct calls with at most four argument words (registers R0-R6, R7 as scratch, no R8 or R12; RQ-91-M0I32, RQ-92-WDGTHIN). Refused with a named diagnostic: linear memory, globals, indirect calls, i64 arithmetic, division, bit counts, floats, stack-passed parameters and call arguments, and a function the selector can only select on a register-pressure recovery rung. Measured v0.92: 53 of 112 per-op probes accepted, and 110 tracked corpus inputs yield objects with accepted code. `synth verify-embedder --target cortex-m0` refuses a linked image holding any instruction that is not ARMv6-M (`verify_embedder_armv6m_1741.rs`). No Rocq model and no cycle model exist for ARMv6-M, so L1 is not reachable. |

---

## WebAssembly Operation Coverage (ARM Thumb-2 primary path)

| Category | Status | Notes |
|----------|--------|-------|
| i32 arithmetic / bitwise / comparison / shift / rotate | Y | Full Rocq T1 proofs; Renode + silicon (gale) execution evidence |
| i64 (register pairs) — arithmetic, shifts, rotates, div/rem, compare | Y | Pair lowering complete (#599, #610, #615); execution differentials vs wasmtime |
| f32 scalar via VFP | P (FPU targets) | Arithmetic, all six comparisons, abs/neg/copysign, load/store and conversions — NaN-aware (v0.41); requires an FPU target (e.g. `cortex-m4f`). **Residual: `f32.{min,max}` LOUD-DECLINE on every ARM target** (#1285): the available lowering is not correct for WASM's NaN and signed-zero rules, so both selectors refuse it (`F32Min not supported on ARM32`) until the VMINNM + fix-up twin of the shipping f64 path lands. This row listed `min/max` as lowering until v0.68; measured by compiling `(f32.min x y)` and `(f32.max x y)` on cortex-m4f, cortex-m7 and cortex-m7dp, self-contained and `--relocatable` — every combination declined. `f64.{min,max}` do lower (cortex-m7dp). **Residual: `f32.{ceil,floor,trunc,nearest}` LOUD-DECLINE on every ARM target** (v0.54): the legacy pseudo-op round-tripped through a saturating `VCVT`, so `ceil(1e30)`, `ceil(±inf)` and `ceil(NaN)` were all wrong — the #709 more-total-than-WASM class. Declining keeps it latent rather than shipping it; a real `VRINT.F32` lowering (the f32 twin of the shipping f64 path) is the follow-up. The f64 rounding ops lower on a double-FPU target (`cortex-m7dp`). |
| f64 scalar via VFP | Y (FPU targets) | Complete (v0.43, #369 closed); marshalling + AAPCS-VFP mixed params |
| Trapping float→int truncations | Y | Domain-guarded (trap, not saturate) — the #709 soundness class |
| Non-trapping `trunc_sat` (0xFC prefix) | Y (FPU targets) | Decoded and lowered as bare saturating VCVT (§4.3.2: NaN→0, out-of-range saturates, never traps). i32-target forms on any FPU target; i64-target forms on a double-FPU target (`cortex-m7dp`) via a branch-free FP word-decompose (v0.49, #782); aarch64 lowers all eight. Residual: i64-from-f32 declines on single-precision FPUs (needs the f64 promote). The falcon `--relocatable cortex-m7dp` D-register-pressure + RA tail closed in v0.53 via VFP register-file spilling (#881); #782 closed v0.49 |
| Control flow (block, loop, if/else, br, br_if, br_table) | Y | Renode execution tests |
| Function calls (direct + `call_indirect`) | Y | `call_indirect` traps per WASM §4.4.8 (OOB index, type mismatch, null slot); self-contained dispatch is PC-relative via a flash funcref table (v0.47); not supported yet on ARM `--relocatable --native-pointer-abi`, where the function is refused (RQ-93-NPACALLIND) |
| Memory (load/store incl. sub-word, size/grow) | Y | `memory.grow` returns -1 on fixed-memory embedded targets; grow(0) ≡ size |
| Multi-memory | P | N memories lower to N distinct native base regions on ARM `--relocatable` (memory 0 keeps the runtime R11 base; memory k>0 via its own `__synth_wasm_data_<k>` symbol, #406) with an execution differential; everything outside that lane declines loudly — self-contained, native-pointer-abi, shadow-stack, riscv/aarch64, cross-memory copy/fill, i64/f32 access on memory k>0 |
| MPU isolation (`--safety-bounds mpu`) | P (embedder-programmed) | synth emits NO MPU or PMP programming. Accepted only on an ARM `--relocatable` object with `--embedder-mpu`: the EMBEDDER programs one region per memory, granted per execution context, from R11/R10 and the region table; the object is byte-identical to `none` and each `.synth.wasm_mem_k` is aligned to its MPU region size. Containment demonstrated by gale on Renode and on STM32WB55 silicon (#1145). Refused on self-contained ARM images, on RV32 (`mpu` and `pmp`) and on AArch64 (#1284), whose embedder form is `--embedder-protects` (host page protection, #1811) |
| Globals, select, locals | Y | R9-based globals; cmp→select fusion default-on |
| SIMD (ARM Helium MVE) | R | Cortex-M55 encoder arms exist but are unreachable: SIMD functions loud-skip on every target, cortex-m55 included (category-level gate, #680); untested on silicon/emulator |
| Component Model | P | Parses + ABI lift/lower; execution needs kiln-builtins; `cabi-arena-realloc` binds natively on self-contained dissolves since v0.47 (#418 closed) |
| Co-linking wit-bindgen objects (`--local-export`) | Y (ARM Thumb-2 / A32 / AArch64 relocatable) | Every wit-bindgen core exports `cabi_realloc` and `cabi_realloc_wit_bindgen_<ver>`; `--local-export NAME` binds each named export `STB_LOCAL` so two objects link into one image without an `objcopy --localize-symbol` step (#1726). `.text` unchanged; recorded in the provenance sidecar and SBOM. A real-linker co-link (`arm-none-eabi-ld` / `ld.lld`, red without the flag) in `local_export_1726.rs`; executed against kiln in `local_export_1726_oracle.rs`. Refused on RV32, x86-64, self-contained images and for a name the object does not export |

---

## Mechanized Proofs & Verification

Counts below are machine-derived into `artifacts/status.json` and CI-gated —
see [coq/STATUS.md](../../coq/STATUS.md) for the per-file matrix.

| Track | Derived count(s) | What it covers |
|-------|------------------|----------------|
| Rocq proof suite | 645 Qed / 2 Admitted (+2 `admit.` tactics) | T1 result-correspondence for all i32 and i64 selection; T2 existence-only for float/SIMD; trusted base: 93 Axiom/Parameter declarations |
| Verified selector DSL (VCR-SEL-001) | 80 rules / 80 Qed (1:1, + 7 pilot Qed) | The Rocq-proved rules ARE the shipped lowering path for their covered ops; model generated from the shipped rule table (#667), so selector drift breaks the matching proof |
| Sail/ASL ISA bridge (VCR-ISA-001) | 92 Qed | `coq/Synth/ARM/SailArmBridge.v` |
| ISA-model basis (#867) | 80/80 rule theorems stated against the SIMPLIFIED `ArmSemantics.v` model (0 against the Sail-derived one) · 5 assumed simplified→Sail obligations (`ArmRefinement.v`) · 72 simplified-model axioms | The counted #682-class trusted base — "covered" ≠ "faithful": a Qed against a simplified model is only as good as that model; see `coq/STATUS.md` |
| Model coverage (#867 phase 2) | 26 bridge-validated / 73 simplified-only / 4 UNCOVERED modelled `arm_instr` behaviours | The uncovered complement = candidate list for the next silent miscompile (`artifacts/model-coverage.json`, static heuristic labelled as one; complement is an under-approximation) |
| WasmCert-Coq source anchor (VCR-WASM-001) | 104 Qed | `coq/Synth/WASM/WasmCertBridge.v` — i32 (19 ops) + i64 (22 ops) integer fragments refined against pinned WasmCert-Coq rules |
| Kani (bounded model checking) | 18 harnesses | ARM encoder properties |
| Verus (SMT contracts) | 8 spec declarations — **never verified** | `synth-synthesis/src/contracts.rs` — a count of declarations, not a result: no CI job runs the verifier, and it currently cannot load (see the README's Verus row) |

### Per-compilation validators (run at compile time, not proof time)

| Validator | Status | What it catches |
|-----------|--------|-----------------|
| SMT translation validation | Y | ordeal (pure-Rust QF_BV) default since v0.27.0; Z3 demoted to a feature-gated differential oracle |
| Trap-preservation VC (VCR-VER-002) | Y (live classes) | Dropped WASM traps: i32 + i64 div/rem, memory OOB (all widths), `call_indirect`, `unreachable`, float→int trunc |
| Static-data addressing VC (VCR-VER-003) | Y | Byte-equality of served vs runtime-image static data (the #757 wrong-segment class); spanned accesses, self-contained ROM image; RV32 ships active data segments as `.wasm_data` records — the emitted blob is read back and any served/runtime disagreement hard-errors the compile (#798, v0.48); AArch64 ships the same records inside its `__synth_init_memory` entry and reads them back the same way (v0.92) |
| Proof-carrying specialization (`SYNTH_FACT_SPEC`) | Y (opt-in) | ordeal-certified elisions from loom `wsc.facts` invariants (#494) |
| Proven-safe bounds elision (`--proven-safe`, VCR-MEM-004) | Y (opt-in) | Consumes scry's `safe-accesses.json` (`scry/safe-accesses/v1`, scry#114) and elides the `--safety-bounds software` inline guard at the access sites scry PROVED in-bounds against the memory's guaranteed minimum. FAIL CLOSED on a `module_sha256` mismatch (verified against the exact bytes handed to the decoder, so a pre-compile rewrite that shifts operator indices refuses too), on a `memory_min_bytes` disagreement, and on a malformed/missing/wrong-schema file — each elides NOTHING, warns, and exits 0. Absence from the list means "not proven", NEVER "unsafe": an unlisted site keeps its guard. Each `(func, pc)` key is re-validated against the decoded operator (existence + access kind + width), so a wrong key space elides nothing LOUDLY instead of stripping the wrong guard. Writes a `synth-proven-safe-elisions-v1` attestation for sigil — on refusal too. MEASURED on `proven_safe_bounds_901.wat` (Cortex-M4): 5 of 8 sites proven ⇒ 232 → 152 B (80 B, 58 % of the guard tax) and 70 → 45 executed instructions (#901). Stripped on ARM, RV32 (`--safety-bounds software`) and AArch64 (its default software bounds): the i32 load/store family on the first memory. A listed i64/float/v128 access, a bulk op and an access to any other memory keep their guard, and the attestation lists only the sites stripped. Same fixture, `probe` body: RV32 352 → 252 B, AArch64 292 → 212 B, 8 → 3 guard traps on each (`proven_safe_guard_elision_kiln_oracle.rs`, kiln vs unicorn) |

### WCET (Track D, #778)

| Feature | Status | Notes |
|---------|--------|-------|
| `--emit-wcet` sound per-function cycle bounds | Y | `synth-wcet-v1` sidecar; documented Cortex-M3/M4 worst-case per-op cycles (max over {M3, M4}); sound-critical model constants pinned in `claims.yaml` |
| Statically-proven const-bound loop bounds | Y | Conservative symbolic walk over the final encoded stream (v0.47); nested-multiplicative |
| `--wcet-hints` (untrusted hint seam) | Y | Every hint verified against synth's own derived trip count or rejected with a machine reason — never trusted into a bound |
| Inter-procedural composition (direct call graph) | Y | `total = own + Σ site-multiplier × callee-total` over direct `BL` calls to local bounded callees (v0.48, phase 3); a declined callee propagates its decline UP |
| Bounded single-self-recursion + masked-ceiling data-dependent loops | Y (hint-gated) | Depth/trip are always synth-DERIVED (mask-bounded, entry-independent), never the raw hint; too-low or unverifiable hints rejected with machine reasons (phases 4–5) |
| Unhinted data-dependent loops, indirect/external calls, tree/mutual recursion, i64 software div/rem, non-M3/M4 cores | D | Loud decline with machine reason |

---

## CLI

| Command | Notes |
|---------|-------|
| `synth compile <in> -o <out>` | WAT/WASM → ELF; `--cortex-m`, `--target <profile>`, `-b <backend>`, `--all-exports`, `--relocatable`, `--local-export <name>` (repeatable; binds that export `STB_LOCAL` in an ARM or AArch64 relocatable object so two objects exporting the same name co-link, #1726), `--verify`, `--emit-wcet`, `--wcet-hints`, `--proven-safe` |
| `synth verify <wat> <elf>` | Standalone translation validation (feature-gated build) |
| `synth disasm <elf>` | Disassemble generated ELF |
| `synth parse <wasm>` | Parse and analyze WASM components |
| `synth synthesize` | Synthesis pipeline entry (WIT-driven) |
| `synth target-info <target>` | Show a target profile |
| `synth backends` | List registered backends and capabilities |

---

## Testing

| Type | Notes |
|------|-------|
| Rust unit + integration tests | `cargo test --workspace`; count is whatever CI runs today — deliberately not hand-pinned here |
| Rocq proofs | `bazel test //coq:verify_proofs` (hermetic via Nix) |
| Renode emulation | ARM Cortex-M4 robot tests via `rules_renode` |
| Execution differentials | unicorn/wasmtime differential scripts in `scripts/repro/`, CI-gated (symtab-based, host-independent) |
| Silicon (gale loop) | Fixture-scoped cycle + correctness gates on NUCLEO-G474RE / STM32F100; no broad board matrix |
| WASM spec test suite | Compile census CI-gated (#1095): the `Spec Suite` workflow is the ONLY one that checks out `tests/spec-testsuite` (`submodules: recursive`) and it runs `scripts/spec_compile_census.py`, which exact-pins the per-backend census over all 257 top-level .wast files with declines counted separately from errors — full-module compile 16 ARM / 10 RV32 / 25 AArch64, at-least-one-export 43 / 39 / 42, panics 0 / 0 / 0; ARM with an FPU (#1609 — the ARM leg above is `--cortex-m` = cortex-m3, which declines every f32/f64 function): full-module compile 19 cortex-m4f / 27 cortex-m7dp, at-least-one-export 47 / 50, panics 0 / 0; an empty or missing suite is RED (floor: 257 files). Measured on the single-module path since v0.65 (#1225: a one-module .wast compiles to exactly the bytes its module compiles to alone, byte-identity gated in the same workflow; the multi-module merge refuses what it cannot represent). Compilation only — not executed on emulator |

---

## Honest Summary

- The primary ARM Thumb-2 path is a complete i32/i64/f64 compiler — and f32
  complete except the four rounding ops, which loud-decline (see the f32 row) — with
  mechanized proofs on the integer selection and per-compilation validators
  (translation, trap-preservation, static-data addressing) on every build.
- The other four backends are honest subsets: their gaps decline loudly and
  their coverage is listed above, not implied.
- Broad hardware validation is still missing: silicon evidence is
  fixture-scoped (gale), emulation is Renode/QEMU/unicorn.
- Known open soundness/coverage residuals are tracked as issues (e.g. #890: the
  oracle-wiring gate now leaves 0 undeclared and 0 unwired scripts, so a
  forgotten gate is no longer indistinguishable from a deliberately manual one
  — what remains open is the 7 `manual` scripts (external fixture, measurement
  and scratch categories); #851: the aarch64
  op-surface gaps the VCR-SEL-005 third-backend oracle now enumerates
  mechanically; #846: the two `gpio-thin` CRL/CRH sites are now PROVEN by a
  bounded masked-seed evaluation (502 -> 494 B, 3 -> 1 masks); the ONE
  remaining mask is genuinely required, not a residual — its amount is a
  frame-reloaded raw param, so eliding it would be the #682 miscompile).
- **What the oracle steps ATTEST is now stated (#910).** The exit-status-only
  residual noted above was measured and was larger than described: **152 of the
  160** workflow steps that run a `scripts/repro/` oracle asserted nothing
  beyond the process exit code — the pre-#890 hand-wired steps too, not only
  the newly wired ones; exactly 8 asserted a printed verdict or count. Every
  `wired` oracle now declares a `# ci-checks:` floor that
  `scripts/oracle_run.py` enforces per run by counting real emulator entries,
  wasmtime executions and compilations: **147 oracles assert 322,754 emulator
  entries**, 7 assert a printed count, 9 assert compilations, and 1
  (`aarch64_matrix.sh`, a POSIX shell oracle the in-process driver cannot
  instrument) is itemized as unbindable in `scripts/repro/ORACLE_WIRING.md`
  alongside the five other weak floors.
- **The `Code Coverage` percentage was renamed for what it measures (#910).**
  It is `Rust-test Line Coverage (unit + integration only)`: `cargo llvm-cov
  --workspace`, the Rust test suite, in process. It is structurally blind to
  the execution differentials, which spawn the compiler as a separate
  UNINSTRUMENTED process from other jobs — which is why
  `synth-backend-*/src/backend.rs` reads ~42 % while being exercised
  end-to-end by nearly every differential. The number understates the testing
  that exists and is not a completeness measure. The two populations are
  reported separately, in their own units, and are never added together.
- Two residuals live in code comments rather than issues, and are restated here
  so they are not implied away: `validate_segment_rewrite` does NOT catch a
  recoloured `Pop {…, PC}` in the MIDDLE of a segment (pinned at the pass via
  `arch_pinned`, with whole-function `validate_final_allocation` as the
  independent backstop — #872); and a wrong-return-register rewrite is accepted
  by `validate_cfg_rewrite` AND VCR-RA-003 *both*, caught only by execution
  (VCR-DEC-001, flag-off). Two validators sharing a blind spot agree without
  adding evidence.
- **That second residual is now closed STATICALLY** (VCR-VER-004, v0.54):
  `abi_contract::validate_abi_contract` is a FORWARD, value-level check whose
  obligation is the AAPCS result registers hard-named in its own source and whose
  CFG is re-derived from both instruction streams — it takes nothing from the
  pass, so emptying the shared exit contract cannot empty it. Re-running v0.53's
  exact mutation, the two dataflow validators stay green (`validate_cfg_rewrite`
  → Ok, VCR-RA-003 → Consistent) while this one rejects with a concrete violation
  naming `R0`, and the miscompile is not emitted. That is a CI job, not a claim.
- What VCR-VER-004 does **not** close, stated plainly:
  - It is a **gate only on the flag-off** graph-colouring allocator. On the
    DEFAULT path it is a report-only audit held to a CI floor — measured
    `Holds 431 / NotAttempted 202 / Violated 0` over 633 corpus functions (the corpus is `scripts/repro/*.{wat,wasm}`, so it GROWS as lanes add fixtures — the invariant is `Violated 0`, not the absolute counts), so it
    proves the observable return contract on ~68 % of the shipping path —
    `bl`/`blx` calls included, via the shared AAPCS `liveness::call_effect` — and
    declines (never guesses) on the rest. Making it gate the default path means
    hard-erroring a user's compile on a checker whose false-positive rate is
    measured, not proven; that flip is deliberately not taken here.
  - **Memory is not in its obligation.** A mis-renamed store address that a later
    load reads back is a false negative for this instrument (it is covered by
    `validate_cfg_rewrite`'s use-equations when that seed is intact — the two are
    complementary, which is what independence looks like, not redundancy).
  - **The op model is still shared.** Def/use extraction runs through
    `liveness::reg_effect`, so a *mismodeled op* remains a blind spot common to
    all three instruments. VCR-VER-004 closes the shared-*contract* hole, not the
    shared-*op-model* hole. `synth-verify`'s `ArmSemantics::encode_op` is a
    genuinely second model of the same operations; pinning the two against each
    other is the next rung, and until it is done "three independent validators"
    would be an overclaim.
  - **How second that second model is, measured (#923).** "A genuinely second
    model of the same operations" held for fewer operations than it sounds like:
    `encode_op`'s default arm was a SILENT NO-OP, so 87 of `ArmOp`'s 222
    variants — every register-amount shift the selector emits among them — were
    modeled as doing NOTHING, and a lowering that destroyed its own result
    (`ADD r0,r0,r1 ; UXTB r0,r0`, which returns `(x+y) & 0xFF` on silicon) came
    back `Verified` from the value VC. Modeling the shipped ops and making the
    default arm RECORD-and-DECLINE brings the unmodeled set to **73** (41 MVE
    vector ops; 32 others — flag-setting/carry forms, subword and symbol memory,
    branch and stack ops). Those 73 now DECLINE loudly instead of passing. So the
    second model is genuinely second for the i32/i64/VFP core it covers, and
    explicit about the rest; the faithfulness pin between the two op models
    remains the follow-up above.
