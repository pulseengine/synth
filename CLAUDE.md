# CLAUDE.md — Synth Project Context

What binds every change: what synth is, how to build it, the rules. History,
measurements and per-track detail live under `docs/north-star/`. This file is
capped at 12,000 characters by `SYNTH-CLAUDE-MD-SIZE-CEILING` in `claims.yaml`.

## What This Is

Synth is a WebAssembly-to-ARM Cortex-M (Thumb-2), Cortex-R5 (A32), RISC-V (RV32IMAC), AArch64 (host-native) and x86-64 (host-native, skeleton) compiler with mechanized correctness proofs in Rocq (formerly Coq). It produces bare-metal ELF binaries for embedded targets.

Part of [PulseEngine](https://github.com/pulseengine): synth (compiler) + [loom](https://github.com/pulseengine/loom) (WASM optimizer) + [meld](https://github.com/pulseengine/meld) (platform).

## Build Commands

```bash
cargo test --workspace             # full suite; no C++ toolchain needed (ordeal is the default solver)
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --check
bazel build //crates:synth         # Rust binary via Bazel
bazel test //coq:verify_proofs     # compile all Rocq proofs (or: cd coq && make proofs)
bazel test //tests/...             # Renode ARM Cortex-M4 emulation tests
python3 scripts/claim_check.py claims.yaml [--metric]   # the claim gate and its ratchet table
```

## Crate Map

| Crate | Purpose |
|-------|---------|
| `synth-cli` | CLI entry point (`synth compile`, `synth verify`, `synth disasm`) |
| `synth-core` | Shared types, error handling, `Backend` trait, WASM decoder |
| `synth-frontend` | WASM Component Model parser and validator |
| `synth-backend` | ARM Thumb-2 (Cortex-M) + A32 (Cortex-R5) encoder, ELF builder, vector table, linker scripts, MPU |
| `synth-backend-riscv` | RISC-V RV32IMAC backend (selector, encoder, relocatable ELF) — qemu_riscv32 / ESP32-C3 |
| `synth-backend-aarch64` | AArch64 (A64) host-native backend, `-b aarch64`; what it lowers is in `docs/status/FEATURE_MATRIX.md` |
| `synth-backend-x86_64` | x86-64 (SysV) host-native skeleton, `-b x86_64`: integer leaf functions into an ELF64 `ET_REL`; the rest is refused by name (#1741) |
| `synth-backend-awsm` | aWsm backend integration (WASM→native via aWsm) |
| `synth-backend-wasker` | Wasker backend integration (WASM→Rust transpiler) |
| `synth-synthesis` | WASM→ARM instruction selection, peephole optimizer, pattern matcher |
| `synth-cfg` | Control flow graph construction and analysis |
| `synth-opt` | IR-level optimization passes (CSE, constant folding, DCE) |
| `synth-verify` | SMT translation validation — ordeal (pure-Rust QF_BV) default; Z3 = feature-gated differential oracle |
| `synth-oracle` | Execution-oracle harness (kiln reference vs unicorn emulation) and the Rust CI check bins; test-only, never shipped or published |
| `synth-mcdc-harness` | MC/DC row drivers for synth's own decision logic, built for `wasm32-wasip1` (#912); not published |
| `synth-qemu` | QEMU integration for testing |
| `synth-test` | WAST→Robot Framework test generator for Renode |
| `synth-analysis` | SSA, control flow analysis, call graph — **library only**: not linked into the `synth` binary and not published (#1277) |
| `synth-abi` | Component Model ABI (lift/lower) — **library only**: not linked into the `synth` binary and not published (#1277) |
| `synth-memory` | Portable memory abstraction — **library only**: not linked into the `synth` binary and not published (#1277) |
| `synth-wit` | WIT parser — **library only**: not linked into the `synth` binary and not published (#1277) |

## Rocq Proof Suite

`coq/Synth/` (logical prefix `Synth`, `-Q Synth Synth`, see `coq/_CoqProject`).
Key files: `Common/Base.v` (definitions, tactics), `Common/Integers.v`
(CompCert-style I32/I64), `Synth/Compilation.v` (`compile_wasm_to_arm`),
`Synth/Tactics.v`, `Synth/Correctness*.v`, `Synth/VcrSelRules.v` (rule
theorems about the GENERATED model), `ARM/ArmSemantics.v`,
`WASM/WasmSemantics.v`.

Rocq 9: use `From Stdlib Require Import ...`; `Require Import` does NOT
re-export to dependent files (use `Export` or import directly).

Proof status: 645 Qed / 2 Admitted across `coq/Synth/`; the matrix is
`coq/STATUS.md`. The count is CI-gated — when a proof lands, update the docs
AND `claims.yaml` in the same PR. The proof pattern and the admit detail:
`docs/north-star/proof-notes.md`.

## The claim gate

Load-bearing doc claims are pinned in `claims.yaml` and re-derived by
`scripts/claim_check.py` (CI job `claim-check`). Never fix a red gate by
loosening the ledger — when evidence genuinely weakened, change the public
claim; when a proof or rule landed, bump doc and ledger together. Do not copy a
measured number into prose: cite where it is derived (`--metric`,
`artifacts/status.json`, `docs/status/ACCEPTANCE_LADDER.md`). A second copy of
a measured number is how it goes stale.

## North Star

**Replace synth's patch-accreting code generator with foundationally-verified,
allocator-robust infrastructure — correctness from construction, not an
ever-growing pile of locally-correct patches.** Four rules follow; how each was
earned is in `docs/north-star/history.md`.

1. **Derive what you check against from the artifact you ship.** No
   hand-written mirror of a shipped thing: a proof about a hand-written spec
   certifies the spec, and an atomic model of a multi-instruction expansion is
   a silent claim that the expansion is scratch-free (#1021).
2. **Reach is part of correctness.** A proof about input we refuse is worth
   nothing. Acceptance figures are cited from the ladder in
   `docs/status/ACCEPTANCE_LADDER.md`, never copied.
3. **The metric is subtraction.** A rule is NOT done when it is proven.
   It is done when the hand-written arm it
   replaces is **DELETED**. Selector line count and wildcard count are CEILINGS
   that must fall; the rule count is a FLOOR that must rise. Each is a
   slack-free `kind: ratchet` pin in `claims.yaml` whose `value:` must EQUAL
   the live derivation; moving one the wrong way costs a `waivers:` entry bound
   to the new value with a written reason, in the same PR. A known-open oracle
   pin is debt under the same ratchet. Full statement, the waiver rule and the
   measured escapes: `docs/north-star/ratchets.md`.
4. **Every subtraction is gated on byte-identity or an execution
   differential.** This is not "clean up the codebase": a deletion that moves
   emitted bytes without an oracle proving the new bytes correct is REFUSED,
   not explained.

**What the research also says NOT to do**, recorded so it is not re-litigated:
the search strategy is not where allocator quality lives. LLVM moved to greedy
in 2011 and WebKit recently replaced Air's IRC graph colouring with a greedy
allocator at similar quality and much higher speed; both converged on cost
model, coalescing/hints and splitting as the real levers. synth's own
RQ-59-MEASURE verdict found the same thing independently — the regression tail
traced to the **cost metric** (which prices a 2-byte register copy and a 4-byte
frame reload identically), not to the algorithm. So VCR-DEC-001's remaining
increments target the cost model and the tied-operand handling, NOT a better
search. Also ruled out with reasons: porting regalloc2's backtracking engine
(its wins are pressure-at-scale wins), ILP/SMT in the compile path (trusted-base
cost), SSA-chordal (optimizes the non-binding constraint; synth is not SSA),
ML-guided eviction (non-deterministic quality, antithetical to a proof-carrying
compiler), a full bare-metal WASI (nobody has one; a ~10-function BSP archive is
the practice), and competing with WAMR on feature breadth. The moat is the two
artifacts DAL-A certification actually consumes — proven functional correctness
and sound timing bounds — which no surveyed system produces.

The work is the phased **VCR-\*** rivet program (epic #242,
`artifacts/verified-codegen-roadmap.yaml`). Status and detail per track:
`docs/north-star/track-a-core.md` (allocator, verified selector DSL),
`track-b-semantics.md` (Sail ISA model, WasmCert semantics),
`track-c-validation.md` (differential oracles, static-data validator, gate
`VCR-VER-001`), `track-d-schedulability.md` (the sound WCET bound).

## Compliance envelope (state this before any performance comparison)

**In its default embedded configuration synth emits no out-of-bounds trap.** An
OOB linear-memory access reads or writes whatever sits at `R11 + addr`; the
default (`SafetyBounds::None`) is a deliberate bare-metal choice, pinned so it
cannot change silently. Spec-conformant OOB trapping requires
`--safety-bounds software|mask` on ARM/RV32. On AArch64 it is the default:
`--safety-bounds none` is the explicit opt-out, and
`--embedder-protects` hands the obligation to the embedder's page protection.
ARM `--relocatable` `software` guards assume R10 >= memory 0's initial
size (`embedder_r10_min_bytes`, checked by `synth verify-embedder`); below
it an access can go untrapped.
**`--safety-bounds mpu`
traps nothing from synth**: synth emits no MPU or PMP programming on any path,
so `mpu` is accepted only on an ARM `--relocatable` object with
`--embedder-mpu` and refused everywhere else. Multi-memory:
memory k > 0 is bounds-checked ONLY under `--safety-bounds
software`; `mask` loud-skips it and `none` emits no guard.

So, for any comparison:

- **Never publish a cross-compiler benchmark without a compliance column** —
  bounds-check mode, trap-preservation status, spec categories passed. Where a
  competitor's status is unverified, write "unverified".
- **Publish the acceptance rate as the denominator, and as a feature.** Cite the
  ladder in `docs/status/ACCEPTANCE_LADDER.md` with its measurement date,
  commit and corpus: every rung separately, never one summed rate, and never a
  figure from a different corpus beside it as if it were a trend (#1286). If
  the ladder predates the build being compared, re-measure first. Perf numbers
  describe the accepted subset only.
- **Report WCET claims separately from throughput.**

The full envelope, per flag and per memory: `docs/north-star/rules-in-full.md`.

## Trap preservation

A wasm load traps as an effect of EXECUTING it: a load whose value is dead
still traps if its address is out of bounds. synth is compliant today by not
having the optimizations that would break it — DCE removes only unreachable
blocks, CSE refuses `MemLoad`/`MemStore`, and
No linear-memory load elimination runs on the shipped path (#1306).
Wiring any load forwarding onto the shipped path is a change this section must
be updated for.

**THE RULE, for any future alias-aware CSE/LICM in synth-opt or loom:** a
wasm-level linear-memory load may be removed only if (a) it is dominated by a
same-address same-width access, or (b) its address is proven in-bounds by a
certified fact. Anything else drops a trap. `--proven-safe` / fact-spec
elisions remove the GUARD on an access PROVEN in bounds, fail-closed; that is a
different thing and legitimate. Detail: `docs/north-star/rules-in-full.md`.

## What an issue number in a diagnostic MEANS (#345)

A `#N` inside a user-facing diagnostic names **where the limitation was
analysed**. It does **not** assert that the issue is open or that the gap is
scheduled; those issues are normally CLOSED, and citing a closed issue is the
convention, not a defect. No tripwire enforces this, deliberately. Writing a diagnostic: cite the issue
with the analysis, in wording that survives it closing. Reading one: check the
issue's STATE before its BODY.

## Conventions

- Rust edition 2024, MSRV 1.88: `unsafe fn` bodies need inner `unsafe {}` blocks; `#[no_mangle]` is `#[unsafe(no_mangle)]`; `static mut` access via `&raw const`/`&raw mut`
- Bazel 8.x with bzlmod (`MODULE.bazel`, not `WORKSPACE`); Renode tests use `rules_renode` (PulseEngine fork with macOS support)
- New tooling and checks are Rust (a bin in `crates/synth-oracle`), not Python
- Cite a CI job or step by NAME, never by `ci.yml` line number
