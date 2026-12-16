# The binding rules, in full

Moved from `CLAUDE.md`, which keeps each rule in one paragraph. This page is the
full text: the reasons, the incidents and the detail of each envelope. Where the
two disagree, that is a defect — fix both in one PR.

## Compliance envelope (state this before any performance comparison)

**In its default embedded configuration synth emits no out-of-bounds trap.** An
OOB linear-memory access reads or writes whatever sits at `R11 + addr`.
Spec-conformant OOB trapping requires `--safety-bounds software|mask` on
ARM/RV32. On AArch64 it is the default (v0.52 #865): `--safety-bounds none` is
the explicit unchecked opt-out, and `--embedder-protects` hands the obligation
to the embedder. synth then emits no per-access check, the embedder's page
protection over the 8 GiB + 6 B window above x28 is the trap, and the safety
manifest records `embedder-protects`, never `none` (RQ-92-EMBEDPROT, #1811;
`docs/embedder-abi-relocatable-aarch64.md`). Under `--safety-bounds software`
on an ARM `--relocatable` object, the guards assume R10 is at least memory 0's
declared initial size: the safety manifest records it as
`embedder_r10_min_bytes`, and `synth verify-embedder --safety-manifest` refuses
an image whose boot shim writes R10 with anything but a link-time constant at
or above it. Below that floor, an access whose `offset + width` fits the floor
can go untrapped (RQ-92-GUARDSHAPE, `docs/embedder-abi-relocatable-arm.md`).
Self-contained images and the optimized path assume no floor. **`--safety-bounds mpu`
traps nothing from synth**: synth emits NO MPU or PMP programming on any path,
so `mpu` is accepted only on an ARM `--relocatable` object with
`--embedder-mpu` — embedder-programmed; containment demonstrated by gale on Renode and on STM32WB55 silicon (#1145) — and refused on
self-contained ARM images, on RV32 (`mpu` and `pmp`) and on AArch64
(RQ-68-MPUHONEST, #1284; the byte-identical-to-`none` passthrough it replaced
was silent). The default
(`SafetyBounds::None`, `synth-core/src/backend.rs`) is a deliberate bare-metal
choice — "fastest, unsafe", relying on MPU/PMP or a trusted module — not an
oversight. It is pinned by `SYNTH-SAFETY-BOUNDS-DEFAULT-ENVELOPE` in
`claims.yaml` so it cannot change silently.

Why this section exists: the 2026 wasm2c-performance findings (Narayan, UT
Austin) showed several AOT wasm compilers posting numbers flattered by
undisclosed non-compliance — aWsm lowering i32/i64 accesses to typed LLVM
pointers so LLVM assumes no-alias (illegal under wasm's untyped linear memory),
and per that talk WAMR and Wasmer trading away the dead-load trap obligation.
The failure mode is not dishonesty; it is that an unstated envelope turns every
comparison into flattery. So:

- **Never publish a cross-compiler benchmark without a compliance column** —
  bounds-check mode, trap-preservation status, and which spec categories each
  configuration passes. Where a competitor's status is unverified, write
  "unverified" rather than repeating a claim.
- **Publish the acceptance rate as the denominator, and as a feature.** Cite the
  ladder in `docs/status/ACCEPTANCE_LADDER.md` with its measurement date,
  commit and corpus: every rung separately, never one summed rate, and never a
  figure from a different corpus set beside it as if it were a trend (#1286).
  If the ladder predates the build being compared, re-measure before
  publishing. Perf numbers describe the accepted subset only. Loud-decline-over-silent-miscompile is the
  actual differentiator against systems that accept everything and are quietly
  wrong on some of it — disclosed, selection bias becomes a soundness story;
  undisclosed, it is the same flattery.
- **Report WCET claims separately from throughput.** synth is the only system in
  this comparison space emitting a sound cycle bound; mixing "fast" and
  "bounded" invites exactly the confusion that makes fast/slow-path
  optimizations look like wins (see VCR-VER-002 and the Track D note on
  loop-versioning).
- **Multi-memory: memory k > 0 is bounds-checked ONLY under `--safety-bounds
  software`** (#1619, v0.90). Before it, memory k could not be bounds-checked
  on ANY profile (#1145, RQ-62-MEMISOLATE — gale's finding, and it outranks
  the MPU headline it arrived beside): the guards read R10, MEMORY 0's size by
  the register contract, and memory k has no size register. `software` now
  guards every lowered memory-k op — the i32/i64 load/store families, the
  f32/f64 loads and stores (#1673, v0.91) and `memory.fill`/`memory.copy` —
  against memory k's OWN size,
  `__synth_mem_size_k` (the region table's SHN_ABS symbol, read through an
  `R_ARM_ABS32` literal, so the guard and the embedder's region read one
  number); memory 0 keeps R10. A bulk op checks every side's whole range
  before it writes a byte, as wasm does. What is still not covered, loudly:
  `--safety-bounds mask` LOUD-SKIPS every memory-k access (mask wraps with
  `AND size-1`, which needs a power-of-two size, and memory k's need not be
  one) and the module then fails via #952; under `--native-pointer-abi`,
  `software` refuses a `memory.copy` with a memory-0 side (memory 0's guard
  compares against R10, which bounds no native pointer). The default `none`
  emits no memory-k guard, byte-identical to before. `--safety-bounds mpu` is
  accepted only with `--embedder-mpu` (synth emits no MPU programming; memory
  k gets no inline guard under it, the embedder's per-memory region is the
  enforcement — and its object is byte-identical to `none`, so an OOB bulk
  op's byte loop still writes the bytes it reaches before the first
  out-of-region byte faults; only `software` gives wasm's no-write trap).
  What ships for the MPU (v0.62, #1145 option 3): the per-memory region table
  (`__synth_mem_base_N`/`__synth_mem_size_N`/`__synth_mem_count`) from which
  the EMBEDDER programs one MPU region per memory — embedder-trusted
  isolation, obligations in `docs/embedder-abi-relocatable-arm.md`;
  `--safety-bounds mpu --embedder-mpu` records that obligation
  (embedder-programmed; containment demonstrated by gale on Renode and on STM32WB55 silicon (#1145); v0.68 aligns each
  `.synth.wasm_mem_k` to its MPU region size). Pinned executable:
  `scripts/repro/memk_bulk_oob_1619_differential.py` (the memory-k trap, vs
  wasmtime) and `scripts/repro/mem_isolation_red_1145.py` (the decline
  needles, the landed cross-tenant write under `none`, and both tenants
  contained under `software`).

## Trap preservation — the rule, written down while it is free

The WebAssembly spec traps an out-of-bounds load as an effect of EXECUTING the
instruction, not as a property of its result: a load whose value is dead still
traps if its address is out of bounds. wasm2c pays real performance (inline-asm
optimization barriers, forced register materialization, lost load+op fusion) to
stay on the right side of this.

synth is compliant today **by not having the optimizations that would break it**,
which is a fragile reason to be right:

- DCE removes only instructions in UNREACHABLE blocks — never executed, no trap
  lost.
- CSE explicitly refuses `MemLoad`/`MemStore` (`synth-opt/src/lib.rs`: "there is
  no alias analysis for linear memory; any MemStore can invalidate any address").
- No linear-memory load elimination runs on the shipped path (#1306). The
  store-to-load forwarding in `synth-synthesis/src/peephole.rs`
  (`PeepholeOptimizer`) is reachable only from tests; the optimized path's
  IR peephole (`synth-opt`) does not touch loads. That forwarding would be
  trap-preserving if wired — the same-address, same-width store executes
  immediately before, so an OOB address faults at the store — but wiring it,
  or any load forwarding, onto the shipped path is a change this section
  must be updated for.

**THE RULE, for any future alias-aware CSE/LICM in synth-opt or loom:** a
wasm-level linear-memory load may be removed only if (a) it is dominated by a
same-address same-width access, or (b) its address is proven in-bounds by a
certified fact. Anything else drops a trap and is the wasm2c-force-read class.
Widening the peephole (different widths, an intervening instruction, forwarding
across a guard) leaves the legitimate class — flag it in review. This obligation
belongs to `VCR-VER-002`, which is still `proposed`.

Note the distinction that matters: `--proven-safe` / fact-spec elisions remove
the GUARD on an access PROVEN in bounds, fail-closed. That is categorically
different from eliding the trap of a possibly-OOB access, and it is legitimate.
`--proven-safe` strips the `--safety-bounds software` guard on ARM, RV32 and
AArch64 (where software bounds is the default), only at i32 loads and stores of
memory 0; a listed i64/float/v128 access, a bulk op and memory k > 0 keep their
guard, and an access no address makes in-bounds keeps its unconditional trap.

## What an issue number in a diagnostic MEANS (RQ-74-STALEMSG, #345)

A `#N` inside a user-facing diagnostic names **where the limitation was
analysed** — the issue carrying the measurement, the repro and the decision. It
does **not** assert that the issue is open, or that the gap is scheduled. Those
issues are normally CLOSED, precisely because the analysis finished.

Measured at the v0.74 cut by `scripts/repro/diagnostic_issue_census_345.py`
(re-run it rather than quoting this): **93% of citation sites point at a closed
issue** — 363 of 389, across 105 distinct numbers. Citing a closed issue is the
convention here, not a defect.

**This is written down because not writing it down cost time twice in one
release.** `LdrSym literal pool out of range (#345)` reuses a number closed in
June — silicon-verified, its own asks delivered — for an unrelated function-size
limit. An external reporter asked whether #345 was tracked for large functions,
and a coordinator read that issue's body without its state and nearly held a
closed issue open.

**No tripwire enforces this, deliberately.** RQ-74-STALEMSG set out to build one
and the census refuted it: a rule refusing closed-issue citations would red 363
sites the day it landed, and a gate people cannot move honestly is a gate they
route around. What would change the verdict is the share inverting; re-run the
census before assuming it has.

**When writing a new diagnostic:** cite the issue with the analysis, and prefer
wording that survives that issue closing. When READING one, check the issue's
STATE before its BODY — a body is written once and never updated.
