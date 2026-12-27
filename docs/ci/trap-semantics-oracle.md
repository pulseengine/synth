# ci.yml notes: job `trap-semantics-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#665: wasm `unreachable` must TRAP (WASM §4.4.5) — it was decoder-dropped
to a no-op on EVERY backend, falling through panic/abort guards. #666:
rv32 rem_s wrongly carried div_s's INT_MIN/-1 ebreak guard —
irem_s(INT_MIN,-1) = 0, no trap (§4.3.2). Both EXECUTION-validated under
unicorn (thumb2 + rv32) against wasmtime ground truth, including the
non-vacuity direction (a guarded `unreachable` NOT taken runs normally;
rem_s zero-divisor + div_s overflow traps are KEPT). Isolated job:
emulation deps pip-installed here ONLY.
```

<a id="note-2"></a>
## Note 2

```text
binutils only (NOT the full gcc-arm-none-eabi): the #881 oracle links
its ET_REL object with a REAL ld so the internal `bl` reloc is proven
to resolve. Skipping the link would make that half of the gate
vacuous, so install the linker rather than weaken the check.
```

<a id="note-3"></a>
## Note 3

```text
#686: the same oracle under the mask-elision lever (opt-in,
SYNTH_SHIFT_MASK_ELIDE=1) — const amounts fold to the immediate form
mod 32, unproven amounts keep the mask; the >= 32 rows pin that the
elision never fires unsoundly (red-tested at land time).
```

<a id="note-4"></a>
## Note 4

```text
#752: the software bounds guard must trap the top-of-address-space
wraparound class — the retired shape ADD-computed the end address
mod 2^32, so `addr >= 2^32 - (offset+size-1)` wrapped small, passed
the BLO, and the OOB access escaped below the linear-memory base.
19 vectors (in-bounds, exact-boundary, first-OOB, far-OOB, and six
#752 top-of-space rows) x BOTH codegen paths, wasmtime ground truth.
```

<a id="note-5"></a>
## Note 5

```text
#1642: an out-of-bounds f64.store must write NOTHING before it traps.
cortex-m7dp lowered it as two 4-byte stores, each behind its own guard,
so a store straddling the end of memory wrote its low word and THEN
trapped. 29 vectors (straddles size-7..size-1, through offset=4 and a
MOVW-materialized offset=4096, fully-OOB, wraparound, plus f64.load and
i64.store controls) x 3 images, trap AND the whole memory image vs
wasmtime; the base binary got 24 of 87 wrong.
```

<a id="note-6"></a>
## Note 6

```text
f32 hard-float SOUNDNESS oracles (GI-FPU-002). Dev-only before v0.40.0 —
the exact gap that let TWO silent miscompiles ship in v0.39.0 (trunc
saturation #709, and every compare returning 0 via a flag-clobber #712).
CI-gated now so the f32 path can't silently regress. The compare oracle
covers ALL SIX comparisons (#712: eq/ne/lt/gt/le/ge — the old harness
exercised only lt/gt, which is how eq/ne/le/ge stayed ungated).
```

<a id="note-7"></a>
## Note 7

```text
#881: the VFP register-file spilling gate (GI-FPU-002 phase 1 S0..S15 +
phase 2 D0..D7) — the oracle behind the "falcon reaches the M7" claim,
so it must RUN, not merely exist. The lane wrote this differential and
never wired it: the #879 shelfware class, recurring in the very release
whose audit fixed two other instances of it. The greps assert BOTH
halves of the claim from the script's own summary lines — every export
actually emitted (nm -> T, so a silent decline cannot read as success)
AND a non-zero count of execution rows bit-identical to wasmtime. Exit
0 alone is not trusted (the "0 ops accepted PASS" lesson).
```

<a id="note-8"></a>
## Note 8

```text
#719: the falcon f32 residual — f32.store, abs/neg/copysign, local.set/
tee, and mixed f32/int AAPCS-VFP params — bit-exact vs wasmtime on m4f,
including the copysign ±0/NaN-sign/±inf sign edges. m3 honest-reject.
#719 phase 2 extension (same harness): f32 live ACROSS an integer call
(spill/reload around the bl, non-vacuous — the callee clobbers S0/S1)
+ float-signature-callee loud-decline pinned via symtab absence.
```

<a id="note-9"></a>
## Note 9

```text
#369 (GI-FPU-002 phase 2): the scalar f64 subset on cortex-m7dp —
const/promote_f32/arith/compare/load/store + f64-across-call, bit-exact
(NaN==NaN per Core §4.3.3) vs wasmtime under unicorn. Pins the
#712-class f64 compare flag-clobber fix (MOVS after VMRS returned
stale-flag results), the m4f/m3 honest-reject (single-precision / no
FPU), and the f64-ABI-boundary loud-declines (f64 params, f64-returning
calls).
```

<a id="note-10"></a>
## Note 10

```text
#782a: the NONTRAPPING trunc_sat family (§4.3.2 — NaN→0, out-of-range
saturates, NEVER traps). Full boundary table (NaN/±inf/exact
INT_MIN-INT_MAX bounds/±0.5) vs wasmtime on BOTH prioritized backends:
ARM32 m7dp+m4f (bare RZ VCVT — the guard-free dual of the #709 trapping
forms) and aarch64 (bare FCVTZS/FCVTZU, all 8 forms incl. i64 targets).
Also pins falcon's exact flags (-t cortex-m7dp --relocatable): the i32
forms must NOT skip, the ARM32 i64 forms MUST decline loudly by name.
This gate caught the optimized-path silent-NOP drop at land time.
```

<a id="note-11"></a>
## Note 11

```text
#869: the 64-bit integer<->float conversion family (gale's six +
the #756 i64.trunc_f64 pair) on cortex-m7dp — converts bit-exact
(incl. the round-to-odd double-rounding killers), the TRAPPING trunc
forms EXECUTED on every NaN/±inf/2^63/-2^63/2^64 boundary row (a
wasmtime trap must be an ARM UDF stop — the #709-class silent-
miscompile gate), m4f loud-decline honesty, falcon-flags symbol
presence, and >=10k fixed-seed fuzz per direction. This gate caught
the range-realloc cross-barrier live-in miscompile at land time.
```

<a id="note-12"></a>
## Note 12

```text
#1069 (RQ-60-VFPPRESSURE increment 1): the AEABI-routed i64<->f32
conversion family on SINGLE-precision cortex-m4f (--relocatable) —
where the six ops previously DECLINED outright. Verifies everything
synth emits around the `bl __aeabi_*` (marshalling, preservation, the
f32 domain guard with every trap row EXECUTED, the unsigned
(-1,0)->+0 clamp, inline trunc_sat saturation/NaN selection, result
capture) against wasmtime under unicorn; the builtins are spec-exact
stubs that ASSERT their C-defined input domain, so a guard hole
reddens the run even when the numeric answer coincides.
```

<a id="note-13"></a>
## Note 13

```text
RQ-72-ISLANDS: the #345 decline pin MOVED to the `litpool-islands-345`
job, which runs it beside the accept/byte-identity/execution
differential on the self-hosted pool. Kept out of this ubuntu-latest
job deliberately: running it in both places would duplicate work on
the pool RQ-72-CIPOOL measured as the bottleneck.
#1069 (RQ-60-VFPPRESSURE increment 2): VFP pressure from HOMED locals
— jess's 13-ok/14-exhausted wall (attitude#tick / ekf#estimate shape).
Frame-homed overflow locals (rung-only) on cortex-m7dp --relocatable:
live13 negative control (base path), live14/live16 the S-file wall,
live24 the grown-pool composition, live8d the f64/D-file twin, and
wide60/wsum60 the vfp-wide-file rung + its pool-grow retry (#1439,
asserted reached from SYNTH_RECOVERY_STATS; wsum60 does not saturate,
so it sees any wrong-register value, not only a sign) — all
nm -> T AND bit-identical to wasmtime under unicorn (a wrong-slot
reload is a plausible wrong float; every local feeds the product, so
any mixup flips result bits).
```

<a id="note-14"></a>
## Note 14

```text
RQ-89-WIDESTAGE (#1593): the vfp-wide-file rung's CALL-ARGUMENT
staging, which #1585's oracle above never reached. A float argument
computed into S16..S31 was parked from S(n-16) (the #1439 `% 16` wrap,
second site) into a slot past the 16-word VFP call-spill area, i.e. onto
a live frame home. Three exports x two targets, GARBAGE caller-saved
registers and stack, callee-saved S16..S31/R4..R11/SP checked; gate 1
asserts the rung from SYNTH_RECOVERY_STATS, gate 2 that an argument temp
really sits in S16..S31. Red on main d4c0b232 (148/210), and on each
half-fix alone (register-only 66/210, slot-only 130/210).
```

<a id="note-15"></a>
## Note 15

```text
RQ-71-VFPALIAS (#881/#1069): the twin narrowing's execution half. The
#881 VFP slot-aliasing check policed EVERY `[sp,#off]` VFP access,
including the permanent home the #1069 rung gives an overflow local —
where `local.set` IS the def, so a legal wasm REDEFINITION writes it
again with a different value and was refused as "a compiler bug"
(measured: f32 from 14 homed locals, f64 from 8). Narrowing the check
to exclude declared homes turns that LOUD refusal into silence, so this
oracle supplies what compiling cannot: the emitted code is right.
Gate 2 is the potency control — `redef_none` is `redef_diff` minus the
redefinition, so a STALE home read would make the two agree.
```

<a id="note-16"></a>
## Note 16

```text
RQ-89-FLOATZERO (#1594): a float local written on only SOME path (one
`if` arm, skipped by a `br_if`, a loop accumulator) must read wasm's
0.0 at the join. Its home — base-rung VFP register or #1069 frame slot
— is now reserved and zeroed at entry. f32 on m4f (rel + self-
contained) and m7, f64 on m7dp (rel + self-contained); base, vfp-spill,
vfp-frame-locals and (f32) vfp-wide-file rungs, every shape on
its asserted rung (SYNTH_RECOVERY_STATS), executed vs wasmtime with a
zeroed machine, a GARBAGE stack (the frame-home half — a zeroed-only
oracle, like the #1069 one, is blind to it) and GARBAGE registers.
Red on d4c0b232: 1362 of 10080 emulations wrong + 4 shapes declined.
```

<a id="note-17"></a>
## Note 17

```text
RQ-89-FALCONSTEP (#1318): VCR-RA-003 refused a CORRECT wide-file call
staging. A live low S-register passed directly as a float argument is
stored to its call-spill slot twice (preserve, then arg-stage) with
the same untouched value; with an S16..S31 staging store between the
two, the #881 slot check — which mapped only S0..S15 — widened the
high-bank store to "every word redefined" and reported
VfpSpillSlotAliased (the external reporter's `step`, slot 20). The
validator now models S16..S31 (which also POLICES high-bank stores it
used to skip); this oracle supplies the execution half: 4 exports x
m7/m7dp, rung + re-store shape asserted, garbage and zeroed machine.
Red on main 9f123a65: every export refused (VfpSpillSlotAliased).
```

<a id="note-18"></a>
## Note 18

```text
RQ-89-REINTERP (#1603): the f64<->i64 bit-casts had no stack-aware
lowering on the direct selector — both fell to the register-blind
`select_default` fallback, so `i64.reinterpret_f64` returned a pair of
registers nothing had written (`vmov r3,r4,d0; mov r0,r5`, rc=0) and
`f64.reinterpret_i64` declined at its first f64 consumer. Also the
i64-local width model counted no float->i64 producer (`infer_i64_locals`),
dropping the upper word of an i64 local written from a bit-cast or a
trunc{,_sat}. 49 exports x every position (result, call arg/result,
store, arith, compare, local/tee, if, select, loop, round trip), m7dp
rel + self-contained + the m7 single-precision control (incl. the #1069
AEABI route), zeroed AND garbage machine vs wasmtime.
Red on 7e170d62: 1128 failures over 1652 emulations.
```

<a id="note-19"></a>
## Note 19

```text
RQ-89-BRF32 (#1614): the #1318 f32 branch RENDEZVOUS slot was drawn
from a spill pool the frame had not reserved, so it landed on the
prologue's saved R4 (no `sub sp` at all: the caller got the float's
bits back in R4) or, in a function with a call, on a #204 param-backing
slot (a WRONG VALUE). 14 class rows + 2 controls x m4f/m7dp x
self-contained/--relocatable, GARBAGE caller-saved registers and
stack, random canaries in R4..R11 / S16..S31, SP and the caller's
frame checked, result bit-exact vs wasmtime. Red on main d048b523:
1784 of 3608 emulations wrong (10 of 16 rows).
```

<a id="note-20"></a>
## Note 20

```text
#782(b): float `select` + explicit float `return` — the dominant class
on the real falcon fused core (12/26 skips incl. run-stabilization was
"an integer operation popped an f32"): select over two f32/f64 values
(the clamp idiom) and `return` of an f32 result. Bit-exact (selects
NaN-payload-STRICT — a select picks, never computes) vs wasmtime on
m7dp; m3/m4f capability gates pinned. Also pins the WIDE (i64) select
hi-half SILENT miscompile found adversarially (cond==0 returned val2's
lo paired with val1's hi — soft-float f64 select rode the same path)
and the hard-float SIGNATURE-only ABI hole (a float-signature function
with no float op stayed on the float-naive optimized path: callers
marshal S0/S1, the body read R0/R1).
```

<a id="note-21"></a>
## Note 21

```text
#739: static ABOVE sp_init under --shadow-stack-size — the sub-word
load/store arms previously BAKED the linmem offset as an un-relocated
MOVW/MOVT immediate (invisible to the #678 reloc-walking rebase AND to
the reloc-walking in-range oracle, which passed on the miscompile — a
vacuous gate, the #712-class lesson). Store/load through the above-SP
static after the shrink must match wasmtime, with .bss/.data mapped at
SEPARATE bases so a baked absolute offset cannot accidentally resolve.
```

<a id="note-22"></a>
## Note 22

```text
#1563: VCR-VER-003 now spans each static-data reloc at the access
width the backend PROVES from the final stream (8 only when unproven).
The objects that narrowing newly ACCEPTS — gale's 1-byte constructor
guard before a packed neighbour, 1-byte accesses inside a staggered
overlap — are hand-linked (.text/.data/.bss at separate bases) and
run against wasmtime, call sequence by call sequence in one instance,
so a store through a narrowed reloc is observed by the loads after it.
```

<a id="note-23"></a>
## Note 23

```text
--native-pointer-abi has R11 = 0, so a wasm static is reachable only
through its __synth_wasm_data relocation. A constant address the
selector did not relocate (no stack-pointer global: every one above the
0xFFF fold limit, and every one on the i64/float/bulk arms) was baked
as `[fp, rX]` and read absolute `addr`. The i32 arms now fold and
relocate any static address (executed against wasmtime here, incl.
multi_segment_static_data.wat). Since RQ-91-NPAMODEL the non-folding
arms get the constant relocated by the module-level memory-0 decision
and are EXECUTED (RELOCATED rows); what it cannot relocate soundly is
refused with a named npa-* diagnostic and no object (counted, #1113
non-vacuity).
RQ-90-NPASHAPE2 (#1568 shape 2): a DYNAMIC access whose memarg offset
lands in the static region of a module with no stack-pointer global
refuses the WHOLE module (20 rows, plain and --allow-skipped-exports,
no object); the near miss and the stack-pointer twin execute against
wasmtime. RED at c20d37b2: the positive control compiles, exit 0.
```

<a id="note-24"></a>
## Note 24

```text
RQ-91-IMPGLOBAL (#1676): an imported global took a leading slot in the
selector's index space but not in the table producers, so every
defined global after one read its neighbour's slot (and, under
--native-pointer-abi, the stack-pointer rebase landed on the import).
Executed against wasmtime on the native-pointer, self-contained and
plain-relocatable paths; a function that reads an imported global must
refuse (IMPORTED-GLOBAL). RED at eab66646: 14 of 32 values wrong, 4
refusal legs silently compiled.
```

<a id="note-25"></a>
## Note 25

```text
RQ-91-NAMECOLL (#1698): every object builder resolved a called import's
symbol (its field name) among the object's OWN definitions, so an
import named like an export, a func_N label, __synth_globals, the
aarch64 funcref table or an __aeabi helper bound the call to that
definition, rc 0. Collisions now refuse; this executes the paired
control and the fixed label cases against wasmtime on ARM Thumb-2/A32,
RV32 and AArch64 and pins the undefined import symbols. RED at
52add192: 24 failures (5 x use_import() = 7 where wasmtime gives 42).
```

<a id="note-26"></a>
## Note 26

```text
RQ-91-MVDROP: an ARM function returns its wasm stack TOP (the optimized
path returned the last value PRODUCED, so `x; y; drop`, a trailing
store or local/global set, and the mem::take shape returned the wrong
value), a multi-result call is REFUSED (`call $two; drop` returned 20,
wasm 10), and a void call_indirect pushes no phantom result. Executed
against wasmtime on Thumb and A32 images and relocatable objects; the
111 wrong cells of d2094ca4 are pinned in the script (`--red`).
```

<a id="note-27"></a>
## Note 27

```text
#1574 / #1568: the v0.88 NPACONST before/after figures, re-derived from
a committed generator. 162 constant-address modules (19 access
families; shapes le_fff/gt_fff/gt_ffff/off_gt_fff in the nosp and sp
kinds, `sliver` only in spsliver; memory.* has no memarg so skips the
offset shapes: 73 + 73 + 16) under --native-pointer-abi, executed
against wasmtime. Pinned EXACT: 158 ok, 4 refused (the 4 GI-FPU-002
declines the matrix has always carried; 0 by an npa-* diagnostic), 0
wrong. RQ-91-NPAMODEL moved it from 99/63/59: the module-level
memory-0 decision relocates the constant on the non-folding arms
instead of refusing them (59 cells REFUSED -> ok, executed). RED on
the pre-fix f982481f binary: 81 WRONG, 75 ok, 6 refused; eab66646
measures 99/63/59 against this pin.
```

<a id="note-28"></a>
## Note 28

```text
#1580: WITH a stack-pointer global, a constant address plus a non-zero
memarg offset is relocated on its EFFECTIVE address (the offset is
folded into the constant), so the mixed split retargets it to the
region holding C+offset. 42 calls vs wasmtime (i32 / narrow / i64 /
f32 / f64 loads and stores, garbage registers and stack), plus 5
refusal rows for a constant routed through a local (offset leaving
the relocated part's region, or both parts relocated). RED on the
pre-fix 7e170d62 binary: exit 1.
```

<a id="note-29"></a>
## Note 29

```text
#1604 (RQ-90-NPASTRADDLE, the revived #1616 refusal): the mixed split
is not a contiguous image (reservation .bss, segments packed 4-aligned
in declaration order, globals after), so an access whose bytes span
two data regions is REFUSED (255 rows: reservation->segment,
segment->gap/padding/segment, overlap x const/offset/local/run-time
base x loads/stores x i16..f64, plus memory.fill/copy). 88 calls still
execute vs wasmtime (garbage registers and stack; stores read back
byte by byte): 82 boundary-touching in-region calls plus 6 straddles
on the contiguous one-PROGBITS image (a segment below the base), which
must keep compiling. RED on main c20d37b2: 0 of 255 refused.
```

<a id="note-30"></a>
## Note 30

```text
RQ-91-NPAMODEL (#1672, #1568, #1604, #1661): memory-0 address
provenance decided once per module. One row per shape, executed vs
wasmtime or refused with its named diagnostic: the #1672 data-pointer
repro and a &'static str shape refused (`npa-data-pointer`), the
word-only near miss and gale's bump allocator (HEAP + OFF, plain and
with a pointer word in data) executed; #1568 arithmetic / select /
arithmetic local executed; MMIO base + run-time offset in a module
with no data (R2) executed on the native contract; #1604 arithmetic
straddle and computed bulk destination refused; data below the stack
pointer executed (positional and arithmetic) and its run-time offset
refused; #1661 software bounds refused; the R1 boundary rule: gale's
shape (a flag at the start of the segment after another) executed,
an end pointer compared in a loop refused (npa-end-pointer-compare),
also as `<`, as an i64 comparison and against an i64.const, and a
counter compared with a segment end; the same walk against an
interior constant executed; #1684: an i64.const naming a static,
compared with a static-derived pointer or reaching an address,
refused (npa-i64-static-const), four i64 controls executed.
RED on eab66646: 21 failures.
```

<a id="note-31"></a>
## Note 31

```text
#746 (the #739 residual): the i64/WIDE static-region arms — i64.load/
i64.store pair accesses plus the i64 narrow loads/stores (load8/16/32,
store8/16/32) — get the #744 relocation treatment instead of the loud
decline that skipped gale's gust:os log-emit function. i64 store/load
round-trips + narrow sign/zero-extend reads through an above-sp_init
static after the --shadow-stack-size shrink must match wasmtime
(unicorn, .bss/.data at SEPARATE bases). RED on v0.42.0 (compile
declines, nothing to emit) -> GREEN with the relocated arms.
```

<a id="note-32"></a>
## Note 32

```text
#757: the multi-chunk static-copy CONTROL (gale's gust:os v0.4.0
static-string copy shape). The triage claimed the #746 fix miscompiles
the head chunk's source ADDRESS relocation; six faithful shapes — incl.
the copy source/index LIVE ACROSS an internal `call` kept here — all
copy "gust:os up\n" correctly on 0.43.0. The oracle resolves the
R_ARM_THM_CALL relocation (the `bl` the copy loop is reached through)
and HARD-FAILS on any unhandled relocation type — an oracle that skips
the call relocation is a vacuous gate (the self-call masqueraded as a
miscompile). Guards that the call-crossing static copy stays correct.
```

<a id="note-33"></a>
## Note 33

```text
#757 v0.45 investigation: a RawVec-grow + memmove reconstruction of gale's
exact characterization (a >=9-byte static above wasm_data_base copied via a
bump-allocator memmove reached through a grow-call spill/reload). Seven such
faithful shapes ALL compile byte-correct vs wasmtime — the miscompile does
NOT reproduce from the issue text; it needs gale's exact loom.wasm/os-tl-cm3.o.
Kept as a regression guard that the RawVec-grow copy path stays correct.
```

<a id="note-34"></a>
## Note 34

```text
#740: the Thumb-2 B<cond>.W (T3) arm packed `halfword_offset >> 1`,
HALVING every conditional branch spanning > 254 bytes — gust_poll's
loop-head `br_if` to an outer block end landed mid-shape (spurious
state write + spurious calls on the empty-budget round). Minimal
loop-inside-block shape with wide exits, direct path (non-tail return
declines the optimized path, #500); return AND a linear-memory window
must match wasmtime. Anti-vacuous: FAILS if `poll` stops containing a
32-bit T3 conditional branch. RED on v0.42.0 (5/6 cases) -> GREEN.
```

<a id="note-35"></a>
## Note 35

```text
EST1206 (#1206): the optimized path resolves branch displacements by
summing `estimate_arm_byte_size`, a hand mirror of the encoder that
sized a loop condition's R8 `SetCond` 6 (encoded 10) and `cmp.w r8,#0`
2 (encoded 4) — every do-while `br_if` back-edge over them landed 6
bytes short, after the increment, and hung (exit 0). 8 exports (count-
up/down, const + param bounds, #1206's countdown, a `memory.size`
body — a second drift row — and an R7 control) x 80 vectors x
cortex-m3/m4/m4f/m7/m7dp/m55, self-contained default image, every
export asserted on the OPTIMIZED path, executed vs wasmtime under a
100k-insn budget so a hang is a FAIL. Red on main df847a16: 1595 of
3200 hang (five targets). The cortex-m55 leg was added by the v0.89.2
cold-review corrections: on the v0.89.1 tag's binary 1914 of 3840 hang
(319 of 640 on each of the six targets).
```

<a id="note-36"></a>
## Note 36

```text
#930: sibling of #740 on the SAME SC-5 sentence ("branch offset
calculation shall account for Thumb instruction alignment and variable
instruction widths"). The direct selector's End handler misattributed
a block-End inside an if-arm to the enclosing if, so the block's end
label was NEVER emitted and its `br` encoded as a `b #0` placeholder
landing on the second halfword of a 32-bit movw (labels.wast br /
br_if2 — silent wrong value, exit 0). Executes both labels.wast shapes
plus both if-edges and both br_if-edges under unicorn vs wasmtime on
BOTH ARM codegen paths (--relocatable direct + default optimized),
scratch registers seeded with a nonzero sentinel so a read of the
never-written condition register cannot green by lucky zero.
RED on 47f8ab84 (14/16 vectors, both paths) -> GREEN with the fix.
The compile-time half of SC-5's discharge is validate_branch_targets
(arm_backend.rs): any branch target outside the instruction-start set
of the final stream is a hard compile error, not silent garbage.
```

<a id="note-37"></a>
## Note 37

```text
#406 (VCR-MEM-002 phase 1): N wasm memories = N DISTINCT native base
regions. Memory 0 keeps the runtime R11 base; memory k > 0 is
addressed via its own __synth_wasm_data_<k> symbol at the base of the
object's .synth.wasm_mem_<k> reservation section. The oracle maps the
two memories at DISTINCT unicorn bases (far apart, so residual
aliasing faults or mismatches — never accidentally correct) and checks
store-both aliasing discriminators, memory-1 init-data peeks (pre-#406
those segments were silently DROPPED), sub-word round-trips, and
per-memory size/grow against wasmtime multi-memory. RED on v0.42.0
(the object has no per-memory region — every memory aliased R11);
GREEN with the per-memory lowering. The decline matrix (self-contained,
native-pointer-abi, shadow-stack, riscv/aarch64, cross-memory copy,
wide accesses, non-const segment offsets) is the cargo test
crates/synth-cli/tests/multi_memory_406.rs.
```

<a id="note-38"></a>
## Note 38

```text
RQ-62-MEMISOLATE (#1145): the RED leg of gale's two-tenant isolation
kill-criterion — tenant A's one-past-its-page store LANDS in tenant
B's adjacent region under a no-MPU harness (wasmtime first proves the
spec TRAPS the same store), plus the #1145 region-table structural
pins (__synth_mem_{count,size_N} SHN_ABS exact, __synth_mem_base_1 at
the region base, NO __synth_mem_base_0) and the envelope pins
(mask still loud-skips the memory-1 access via #952; mpu still
refuses naming the criterion; since #1619 software is ACCEPTED and
both tenants' out-of-region accesses stop on the guard's UDF). The GREEN leg — the write FAULTS
with MPU regions programmed from the table — is unicorn-inexecutable
(no MPU model) and runs on gale's Renode M4 platform / STM32G474RE.
RED pre-#1145 (no region table, refusal pointed at closed "#406
phase 2") -> GREEN with the emission.
```

<a id="note-39"></a>
## Note 39

```text
RQ-91-MPUENFORCE (#1145): the `--emit-memory-facts` sidecar gale's
MPU gate consumes (synth emits no MPU programming; gale's verified
switch is the only writer). Every legitimate access of every #1145 /
#1619 / #1622 multi-memory fixture, executed and attributed by PC to
its func_N body, must be in that body's emitted memory set; the sets
must equal the source oracles' hand-written tables; a mutated sidecar
must red; the object is byte-identical with and without the flag; the
bounds equal the object's own symbols; --mpu-layout pads and refuses
by name. RED on eab66646 (the flag does not exist).
```

<a id="note-40"></a>
## Note 40

```text
RQ-89-MEMLAYER6 (#1145): --native-pointer-abi on a MULTI-MEMORY ARM
--relocatable module, layered per memory (memory 0 native, memory k a
wasm offset via __synth_wasm_data_<k>; the CLI provenance pass keeps
memory-k constants inside memory 0's window raw and picks memory 0's
stack pointer). Executed against wasmtime (multi-memory + custom page
sizes) with every section at a distinct non-adjacent base, an
access-region ISOLATION hook, both memories compared byte for byte,
gale's (pagesize 1) byte extents + region table, the opt-in
--embedder-copies-carry-no-pointers assertion (accepted and correct on
a Canonical-ABI adapter module; a module VIOLATING it must diverge),
and nine loud
refusals. RED at 7e170d62 (refused at the gate); the no-layering lift
(RQ-88-MEMLAYER5) diverges on 34 of 43 calls and accepts all 4 layering refusals.
```

<a id="note-41"></a>
## Note 41

```text
RQ-89-MEMLAYER6 (#1145): multi-memory BULK memory on ARM --relocatable
— memory.copy across memories (0->k, k->0, k->k, j->k) and
memory.fill on memory k, the ops `meld --memory multi` lowers a
Component Model boundary to — with AND without --native-pointer-abi.
A meld-adapter-shaped fixture (tenant memory 0, supervisor memory 1,
args copied 0->1, transformed, result copied 1->0) and a three-memory
fixture, executed against wasmtime; every access is attributed to its
FUNCTION by PC and only the adapter (two copies and a call) may touch
both memories. RED at 7e170d62: every fixture fails to compile (the
adapter is loud-skipped, rc 1 via #952).
```

<a id="note-42"></a>
## Note 42

```text
MEMK64 (#1622): the i64 load/store family on a NON-DEFAULT memory
(i64.load/store at align=4 and natural, load8/16/32_s/u,
store8/16/32) at gale's offsets 0/8/16/24/28/48/108 — the 12 accesses
in gale's fused supervisor domain — under --native-pointer-abi AND the
plain embedder path, on (pagesize 1) byte extents and 64 KiB pages,
cortex-m3/m4f/m7. Memory 1 is seeded from its own data segment and
BOTH memories are compared byte for byte with wasmtime after every
call; every access must land inside memory 1's region. RED at v0.89.0
dd2b791a: every fixture fails to compile (the memory-k i64 decline).
Every call also checks R4-R11, SP and the caller's frame are
preserved, and four functions touch i64 ONLY through memory 1 (six
live pairs that spill, six through locals, select, a call result).
Potency: swapping the two words of the memory-k i64 store reds 2796
of the 5484 full-fixture calls (v0.89.1 measurement). Dropping the
#1622 width-inference unwrap makes rev6 refuse on every full leg, and
(RQ-90-MEMKFIXTURE, #1654) the gale-min/paged-min legs, which hold
ONLY the minimal `local.set (i64.load 1 ..)` / `local.get` shape,
compile at rc 0 and fail 192 of their 240 calls by VALUE.
```

<a id="note-43"></a>
## Note 43

```text
MEMKBULK (#1619): under --safety-bounds software an out-of-bounds
memory.fill / memory.copy / load / store on a NON-DEFAULT memory traps
(inline UDF) BEFORE writing a byte — each side checked against its own
memory's size, memory k against the region table's __synth_mem_size_k.
Three memories of three different sizes (64 KiB, a (pagesize 1) 5,376 B,
128 KiB), every memory compared with wasmtime after each call AND a
canary band after each memory's end watched; a trap counts only on the
guard's UDF. RED at c20d37b2: both software legs are refused at
compile. Seven planted mutants (R10 instead of the size symbol, no
overflow trap, dst side only, HS->HI, halved access width, no
load/store guard, the native-pointer refusal removed) each red it.
```

<a id="note-44"></a>
## Note 44

```text
MEMKFLOAT (#1673): f32/f64 load/store on a NON-DEFAULT memory k lower
through the i32/i64 memory-k arms plus memory 0's bit-exact VMOV.
cortex-m4f (f32) and cortex-m7dp (f32+f64), software/none x plain/npa,
vs wasmtime driven through bit-carrying twins: NaN payloads (sNaN
included) bit-exact, unaligned and boundary addresses, every memory's
image and a canary past each end after every call; under software an
OOB store traps on the UDF with ZERO bytes written. Plus decline parity
(m3/m4f/m7 decline the memory-k twin with memory 0's exact text) and
mask's loud-skip. RED at 617e440b: 0 of 1666 compiled. Mutants (guard
against R10, width-1 guard, store before guard, scope unwrap removed)
each red it.
```

<a id="note-45"></a>
## Note 45

```text
#758: the DEFAULT self-contained `--cortex-m` image (no --relocatable,
no native-pointer ABI) must SHIP active memory-0 data segments. Before
the fix `.linear_memory` was NoBits and the reset path had no copy loop,
so every load from an initialized region read 0 (silent miscompile of
any string/lookup/const table). The fix appends the segment bytes to
`.text` as a flash ROM image and copies ROM->RAM in Reset_Handler (crt0
`.data` init), copy dst = the same optimized_linmem_base() the functions
address. The oracle fills RAM with a pattern (inits must come from startup),
executes the REAL reset path, and checks two segments at distinct
offsets, a byte load mid-segment, an unaligned segment, and a zero-init
region (must stay 0). RED on v0.43.0 (4/5 read 0) -> GREEN.
```

<a id="note-46"></a>
## Note 46

```text
#275: the DIRECT reachable call graph must EXECUTE on the self-contained
--cortex-m image (no --relocatable, no loader). Only `entry` is exported;
it calls two non-exported helpers, one of which calls a third — result
8*x+8 depends on the whole transitive `call` closure being compiled in
and every internal BL patched to the emitted callee. Runs the DEFAULT
image (its own Reset_Handler startup) on unicorn vs wasmtime for 7
vectors; an unreachable helper is confirmed absent (closure, not
emit-all). The reachability walk is #235 (v0.11.28) — this is the missing
EXECUTION gate.
```

<a id="note-47"></a>
## Note 47

```text
Non-vacuity: a SEPARATE probe binary (feature `exports_only_275_probe`,
NEVER in the default/release build) exposes an `EXPORTS_ONLY_275=1` env
hatch that reverts to the pre-#235 exports-only drop (non-exported
reachable callees removed). `entry`'s BL then becomes an external
relocation and the builder degrades to a link-me ET_REL object with no
Reset_Handler — NOT self-contained. The gate MUST go RED, proving it
catches the historical #275 drop. `! ...` because RED = expected here.
The probe binary goes to a distinct target dir so it never shadows the
default binary the GREEN steps use.
```

<a id="note-48"></a>
## Note 48

```text
#406/#739-cluster coverage WIDENER: multi-chunk / multi-segment static
data across BOTH the self-contained (--cortex-m) and --relocatable
paths, segments at varied offsets — low, an UNALIGNED segment
straddling a 4 KiB internal page boundary (0x1000), an overlapping
later-wins pair, a HIGH segment near the top of a 2-page memory (0x1FF0,
approaching the globals boundary), and a long multi-word ROM->RAM copy.
Self-contained side runs the REAL reset path on RAM filled with a pattern (a dropped/
short/mis-based copy — the #758/#746/#739 family — reads 0 and goes
RED); relocatable side maps memory 0 at R11 with an embedder-populated
init image and .text far away (baked-absolute offsets fault). Ground
truth is wasmtime. WIDENS coverage only — #757 stays OPEN (blocked on
the reporter's reduced module); a divergence here is a real find.
```

<a id="note-49"></a>
## Note 49

```text
#757: gale's EXACT fused os-tl node (loom.wasm) — the real miscompile that
7 synthetic reconstructions could not reproduce (PR #772). Three active data
segments overlap at linmem 0x100000; the #354 reloc retargeting bound the
string source to the wrong (first, stale) overlapping segment. This oracle
reconstructs runtime linmem (segments applied in order, later-wins) and
asserts every static-data reloc reads the runtime-correct byte. RED on the
pre-fix binary (seg_0+8 reads 0x02, runtime owns 'g'); the permanent
regression fixture the synthetic shapes provably don't cover.
```

<a id="note-50"></a>
## Note 50

```text
VCR-VER-761: the self-contained --cortex-m full-page linmem view could
OVERLAP the R9 globals table at the top of SRAM — a store to the top of
the first page silently ALIASED a global slot (the R9 base was placed at
R11_base + memory_size, forgetting the #687 0x100 function-visible gap).
This boots the REAL self-contained image from reset under unicorn:
overlap_probe stores 0xDEADBEEF at mem[0xFF00] then reads global 0 (init
0xABCD). RED pre-fix (0xDEADBEEF vs wasmtime 0xABCD); GREEN with the fix
(R9 based at func_visible + memory_size, above the page ceiling). Runs
BOTH stack layouts (--stack-layout=low does NOT sidestep the overlap).
```

<a id="note-51"></a>
## Note 51

```text
VCR-DEC-001 (epic #242, the North Star's first foothold): the
SYNTH_GRAPH_ALLOC whole-function graph-colouring allocator SPIKE. Gates
three properties on the ARM corpus: (1) flag-OFF ≡ the frozen goldens
(the GOLDEN trick — the spike is byte-invisible when off), (2) flag-ON
APPLIES on ≥2 fixtures and the UNCONDITIONAL VCR-RA-003 validator returns
Consistent on every applied function (observed via SYNTH_RA003_VERBOSE —
the acceptance oracle validating the new allocator's REAL output), and
(3) NO SILENT DRIFT / NO GROWTH. v0.53 widened the spike to colour
ACROSS if/else joins (increment 2), so applied functions now genuinely
DIVERGE from the shipping bytes and the old "flag-ON ≡ flag-OFF
corpus-wide" claim — which made execution correctness TRANSITIVE — is
retired. What replaces it: a fixture the allocator did NOT apply to must
stay byte-identical (no drift through a decline path), an applied one
must not GROW its .text, and ≥2 fixtures must actually diverge or
increment 2's reach has regressed. Byte-only compare — needs pyelftools
ONLY (no unicorn/wasmtime).
```

<a id="note-52"></a>
## Note 52

```text
VCR-DEC-001 increments 2+3 (#242): EXECUTION-gate the DIVERGENT bytes the
join- and call-aware colouring now produces. This is NOT redundant with
the byte differential above: increment 1's correctness followed
transitively from byte identity, and increment 2 broke that.
`validate_cfg_rewrite` — the pass's own CFG-lifted trace-equality oracle
— SHARES the CFG shape with the pass it validates, and #872 is the
standing lesson that a validator can share its pass's blind spot, so the
new bytes get EXECUTED: unicorn runs the flag-ON image and compares
return value + linear-memory window against wasmtime, over every join
shape the allocator reaches (real if/else, if-without-else, desugared
block+br_if, early return, counted and data-dependent loops, two-level
br_if). PROVEN non-vacuous by MUTATION: emptying `cfg_exit_observable`
(the exit contract the pass and its validator SHARE) while removing the
churn bias that masks it emits code leaving the return value in the wrong
register — validate_cfg_rewrite AND VCR-RA-003 both ACCEPT it and only
this gate catches it (16 wrong results).

Increment 3 (v0.54) adds the CALL shapes and the same argument applies
with MORE force: the AAPCS contract (`liveness::call_effect`) is SHARED
by the pass and the validator on purpose (two hand-maintained copies
would be the VCR-ORACLE mirror-pinning failure mode), so neither can
catch an error IN the contract. Both halves are executed — the CLOBBER
half (a value live across a `bl`, incl. self-recursion) and the ARGUMENT
half (5/6/7-argument callees that pack each argument into its own nibble,
register AND stack). Likewise proven non-vacuous by MUTATION: emptying
`call_effect`'s clobber set makes the colourer home a cross-call value in
R0-R3; `validate_cfg_rewrite` accepts it and only this gate fails it.

Increment 4 (VCR-REACH-001, v0.55) adds the i64 register-PAIR shapes and
the argument is the same a third time: `liveness::pair_effect` is SHARED
by the pass, `validate_cfg_rewrite` and the ABI observable contract, so
none of them can catch an error IN the model. Proven non-vacuous by
MUTATION, and this one is the sharpest of the three: deleting the
EARLY-CLOBBER interference edges (`pair_early_clobber`, the obligation a
defs/uses pair structurally cannot express) lets the colourer coalesce
`I64Ldr`'s `rdlo` onto a `base` the second `LDR` still re-reads —
`validate_cfg_rewrite` ACCEPTS all 7 functions, VCR-RA-003 reports
Consistent on all 7, the ABI observable contract passes all 7, and ONLY
this gate fails (3 wrong values). Three static instruments green, one
execution instrument red.

The awk asserts the NON-ZERO check count, a non-zero engaged-function
count, the ≥4 engaged CALL-shape floor AND increment 4's two floors —
≥4 engaged i64-PAIR functions and ≥2 of them containing a REAL i64 shift
expansion (detected in the emitted bytes). Exit 0 alone is not trusted,
and a run where the allocator stopped reaching one of these classes
would pass every comparison while leaving that whole class ungated.
Field positions under -F'[=/ ]':
  $3/$4 CHECKS, $6 ENGAGED, $8 CALLSHAPES, $10 PAIRSHAPES, $12 SHIFTSHAPES
```

<a id="note-53"></a>
## Note 53

```text
#798/#879: the RV32 active-data-segment FULL-BOOT oracle — found
un-wired in the same #879 audit as the gpio gate. clang+lld build a
bare-metal riscv32 firmware from synth's object + generated startup/
linker script; unicorn boots it FROM _reset so the record-copy loop
(declaration order => later-wins) is what initializes linear memory;
result vs wasmtime. The script LOUD-fails on missing tools (never a
skip) and this wiring is pinned in claims.yaml
(SYNTH-MATRIX-RV32-DATA-SHIP).
```

<a id="note-54"></a>
## Note 54

```text
#1168 (RQ-63-WASTCLOSURE): the .wast INPUT PATH skipped the #235
reachable-callgraph closure and compiled exports only — a non-exported
callee was never built and three of four backends shipped the object
with a dangling `func_N` at exit 0 (the self-contained census leg
silently flipped to a link-me ET_REL). This oracle proves, per backend
leg, that the object is COMPLETE (helpers defined, unreachable helper
absent, zero UNDEF), LINKABLE (a REAL link: arm-none-eabi-ld for
ARM/A32, ld.lld for RV32 and aarch64 — both installed above) and
CORRECT (the linked image executes under unicorn vs wasmtime). Placed
here, after the lld install, because the links are hard failures.
```

<a id="note-55"></a>
## Note 55

```text
#1565 (RQ-89-RELOCSINGLE): `--relocatable` on the ARM single-function
path (`-n` / `--func-index`) was silently ignored — exit 0, an ET_EXEC
image with its own Reset_Handler that no host linker accepts. Per leg
(cortex-m3/m4/m7 Thumb-2 + cortex-r5 A32, x `-n a` / `--func-index 1`
/ `-n entry` with a non-exported callee): ET_REL, no Reset_Handler,
the export defined global, 0 UNDEF, a REAL arm-none-eabi-ld link
(installed above; a missing linker is a hard failure), and the linked
export executed under unicorn vs wasmtime. Red against the pre-fix
binary at the first leg.
```

<a id="note-56"></a>
## Note 56

```text
Non-vacuity, the OTHER half of #1168: the SAME probe binary + hatch
(`EXPORTS_ONLY_275=1`, built above) reverts the .wast merge to its
pre-fix exports-only behaviour, and the harness then asserts that the
generalized "not placed in this object" refusal fires on EVERY leg —
clean exit, the #1168 reason, no object written. #1102's gate keyed on
the DECLINED set and so could not catch a never-compiled callee. Not
routed through oracle_run.py: this mode emulates nothing by design
(see ORACLE_WIRING.md, "not routed" table).
```

<a id="note-57"></a>
## Note 57

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
RQ-63-RVGLOBAL (#242): RV32 WASM globals — the same full-boot shape.
synth emits the globals as a `.data` `__synth_globals` image reached
via `la` HI20/LO12_I relocations; only a REAL link + boot makes that
observable, so clang+lld link the object against synth's generated
startup/linker script, unicorn boots from _reset (the startup's own
.data copy seeds the globals) and 23 export executions across three
fresh boots are compared against a wasmtime instance carrying the
same state. RED on v0.62 (every global.get declined). Declares
`emulations >= 26` (3 boots + 23 calls); the floor pin above moved
by exactly that.
```

<a id="note-58"></a>
## Note 58

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
