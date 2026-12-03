# ci.yml notes: job `aarch64-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#538: the host-native A64 backend, oracle-gated per milestone. EXECUTE
every covered op's emitted A64 `.text` under unicorn (UC_ARCH_ARM64) and
diff vs wasmtime ground truth — the "third backend = third oracle"
property: m1 integer core, m2 full i32+i64 ALU, m3 scalar floats
(NaN-ordering compares, promote/demote, converts, reinterprets), m4 the
#709 boundary table (domain-guarded trapping trunc: every case where
WASM traps must TRAP under emulation, in-range must match bit-exactly)
+ min/max NaN/±0 matrix + copysign. #851 added div/rem (SDIV/UDIV+MSUB
with WASM ÷0 + INT_MIN/-1 trap guards, execution-verified), popcnt (SIMD
CNT/ADDV), and f64<->i64 reinterpret. v0.54 L2 completes the SCALAR float
surface — rounding (FRINT), f32/f64 load/store (bounds-checked), i64->
float converts, and the DOMAIN-GUARDED trapping i64-target truncations —
so the decline-matrix probe moved on to the STRUCTURAL declines. v0.54 L3
then landed call_indirect + globals and v0.55 L6 (VCR-A64-CF-001)
`br_table` + value-carrying block/loop/if. RQ-57-A64PARAM (#851) then
landed PARAM HOMING, which moved "local.set on a param" off the list —
what replaced it is the narrower FLOAT-param residual, now asserted from
BOTH directions (a non-leaf float param, and a LEAF function that writes a
param), because the home-slot model is single-register-file. So what the
probe asserts today is: bulk memory, SIMD, a `br_table` past 16 targets or
with value-carrying targets, a block type with params / multi-value
results, the table/global structural declines, and a FLOAT param in any
function that homes. Each
entry LEAVES this list the day its lowering lands — asserting a decline
for a capability that now ships is the same doc-honesty defect as claiming
one that does not.
Pinned to ubuntu-24.04 (v0.88, #1564): on the ubuntu-26.04 image that
ubuntu-latest began rolling to on 2026-10-21 this job's apt toolchain
changed underneath it (qemu-user-static has no candidate; the newer
arm-none-eabi-ld rejects an interworking reloc). Unpin when the job is
ported to 26.04 — tracked as its own issue.
```

<a id="note-2"></a>
## Note 2

```text
A REAL linker for arm64-linux (ld.lld), clang for the freestanding C
harness (`-target aarch64-unknown-linux-gnu`, no sysroot needed),
llvm-objcopy for the RQ-65-FUNCN binding red-first control (func_N
re-globalized in both objects must bring the #1180 collision back),
and qemu-user so the linked image ALSO runs under an ELF loader +
syscall layer that is not the oracle's own.
```

<a id="note-3"></a>
## Note 3

```text
NOTE the quoting: an UNQUOTED step name containing " #" is truncated by
YAML at the comment marker, so 14 other steps in this file all display
as bare "Run" in the Actions UI — which makes a red oracle job hard to
attribute. Quoting keeps this one legible. (Sweeping the other 14 is a
separate, purely cosmetic change; not done here.)
```

<a id="note-4"></a>
## Note 4

```text
Every export WRITES one of its own params — the shape that
loud-declined before param homing. Includes `cond_write_param`, whose
param is written only on ONE branch: that shape did NOT decline, it
SILENTLY MISCOMPILED (the read-before-write param heuristic demoted the
param to a zero-init local), so the oracle is the only thing that
catches it. NON-VACUITY: assert a non-zero emulation count and the
summary verdict, so a harness that compiled nothing cannot pass
silently. `set -euo pipefail` (not bare `pipefail`, which would leave
the step's status as the LAST command's) makes the script's own
non-zero exit fail the step (#890).
```

<a id="note-5"></a>
## Note 5

```text
RQ-91-A64BELOW (#1740): dead code after a transfer may pop BELOW its
frame's entry height (wasm's polymorphic stack); lowering it popped the
live values beneath out of the selector's model — a debug panic, a
release `binop underflow`. Dead code is now skipped. Executes the
#1740 below-entry shapes and every #1691 dead-arm shape on AArch64,
bit-exact vs wasmtime; the br_table decline set is pinned exactly.
```

<a id="note-6"></a>
## Note 6

```text
RQ-89-IMPSIZE (#1584, and the imported-memory residual of #1339):
an IMPORTED memory 0 was sized from the DEFINED-memory list, so an
imported-only module compiled rc=0 with memory 0 = 0 bytes on RV32
and AArch64 (memory.size 0; AArch64 trapped in-bounds loads) and
one page on self-contained ARM whatever the import declared, and an
imported `(pagesize 1)` skipped the page-size refusal. Six limits
shapes x seven legs, every accepted leg EXECUTED against wasmtime
(the import satisfied with exactly its declared minimum); the RV32/
AArch64 refusal of an import whose limits do not pin its size must
name #1584. Red-first: 41 disagreements on d4c0b232. Lives in this
job because it is the one that already installs wasmtime + unicorn
+ pyelftools and builds the default (riscv-featured) synth.
```

<a id="note-7"></a>
## Note 7

```text
A WebAssembly COMPONENT was decoded as ONE flattened core module
(`Parser::parse_all` descends into every nested module): rc=0 on
every backend, exporting internal interfaces, omitting declared
ones, leaving internal wiring undefined, and binding `g` to the
WRONG body (2 under unicorn vs 101 from wasmtime's component
runtime). Five component shapes x six modes (+ the .wat input) must
now REFUSE naming #1191 and `meld fuse`, writing no output; the
declared interface is derived from wasmtime's component type. The
CORE-module controls (shape 4's twin and its frozen meld 0.9.0
fused module) still compile and EXECUTE to wasmtime's values.
Red-first: `--expect-red` passes on 6b697bcf (35 red cases, 5
symbol-table mismatches, g() = 2). Lives here because this job
installs wasmtime + unicorn + pyelftools and builds the default
(riscv-featured) synth. `set -euo pipefail` per #890.
```

<a id="note-8"></a>
## Note 8

```text
The VCR-SEL-005 third-backend closes: select (CSEL/FCSEL) incl.
NaN/-0 carry, wrap/extends with POISONED upper argument bits (the
AAPCS64 x-view hazard), drop/nop, fixed-memory size/grow parity
against a min=max module (growth failure is spec-forced there).
```

<a id="note-9"></a>
## Note 9

```text
synth EMITS the globals region (a `.data` image carrying the decoded
initializers) and reaches it `adrp`+`add :lo12:` — no base register,
no precondition. The harness places `.text` and `.data` on DIFFERENT
pages and resolves the relocations itself, so a wrong page delta or
lo12 lands on the wrong bytes. NON-VACUITY: assert a non-zero check
count (a harness that compiled nothing would otherwise pass silently)
AND the summary verdict. `set -euo pipefail` (not bare `pipefail`,
which leaves the step's status as the LAST command's) makes the
script's own non-zero exit fail the step (#890).
```

<a id="note-10"></a>
## Note 10

```text
A64's `blr` is TOTAL; WASM §4.4.8 is not. All three traps must fire
exactly where wasmtime traps — and the structurally-DUPLICATE type
must NOT trap (the direction an "always trap" lowering would hide).
NON-VACUITY: assert non-zero counts in BOTH directions, so a run that
only trapped (or only returned values) fails, plus the summary
verdict. `set -euo pipefail` makes the script's own non-zero exit fail
the step (bare `pipefail` would leave the status as the last command's
— the #890 class).
```

<a id="note-11"></a>
## Note 11

```text
The #1017 contract end to end: an imported function becomes a GLOBAL
STT_FUNC SHN_UNDEF symbol under its wasm FIELD name, with the CALL26
(direct call) resp. JUMP26 (table trampoline) relocation binding to
it — read from the SYMTAB via pyelftools, never disasm text. The
harness then acts as the host linker (places .text, appends its own
A64 definitions of the imports, resolves every relocation) and runs
the result under unicorn against wasmtime-first expected values,
including the still-must-TRAP out-of-range table cases. DECLINE
HONESTY leg: a loud-declined LOCAL callee must still refuse with the
#1013 exit-1 naming the symbol — the externals allowlist is
imports-only. NON-VACUITY: both value and trap counts asserted
non-zero; `set -euo pipefail` per #890.
```

<a id="note-12"></a>
## Note 12

```text
The largest aarch64 corpus blocker in RQ-62-REACH's census (77
modules): every value-stack entry is a caller-saved temp, so a call
with anything below its args used to loud-decline. v0.63 spills the
entries below the args around the `bl`/`blr`. The harness links the
object against ITS OWN host callee, which overwrites x9..x17 and
v16..v23 with named canaries before returning, so a missing reload
is a WRONG VALUE (and a canary value NAMES the register); every
non-contract GP register is seeded, and callee-saved x19..x28 + SP
are asserted intact after each run — the #1093 "returned an
uninitialised register" class cannot pass as a value match. Shapes:
a GP / i64 / f64 value below a local, import, nested, double,
3-deep, call_indirect, store and value-carrying-block call, plus the
still-must-TRAP out-of-range table index. DECLINE HONESTY leg: the
float-result, >8-arg and #1093 block-param refusals still fire.
NON-VACUITY: value AND trap counts, refusals, and callee-saved
checks asserted non-zero; `set -euo pipefail` per #890.
```

<a id="note-13"></a>
## Note 13

```text
The four classes the VCR-SEL-005 third-backend parity gate listed as
Err(reason). The soundness-critical one is TRAP_TRUNC_I64: A64
FCVTZ{S,U} SATURATE where WASM §4.3.3 TRAPS, so the harness runs a
FULL boundary table (both sides of ±2^63 / 2^64, the nearest float
inside/outside each bound, ±0, ±inf, NaN) and requires every trap
case to ACTUALLY TRAP. Rounding is compared bit-exactly over a
halfway table, which is what makes the "FRINTN is ties-to-EVEN"
claim real rather than assumed.

ANTI-VACUITY (#890). `set -euo pipefail`, NOT bare `pipefail`: with
pipefail ALONE the step's exit status is that of the LAST command, so
an oracle that printed FAIL and exited 1 still went GREEN. `-e` is
what makes the failing pipeline abort the step — and it is stated
explicitly here rather than left to the runner's default shell flags.

The verdict is then taken from the script's OWN summary line, not
from exit 0 alone, and the counts are asserted non-collapsed: an
oracle that quietly stops exercising anything — or that loses the
out-of-range half of the #709 boundary table, which is this gate's
entire purpose — must go RED.
```

<a id="note-14"></a>
## Note 14

```text
The two largest entries in the mechanically-derived aarch64 decline
complement, now lowered. `br_table` is a compare-and-branch CHAIN, so
a wrong destination is a wrong RESULT: the harness walks the index
lattice per table (every arm, the index AT the bound, one OVER it, and
0xFFFFFFFF — which a SIGNED compare would mis-dispatch, since WASM
reads the index UNSIGNED), and puts a LOOP HEADER in the same table as
a forward block end so a wrong branch DIRECTION shows up as a wrong
trip count. The value-carrying frames are driven down BOTH edges of
every join, including a frame containing a `bl` — the one soundness
claim (a call cannot clobber a live reconciliation slot) that nothing
else executes.

ANTI-VACUITY (#890). `set -euo pipefail`, NOT bare `pipefail`: with
pipefail ALONE the step's exit status is the LAST command's, so an
oracle that printed FAIL and exited 1 still went GREEN. The verdict is
then taken from the script's OWN summary line, and the counts are
asserted NON-ZERO in both outcome classes — an oracle that stopped
trapping (or stopped returning values) must go RED. The relocation
count is asserted too: the harness APPLIES the `R_AARCH64_CALL26`
relocations itself, and if they vanished the calls would become
self-branches and the clobber claim would go untested while the gate
stayed green.
```

<a id="note-15"></a>
## Note 15

```text
The CONTAINER increment's host-independent half. For the fixture and
every `.wat` under scripts/repro + tests the aarch64 backend accepts,
BOTH containers are emitted and `.text == __text`, `.data == __data`,
the symbols (under Darwin's `_`) and the relocation SET (CALL26/
JUMP26 -> BRANCH26, PG_HI21 -> PAGE21, LO12 -> PAGEOFF12) must be
IDENTICAL, and the acceptance decision must AGREE — the writer lays
Mach-O around the ELF plan, and this is the outside check that it
does. The identity mutation control (a bit flipped in __text must be
reported) runs here too. Linking with the macOS host linker and
EXECUTING against wasmtime needs an arm64-Darwin host and runs in
`macho-host-link-native`; on this runner that leg is an explicit,
printed skip and the counters below say what DID run.
NON-VACUITY: >= 100 byte-identical modules (the sweep ran, not just
the fixture), zero disagreements, the mutation verdict and the
driver floor `compiles >= 100`; `set -euo pipefail` per #890.
```

<a id="note-16"></a>
## Note 16

```text
The arm64-Linux host-library CLAIM, end to end: the `--relocatable`
object is linked by a REAL host linker against a generated
freestanding C harness (the import `host_add` defined in C, `x28`
set once in `_start`, `-ffixed-x28`), the image is checked
(ET_EXEC/EM_AARCH64/SYSV, 0 undefined, 0 .rela), and EXECUTED —
under unicorn with the Linux loader's semantics, and under
qemu-user (REQUIRE_QEMU=1: an independent loader + syscall layer;
its absence is RED, not a skip). Every value is wasmtime-first.
RED-FIRST built in: an EM_ARM object, an elf_x86_64 emulation and
a missing import must each be REFUSED by the linker by name, and a
bit flipped in the linked image must be a reported mismatch.
RQ-65-FUNCN (#1180): TWO synth objects — the fixture plus a second
module defining its own func_1 / __synth_globals / __synth_func_table
— must link UNAIDED and the co-linked image must EXECUTE (23 values
from both objects vs wasmtime); the binding red-first control
(func_N re-globalized by llvm-objcopy in both objects -> the #1180
`duplicate symbol: func_1` RETURNS) is REQUIRED here, not skipped.
NON-VACUITY: executions, refusals, qemu runs, co-link runs, the
binding control and the mutation verdict are all asserted;
`set -euo pipefail` per #890.
```

<a id="note-17"></a>
## Note 17

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
