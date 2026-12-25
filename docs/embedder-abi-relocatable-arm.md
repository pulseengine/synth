# The embedder ABI for `--relocatable` on ARM Cortex-M (#1131)

This document states the complete register and layout contract between a synth
`--relocatable` (ET_REL, host-linked) ARM object and the embedder/harness that
links and runs it. Every fact below is **derived from the code that emits it**,
cited as `file:line` (line numbers as of the commit that landed this document;
the symbol names beside them survive drift). The load-bearing facts are
additionally pinned in `claims.yaml` (`SYNTH-EMBEDDER-ABI-RELOCATABLE-1131`),
so a change to the emitter that invalidates a sentence here turns the
`claim-check` CI job red instead of silently orphaning this page.

Scope: the `--relocatable` Cortex-M (Thumb-2) and Cortex-R5 (A32) path only.
`--relocatable` **forces the direct instruction selector**
(`select_with_stack`) for every function. It is also the default for images
(RQ-93-OPTOFF); the optimizing path needs `--optimize` and is never used on
host-linked objects, because it materializes an *absolute* linear-memory base
instead of using a register (`crates/synth-backend/src/arm_backend.rs:887-892`,
routing at `:991`; `CompileConfig::relocatable` doc,
`crates/synth-core/src/backend.rs:124-133`). Everything below describes what
that selector and the ARM encoders actually emit. `--native-pointer-abi`
changes the geometry (linmem base 0, statics via `__synth_wasm_data`); its
geometry is otherwise out of scope here, but the rules that decide which
memory-0 values are wasm statics are an embedder contract and are stated in
[`--native-pointer-abi`: memory-0 address provenance](#--native-pointer-abi-memory-0-address-provenance-rq-91-npamodel-v091).

**A call to a function import selects this contract without the flag.** A
module that calls an imported function cannot be a self-contained image:
nothing in the image defines the import. So `synth compile` compiles every
such module on the ARM backend exactly as `--relocatable` does — the object
is byte-identical to the `--relocatable` one — whether or not the flag is
given, and with `--cortex-m` too. It says so at WARN level (`module calls
imported function(s) ... produces a relocatable object`). The call must be
one the compile retains: a module whose function imports are declared but
never called, or called only from a function that no export, table entry or
start function reaches (the compile drops such a function), references no
external symbol and is still compiled as the self-contained image. Everything in this document then applies: the register
contract, the initialization obligations and their refusals, the
`call_indirect` table layout. Before v0.92 the output was already an `ET_REL`
object, but its functions were compiled for the self-contained image and gave
wrong values (#1696, #1755, #1699, #1758). The single-function path
(`--func-name`/`--func-index` without `--relocatable`) builds an image holding
one function, so it refuses a function that calls an import or another
function.

## The register contract

| Register | Meaning | Who sets the register | Who chooses the value | Category |
|---|---|---|---|---|
| **R11** (`fp`) | Linear-memory (memory 0) base address | Embedder, before any export runs | Embedder | (b) chosen |
| **R10** (`sl`) | Linear-memory (memory 0) size **in bytes** | Embedder, before any export runs | Embedder (constrained, see below: **at least the module's declared initial size**, an obligation under `--safety-bounds software` — "The R10 floor") | (b) chosen |
| **R9** (`sb`) | Globals-table base address | Embedder, before any export runs | Embedder | (b) chosen |
| **R12** (`ip`) | Encoder scratch — clobbered freely by emitted code | synth | synth | (a) fixed |
| **SP** | AAPCS stack | Embedder (entry SP per AAPCS) | Embedder | (b) chosen |
| R0-R8, LR | AAPCS argument/result/scratch + callee-saved per AAPCS | — | — | (a) fixed (AAPCS) |

The *assignment* of R9/R10/R11 to these roles is **(a) FIXED by synth** — the
embedder cannot pick different registers. The *values* they hold are
**(b) CHOSEN by the embedder**; synth adapts because every access is
register-relative (that is the whole point of the relocatable path).

**ARMv6-M (`--target cortex-m0` / `cortex-m0plus`, #1301, #1741).** The same
assignment holds: R11, R10 and R9 keep these roles. Two rows differ. synth
writes **no R12** on ARMv6-M: its scratch there is R7, which it saves and
restores like any callee-saved register. And synth allocates no R8. Today
no ARMv6-M function reads R9, R10 or R11 at all, because linear memory and
globals are refused on that target; an import call is a plain AAPCS
`bl <field>` with at most four argument words. Set the three registers
anyway, with ARMv6-M instructions: `synth verify-embedder --target
cortex-m0` (below) refuses a boot shim that still uses an ARMv7-M encoding.

### Where each fact comes from

- **R9/R10/R11 are reserved — never allocated, never written.** The register
  allocator's universe is R0-R8 only
  (`ALLOCATABLE_REGS`,
  `crates/synth-synthesis/src/instruction_selector.rs:107-125`; the
  `index_to_reg` contract at `:127-147` states `result != R9/R10/R11`).
  Emitted function code *reads* them and never writes them; the prologue
  saves only `{R4-R8, LR}`
  (`crates/synth-synthesis/src/instruction_selector/select_with_stack.rs:174-185`).
  Encoder expansions may not borrow them as scratch either — that was the
  #1021 defect class, and `scripts/repro/expansion_canary_gate_1021.py`
  (CI-wired) executes every rule-emitted expansion under canaries and pins the
  unguarded-clobber set at EMPTY.
- **R11 is the linear-memory base.** Every memory-0 load/store is emitted
  R11-relative: `[R11, #imm]` when the effective offset folds
  (`select_with_stack.rs:2575`, `:2690`), `[R11, Rindex]` otherwise
  (`generate_load_with_bounds_check` /
  `generate_store_with_bounds_check`,
  `instruction_selector.rs:7108-7215` — `MemAddr::reg_imm(Reg::R11, ...)`).
  Wasm address `a` lives at machine address `R11 + a`. There is no other
  base: the object carries **no data relocations** for memory-0 accesses.
- **R10 is the memory-0 size in bytes.** Read by exactly three emission
  classes:
  1. `memory.size` — a right shift by **log2 of the memory's DECLARED page
     size** (Thumb-2: `crates/synth-backend/src/arm_encoder.rs:3849-3894`;
     A32: `:1756-1782`), i.e. bytes → declared pages. For the default 64 KiB
     page that is `LSR rd, R10, #16`, byte-identical to every release before
     v0.83. For `(pagesize 1)` (#1441, honoured on `--relocatable` only) the
     byte count IS the page count, so it emits `MOV rd, R10` — a shift of zero
     is NOT an LSR in either encoding (A32 `shift5=0, type=01` means shift BY
     32), and the encoder refuses any shift it cannot encode rather than
     emitting a wrong word;
  2. the bulk-memory bounds guards (`memory.copy`/`memory.fill`,
     `select_with_stack.rs:7282-7295` — "addresses are R11-relative; R10 =
     size in bytes");
  3. every per-access guard under `--safety-bounds software|mask`
     (`InstructionSelector::software_bounds_guard` and
     `mask_effective_address`, `instruction_selector.rs` — mask mode derives
     `size-1` from R10 per access, #651). The software guard has two forms,
     and one of them ASSUMES a lower bound on R10: see "The R10 floor" below.
  `memory.grow` **never writes R10**: it is emitted as a constant `-1`
  (`MVN rd, #0`, `arm_encoder.rs:3834-3846` Thumb-2, `:1780-1785` A32) —
  memory cannot grow, so R10 is constant for the life of the process.
- **R9 is the globals-table base.** `global.get`/`global.set` are emitted as
  `LDR/STR [R9, #slot_offset]`
  (`select_with_stack.rs:5637-5666` get, `:5722-5822` set; i64 globals are a
  register PAIR at `[R9, off]` / `[R9, off+4]`, `:5533`).
- **R12 is clobbered.** It is the encoder's sanctioned scratch
  (`instruction_selector.rs:109-114`): indexed accesses lower to
  `ADD ip, addr, #off; LDR/STR rd, [R11, ip]`, and constant/VFP helpers use
  it too. The embedder must treat it as dead across any call into the object
  (ordinary AAPCS caller-saved discipline already implies this).

## Timing and preservation

**All three of R9, R10, R11 must hold their contract values before the first
export is entered, and the embedder may set them once.** Reasons, both
checkable:

1. Emitted code never writes any of them (allocator universe above; verified
   by the expansion canary gate, and empirically by disassembling emitted
   objects — the audit in `scripts/embedder_abi_audit_1131.py` decodes
   every function and asserts zero writes to R9/R10/R11), with one exception:
   signed 64-bit division and remainder (`i64.div_s`, `i64.rem_s`) use R9 for
   a short time and restore it before the operation ends. The audit's inputs
   contain neither. `synth verify-embedder` looks for writes to R9 and
   therefore refuses a correct object that contains one of the two.
2. Anything the object calls *out* to must preserve them because they are
   AAPCS callee-saved registers (v6+ of the AAPCS makes R9 platform-reserved,
   which is exactly how synth uses it): stock `arm-none-eabi` libgcc AEABI
   helpers (`__aeabi_f2lz` etc.) comply, and any function the embedder links
   in must comply too. An embedder callback that clobbers R9/R10/R11 without
   restoring them breaks the contract — that is the one way "set once" can
   fail, and it is the caller's bug, not a per-call re-establishment
   obligation.

Per-call re-establishment is therefore unnecessary but harmless.

**Interrupts.** Do not call a wasm function from an interrupt handler unless
the handler first saves R9, R10 and R11, sets them to their contract values,
and restores them afterwards. They can hold other values when the interrupt
arrives: host or library code may be using them, and so may wasm code during a
signed 64-bit division or remainder.

**Host functions.** A host function called from wasm must return with R9, R10
and R11 unchanged. If it calls a wasm function itself, the three registers must
hold their contract values at that call.

Setting the registers does not make a module safe to re-enter. The handler and
the interrupted code share the same memory, globals and wasm stack.

On RV32 the same holds for `s11`: before a wasm function is called from an
interrupt handler, `s11` must hold the memory base. synth never changes it, but
interrupted host code may have.

**`--safety-bounds mask`:** R10 must be a power of two and not zero. The mask
is `R10 - 1`, and any other value lets an address through to the wrong place.

**A self-contained Cortex-R5 image** has no start code. Set SP, R9, R10 and R11
before the first call.

## Region requirements

- **Linear memory (at R11):** the embedder must reserve at least the module's
  declared initial memory, `initial_pages x page_bytes` where `page_bytes` is
  the memory's DECLARED page size (65536 unless the module says
  `(pagesize 1)`, #1441), and R10 must state the reserved size in bytes. R10
  should be a whole multiple of that page size — the `memory.size` lowering
  truncates toward it, so a non-multiple
  under-reports and, worse, the software/mask guards would permit accesses
  into the fractional tail that `memory.size`-based module logic believes
  does not exist. With the default `--safety-bounds none`, nothing checks
  accesses against R10 at all (the CLAUDE.md compliance envelope; pinned by
  `SYNTH-SAFETY-BOUNDS-DEFAULT-ENVELOPE`) — an OOB access reads/writes
  whatever sits at `R11 + addr`.

### The R10 floor: `R10 >= declared initial size` (an obligation under `software`)

**Under `--safety-bounds software`, R10 MUST be at least memory 0's declared
initial size in bytes** (`initial_pages x page_bytes`, the number the object's
safety manifest records as `embedder_r10_min_bytes`). Larger is allowed, as
before. Smaller is not merely "a smaller memory": it makes some out-of-bounds
accesses **not trap**.

Why. The guard of an access of `k = memarg offset + access width` bytes traps
iff `addr + k > R10`, in exact arithmetic. Its general form is

```
adds  ip, addr, #k      ; ip = addr + k
bcs   <trap>            ; the sum left 32 bits: out of bounds
cmp   ip, sl            ; addr + k  vs  R10
bhi   <trap>
```

and that form is right for ANY R10. When `k` is no larger than the declared
initial size, synth emits the shorter

```
sub   ip, sl, #k        ; ip = R10 - k
cmp   addr, ip
bhi   <trap>
```

which is the same condition **only if `R10 - k` does not wrap, i.e. if
`R10 >= k`**. synth knows `k <= declared initial size`; that R10 is at least
the declared initial size is what you provide. With `R10 < k` the subtraction
wraps to a huge value, every address passes the compare, and the access
reads or writes `R11 + addr` unchecked. Measured
(`crates/synth-oracle/tests/arm_bounds_guard_oracle.rs`): a one-page module
run with `R10 = 2` performs a 4-byte load at address 0 without trapping; the
same access in an object compiled under no floor traps.

`<trap>` is one `udf #0` per function, placed after its last instruction;
both branches are not taken on an in-bounds access.

What is and is not under the obligation:

- **It applies to** an ARM `--relocatable --safety-bounds software` object
  whose memory 0 is DEFINED by the module, compiled without
  `--native-pointer-abi`. Its manifest carries `embedder_r10_min_bytes`.
- **It does not apply when the manifest has no `embedder_r10_min_bytes`**: an
  imported memory 0 (the module does not state its size to the ARM backend),
  `--safety-bounds none|mask|mpu`, a self-contained image (R10 is set by
  synth's own startup). Those objects contain only the general form.
- **Accesses larger than the floor** (`k` above the declared initial size)
  keep the general form in the same object, and so does a `k` between 4096
  and the floor that the `adds` encodes as an immediate.
- **Memory k > 0** (`__synth_mem_size_k`, #1619) always gets the general
  form. `__synth_mem_size_k` IS memory k's declared size, a link-time
  constant synth itself emits, so nothing is asked of you there.
- **R10 never changes** (`memory.grow` returns -1 and writes nothing), so
  meeting the floor once, before the first export, meets it for good.

This was already implied by "reserve at least the declared initial memory and
state the reserved size in R10" above, and `--proven-safe` elisions have
always relied on the same floor (scry proves accesses in bounds against the
declared minimum). It is now load-bearing on every guarded access, so it is
stated, recorded and checked: `synth verify-embedder --safety-manifest`
(below) refuses a boot shim that sets R10 below it.
- **Globals table (at R9):** size is the sum of the module's global slot
  widths — 4 bytes for i32/f32, 8 for i64/f64, 16 for v128, laid out densely
  in declaration order (`global_slot_width` / `global_slot_offset`,
  `instruction_selector.rs:6752-6777`, #643). Slot offsets are compile-time
  constants; an i64 slot is two word accesses at `off`/`off+4`.
  The order is the FULL wasm global index space: imported globals take the
  leading slots (with their own widths), then the defined globals. synth
  binds no imported global's value, so a function that reads or writes one
  is refused (`IMPORTED-GLOBAL`, RQ-91-IMPGLOBAL, #1676); an unreferenced
  import only positions the defined globals after it.
- **Alignment:** 4-byte-align both R9 and R11. The globals lowering emits
  word `LDR/STR` at `R9 + 4k` and its stated requirement is word alignment
  (`instruction_selector.rs:6770`: "word alignment is all the paired
  `LDR`/`STR` lowering requires"). For R11, a 4-aligned base keeps every
  naturally-aligned wasm access naturally aligned on the bus; synth never
  checks the base, so a misaligned base "works" only on cores configured to
  tolerate unaligned word access (UNALIGN_TRP clear) — do not rely on that.
- **Disjointness is the embedder's job.** The linmem region, the globals
  table, and the stack must not overlap. synth validates this **only on the
  self-contained image path** (`validate_linmem_globals_disjoint`,
  `crates/synth-core/src/static_data_addr.rs:465`, called from the Cortex-M
  image builder); on `--relocatable` nothing checks your layout.
- **Stack:** plain AAPCS — the embedder owns placement and size;
  `--stack-layout` is refused with `--relocatable` precisely because "the
  linker/harness owns the layout" (`resolve_stack_layout`,
  `crates/synth-cli/src/main.rs:1554-1576`). Functions need their frames
  (locals + spill area + outgoing args) on SP; there is no shadow-stack or
  split-stack machinery on this path.

  **synth will tell you the size — ask for it with `--emit-stack-depth`**
  (#1341). You still own placement, but you no longer have to guess the
  number:

  ```
  $ synth compile module.wasm --target cortex-m7 --relocatable --all-exports \
      --emit-stack-depth -o module.o
    Stack: wrote module.o.stack.json (4 bounded, 0 declined, deepest 120 B) — synth-stack-v1
  ```

  The `synth-stack-v1` sidecar lands at `<output>.stack.json`, beside the
  object, the same way `--emit-wcet`'s does. Read the entry whose `name`
  matches the export you call:

  ```json
  { "schema": "synth-stack-v1", "module": "module.wasm",
    "exports": [ { "name": "controller#step", "status": "bounded", "bytes": 120 },
                 { "name": "func_0",          "status": "bounded", "bytes": 8 } ] }
  ```

  Two notes on reading it. The array is named `exports` but carries **every**
  compiled function, exported or not — match on `name`, do not assume the
  export is first. And an export name containing `#` or `@` is carried
  through **verbatim**, in the sidecar and in the ELF symbol table alike, so
  `controller#step` is the key you look up (this is *not* affected by the
  `@`-in-export-names hazard described below, which is about linking, not
  about this file).

  **What the number is.** A MAX over the direct call tree, derived by walking
  the **emitted instruction stream** and tracking the running SP delta at every
  instruction boundary (`crates/synth-backend/src/stack_depth.rs`). It counts
  the callee-saved `push`, any `vpush` of the VFP half, the `sub sp` frame, and
  transient `PUSH`/`POP` inside encoder expansions. It is a maximum, not a sum:
  a callee invoked a thousand times in a loop costs its frame **once**, because
  frames are popped between calls.

  **Objects built with v0.71.0 to v0.92.0: the number can be too small.** Those
  versions counted the registers that an i64 division, remainder, rotate or
  `popcnt` pushes and pops again as 0 bytes. Measured on v0.92.0 for Cortex-M3,
  Cortex-M4F and Cortex-M7, the executed peak was above the reported number by
  48 B (`i64.div_s`, `i64.rem_s`), 36 B (`i64.rem_u`), 32 B (`i64.div_u`), 28 B
  (`i64.rotl`, `i64.rotr`) and 12 B (`i64.popcnt`). Recompile with a later
  version and read the number again. They also declined every function with a
  float operation (`unknown-sp-move`), which is now bounded.

  **The number can be above the real peak.** It adds a callee's depth to the
  deepest point of the caller, also when the caller is less deep at the call,
  and it counts code that never runs. Interrupts are not in it; see "What you
  must still add on top" below.

  **Do not compute this yourself from the object.** Summing every
  `sub sp, #N` — the obvious reading — is wrong in the dangerous direction:
  it misses the callee-saved push entirely, and misses every function whose
  frame size is 0, which emits no `sub sp` at all while still consuming 8 or
  24 bytes. On the shipped fixture `scripts/repro/stack_depth_branch_1341.wat`
  that method yields 96 B against a true **120 B** — a 20 % UNDER-report. (The
  immediate is also printed in hex, so a `#[0-9]+` regex silently reads `#0x20`
  as 0.)

  **An absent number is information, not a gap.** When synth cannot prove a
  bound it says so per export and never emits a lower bound, because a silent
  lower bound would reproduce exactly the corruption this flag exists to
  prevent:

  ```json
  { "name": "top", "status": "declined", "reason": "call_indirect" }
  ```

  The reasons are `recursion` (a cycle in the direct call graph), `call_indirect`
  (the callee set is not statically known), `external-call` (a direct call to an
  import, whose frame is code synth did not emit), `callee-unbounded` (a decline
  propagates up), and `unknown-sp-move` (an SP movement the walker cannot price).
  A `declined` export means **you** must bound that call tree; it does not mean
  the module is unsafe.

  **WHAT YOU MUST STILL ADD ON TOP — synth cannot see it.** This number covers
  the frames synth itself emits. It does **not** include the exception frame
  your core pushes on entry to an interrupt, anything your ISRs then use, or
  nesting between them. The stack-depth pass has no model of interrupts at
  all; it walks the instruction stream and nothing else.

  Splitting MSP/PSP does **not** remove this from your budget, which is the
  part that is easy to get backwards: on Cortex-M the exception **stacking**
  uses whichever stack pointer was active, so if synth's export is running on
  a task stack (PSP) the hardware frame — 8 words, or 26 with FP context
  stacking enabled — lands on **that** stack. Only the handler body then runs
  on MSP. So a task stack must budget synth's number plus at least one
  exception frame, plus a tail-chained or late-arriving one if your priority
  configuration allows it. So:

  > **region size ≥ synth's number + your worst-case interrupt/nesting
  > allowance**, not synth's number.

  Sizing the region to the reported bytes exactly re-creates the original
  #1341 failure — a correct result followed by a corrupted neighbour — with
  the extra hazard that the number now looks authoritative. If your export
  runs on a task stack, size the **task**, and remember that a bound is a
  worst case over the call tree, not an observation like DWT or stack
  colouring.

## Initialization obligations (the three `--embedder-*` promises)

Emitted code assumes, before any export runs:

- **Linear memory cleared**: every byte of memory 0 is 0 before the data
  segments are written. Wasm guarantees 0 for memory the module never wrote,
  and code relies on it. The object has no section for memory 0 and prints no
  message about this, so your start code must clear the whole region, also
  after a warm reset and before each new start of the module. (A self-contained
  image has the same gap: its start code copies the data segments and globals
  and clears nothing else. Clear RAM before you start it.)
- **Active data segments applied**: each segment's bytes at `R11 + offset`
  (declared by `--embedder-data-init`; without the flag a data-carrying
  module refuses, `crates/synth-cli/src/main.rs:344-358`).
- **Globals seeded**: each global's evaluated initializer at
  `R9 + slot_offset` (declared by `--embedder-global-init`; without the flag
  a module with nonzero/non-const initializers refuses, `main.rs:361-376`).
  All-zero initializers need no seeding beyond a zeroed table.
- **Start function run** (declared by `--embedder-runs-start`, P3-BUILTINS
  I0, #1046): see the next subsection. Without the flag a module with a
  `(start ...)` section refuses on this path (#1046).

The first two flags are byte-invisible in the object — they convert a refusal
into an acknowledged contract; nothing in the artifact can verify the embedder
kept the promise. The observed failure mode for a broken promise is zeros (or
whatever the region holds), not a trap.

### The start function: `--embedder-runs-start` (#1046)

WASM Core §4.5.5 runs a module's start function at instantiation, before any
export is callable. A relocatable object has no startup of its own, so
without the flag synth refuses such a module (#1046): the start function's
code would not be in the object, and nothing would call it. With
`--embedder-runs-start` the object compiles the start function (and every
function it calls) and defines it as the GLOBAL `STT_FUNC` symbol
`__synth_start`, at the start function's address and size, beside any export
name it already has (meld's `_initialize`, for example) and beside its
file-local `func_N` label. The contract:

**The embedder MUST call `__synth_start` exactly once per instance, after
R11, R10 and R9 hold their contract values and after the data segments and
globals above are in place, and before any export runs.** It is an AAPCS
function taking no arguments and returning nothing; it may call imports and
clobbers what any export may clobber. Calling it twice re-runs the module's
initialization, and not calling it leaves every export reading the state the
start function was meant to establish.

Unlike the first two flags, this one changes the object: it adds the one
`__synth_start` symbol and, when the start function is reached from nothing
else, its body. Compiles without the flag are byte-identical to before. The
flag is REFUSED, with a message naming the reason, for a module with no
start section (there would be no symbol to call), an imported start function
(no body in the object), a self-contained image (the Cortex-M Reset_Handler
already calls the start function, #1017; an A32 image has no embedder), the
single-function path, a multi-module `.wast`, and the RISC-V and AArch64
backends (their contracts define no start symbol, so they keep the #1046
refusal). A start function the backend declines is refused too, even under
`--allow-skipped-exports`, because the object would lack the symbol the
embedder must call. The hosted execution oracle
(`crates/synth-oracle/tests/embedder_runs_start_oracle.rs`) calls
`__synth_start` and then the exports, and compares with kiln, which runs the
start function at instantiation.

## `call_indirect`, extra memories, symbols

- **`call_indirect` (modules that use it):** the host-linked path dispatches
  through the #650 R11 multi-table layout: the embedder links ALL funcref
  tables as one contiguous region of raw 4-byte code pointers **at
  `R11 + 0`** (table N at `R11 + sum(size(0..N)) * 4`), uninitialized slots
  as ZERO words, and — for heterogeneous tables — copies the object's
  `.synth.table_type_ids` section verbatim to `R11 + type_ids_byte_offset`.
  The full normative statement lives on
  [`CallIndirectGuards`](../crates/synth-core/src/wasm_decoder.rs)
  (`crates/synth-core/src/wasm_decoder.rs:164-230`). Note the consequence:
  the pointer region occupies the LOW BYTES of linear memory, so wasm
  addresses `[0, tables*4)` alias it — a module that both stores to low
  linear-memory addresses and uses `call_indirect` will corrupt its own
  dispatch table, and synth does not detect that on this path. (The
  self-contained path DECLINES this very collision, #717; the host-linked
  path inherits it as the embedder's layout responsibility.)
  `call_indirect` is not supported with `--native-pointer-abi` on this path
  yet: under that ABI the funcref table has no native placement, so a
  function containing one is refused (RQ-93-NPACALLIND).
- **Extra linear memories (k > 0):** addressed via their own
  `__synth_wasm_data_<k>` region symbol, which the linker/embedder places —
  R10/R11 are memory-0-only (`main.rs:3617-3627`, VCR-MEM-002 #406). A
  multi-memory object additionally carries the #1145 region table; the full
  contract — including the MPU obligation it exists for — is the
  "Multi-memory region table" section below.
- **Symbols:** every function is exported twice at the same address
  (`func_N` and, for exports, the wasm export name; under
  `--embedder-runs-start` the start function also carries the GLOBAL
  `__synth_start`, above; a module carrying meld's `pulseengine:async-edges`
  section adds the three `__synth_async_edge*` symbols, below); imported functions
  become direct `func_N` BLs rewritten to the wasm field name, resolved by
  the linker (`arm_backend.rs:517-520`, #197). That is the ONLY way an
  import is called: a direct AAPCS `bl <bare field name>` — arguments in
  R0-R3 then the stack, result in R0 (R0:R1 for an i64) — which may
  clobber R0-R3, R12 and the flags and must preserve R9/R10/R11. There is
  no dispatcher: no synth output references `__meld_dispatch_import`
  (#1699). A provider whose functions are not named like the fields (for
  example kiln-builtins' `__p3_task_return` for the field `[task-return]0`)
  exports an alias per field. A called import's field name
  must therefore be a symbol of its own: if it equals a name the object
  defines (an export, a `func_N` label, a `__synth_*` symbol), equals an
  external the object references for another purpose (an `__aeabi_*`
  helper), or is shared by imports from two different modules, the compile
  REFUSES and names the import and the symbol (RQ-91-NAMECOLL, #1698). It
  used to bind the call to the object's own definition. An import that is
  declared but never called emits no symbol and refuses nothing. Internal calls also carry
  `R_ARM_THM_CALL` relocations — an object whose every relocation is
  `R_ARM_THM_CALL` is the expected shape. Read the symbol table by section
  TYPE (`SHT_SYMTAB`), not name: the ARM builder emits its symtab with an
  empty section name.
- **Keeping an export out of the link: `--local-export NAME` (#1726).**
  Every wasm export name is a GLOBAL symbol, so two objects that export the
  same name — every wit-bindgen core exports `cabi_realloc` and
  `cabi_realloc_wit_bindgen_<ver>` — fail a co-link with `duplicate symbol:
  cabi_realloc`. `--local-export NAME` (repeatable) binds that export name
  `STB_LOCAL` instead, in synth, so no `objcopy --localize-symbol` step is
  needed after it. The function is still compiled and placed, in-object
  calls and table slots still reach it (they relocate against `func_N` or
  the symbol by index), the locals-first order and `sh_info` stay right, and
  `.text` is byte-identical to the compile without the flag. It applies per
  NAME: another export name of the same function stays GLOBAL unless named
  too. The edit is recorded in the `--emit-provenance` sidecar
  (`"local_exports"`) and the `--sbom` metadata (`synth:local-export`).
  REFUSED, non-zero exit: a NAME the object does not export, `__synth_start`
  (the embedder must reach it), a set that would leave nothing GLOBAL to
  link against, a self-contained image, and the RV32 and x86-64 backends
  (the AArch64 writer supports it, [its ABI](embedder-abi-relocatable-aarch64.md)).
  Pinned by `crates/synth-cli/tests/local_export_1726.rs` (a real-linker
  co-link, red without the flag) and executed against kiln by
  `crates/synth-oracle/tests/local_export_1726_oracle.rs`.
- **Multi-result functions are not part of this ABI (#1450).** No return
  convention is defined for a function with more than one result, so synth
  refuses to emit one as an entry point: an exported multi-result function,
  or one that sits in a funcref table of a module that dispatches through
  it, is skipped with a `MULTI-RESULT function` diagnostic and the compile
  exits non-zero (the #952 rule; `--allow-skipped-exports` ships the object
  WITHOUT that symbol). Before this refusal the object returned only the
  function's LAST result in R0 (S0 for a float), exit 0. The same refusal
  applies on RV32 and AArch64. A multi-result function that is neither
  exported nor reachable through a table is not emitted by `synth compile`,
  and a call to one from inside the module is refused at the call site
  (by `synth compile`, and by the library `ArmBackend::compile_module`).

### The `@`-in-export-names hazard — UNSOLVED, work around it

Component-model export names keep the WIT name verbatim, including `:` `@`
`#` — and in GNU ARM assembly `@` begins a comment, so a C-side `__asm__`
rename label on such a name truncates SILENTLY mid-symbol; the assembler's
"garbage following instruction" does not point at the cause. **Do not use
the `@`-bearing name as an asm label.**

Two things that look like remedies and are not (both measured, #1132):

- **The `func_N` alias does NOT solve this across translation units.** It
  exists at the same address but is emitted `STB_LOCAL` — `nm --extern-only`
  lists only the `@`-bearing name, so an external `bl func_N` cannot resolve
  to it. That binding is DELIBERATE, not an oversight: `func_N` is named by
  per-object wasm function INDEX, and emitting it GLOBAL made co-linking two
  independently-dissolved synth objects fail with `multiple definition of
  'func_N'` — a real consumer-filed collision (#656). Re-globalizing the
  alias would trade this papercut for that one.
- **`-ffixed-*`-style flag discipline doesn't apply here either** — there is
  no flag; the truncation happens inside the assembler.

The load-bearing workaround is the consumer's own:
`objcopy --redefine-sym 'pulseengine:ns/iface@0.7.0#tick=your_c_name'` —
and ASSERT the rename landed (`nm | grep " T your_c_name$"`) rather than
trusting it; a silent no-op surfaces three steps later as an unresolved
reference.

## meld's async edges: `pulseengine:async-edges` (P3-BUILTINS I4, #1786)

meld describes each async-lower call between fused components (and, from
format version 3, each stream/future type a built-in names) in the wasm
custom section `pulseengine:async-edges`; its layout is meld's
(`meld-core/src/async_edges.rs`, versions 1, 2 and 3, frozen). A runtime on
the device (kiln-builtins, kiln-async) has no wasm to read it from, so the
relocatable object carries it. A module without the section gets none of
what follows, and its object is byte-identical to one compiled before this
increment.

### What the object carries (category (a) — FIXED by synth)

| section (ALLOC, read-only PROGBITS) | content | symbol(s) |
|---|---|---|
| `.rodata.pulseengine.async_edges` | the section payload, **byte for byte** as meld wrote it — synth defines no format of its own and re-encodes nothing | GLOBAL `STT_OBJECT` `__synth_async_edges` at its start (`st_size` = length); GLOBAL `SHN_ABS` `__synth_async_edges_size`, `st_value` = length |
| `.rodata.pulseengine.async_edge_fns` | for each edge, **in section order**, three 4-byte words: `[start, callback, return]` — 12 bytes per edge, 0 bytes for a section with no edge | GLOBAL `STT_OBJECT` `__synth_async_edge_fns` at its start (`st_size` = 12 × edges) |

Each pointer word carries an `R_ARM_ABS32` relocation (in
`.rel.rodata.pulseengine.async_edge_fns`) against the export's own
`STT_FUNC` symbol, so the linker writes the function's address — **with the
Thumb bit set** on a Thumb target (clear on A32). Edge *i*'s start adapter is
the word at `__synth_async_edge_fns + 12*i`, its callback `+ 12*i + 4`, its
return adapter `+ 12*i + 8`: the runtime indexes an edge by position and never
looks a name up on the device. The edge's names are still in the payload, and
each export also keeps its ordinary GLOBAL symbol (above).

Both sections are ALLOC so they survive into flash; place them with your
`.rodata` (a default GNU/LLVM script folds `.rodata.*` into `.rodata`). The
payload has no alignment requirement (meld's fields are LEB128 and byte-wide);
the pointer table is 4-byte aligned.

### What synth checks before it carries the section

The payload is parsed strictly against meld's three versions; the compile
REFUSES, naming the field, on: an unknown version, trailing or truncated
bytes, a LEB128 that is not minimal or does not fit 32 bits, a reserved
`flags` bit, `max_edges` ≠ `edge_count`, a zero capacity, an undefined
`param_kind`/`retptr`/`kind`/`memory_present` byte or result valtype, a
`type_count` ≠ 0 in a version 1 or 2 section, a non-power-of-two
`elem_align` (or one ≠ 1 for an untyped element), a non-empty v3 `adapter`
name (version 3 always writes it empty, so a name means a later format),
and a module carrying the section twice. Against the module, it refuses an
edge whose `(import_module, import_field)` is not a function import, an
edge whose start, callback or return export is not an exported function the
module defines, a type entry whose import is not a function import, and a
type `memory` outside the module's memory index space. An untyped
stream/future (`elem_size` 0, `elem_align` 1) is valid, and so is a
stream/future built-in import with no type entry (meld writes entries only for
byte-copyable elements).

An edge export the compile declined (for example under
`--allow-skipped-exports`) refuses the compile: an edge without its code is
not carryable. The section is read from the bytes given to synth, before
`--loom` or the #418 arena bind rewrite the module.

Every output that cannot carry the section REFUSES a module that has one,
rather than dropping it: the AArch64, RISC-V and x86-64 backends, a
self-contained image, the single-function path (`--func-index` /
`--func-name`), and a multi-module `.wast`. Both the Thumb-2 (Cortex-M) and
the A32 (Cortex-R5) relocatable objects carry it; the link check
(`crates/synth-cli/tests/async_edges_1786.rs`, rust-lld) is Thumb-2 only.

### What the embedder must arrange (category (b))

- Read the payload at `__synth_async_edges` (length
  `__synth_async_edges_size`) with a reader for meld's layout, and take edge
  *i*'s three entry points from the pointer table, never by name.
- Call those entry points with the same register contract as any export
  (R9/R10/R11 set, AAPCS arguments): they are ordinary compiled exports.
- Nothing here bounds-checks a type entry's `memory`/`elem_size` copies; that
  is the runtime's job, against `R10` (memory 0) or `__synth_mem_size_<k>`.

What this does NOT give you: no synth output runs the async protocol (no
scheduler, no subtask or waitable table), and the stream/future built-ins
are still ordinary imports bound by field name (above). A table-reached
built-in import (one that sits only in a funcref slot) still gets no symbol.

## The multi-memory region table (#1145, RQ-62-MEMISOLATE)

A `--relocatable` object compiled from a module with **more than one** linear
memory carries a per-memory region table — the link-time input from which the
embedder programs one MPU (or PMP) region per memory. Emission:
`build_relocatable_elf`, `crates/synth-cli/src/main.rs` (the
`RQ-62-MEMISOLATE` block after the `__synth_wasm_data_<k>` symbols).
Single-memory objects carry **none** of these symbols (byte-identical to
pre-#1145 output; pinned by `region_table_absent_on_single_memory_1145`).

### What the table is (category (a) — FIXED by synth)

| Symbol | Encoding | Meaning |
|---|---|---|
| `__synth_mem_count` | `SHN_ABS`, `st_value` = N | Total memory count, memory 0 included. |
| `__synth_mem_size_0` | `SHN_ABS`, `st_value` = bytes | Memory 0's declared initial size (`initial_pages x` its DECLARED page size — 65536 unless the module says `(pagesize 1)`, #1441). |
| `__synth_mem_size_k` (k ≥ 1) | `SHN_ABS`, `st_value` = bytes | Memory k's declared initial size, on the same rule. |
| `__synth_mem_region_k` (all k) | `SHN_ABS`, `st_value` = bytes | **The MPU-legal extent covering that memory** (#1441): the smallest power of two ≥ 32 that is ≥ `__synth_mem_size_k`. PROGRAM YOUR REGION FROM THIS, not from the size. Two symbols because one number cannot be true about both the declaration and the region: reporting only the rounded extent re-creates #1315's over-grant in miniature, and reporting only the declaration moves an unstated rounding obligation onto you — the class #1145 exists to prevent. Under the default page size the two already differ for any page count that is not itself a power of two, so this is emitted unconditionally rather than only under a custom page size. |
| `__synth_mem_base_k` (k ≥ 1) | offset 0 of `.synth.wasm_mem_k`, `st_size` = region bytes | Its **linked address** is memory k's region base, wherever your linker script places the section. |

`SHN_ABS` symbols are link-invariant values, not placed addresses — read one
from C as `(uint32_t)(uintptr_t)&__synth_mem_size_1`.

The sizes are **exact for the life of the process**: `memory.grow` on this
backend always returns `-1` (every memory is fixed), and memory k's
`memory.size` is lowered as the same constant — a region programmed from this
table can never need to move or grow.

**There is deliberately NO `__synth_mem_base_0`.** Memory 0's base is the R11
*value* the embedder itself chooses at runtime (the register contract above);
a link-time symbol for it would be a second copy of that truth which nothing
forces to agree with the register. Derive region 0 from the same address you
load into R11 — one source, no drift.

### What the embedder must arrange (category (b) — CHOSEN, constrained)

1. **Placement is yours, MPU legality is yours.** Since v0.68 synth emits
   `.synth.wasm_mem_k` with `sh_addralign` = its **MPU region size** — the
   smallest power of two covering the memory's declared size, never below the
   PMSAv7 minimum of 32 B (RQ-68-MPUHONEST, #1145) — so a linker honouring
   section alignment places it at a PMSAv7-legal base. (ARMv6-M's 256 B minimum
   region is not applied yet; it lands with ARMv6-M support, #1301.) **Why it
   matters, from gale's two-tenant run:** a misaligned base does not fail as
   "misaligned" — a verified MPU switch that refuses a table whose base is not
   size-aligned reads exactly like *this platform has no MPU*. Before v0.68 the
   fix was placing the section by hand, e.g.
   `--section-start=.synth.wasm_mem_1=0x20030000`; a linker script that places
   sections at explicit addresses still owns legality. **Alignment makes every
   placement *valid*, not every placement *fit*:** on a part without spare RAM
   the linker's orphan ordering can still overflow — gale relinked its 192 KiB
   STM32WB55 image without `--section-start` and lld placed the aligned
   `.synth.wasm_mem_1` ahead of the embedder's memory 0, overflowing RAM by
   64 KiB. On a RAM-constrained part, place `.synth.wasm_mem_k` explicitly
   (linker script or `--section-start`) relative to your own memory 0 and
   stack. **Watch memory 0's section too:** if you place a region-aligned
   memory 0 in `.bss`, its 64 KiB alignment raises the WHOLE `.bss` section's
   alignment and can push other runtime data past the end of RAM — gale moved
   memory 0 to a separate `.uninit` section. What each profile
   requires:
   - **PMSAv7 (Cortex-M3/M4/M7):** a region's size must be a power of two
     (≥ 32 B) and its base aligned to that size. A 1-page memory (64 KiB) is
     a power of two — place the section 64 KiB-aligned. A non-power-of-two
     size (e.g. 3 pages = 192 KiB) needs the next power of two (256 KiB
     region, base 256 KiB-aligned) with 8-slice SRD subregion disables — or a
     split across regions. Your linker script owns this; synth only
     guarantees the size symbol is exact.
   - **PMSAv8 (Cortex-M23/M33/M55/M85):** base and limit on a 32-byte
     granule; any 32 B-aligned placement of any of these sizes is legal.
2. **Region 0 covers what R10 states.** If you reserve more than
   `__synth_mem_size_0` for memory 0 (R10 larger, allowed), your MPU region
   must cover the RESERVED extent — the guards and `memory.size` believe R10.
3. **Disjointness, again yours.** `[R11, R11 + R10)` and every
   `[&__synth_mem_base_k, +__synth_mem_size_k)` must be pairwise disjoint
   (and disjoint from the globals table and stack). Nothing on this path
   checks your layout.
4. **Initialization.** A memory k with active data segments ships
   `.synth.wasm_mem_k` as PROGBITS (segment bytes at their offsets, rest
   zero) — your normal `.data` LMA→VMA startup copy must cover it before any
   export runs. A pure zero-init memory ships NOBITS — zero it like `.bss`.
   **On silicon, those initial contents are your startup's job, never the
   flasher's:** a PROGBITS `.synth.wasm_mem_k` addressed in RAM is folded by
   lld into an in-file RAM segment, and a debugger's `program … verify` then
   fails (gale's STM32WB55 run; Renode loads such a segment directly and
   cannot show this). Flash only the flash-addressed contents and let your
   startup copy the memory's bytes into RAM.
   Memory 0's segments remain the `--embedder-data-init` promise.
5. **Programming the MPU is yours, and it is a memory-safety control.** synth
   emits NO MPU programming on this path — the symbols above are the input to
   YOUR startup, not a claim by synth that isolation exists. To compile with
   `--safety-bounds mpu` you must pass **`--embedder-mpu`**, which states that
   obligation; without it `mpu` REFUSES on every ARM relocatable object (single
   and multi-memory), and on self-contained images, RV32 and AArch64 it refuses
   outright (RQ-68-MPUHONEST, #1284). The object is byte-identical to
   `--safety-bounds none`; the safety manifest records
   `"mpu_programming": "embedder"`. The MPU sees only the final address: a load
   or store with a constant offset adds it in 32 bits, so a pointer less than the
   offset below 4 GiB (a slightly negative one) wraps to the first bytes of the
   same memory and is not noticed. A large pointer reaches whatever lies at that
   address, including another linear memory or the stack, unless the MPU denies
   that region to the running code at that moment. `--safety-bounds software`
   traps in both cases.
   Status of the arrangement: embedder-programmed; containment demonstrated by gale on Renode and on STM32WB55 silicon (#1145).
6. **Grant regions per EXECUTION CONTEXT, not per tenant.** An MPU region is a
   property of whoever is running, not of a tenant. Enabling every
   `__synth_mem_base_k` region at once hands memory k to whatever executes —
   including tenant A — and an image built that way LOOKS isolated and is not
   (gale's first two-tenant attempt escaped exactly this way). Each context
   switch must grant only the memory of the tenant about to run.

### Facts for your MPU gate: `--emit-memory-facts`, `--memory-domain`, `--mpu-layout` (RQ-91-MPUENFORCE, v0.91)

**The decision, and who made it.** #1145 asked for synth-emitted MPU
enforcement. On 2026-11-08 gale, the embedder whose isolation model this is,
chose that the embedder obligation stays the enforcement: gale's verified
`switch_to_partition` and its `gust:mpu/regs` seam stay the ONLY MPU writer,
because synth is build-time and outside the flight TCB. So synth emits **no
MPU register writes, no init routine and no RBAR/RASR words** on any path —
the encoding belongs to the embedder's verified driver. What synth delivers
instead is FACTS, as data, for the embedder's own build-time gate.

**`--emit-memory-facts`** (ARM `--relocatable --all-exports`, multi-memory
only) writes `<output>.memfacts.json` (`synth-memfacts-v1`). The object is
byte-identical with or without the flag; the sidecar carries the object's
`object_sha256`, so a sidecar beside a rebuilt object is detectable. A sidecar,
not a section: a section would change the object's bytes, and a linker merges
or drops same-named non-alloc sections across inputs, losing per-object
attribution; and `--emit-wcet`/`--emit-stack-depth` are sidecars already.

| Field | Meaning | Source |
|---|---|---|
| `functions[].direct_memories` | memories this `func_N` body accesses itself | the memory index of every load/store/`memory.fill`/both sides of `memory.copy` — a static immediate in wasm, so exact |
| `functions[].direct_calls` | the body's direct callees (`func_N`, or `module.field` for an import): with `direct_memories`, the call graph, so you can place a context switch at any edge | |
| `functions[].direct_multi_memory`, `direct_domains`, `direct_spans_domains` | the DIRECT reading. **Role: the key for the supervisor-only assertion.** `direct_spans_domains` = this body itself touches memories of more than one domain, so it is an adapter and must be supervisor code, wherever its callers run | |
| `functions[].sits_in_domains` | the domains the function runs in: its own body's, or, for a body that touches no memory, the union of its callers' (it runs in their context); `[]` for such a body nothing calls | |
| `functions[].direct_call_indirect` | this body itself contains a `call_indirect` | |
| `functions[].memories` | the grant a context running this function needs IF no context switch happens below it: the body plus everything it can call | closure over the direct call graph |
| `functions[].via_call_indirect` | `memories` was widened to every memory because a `call_indirect` is reachable | stated, never folded in silently |
| `functions[].imports_called` | host functions reachable by direct call; their accesses are YOURS and are not in `memories` | |
| `functions[].multi_memory`, `domains`, `spans_domains` | the TRANSITIVE reading. **Role: the key for the reachability / boundary census.** A tenant entry that calls a supervisor adapter is `true` here — a TRUE finding: that tenant entry can reach supervisor memory, through the crossing listed in `cross_domain_edges` — and `false` in `direct_spans_domains` | |
| `cross_domain_edges[]` | one entry per CALL SITE whose callee's call tree reaches a domain the caller does not sit in: `kind`, `caller` (+ `caller_export`), `callee`, `site` (`function_index`, `op_index`, `wasm_offset`), `caller_domains` (its `sits_in_domains`), `callee_domains` (its transitive `domains`). `kind: import` — every call to a host function, always listed (it leaves the module; its accesses are yours, so `callee_domains` is empty). `kind: call-indirect` — callee unknown, treated as reaching EVERY domain, as the memory sets treat it. Cutting exactly these edges leaves every function's reach inside its `sits_in_domains`: allowlist them as the sanctioned crossings. Empty without `--memory-domain` | the decoded call ops and the sets above |
| `field_roles` | the role of each reading above, carried in every sidecar | |
| `memories[].size_bytes` | declared size, exact for the process's life | read back: `__synth_mem_size_k` |
| `memories[].pmsav7_region_bytes` | smallest PMSAv7 region covering it (power of two, >= 32 B) | read back: `__synth_mem_region_k` |
| `memories[].base` | `symbol` (`__synth_mem_base_k` in `.synth.wasm_mem_k`, k >= 1), `register` (`r11`, memory 0), or `native` (memory 0 under `--native-pointer-abi`: native addresses, statics in `__synth_wasm_data` when present) | read back from the symbol table |
| `memories[].section_align`, `section_bytes` | `sh_addralign` / `sh_size` of `.synth.wasm_mem_k` | read back from the section header |
| `memories[].pmsav7_subregions_enabled` | when a section is padded to a subregion granule and does not fill its region, how many of its 8 subregions it covers; `null` otherwise (set under `--mpu-layout pmsav7-srd`) | derived from `section_bytes` and the region |
| `memories[].pmsav8_granule_bytes` | 32: PMSAv8 (M33/M55) base and limit granule; any size is legal there, so nothing here assumes a power of two | |
| `not_covered` | what the facts do not cover, carried in every sidecar | |

Every bound is read back from the written object, never recomputed. The sets
come from the module and are cross-checked against the object before the
sidecar is written: the functions described are exactly the `func_N` bodies
the object defines, and a relocation in a function's own code against memory
k's base or size symbol (k >= 1) must find k in its `direct_memories` — a
disagreement refuses the compile. Memory 0 is not checkable that way (it is
R11-relative, and under `--native-pointer-abi` a relocation against its statics
can FORM a pointer a callee dereferences), so it rests on the execution oracle. Executed by `scripts/repro/memory_facts_1145_differential.py`: every
legitimate (wasmtime-non-trapping) access of every #1145, #1619 and #1622
multi-memory fixture, attributed by PC to its `func_N`, must be in that body's
`direct_memories` and in the called export's `memories`; the sets equal the
hand-written tables those oracles carry; a sidecar with one observed memory
removed reds. That is emulation (unicorn, which models no MPU) of the
SUFFICIENCY of the sets, not a containment result — containment is your MPU,
and its evidence is your Renode/silicon matched pair.

**`--memory-domain NAME=K[,K...]`** (repeatable, needs `--emit-memory-facts`)
names which memories each execution domain owns. A meld `--domain` maps to one
memory today; nothing assumes it. Every memory must belong to exactly one
domain — a map that leaves a memory out, or gives one to two domains, refuses.

**`--mpu-layout pmsav7|pmsav7-srd`** (opt-in; refuses on a single-memory
module, on a module that imports a memory, and on a memory no single region
covers) lays out every section synth places, `.synth.wasm_mem_k` for k >= 1,
as a legal PMSAv7 region. It composes with v0.68: the base alignment is
unchanged (already the region size); what moves is the section's SIZE.
`pmsav7` pads it to the whole region, so nothing the linker places after it
falls inside the region you program; `pmsav7-srd` pads only to the region's
subregion granule (region / 8, regions >= 256 B), and the sidecar's
`pmsav7_subregions_enabled` says how many low subregions to keep — e.g. a
3-page memory is a 256 KiB region with 6 of 8 subregions enabled, no padding.
`__synth_mem_size_k`, `memory.size` and the `software` guard still read the
DECLARED size. **Memory 0 is not placed by synth** (its base is your R11
value, or native under `--native-pointer-abi`): give its region the alignment
the sidecar states, and place it yourself.

**What none of this protects** (the compliance envelope, unchanged): an
out-of-bounds address of memory k can land in any memory, so a set is a
statement about legitimate accesses, not about where a bug can write; an
access between `size_bytes` and the region's end does not fault; an MPU fault
is not a wasm trap, and under `none`/`mpu` an out-of-bounds bulk op writes
in-region memory before it faults (a word at a time since #1828) — only
`--safety-bounds software` traps before writing; privileged code can always reach the PPB, including the MPU
registers, so a contained tenant must run unprivileged; the globals table, the
stack and `.text` are shared by every context and are not in the sets.

### Bounds checking memory k: `software` only (#1619, v0.90)

Until v0.90 **memory k > 0 had no bounds-check story on any profile** (#1145,
the finding that outranked the MPU headline): `--safety-bounds software|mask`
loud-skipped every memory-k access, because both guards read R10 — **memory
0's size** by the register contract — and memory k has no size register.

`--safety-bounds software` now guards memory k against **this table's own
`__synth_mem_size_k`**: every lowered memory-k op (the i32/i64 load/store
families, the f32/f64 loads and stores (#1673), `memory.fill`, `memory.copy`
in either direction) loads it through
an `R_ARM_ABS32` literal and runs memory 0's guard against it (always the
general form, see "The R10 floor"), trapping at the function's `UDF`. A bulk
op checks every side's whole range before its loop
writes a byte (`dst+len`, and `src+len` for a copy: overflow or `> size`
traps, `== size` is in bounds), so an out-of-bounds fill or copy writes
nothing, as WebAssembly requires. The memory-0 side of a cross-memory copy is
checked against R10, as memory 0's own bulk ops are. What this asks of you:
nothing new — the guard reads the number you already program region k from,
so map memory k at (at least) `__synth_mem_size_k` bytes, as before.

Still refused, loudly (the function is skipped and the module fails via
#952):
- `--safety-bounds mask` on any memory-k access: mask wraps an address with
  `AND size-1`, which needs a power-of-two size, and `__synth_mem_size_k`
  need not be one (`(pagesize 1)`).
- under `--native-pointer-abi`, `software` or `mask` on a module that touches
  memory 0 at all (v0.91, #1661): memory 0's pointers are native there, and
  R10 bounds no native pointer. This one is a MODULE-level refusal
  (`npa-software-bounds`), not a skipped function; a module that touches only
  memory k is accepted.

The default `none` emits no memory-k guard (byte-identical to before), and
`mpu` + `--embedder-mpu` is byte-identical to `none`: an out-of-bounds fill or
forward copy writes the in-region memory its loop reaches before it faults.
Since #1828 the loop moves four bytes per iteration (plain `LDR`/`STR`, at any
alignment, then a byte loop for the last `len % 4` bytes), so what is written
is every whole word below the first word that touches an out-of-region byte;
whether the in-region bytes of THAT word are written before the fault is the
core's behaviour for a faulting unaligned store, not something synth decides.
A range whose end wraps the 32-bit address space writes nothing, as before.
Only `software` gives a bulk op wasm's no-write trap. Pinned executable: `scripts/repro/memk_bulk_oob_1619_differential.py`
(in-bounds, end-exact, straddling, fully out-of-bounds and wrapping fill,
copy and load/store on memories of three different sizes, vs wasmtime, with
the bytes after each memory's end watched) and
`scripts/repro/mem_isolation_red_1145.py` (the landed cross-tenant write
under `none`; both tenants contained under `software`).

### With `--native-pointer-abi` (RQ-89-MEMLAYER6, v0.89)

`--native-pointer-abi` is accepted on a multi-memory module since v0.89, and
it is layered per memory rather than applied to all of them:

- **Memory 0 is native**, exactly as on a single-memory object: R11 is 0, its
  statics live in the `__synth_wasm_data` reservation (`.bss`, plus the
  retargeted `__synth_wasm_seg_K` init segments in `.data` on the mixed
  split), its stack-pointer global is rebased on read, and a memory-0 pointer
  crossing the host boundary is a NATIVE address.
- **Memory k > 0 is a wasm offset**, exactly as without the flag: every
  access is `__synth_wasm_data_<k> + addr`, its `.synth.wasm_mem_k` section,
  `__synth_mem_base_k` and `__synth_mem_size_k` are unchanged, and a
  memory-k pointer crossing the host boundary is a wasm OFFSET.

The compiler enforces the split with a module-level value-provenance pass
(`crates/synth-core/src/npa_multi_memory.rs`, run by the CLI before
selection): a constant inside memory 0's static window that may be used as a
memory-k address stays raw, memory 0's stack pointer is chosen only among
globals that never reach memory k, and a value that may be used as an
address in BOTH memory 0 and memory k — a constant, the stack pointer, an
export parameter or an import result — is REFUSED, naming it. The pass is
field-insensitive per memory (one node stands for everything stored in a
memory), so a module that moves memory-0 contents into a memory-k address
can be refused although no single value is actually shared; that refusal is
imprecision, and is named as such in the oracle. Executed against wasmtime,
with an access-region isolation hook, by
`scripts/repro/npa_multi_memory_1145_differential.py`.

Bulk memory across memories (v0.89, same lane): `memory.copy dst_mem src_mem`
(0->k, k->0, k->k, j->k) and `memory.fill` on memory k are lowered on ARM
`--relocatable`, with and without `--native-pointer-abi`. Each side resolves
against its own memory (memory 0 at R11, memory k at `__synth_wasm_data_<k>`),
and the copy loop (four bytes per iteration since #1828, with a byte tail)
picks its direction on the absolute pointers, so a same-memory copy is
memmove-correct at every overlap distance. Inline bounds checking of these ops:
since v0.90 (#1619) `--safety-bounds software` guards them against
`__synth_mem_size_k` (see "Bounds checking memory k" above); `mask` still
refuses every memory-k op. Under `--native-pointer-abi` the provenance pass charges each side
to its memory and lets the copied bytes flow between the two memories'
contents. Because it is field-insensitive, a module that stores pointers in
BOTH memories and copies across them can be refused although no value is
really shared. Executed by
`scripts/repro/multi_memory_bulk_1145_differential.py`.

#### `--embedder-copies-carry-no-pointers` — the Canonical-ABI assertion (opt-in)

The pass treats each memory's contents as one value, so a cross-memory
`memory.copy` joins the two memories' contents. A module that stores pointers
in BOTH memories (every Rust tenant and supervisor) and copies across them is
therefore refused by default, although no value is shared. The refusal message
names this flag.

- **What it asserts:** a cross-memory `memory.copy` never carries a value that
  is later used as an address in the DESTINATION memory. This is the Canonical
  ABI's own discipline: an adapter copies payload bytes and re-derives every
  pointer by allocating in the callee's memory, so a copied word is data there.
- **What synth does with it:** the provenance pass stops joining the two
  memories' contents at a cross-memory copy. Nothing else changes. A value that
  reaches an address in both memories by any OTHER route (a local, a call, a
  global, a store and load in one memory, a compare) is still tracked, and it
  is still refused. A same-memory copy is still tracked.
- **Who guarantees it:** whoever produced the copies. For a `meld --memory multi`
  fusion that is meld's adapter generator. For hand-written or other tooling,
  it is the integrator passing the flag. synth cannot check it.
- **If it is false:** a memory-0 pointer copied into memory k (or the reverse)
  keeps its source memory's representation. Memory 0's is native
  (`__synth_wasm_data + C`) and memory k's is a wasm offset. Dereferencing it in
  the destination memory SILENTLY reads or writes the wrong address, out of
  region or into another tenant. There is no trap: this is the failure the
  default refusal exists to prevent. `scripts/repro/npa_multi_memory_1145_differential.py`
  executes exactly that violation under the flag and requires it to diverge
  from wasmtime.
- The flag is refused without `--native-pointer-abi`, where it would mean
  nothing.

Region 0 under this flag is not the R11 value (R11 is 0): it is the linked
`__synth_wasm_data` reservation plus the `.data` section that holds the
retargeted init segments and `__synth_globals`. `__synth_mem_size_0` still
reports memory 0's DECLARED bytes, which is what an embedder sizes a region
from; the `.bss` reservation itself can be smaller (it covers the used
extent).

### Conformance properties `verify-embedder` COULD check (named, not built)

Stated so the obligation does not go ungated by omission (the #1131
lucky-conformance class). On the **final linked image**, statically checkable
from the symbol table alone:

- every `__synth_mem_base_k`'s linked address is size-aligned for a PMSAv7
  region covering `__synth_mem_size_k` (or 32 B-aligned under a declared
  PMSAv8 target), and
- the `[base_k, base_k + size_k)` regions are pairwise disjoint.

NOT statically checkable, same class as the R11-value question the
register-contract check already names as unseeable: whether the boot code's
`MPU_RBAR/RASR` writes actually program regions matching this table, and
whether region 0 matches the R11/R10 values boot establishes. Those are
execution properties — the two-tenant fault criterion on Renode-M4/silicon is
their gate, not a disassembly scan.

## `--native-pointer-abi`: memory-0 address provenance (RQ-91-NPAMODEL, v0.91)

Under `--native-pointer-abi` R11 is 0 and every memory-0 address is a NATIVE
pointer. A wasm static at offset `C` is reached as `__synth_wasm_data + C`
(retargeted to `__synth_wasm_seg_K` on the split layout). Which values are
wasm statics is decided ONCE per module by the provenance pass
(`synth_core::npa_multi_memory::Provenance::memory0_plan`), and the emitted
instruction stream is checked against the same rule by the ARM backend
(`npa_stream_validate`: a compile-time-constant address inside memory 0's
static range that carries no relocation is a compiler defect, refused as
`npa-addr-validate`). These are the rules; each is a promise one side makes.

**What synth decides (category (a)).**
- With a stack-pointer global, a constant in `[sp_init, memory-0 size)` is a
  pointer and is relocated wherever it appears; a run-time value added to it
  is an index.
  **Limit:** synth refuses such a constant where a number is expected or
  where it cannot show that it is an address (`npa-number-in-window` below).
  That also refuses correct code that compares a static address with a pointer
  from a parameter or from memory, or aligns a static address with a mask. It cannot tell when the constant is
  only returned, stored, passed to a function, chosen by a `select`, or added
  or subtracted, or when it is compared with a value that is an address on
  another path or in another call: there it becomes an address without an
  error, also where the code means a number. Keep such numbers outside this range, or compile
  without `--native-pointer-abi`.
- A constant address computed only from constants — through locals, `select`,
  `i32.add` / `i32.sub` — is a static and is relocated at its definition (the
  larger term of an add, the minuend of a sub). This includes statics BELOW
  the stack-pointer init (a toolchain that places data under the stack) and
  the i64 / f32 / v128 / bulk arms.
- Refused for the whole module (non-zero exit, no object, NOT waived by
  `--allow-skipped-exports`), each with its own diagnostic name:
  - `npa-data-pointer (#1672)` — a data-segment WORD holding a wasm address in
    the static range may be loaded and then dereferenced as the pointer.
    Initialised data ships verbatim, so the word is a wasm offset, not a
    native address. The diagnostic names the dereferencing function, the
    load site and the word's segment offset. A word only loaded (returned,
    compared) is not refused, and a loaded value used as an INDEX added to a
    static (`HEAP + OFF`) is not refused. Only a function reachable from the
    exports or the start function is refused; once a reachable function
    executes a `call_indirect`, every element-segment function counts as
    reachable. Which words a load may read is judged by its whole address,
    memarg offset included: a run-time index beside a static memarg base is
    taken to stay in the base's segment (R1), so a pointer TABLE read by
    index is refused while an index table beside an unrelated pointer word
    is not. The same holds for a static base INSIDE the address (`4488 +
    192 + (i << 5)`): the read is judged by the base's segment, not by the
    regions a host-supplied index may carry. A value dereferenced beside a
    static memarg offset (`i32.load offset=7336 (idx << 2)`, the offset at
    or above the stack-pointer init) is an INDEX added to a relocated static,
    as with `HEAP + OFF`, and is not refused.
  - `npa-dynamic-static-offset (#1568)` — with a memory-0 data segment and no
    stack-pointer global (or below the stack-pointer init), a constant or
    memarg offset in the static region beside a run-time value.
  - `npa-static-observed (#1568)` — a static constant below the
    stack-pointer window that is also consumed as a scalar (a comparison, a
    branch condition, arithmetic other than add/sub, or a value handed to the
    host).
  - `npa-static-unrelocatable (#1568)` — a constant static address no
    constant of which can carry the relocation, a local's implicit zero
    dereferenced, or a static constant that reaches an address only through
    memory or a global.
  - `npa-region-straddle (#1604)` — on the split layout, a constant access
    whose bytes span two regions, a relocated constant naming another region
    than the bytes accessed, or a bulk op with a constant destination and a
    run-time length.
  - `npa-double-relocation (#1580)` — a self-relocated memarg offset added to
    an address that already carries a relocated static.
  - `npa-end-pointer-compare (#1604)` — on the split layout, a relocated
    constant one past a segment's end used as an operand of a comparison (see
    R1's boundary rule).
  - `npa-i64-static-const (#1684)` — an `i64.const` inside memory 0's static
    window that reaches a memory-0 address, or is compared with a pointer
    derived from a static (i64 constants are not relocated).
  - `npa-number-in-window` — a constant in `[sp_init, memory-0 size)` that is
    used as a number: as an operand of a multiplication, division, mask, shift
    or rotation, as the length of a bulk operation, the fill value, the amount
    of `memory.grow`, a jump-table or table index, or in a comparison with a
    value that synth cannot trace to an address (a parameter, a loaded value). Only functions that go into the
    object count. An address that is stored byte by byte stays accepted.
  - `npa-software-bounds (#1661)` — `--safety-bounds software|mask` with any
    memory-0 access.

**What you promise (category (b)) — R1-R4.**
- **R1 (pointer arithmetic stays in its object).** A static pointer plus a
  RUN-TIME delta stays inside the object the pointer names: within the
  CLOSED range `[base, base + size]`, one-past-the-end included (slice
  iterators compute `end = base + len`). synth checks the bytes only where the
  delta is a constant; across the split layout an access past the object can
  land in packing padding or another segment. `wrapping_add` and arithmetic
  through integer casts fall outside this guarantee.
  **The boundary rule (v0.91, gale's decision).** On the split layout (every
  data segment at or above the stack-pointer init, so memory 0's segments are
  laid out as separate regions) a constant ONE PAST THE END of a memory-0
  segment resolves to the START of the region holding that address — the
  segment that begins there, or the zero reservation. That is the meaning of
  a plain address use (a flag or object that starts there; gale's run-once
  flag at the start of the segment after another). The OBLIGATION, on you and
  on the source: do not COMPARE against such a constant unless "the start of
  what follows" is the meaning. synth refuses the shape where it is most
  likely not: the constant as an operand of a comparison (`i32.eq`/`ne`,
  `lt`/`le`/`gt`/`ge`, signed and unsigned, and the `i64` forms over an
  `i64.extend_i32_*` of it or an equal `i64.const`) is
  `npa-end-pointer-compare` (`p = base; while p != END` over a segment). Comparing against a length or
  an index, or keeping the walked object in one segment that also covers its
  end, keeps it compiling. Memory k is not split, so the rule is memory 0's
  only.
- **One stack pointer (RQ-93-MULTISP).** The mode converts exactly one
  stack-pointer global, a mutable i32 global that starts inside memory 0. If
  several exist, it is the one with the highest start value, and the last one
  among equals. synth does not check that the code uses it.
  A module is refused (`npa-second-stack-pointer`) when its code names another
  mutable i32 global that starts inside memory 0, or may use a constant that
  lies inside memory 0 as a memory-0 address. The rule is strict: a plain
  counter that starts inside memory 0 beside a stack pointer is refused too
  (start it at 0 and set only values below the stack pointer's start in code),
  and so are a constant used only as an index and a stack pointer that is
  not the converted one because another, unused one was chosen. v0.92.0 compiled
  such modules without an error, and accesses through the other global went to the
  plain wasm address instead of `__synth_wasm_data` plus it.
  A module with a mutable i32 global whose start value is not a single
  `i32.const` is refused too (`npa-computed-global`).
  Not caught, so avoid them: a global that starts at 0 or outside memory 0 and
  gets a memory-0 address in code, by an offset or by setting it; a memory-0
  address in a global that is passed to the host, which receives the plain wasm
  address. A counter or an index that is itself the one chosen is converted as if
  it were the stack pointer. A constant between the chosen global's start value
  and the end of memory 0 may become an address even where the code means a
  number.
- **R2 (no data, no stack pointer: run-time values are native).** In a module
  with no memory-0 data segment and no stack-pointer global, there is no
  static region: a run-time value that reaches an address is a native pointer,
  and a constant added to it is an offset (the `MMIO_BASE + reg` shape of a
  peripheral driver). The ambiguity refusal above applies only to modules
  that HAVE a memory-0 data segment.
- **R3′ (host pointers into the statics were handed out first).** A pointer
  the host passes into the module's statics is one the module itself produced
  earlier — a realloc result (`cabi_realloc` returning `HEAP + OFF`), an
  exported address, a buffer handed out and received back. It is therefore
  already native. The provenance pass assumes a host pointer may point into
  every region whose address left the module through an export result or an
  import argument, and no other.
- **R4 (the canonical-ABI realloc contract).** For an export named
  `cabi_realloc` or `cabi_realloc_*` (the canonical ABI / wit-bindgen name)
  with the signature `(i32, i32, i32, i32) -> i32`, and for an internal
  function whose whole body forwards its four parameters to one, the
  `old_ptr` argument (parameter 0) is a block that realloc returned earlier,
  or 0 — never an address inside the module's initialised data. The
  OBLIGATION, on you: call it only that way, as the canonical ABI requires.
  synth relies on it narrowly: a `memory.copy` whose source is that
  parameter, or a local holding it unchanged (rustc spills the arguments
  into fresh locals first), is taken to read no pointer word from a data
  segment. It is NOT
  a rule that export parameters never point into statics (R3′ still holds
  for every other parameter).

Pinned executable: `scripts/repro/npa_model_differential.py` (one row per
shape: executed against wasmtime, or refused with its named diagnostic; red on
eab66646), plus the five earlier native-pointer oracles.

## What is INCIDENTAL — observed in some outputs, guaranteed by nothing

Category (c). Do not build a harness on any of these:

- **The concrete values `R11 = 0x2000_0000`, `R10 = 0x1_0000`,
  `R9 = 0x2001_0100`** seen in the SELF-CONTAINED reset handler. They are
  that image's layout choice (`build_multi_func_cortex_m_elf`,
  `crates/synth-cli/src/main.rs:6680-6733`), not the relocatable contract.
- **Globals adjacent to the end of linear memory** (`R9 = R11 + linmem +
  0x100`). Self-contained placement policy. On `--relocatable`, R9 and R11
  are read independently; no emitted instruction derives one from the other.
  Put the table anywhere disjoint.
- **Reading the contract off the self-contained reset handler at all.** It
  happens to agree with the relocatable contract for R9/R10/R11 today, but
  that image also contains the optimized selector's functions, whose
  linear-memory base is an absolute constant
  (`OPTIMIZED_LINMEM_BASE = 0x2000_0100`,
  `crates/synth-core/src/backend.rs:83`) — `0x100` ABOVE that handler's R11,
  a documented pre-existing quirk (`main.rs:6721-6727`). The handler is not
  a statement of any single path's ABI. This document is the contract; the
  disassembly was a corroboration.
- **R10 being ignorable.** A module with no `memory.size`, no bulk-memory
  ops, and default `--safety-bounds none` never reads R10 — an unset R10
  "works" for exactly as long as the module keeps that shape. Set it
  regardless; which emissions read it is an implementation detail.

- **A WORKING RESULT DOES NOT VERIFY THE METHOD THAT PRODUCED IT.** Requested
  by jess after conforming to this contract correctly *by luck, twice*
  (#1131): they read R11 out of the self-contained reset handler — a 1-in-2
  guess between two linear-memory bases in that binary, which they won — and
  their harness then matched a SIL reference bit-exact, which felt like
  confirmation and was not. A correct output means the inferred contract was
  not *detectably* wrong on that input; it says nothing about the contract.
  Everything in this section is the set of things a passing harness can be
  built on top of and still be wrong about.

## Checking YOUR side: `synth verify-embedder` (#1132)

Everything above states obligations; this section is the mechanical check on
the embedder's half of the register contract. #1131's consumer conformed to
it **correctly by luck**: their C shim happened to compile to a bare
tail-branch, so GCC never allocated R11 between boot establishing the
registers and synth's code reading them — one more local variable and the
linear-memory base silently becomes a scratch register, and the symptom is a
wrong value on a control loop, not a build error.

```
synth verify-embedder <elf> [--allow-writer <symbol>]... [--target <core>]
                            [--safety-manifest <object>.safety-manifest.json]...
```

REFUSES (exit nonzero, each site named) when any instruction in the given
ELF **writes R9, R10 or R11** — in any form: destination operands,
`pop`/`ldm` register lists, addressing-mode writeback, long-multiply second
destinations, `mrc`/`mrrc`/`vmov`-to-core forms. It disassembles with your
own toolchain's `objdump` (`arm-none-eabi-objdump`, `llvm-objdump`, or
`SYNTH_OBJDUMP=<path>`), and classification is FAIL-CLOSED: an unknown
mnemonic or undecodable bytes near a reserved register refuse rather than
pass. A scan that decodes zero instructions also refuses — conformance about
nothing is not conformance.

Run it over the **final linked image**. Your boot code legitimately writes
the three registers once — name that symbol with `--allow-writer` (an
acknowledgement in the `--embedder-data-init` mold: it changes no behaviour,
it records that a human accepted the obligation for exactly that symbol; a
misspelled name refuses instead of silently waiving nothing). Pair it with
`-ffixed-r9 -ffixed-r10 -ffixed-r11` on your C objects; the check is what
notices when the flag silently stops applying.

The check is deliberately STRICTER than the dynamic contract: a function
that saves, repurposes and restores R11 around a region is AAPCS-legal *if
nothing in that region enters synth code*, but that is not statically
evident, so any write refuses (or gets a deliberate `--allow-writer`).

**What it cannot see** (bounds, stated like every check in this repo):

- Code NOT in the ELF you hand it — a bootloader, ROM routines, a debugger,
  code injected at a later link stage. Check the final image.
- Runtime register-context switches: an RTOS restoring a task context
  rewrites R9-R11 from memory. The `ldm`/`pop` doing it IS flagged, but
  whether the restored VALUES honour the contract is a runtime property.
- Runtime-generated or self-modifying code, and handlers installed at
  runtime whose code lives outside the scanned sections.
- It trusts objdump's mapping-symbol (`$t`/`$d`) code/data separation.
  Toolchain objects carry mapping symbols; on a STRIPPED object a literal
  pool can desynchronise the decode — the failure direction there is a false
  refusal or an undecodable-bytes refusal, not a silent pass.
- **Code from a synth release before #1831 can be skipped by this scan.**
  Those objects carry function symbols but no mapping symbols. In a linked
  image, a function of synth's that follows another object's literal pool
  sits under that object's `$d`, and `arm-none-eabi-objdump` renders it as
  `.word` data, which this scan does not read. Measured while building the
  ARMv6-M leg: a boot shim ending in a literal pool, then a synth object, and
  the synth function is not among the instructions scanned. Since #1831 every
  synth ARM object carries `$t` (or `$a`) at each function and `$d` over each
  literal pool; on the #1831 test's linked image (a foreign object ending in
  `$d`, then synth's), `arm-none-eabi-objdump` decodes synth's three
  functions as 39 instructions and 6 pool words, against 0 instructions and
  32 data words for the same object with its mapping symbols renamed. The
  emitter audit (`scripts/embedder_abi_audit_1131.py`) still covers synth's
  code independently of this scan. The ARMv6-M leg below does not have this
  gap: it reads function symbols itself.
- Indirect STORES cannot modify a register, so "indirect writes" are not a
  gap for the registers themselves — the indirect hazard is the
  context-restore class above.

It DOES see inline asm and hand-written `.s` — those are emitted code, which
is the point of checking bytes instead of build flags. The check's own
discrimination is CI-pinned: `scripts/repro/verify_embedder_gate_1132.py`
refuses a real 4-shape clobbering object (naming all three registers) and
accepts conforming, acknowledged, and synth-emitted images on every run.

### The R10 floor leg: `--safety-manifest`

The register scan knows WHERE R10 is written. With the safety manifest of a
`--safety-bounds software` object in the image, it also checks WHAT is
written against the floor that object was compiled under
(`embedder_r10_min_bytes`, see "The R10 floor"):

```
synth verify-embedder firmware.elf --allow-writer Reset_Handler \
      --safety-manifest app.safety-manifest.json
```

```
verify-embedder REFUSED: firmware.elf — R10 (memory 0's size in bytes) is not shown to be at least 65536 bytes ...
  <Reset_Handler> 8004: `movt sl, #0` — sets R10 = 32768 (0x8000) bytes, BELOW the object's declared initial memory size 65536 (0x10000)
  with R10 below the floor, out-of-bounds accesses can go UNTRAPPED; set R10 to the reserved size (>= the declared initial size) with a constant this check can read
```

Every write to R10 inside an `--allow-writer` symbol must leave a **link-time
constant no smaller than the floor** (the largest floor, if several manifests
are given). The value is read by constant propagation over the establishment
symbol's disassembly:

- **Read:** `movw`/`movt`, `mov`/`movs`/`mov.w #imm`, `mvn #imm`, a register
  move from a register holding a known constant, `lsl(s)`/`add(s)`/`sub(s)`
  by an immediate (the ARMv6-M way of building a constant in a low register),
  and a PC-relative literal load (`ldr rX, =value`; the word is read from the
  ELF). A write the very next instruction overwrites (`movw` then `movt`) is
  never observed by an export and is not judged.
- **Refused as unchecked, by name** — never passed: a value loaded from RAM
  or a peripheral, an arithmetic result of anything but the forms above, a
  `pop`/`ldm`, a value that reaches the write on only some paths (every
  branch target inside the symbol forgets all register values; a call
  forgets R0-R3 and R12), a symbol with an indirect jump, and an instruction
  or literal that still carries a relocation (an unlinked object: check the
  linked image, where the linker has written the value).
- **No write to R10 in any acknowledged symbol** is refused too: there is
  nothing to judge.

**What it cannot see** — the residue, named:

- **A size that is not a link-time constant.** If your boot code computes the
  reservation at run time (heap probing, a value from a bootloader, a
  variable), this leg cannot show the floor holds and refuses. There is no
  waiver flag: run the scan without `--safety-manifest` (the output then says
  `R10 floor: NOT CHECKED`) and carry the obligation yourself.
- **Writes outside `--allow-writer` symbols** are refused by the register
  scan before this leg runs; a context switch restoring R10 from memory is
  the runtime-value case above.
- **A jump into the middle of the establishment symbol from another
  symbol.** Paths are followed inside the symbol only; the constant read at a
  write assumes control reached it from the symbol's own entry.
- **Whether R10 is the size you actually reserved**, and whether the region
  at R11 is really that large. The floor is a lower bound on a register, not
  a check of your memory map.
- **Which objects are in the image.** The floor comes from the manifests you
  pass; a `software` object whose manifest you leave out is not checked.
- It inherits every bound of the register scan above (code outside the ELF,
  objdump's code/data separation).

Pinned: `verify_embedder.rs` unit tests (both objdump renderings of real
`arm-none-eabi-as` output, `tests/fixtures/embedder_r10_floor_shims.*`), and
`crates/synth-cli/tests/verify_embedder_r10_floor.rs`, which assembles one
shim at a time and runs the CLI: R10 below the declared initial size is
refused, equal and larger are accepted.

### The ARMv6-M leg: `--target cortex-m0` / `cortex-m0plus` (#1741)

A Cortex-M0 or M0+ executes ARMv6-M: the 16-bit Thumb instructions plus
`bl`, `msr`, `mrs` and the barriers. Code assembled for ARMv7-M links for
such a core without complaint and takes a HardFault on the first instruction
the core does not have. The usual carrier is the boot shim: one written for a
Cortex-M3/M4 establishes R11 and R10 with `movw`/`movt` or `mov.w`, and the
register scan above ACCEPTS it, because those are acknowledged writes in the
establishment site.

```
synth verify-embedder firmware.elf --target cortex-m0plus --allow-writer Reset_Handler
```

With an ARMv6-M `--target`, every instruction of every executable section
must also be an ARMv6-M instruction. The check runs first, on the bytes (it
needs no `objdump`), and names each refused instruction by symbol, address,
encoding and class:

```
verify-embedder REFUSED: boot.o — 4 instruction(s) that are not ARMv6-M ...
  <Reset_Handler> .text+0x0: `f240 0b00` — MOVW/MOVT
```

- **`--allow-writer` does not waive it.** An acknowledged symbol still has to
  execute on the core.
- **Pass the flag for a linked image.** The leg also runs, with no flag, when
  the ELF's build attributes say ARMv6-M (`Tag_CPU_arch`). A linker merges
  that attribute upward, so one ARMv7-M object in the image retags the whole
  image as ARMv7-M and the automatic trigger does not fire. Measured: an
  image linking an ARMv7-M boot shim with ARMv6-M objects passes without the
  flag and is refused with it.
- **What is ARMv6-M here.** 16-bit instructions: the set LLVM's
  `thumbv6m-none-eabi` decoder accepts, frozen in
  `tests/fixtures/armv6m_legal16_1301.json` (so IT and CBZ/CBNZ are refused).
  32-bit instructions: `bl`, `dmb`, `dsb`, `isb`, `udf.w`, and `msr` / `mrs`
  of a special register ARMv6-M has (APSR and its views, IPSR, EPSR, MSP,
  PSP, PRIMASK, CONTROL). `msr basepri` and `mrs faultmask` are ARMv7-M and
  are refused, as are the ARMv8-M stack-limit registers. This
  is the architecture, not synth's own stricter contract: a boot shim may load
  a literal and write R11, synth's functions may not.
- **Code and data.** Separated by the ELF's mapping symbols (`$t`, `$d`,
  `$a`) and function symbols. Where they disagree the leg reads the
  fail-closed way: bytes before any marker are decoded as Thumb code, and a
  function symbol wins over a `$d` at the same address. ARM-state (`$a`) code
  is refused. In a section with no marker at all, literal data is decoded as
  instructions; the usual result is a false refusal, and the passing output
  says how many sections were read that way.
- **What it cannot see.** The same things as the register scan: code outside
  this ELF, and code generated or installed at runtime. It also says nothing
  about whether a legal instruction is the right one.

Pinned by `crates/synth-cli/tests/verify_embedder_armv6m_1741.rs`: an
ARMv6-M boot shim passes and its ARMv7-M twin is refused, on both targets,
with and without `--allow-writer`.

## Compliance note

With the default `--safety-bounds none` there is no OOB trap on this path —
see the "Compliance envelope" section of `CLAUDE.md`. `--safety-bounds
software|mask` make the guards above real and make R10 load-bearing on every
memory-0 access; on a multi-memory object `software` also guards memory k
against `__synth_mem_size_k`, and `mask` refuses memory k (#1619). `software`
additionally makes `R10 >= declared initial size` an obligation ("The R10
floor"): below it, guarded accesses stop trapping.
