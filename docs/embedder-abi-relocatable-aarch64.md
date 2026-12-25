# The embedder ABI for `-b aarch64 --relocatable` — arm64-Linux host libraries (RQ-64-ARM64LINUX)

This document states the register and layout contract between a synth
`-b aarch64 --relocatable` object (a SysV ELF64 `ET_REL` for `EM_AARCH64`)
and the host program that links and runs it, and it names exactly what is
PROVEN about that path and by which oracle. It is the AArch64 counterpart of
[`embedder-abi-relocatable-arm.md`](embedder-abi-relocatable-arm.md) and
follows the same rule: every fact is **derived from the code that emits it**,
cited as `file:line` (line numbers as of the commit that landed this document;
the symbol names beside them survive drift), and the load-bearing facts are
pinned in `claims.yaml` (`SYNTH-EMBEDDER-ABI-RELOCATABLE-AARCH64-RQ64`), so
an emitter change that invalidates a sentence here turns `claim-check` red.

## The claim, and the instrument behind it

**A `synth compile -b aarch64 --target cortex-a53 --relocatable` object links
into a normal arm64-Linux static executable/library with a stock host linker,
and the linked code executes with results matching wasmtime.** Until v0.64
this was true by accident — the object had the right container and `nm`
showed global symbols, and nothing more was ever checked. The evidence is now
`scripts/repro/arm64_linux_host_link_rq64_differential.py` (CI-wired; fixture
`arm64_linux_host_link_rq64.wat`), which on every run:

1. compiles the fixture exactly as above;
2. GENERATES a freestanding C harness from its own case table (one source
   for the C call sequence and the wasmtime call sequence), compiled with
   `clang -target aarch64-unknown-linux-gnu -ffreestanding -nostdlib
   -ffixed-x28`, plus an assembly `_start` that sets `x28` once — the
   harness's only kernel surface is `write(2)` and `exit_group(2)`;
3. links `_start` + harness + object with **`ld.lld -m aarch64linux
   -static`** and checks the image with pyelftools: `ET_EXEC`, `EM_AARCH64`,
   `ELFOSABI_SYSV`, zero undefined symbols, zero `.rela` sections left,
   every synth symbol present;
4. EXECUTES the image and compares every printed value against a wasmtime
   instance that ran the same sequence with the same host import — under
   unicorn with the Linux ELF loader's semantics reproduced (PT_LOAD at
   vaddr, bss zeroed, fresh stack, `e_entry`), **natively** on the
   `ubuntu-24.04-arm` CI runner (`REQUIRE_NATIVE=1`), and under
   **qemu-user** on the x86-64 CI runner (`REQUIRE_QEMU=1`) — an independent
   ELF loader and syscall layer, not the oracle's own 30 lines;
5. carries its own red-first controls: an `EM_ARM` object handed to
   `-m aarch64linux`, the aarch64 object handed to `-m elf_x86_64`, and a
   harness without the import's definition must each be REFUSED by the
   linker with the message naming the cause; and a bit flipped in `add`'s
   first instruction in the LINKED image must produce a reported mismatch.

What crosses the boundary in that fixture, each a separate way the claim can
be false: host→synth calls in w/x/d registers; synth→host through an
IMPORT (`host_add`, a `SHN_UNDEF` symbol the linker binds to C); synth→synth
`bl` to a non-exported local; linear memory through `x28`, checked from BOTH
sides (synth stores, C reads the byte at `base + addr`; C writes, synth
loads); globals in synth's own `.data`, persisting across calls;
`call_indirect` through the synth-emitted funcref table; a value below an
import call's arguments (RQ-63-A64STACK); `memory.size`.

### What the oracle does NOT verify

Stated so the claim cannot outrun its instrument:

- **Traps.** Every case is non-trapping on purpose: a WASM trap is `brk #0`
  (`crates/synth-backend-aarch64/src/encoder.rs:424`; the OOB guard at
  `selector.rs:1425` and its statically-unreachable-offset form at `:1412`,
  ÷0 at `:1196`, `INT_MIN/-1` at `:1235`, the float→int domain guard at
  `:1042` — 36 `enc::brk(0)` sites in all), which on Linux is **SIGTRAP**
  and kills an unprepared process. Trap PLACEMENT is gated by the sibling unicorn oracles
  (`aarch64_bounds_865_differential.py`,
  `aarch64_call_indirect_851_differential.py`, `aarch64_divrem_851_…`); what
  the embedder does with SIGTRAP is the embedder's contract.
- **Dynamic linking.** No shared object, PLT, GOT, TLS or dynamic
  relocation is emitted or exercised; the claim is a STATIC library and
  `-static` is what ran. Every relocation synth emits is PC-relative
  (`R_AARCH64_CALL26`/`JUMP26`/`ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC`,
  `elf.rs:26-34`), so a `-pie` link is plausible — and NOT claimed.
- **libc.** The harness is freestanding. A libc-linked embedder adds nothing
  synth's object depends on, but it is not what executed.
- **Anything about the ISA the sibling oracles already cover** — op
  semantics, rounding, trap tables. This oracle is about the CONTAINER and
  the ABI boundary, deliberately.

## The register contract

| Register | Meaning | Who sets it | Who chooses the value | Category |
|---|---|---|---|---|
| **x28** | Linear-memory (memory 0) base address | Embedder, before any export runs | Embedder | (b) chosen |
| x0–x7 / v0–v7 | AAPCS64 argument and result registers | — | — | (a) fixed (AAPCS64) |
| x0–x8 | In a function that makes no call: also homes of its integer locals (v0.92) — clobbered, as AAPCS64 allows | synth | synth | (a) fixed |
| x9–x15 | synth's value-stack temps — clobbered freely | synth | synth | (a) fixed |
| v16–v23 | synth's FP value-stack temps — clobbered freely | synth | synth | (a) fixed |
| x16, x17 (IP0/IP1) | `call_indirect` dispatch and `memory.copy`/`memory.fill` scratch — clobbered | synth | synth | (a) fixed |
| x18 | Platform register — **never touched** by emitted code | — | — | (a) fixed |
| x19–x27 | Callee-saved — homes of integer locals since v0.92: **saved by the prologue and restored on every exit** of a function that uses one, otherwise untouched | synth | synth | (a) fixed (AAPCS64) |
| v8–v15 | Callee-saved — **never touched** by emitted code | — | — | (a) fixed (AAPCS64) |
| x29, x30 | Frame pointer / link register — saved by every non-leaf prologue | synth | — | (a) fixed (AAPCS64) |
| SP | AAPCS64 stack, 16-byte aligned at every call | Embedder (entry SP) | Embedder | (b) chosen |

One entry point takes its base differently: `__synth_init_memory` (emitted
only for a module with active data segments, see "What is NOT a
precondition") takes the linear-memory base in **x0** and does not read x28.

Before a wasm function is called from an interrupt or signal handler, `x28`
must hold the memory base. synth never changes it, but interrupted host code
may have.

There is **no size register and no globals register** on this backend. That
is the single biggest difference from the ARM contract (R9/R10/R11), and it
is why this object needs one precondition where the Cortex-M one needs three.

### Where each fact comes from

- **`x28` is the linear-memory base, read-only to emitted code.**
  `const LINMEM_BASE: Reg = 28;`
  (`crates/synth-backend-aarch64/src/selector.rs:181`), with the contract
  spelled out at `:165-180`: "A memory-using function expects
  `x28 = __linear_memory_base` on entry … the lowering only READS it (never
  clobbers)". Every memory access forms `x28 + uxtw(w_addr) + memarg.offset`
  (`:1371`, `:1444`, `:2255-2260`). The FRONTIER note at `:174-180` is the
  precondition itself: "this backend does NOT yet EMIT anything that
  establishes `x28` — there is no aarch64 startup / linker script".
- **The temp universe is x9–x15 and v16–v23.** `const TEMPS: [Reg; 7] = [9,
  10, 11, 12, 13, 14, 15];` (`selector.rs:151`), `const FTEMPS: [FReg; 8] =
  [16, …, 23];` (`:155`). Nothing outside those, the argument registers, IP0/
  IP1, the frame registers and (v0.92) the local homes below is ever a
  destination — which is what makes v8–v15 "never touched" rather than
  "saved and restored".
- **Integer locals live in registers (RQ-92-A64REGLOCAL, v0.92).** The plan
  is made once per function in `crates/synth-backend-aarch64/src/homes.rs`
  (`plan_homes`). A function that makes no call may use the argument
  registers no integer parameter arrives in, and x8, at no cost; any function
  may use `CALLEE_SAVED` (`x19..=x27`), each of which the prologue saves in
  the frame and every exit restores (`emit_saves` in `selector.rs`). A
  trapping exit (`brk #0`, or a page fault under `--embedder-protects`)
  restores nothing: the embedder abandons the call. **An embedder that turns
  a trap into a return to its own caller must restore x19–x27 and SP
  itself.** `sigsetjmp`/`siglongjmp` around the export call does; resuming
  at a saved return address without restoring them does not. Before v0.92
  emitted code never wrote these registers, so any way of abandoning the
  call left them intact. `x28` is not in the pool. Setting `SYNTH_A64_FRAME_LOCALS` in the
  compiler's environment keeps every local in a frame slot; the object is
  then byte-identical to the one emitted before register homes existed
  (measured over the repo's fixtures in the change that added them).
- **IP0/IP1 are clobbered by `call_indirect`, `memory.copy` and
  `memory.fill`.** The dispatcher materializes the funcref-table slot address
  in `x16` and reads the class id into `x17` (`selector.rs:2646-2656`,
  emitted at `:2768-2771`). Since v0.92 the bulk-memory loops hold the bounds
  limit and the destination pointer in `x16` and the bounds sum and the byte
  in flight in `x17` (`emit_memory_copy` / `emit_memory_fill` in
  `selector.rs`). AAPCS64 already makes them caller-owned scratch.
- **x18 is never written.** The selector's register-choice rationale names
  it among the registers deliberately excluded (`selector.rs:169`). A Linux
  embedder that reserves x18 (`-ffixed-x18`) is unaffected; one that does
  not is equally unaffected.
- **Non-leaf prologue saves FP/LR.** `stp x29, x30, [sp, #-16]!`
  (`selector.rs:364`, `:563`); frames are rounded to 16 bytes (the
  RQ-57-A64PARAM home-slot model, `:80-96`), and RQ-63-A64STACK's spill area
  around a call is 16-byte aligned and released before the result move —
  callee-saved x19–x28 and SP are asserted intact after every run by
  `aarch64_call_valstack_rq63_differential.py`.

## Memory: no size register, a baked limit, no growth

- **The bounds limit is an IMMEDIATE, not a register.** Under the CLI default
  `--safety-bounds software`, the selector receives
  `MemBounds::Software { limit_bytes: memory0_limit_bytes(config) }`
  (`crates/synth-backend-aarch64/src/backend.rs:77-79`; the enum at
  `selector.rs:193-204`) — the module's DECLARED initial memory in bytes,
  carried as a u64 so a 65536-page memory is exactly 2^32 (#1826) —
  and every access proves `uxtw(addr) + offset + size <= limit` before the
  dereference or executes `brk #0` (`:1399-1425`). `--safety-bounds none`
  emits no check (`MemBounds::Unchecked`); `mask`/`mpu` hard-error rather
  than silently degrade (`backend.rs:80-90`, #865).
- **The region at `x28` must be cleared** before the data segments are written
  and before the first export runs: wasm guarantees 0 for memory the module
  never wrote. The object prints no message about this.
- **Consequence for the embedder:** the region at `x28` must be **at least
  `initial_pages × 65536` bytes** — the guard believes the declared size,
  and there is no register through which a larger or smaller reservation
  could be communicated. Reserving MORE is harmless (the tail is simply
  unreachable to the module); reserving LESS turns an in-bounds-by-the-guard
  access into a host memory fault or a silent read of whatever follows.
- **`memory.size` is the declared minimum; `memory.grow` is −1.** Both are
  constants (`selector.rs:2515-2560`, the #539 rule): memory is a FIXED host
  buffer on this backend, so the size never changes for the life of the
  process and the embedder never needs to re-establish anything.
- **Alignment.** The fixture's harness page-aligns its buffer; synth requires
  nothing beyond what the bus does — AArch64 Linux tolerates unaligned
  normal-memory accesses, so even that is not load-bearing. 16-byte
  alignment is a reasonable habit, not a contract.

## `--embedder-protects`: the embedder's page protection instead of synth's check (RQ-92-EMBEDPROT, #1811)

`synth compile -b aarch64 --embedder-protects` emits **no per-access bounds
check** on linear-memory loads and stores. The out-of-bounds trap wasm
requires becomes the embedder's job, done with host page protection
(`mmap`/`mprotect` `PROT_NONE`). This section is normative: an embedder that
passes the flag takes on every obligation below.

### What synth emits under the flag

- **Loads and stores: no guard.** The selector receives
  `MemBounds::EmbedderProtected { limit_bytes }`
  (`crates/synth-backend-aarch64/src/backend.rs:204-223`, the enum at
  `selector.rs:212`). The per-access check (`selector.rs:1498`) runs only
  under `Software`, so each access is the bare effective-address computation
  and `ldr`/`str`, byte-identical to `--safety-bounds none`.
- **`memory.size` / `memory.grow`: unchanged.** Both are the constants they
  are under the default `software` mode (the declared page count, and
  `grow(n>0) = -1`).
- **`memory.copy` / `memory.fill`: the whole-range check is KEPT**
  (`emit_memory_copy`/`emit_memory_fill`, `selector.rs:3037`/`:3099`). Page
  protection faults on the first out-of-region byte, after the byte loop has
  written the bytes before it. Wasm traps before writing any byte, so synth
  keeps that guarantee with its own check: one compare per range per bulk op,
  not per byte.
- **The records.** The safety manifest says `"safety_bounds":
  "embedder-protects"`, `"memory_protection": "embedder-page-protection"` and
  `"embedder_window_bytes": 8589934598`. It never says `none`, which would
  read as unprotected. `--sbom` adds the same three facts as
  `synth:safety-bounds`, `synth:memory-protection` and
  `synth:embedder-window-bytes` properties on the output component, and
  `--emit-provenance` adds `"memory_protection"`.

### The window, derived from the address computation

Every load and store forms its address in `form_ea` (`selector.rs:1530`):

```text
add  x_ea, x28, w_addr, uxtw        ; x28 + ZERO-extended 32-bit address
; then either the memarg offset folds into the load/store's UNSIGNED
; scaled imm12 (offset < 4096 * width, a multiple of width), or:
mov  w_off, #offset                 ; movz [+ movk]
add  x_ea, x_ea, w_off, uxtw        ; + ZERO-extended 32-bit offset
ldr/str ..., [x_ea, #imm12 * width]
```

All three additions are 64-bit, the address and the offset are both
zero-extended, and nothing is subtracted. So for a dynamic address `a` (u32)
and a static memarg offset `o` (u32), an access of `w` bytes touches exactly

```text
x28 + a + o  ..=  x28 + a + o + (w - 1)
```

with no wrap below x28 and no wrap at 4 GiB. The widest access is 8 bytes
(`MAX_ACCESS_LOG2 = 3`, `selector.rs:230`, asserted in `form_ea`), so the
highest byte any access can touch is `x28 + (2^32 - 1) + (2^32 - 1) + 7`.
The window is

```text
[x28, x28 + EMBEDDER_WINDOW_BYTES)   EMBEDDER_WINDOW_BYTES = 2^33 + 6 = 8589934598
```

(`selector.rs:237`). That is 8 GiB plus 6 bytes, **not 4 GiB**. A 4 GiB
reservation covers the address alone. A large memarg offset reaches a
second 4 GiB above it. `memory.copy`/`memory.fill` stay inside the declared
size because their range check is kept.

The CLI takes the manifest's figure from that constant (`main.rs:8066`). The
execution oracle `crates/synth-oracle/tests/aarch64_embedder_protects_kiln_oracle.rs`
checks it on emitted code. With pages mapped at the top of the window,
`i64.load offset=0xFFFFFFFF` at address `0xFFFFFFFF` reads exactly
`x28 + 0x1_FFFF_FFFE ..= x28 + 0x2_0000_0005`. With nothing mapped above the
memory, each of ten out-of-bounds accesses faults at exactly
`x28 + zext(a) + o`. Those cases include an address with bit 31 set, which
sign extension would have sent below x28, and address-plus-offset sums past
4 GiB, which a 32-bit add would have wrapped into the mapped memory.

### The embedder's obligations

1. **Map memory 0's declared size accessible at x28**, read/write, exactly
   `initial_pages × 65536` bytes. That is the size `memory.size` reports and
   the bulk-op checks use. Memory never grows on this backend.
2. **Reserve the rest of the window inaccessible.** Every byte of
   `[x28 + size, x28 + 8589934598)`, rounded up to your page size (so
   8 GiB + one page in practice), must be reserved and `PROT_NONE`. Nothing
   else may be mapped there: not a second tenant's memory, not a guard
   shared with another mapping, not the heap. A narrower reservation turns
   an out-of-bounds access into a read or write of whatever is mapped there.
3. **Turn the fault into a wasm trap.** An out-of-bounds load or store
   raises `SIGSEGV` (or `SIGBUS`) inside the export. The signal handler must
   abandon the call and report a trap. Resuming the faulting instruction is
   not a wasm semantics. The `brk #0` traps synth still emits (division,
   conversion, `call_indirect`, the bulk-op range checks, `unreachable`)
   raise `SIGTRAP` as before.
4. **Keep each tenant's window disjoint.** Two modules in one process need two
   x28 values whose windows do not overlap. Each tenant's x28 is set by the
   embedder at its own entry points.

### What the flag refuses (each by name)

- Any backend other than `aarch64`. ARM has its own form,
  `--relocatable --safety-bounds mpu --embedder-mpu`; RV32 and x86-64 have no
  embedder-protection contract (`check_embedder_protects_request`,
  `main.rs:1891`).
- An explicit `--safety-bounds` (any value) or `--bounds-check` beside it: the
  flag selects the bounds mode itself.
- `--proven-safe`: there is no guard left to elide.
- `--func-index` / `--func-name`: the flag is wired on the module path only.
- A memory 0 whose size page protection cannot bound exactly, one that is
  not a whole number of 64 KiB (`check_embedder_protects_memory`). No module
  reaches it today: `(pagesize 1)` memories, the only such shape, are refused
  earlier, on every aarch64 compile (#1339). A 65536-page (4 GiB) memory is
  accepted: its size is carried exactly, as 2^32 bytes (#1826; it was refused
  while synth carried the size as a u32 that saturated to 4294967295).
- More than one memory: the multi-memory gate refuses those modules on
  aarch64 with or without the flag (#406).

## Timing and preservation

**`x28` must hold the base before the first export is entered, and the
embedder may set it once.** Two checkable reasons:

1. Emitted code never writes it (the destination universe above).
2. Anything the object calls OUT to — the imports it was compiled against —
   must preserve it, because x28 is AAPCS64 callee-saved. Any C compiler
   honours that by construction; the oracle's `host_add` is ordinary `-O2`
   C. The one way "set once" fails is an embedder callback that clobbers
   x28 without restoring it, and that is the callback's bug.

Two ways to keep it set, both measured:

- **Reserve it.** Compile every host object with `-ffixed-x28` and
  establish the register in startup before entering C (the oracle's `_start`
  does `adrp x28, linmem; add x28, x28, :lo12:linmem`). This is the shape
  the oracle executes.
- **Trampoline.** If the host's compile flags are not yours, call every
  export through an assembly shim that saves x28, loads the base, `blr`s,
  and restores x28. Per-call re-establishment is unnecessary but harmless.

Do NOT set x28 from inline asm inside an ordinary C function: without
`-ffixed-x28` the compiler may have x28 live across that point, and the
symptom is a wrong value on some other path, not a build error — the #1131
"conformed correctly by luck" shape on this backend.

## What is NOT a precondition (synth emits it)

- **Globals** live in synth's own `.data`, at the `STT_OBJECT` symbol
  `__synth_globals` (`crates/synth-backend-aarch64/src/substrate.rs:56-64`
  layout — one 8-byte slot per global; the symbol planned in the shared
  `synth_core::object_plan::plan_object`, LOCAL since RQ-65-FUNCN — see "Symbols" below),
  **with their decoded constant initializers already in the bytes**. A normal
  static link places the section and the loader maps it; there is no globals
  register and nothing for the embedder to seed. Code reaches the region by
  `adrp` + `add :lo12:` against that symbol (`substrate.rs:1-24`), which the
  linker resolves — `ld.lld` even relaxes the pair to `nop` + `adr` when the
  region is within range, which is standard and harmless.
- **The funcref table** (`__synth_func_table`, `substrate.rs:36-49`) is
  emitted in `.text`, one `[u32 class id][b func_N]` record per slot, with
  the `R_AARCH64_JUMP26` trampolines the linker resolves. No table register,
  no element-segment work for the embedder.
- **Memory 0's active data segments** (v0.92) are shipped by synth, but
  they are applied by a function the EMBEDDER calls, because there is no
  startup on this path:

  ```c
  void __synth_init_memory(uint8_t *base);   /* GLOBAL STT_FUNC in .text */
  ```

  Call it **once**, with `base` = the same address x28 will hold, on a
  region that is **zero-filled** and at least memory 0's declared size,
  **before the first export runs**. It copies each segment to `base + offset`
  in declaration order, so where segments overlap the later one wins, as
  wasm instantiation does. Emitted by
  `crates/synth-backend-aarch64/src/data_init.rs` (`plan`); it exists only
  when the module has active data segments, so a data-free module's object
  is byte-identical to the v0.91 one.
  - **The base arrives in x0, not x28.** It is a plain AAPCS64 C function:
    a host calls it straight after `mmap`/`calloc`, with no shim and before
    (or without) the x28 discipline it uses for exports. It reads and writes
    only x0-x6 (caller-saved), uses no stack and touches no callee-saved
    register, so the "set x28 before the first export" rule above is
    unchanged and gains no second timing obligation.
  - **Layout.** One `.text` entry after every function and after the
    funcref table (so no other offset moves): a 24-instruction record walker,
    then a `u32` byte length, then the records in the `.wasm_data` format
    RV32 ships (#798; `synth_core::static_data_addr::pack_segment_records`:
    `[u32 off][u32 len][len bytes][pad to 4]` per segment). The walker
    reaches the records with a PC-relative `adr` inside its own body, so the
    entry carries **no relocation** and the ELF and Mach-O objects hold the
    same bytes. The LOCAL label `__synth_data_init` marks the same offset.
  - **Read back at compile time (VCR-VER-003).** The compiler decodes the
    `adr` in the body it emitted, reconstructs the image the records serve
    with `served_image_from_records`, and hard-errors unless
    `validate_served_image` finds it equal to the declared segments applied
    later-wins and inside memory 0.
  - **Refused at compile time:** a segment whose `offset + length` passes
    memory 0's initial size (wasm instantiation of such a module fails, so
    there is no instance to compile; refused under every `--safety-bounds`
    mode, since the initializer carries no run-time check), an offset that
    reads an imported global (any other offset expression is evaluated when
    the module is compiled), and a
    module that exports or calls an import spelled `__synth_init_memory`.
    Passive segments initialize nothing at instantiation and are ignored;
    `memory.init`/`data.drop` are not lowered (the function declines).
  - **`--embedder-data-init`** changes no byte on this backend: the object
    carries the initializer either way. An embedder that populates memory 0
    from the wasm module itself may simply not call it.
  - **Evidence:** `crates/synth-oracle/tests/aarch64_data_segments_kiln_oracle.rs`
    maps memory zero-filled, calls `__synth_init_memory` under unicorn
    (cortex-a53, callee-saved registers checked), then runs loads of every
    width around every segment boundary against kiln instantiating the same
    module, comparing the value and the whole memory at every step; skipping
    the call, or a first-wins reference, must disagree. The Mach-O object was
    also linked with Apple `ld` and run natively on an arm64 Mac for this
    change (a one-off check, not a CI leg).

## Symbols: what the link sees, and what it does not

- **Exports:** an exported function is a GLOBAL `STT_FUNC` symbol under its
  wasm export name (`backend.rs:334-340`); the binding is the plan's
  (`synth_core::object_plan` `PlannedSymbol::binding`, rendered as
  `st_info = (bind << 4) | type` in `write_elf64_rel`). Read the symbol table by
  section type (`SHT_SYMTAB`), not name. `--local-export NAME` (repeatable,
  #1726) plans that export name LOCAL instead (`ObjectFunction::local_symbols`),
  in ELF and Mach-O alike, so two objects that both export `cabi_realloc`
  co-link; the function stays in the object and `.text` is unchanged. The
  rules and refusals are the ARM ones
  ([embedder-abi-relocatable-arm.md](embedder-abi-relocatable-arm.md), "Keeping
  an export out of the link").
- **Imports:** a called import becomes a GLOBAL `STT_FUNC` at `SHN_UNDEF`
  under its wasm FIELD name (`object_plan.rs` `plan_object`, `backend.rs:405-410`,
  the #1017 wasm2c/Wasker pattern), with an `R_AARCH64_CALL26` at each call
  site. Define it in C with the matching AAPCS64 signature and the linker
  binds it; omit it and `ld.lld` refuses with `undefined symbol: host_add`
  (the oracle pins that refusal).
- **Everything synth invents for its own addressing is LOCAL** (RQ-65-FUNCN,
  #1180): the `func_N` call label every function carries (N = full function
  index, imports first), the globals region `__synth_globals`, and the
  funcref table `__synth_func_table` are `STB_LOCAL`, listed first in
  `.symtab` with `sh_info` at the first non-local symbol (the ELF rule #656
  established for ARM, now applied through the one shared
  `synth_core::backend::locals_first`). They are still IN the symbol table —
  `nm` shows `t func_1`, `d __synth_globals`, a debugger sees them — but
  they take no part in cross-object resolution: this object's own
  `CALL26`/`JUMP26`/`ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC` relocations bind to
  them by symbol index, and nothing outside the object needs their names.
  **Consequence, measured and EXECUTED by the oracle:
  two synth aarch64 objects link into one program unaided** — the fixture
  plus a second module (`scripts/repro/colink_second_rq65.wat`) that also defines its own
  `func_1`, `__synth_globals` and `__synth_func_table`, linked by `ld.lld`
  with no objcopy step, every value from BOTH objects matching wasmtime. The
  `llvm-objcopy --localize-symbol` workaround the v0.64 edition of this
  document recorded is no longer needed; the oracle now proves the opposite
  direction too (re-globalizing `func_N` in both objects brings
  `duplicate symbol: func_1` back). The Mach-O container makes the same
  decision by construction — the binding is a field of the shared
  `ObjectPlan`, not a per-writer choice — so `nm` on a `--object-format
  macho` object shows `t _func_1`, `d ___synth_globals`, `T _add`.
- **Deliberate divergence from ARM, so it is not "fixed" later:** ARM keeps
  `__synth_globals` GLOBAL because its embedder contract loads R9 with that
  address (`docs/embedder-abi-relocatable-arm.md`). This backend has no
  globals register — code reaches the region by `adrp`+`add :lo12:` — so
  the name is object-private here.
- **The `@`-in-export-names hazard** from the ARM document applies unchanged
  to a C `__asm__` label here; the `objcopy --redefine-sym` workaround is
  the same.

## The container: what makes this "Linux", and what does not

- **Target.** `--target cortex-a53` is the only `-b aarch64` target
  (`crates/synth-cli/src/main.rs:1201`, `:1253`;
  `supported_targets` at `backend.rs:222-223`); its `TargetSpec` triple is
  `aarch64-none-elf` (`crates/synth-core/src/target.rs:455-463`). There is
  no `aarch64-unknown-linux-gnu` triple and none is needed: the object
  carries **nothing OS-specific** — `EI_OSABI` 0 (SysV), no notes, no
  `.ARM.attributes`-style metadata, no PLT/GOT/TLS, no dynamic relocations.
  Its "Linux-ness" is precisely the SysV ELF64 container plus AAPCS64, which
  is what `ld.lld -m aarch64linux` consumes. The same object would link for
  any ELF64/AArch64/SysV target; only arm64-Linux is CLAIMED, because that is
  what the oracle executes.
- **Emulation.** `ld.lld` also accepts the object with no `-m` at all (it
  infers `aarch64linux` from `e_machine`); the oracle passes `-m` explicitly
  so the wrong-target refusals (`is incompatible with aarch64linux`,
  `is incompatible with elf_x86_64`) are the linker's own words.
- **The CLI's post-compile hint.** Before v0.64 every relocatable compile,
  aarch64 included, printed `Link with: arm-none-eabi-ld … kiln_bridge.o`.
  The aarch64 line now names the toolchain that was actually exercised.

### Linking recipe (the one the oracle executes)

```
synth compile m.wat -b aarch64 --target cortex-a53 --relocatable --all-exports -o m.o
clang -target aarch64-unknown-linux-gnu -ffreestanding -nostdlib -ffixed-x28 -c host.c
clang -target aarch64-unknown-linux-gnu -c start.s
ld.lld -m aarch64linux -static -e _start -o prog start.o host.o m.o
#   (or: clang -target aarch64-unknown-linux-gnu -fuse-ld=lld -nostdlib -static …)
```

On an arm64-Linux host `./prog` simply runs. On any host, `qemu-aarch64 prog`
runs it; the oracle additionally runs it under unicorn with the loader
semantics reproduced.

## What is INCIDENTAL — observed in the oracle, guaranteed by nothing

Category (c). Do not build a harness on any of these:

- The harness's buffer placement (`.bss`, page-aligned, 64 KiB) and the
  addresses `ld.lld` chose (`0x200000`-based). Any disjoint, large-enough,
  readable-writable region works.
- `_start` establishing x28 via `adrp/add` to a symbol. A `mov` from a
  `malloc` result is equally fine — the register is what synth reads.
- `-static`. Chosen because it is the shape claimed; see "Dynamic linking"
  above for what is not claimed.
- `ld.lld` specifically. GNU `ld` for aarch64-linux consumes the same
  relocation set; it was not what ran, so it is not what is claimed.
- **A working result does not verify the method that produced it.** Copied
  verbatim from the ARM document because it is the lesson of #1131: a
  harness that happens to leave x28 correct — because the C compiler
  happened not to allocate it — passes every case above and is still wrong.

## Compliance note

With `--safety-bounds software` (the aarch64 default) every access traps
out-of-bounds at `brk #0`; with `--safety-bounds none` there is no OOB trap;
with `--embedder-protects` synth emits no per-access check and the embedder's
page protection over the 8 GiB + 6 B window above is the trap (the section
above) — see the "Compliance envelope" section of `CLAUDE.md`. `memory.copy` and
`memory.fill` on memory 0 (v0.92) check every range they touch against the
declared size before the first byte is written, as wasm does, and trap at
`brk #0`; under `none` they carry no check; under `--embedder-protects` they
keep it. Multi-memory is not lowered on
this backend (declines loudly), the bulk forms on memory k included.
