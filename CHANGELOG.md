# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Fixed

- **The start code clears linear memory.** WebAssembly memory starts as zero, but the start code of a
  self-contained Cortex-M image, and the `startup.c` of `synth riscv-runtime`, left RAM as it was
  after power-on or a warm reset. Both now set all of linear memory to zero before they copy the
  data segments. A Cortex-M image with a memory grows by 32 bytes. (RQ-93-CLEARRAM)
- **`--func-name` and `--func-index` images reserve the whole memory.** A Cortex-M image of one
  function always reserved 64 KiB. With a larger memory, addresses above that were in the stack or
  outside the image's RAM.
- **The RAM program header of a Cortex-M image covers all of linear memory and the globals.** It
  ended 256 bytes too low, and with `--stack-layout low` by the size of the stack as well. A
  `--func-name` or `--func-index` image had no such header; it has one now, and the symbol
  `__linear_memory_base`.

### Changed

- A Cortex-M image that needs more RAM than the 512 MiB from `0x20000000` is refused, because the
  start code would clear addresses that belong to peripherals. Before, the initial stack pointer of
  such an image was outside that RAM. With `--stack-layout low`, or `--func-name`, it was inside, and
  a module that used only low addresses could run.
- **Check your board's RAM:** the start code now writes to all of the declared memory. A module that
  declares more memory than the board has, and never used the upper part, now stops with a fault at the start.
- With your own linker script for `synth riscv-runtime`'s `startup.c`, define `__linear_memory_end`.
  The generated script does; without it linking fails.
- For a relocatable object, also with `--link`, and for a Cortex-R5 image, your own start code must
  still clear the memory.

## [0.92.2] - 2026-12-25

This patch repairs wrong code. For ARM, 0.92.1 and older versions can compile a valid module without
an error to code that returns a wrong result. We ran 159 published versions, 0.3.1 to 0.92.1, and
all are affected; for the four older ones we have no program to run. The causes are in the use of
registers, in the stack frame and in start values that were left out. Rebuild ARM code with
0.92.2. The optimizing path, where part of the causes were, is now off unless you ask for it.
We do not claim that no such fault is left.

### Who should act

- **You build for ARM (Cortex-M or Cortex-R5), images or `--relocatable` objects:** rebuild with
  0.92.2 and test again. We found no older version and no option that is free of these faults.
- **You run a self-contained image (Cortex-M, or RISC-V linked with our start file) on a board:** the
  start code does not clear RAM. Wasm memory that your module never wrote then holds whatever was in
  RAM, not 0. **0.92.2 does not repair this**; 0.92.3 will. Clear RAM before the image starts, for
  example in your boot loader, also after a warm reset. An object (`--relocatable`) leaves this to
  the program it is linked into: that program must clear the memory too. We ran a Cortex-M image
  of 159 published versions (0.3.1 to 0.92.1) and of 0.92.2 in an emulator with RAM filled with a
  pattern: all read the pattern. For RISC-V we ran 0.92.1 and 0.92.2; the start file has been like
  this since 0.2.0, from reading the source.
- **You use `--safety-bounds software`, or a value from outside decides how much a function
  computes:** read the security advisory
  (https://github.com/pulseengine/synth/security/advisories). Two of the faults can write or read outside the
  memory they belong to.
- **You build an image for a Cortex-R5:** in one image, two functions could use different
  addresses for the start of linear memory, so one did not find what the other had stored. Every
  published version from 0.17.0 to 0.92.1 does this by default (93 of 93 run with one test program).
  `--no-optimize` avoided it.
- **You build for RISC-V:** rebuild if your module has a data segment with a computed address, or
  if you compile one function with `--func-name` or `--func-index` and the module has data segments.
- **You build for RISC-V, AArch64 or x86-64:** the register and stack faults are in ARM code. We did
  not test the other targets for similar ones. The new refusals for start values apply.

To get it: `cargo install synth-cli --version 0.92.2`, or the archives below. `synth --version` must
print 0.92.2.

### Evidence

| Claim | Evidence | Record |
|---|---|---|
| Values in registers were overwritten or not brought back | `value_homes_oracle.rs`: 17 tests for these faults, each run on kiln (our wasm engine) and, as synth's machine code, in an emulator. 0.92.1 fails all 17, 0.92.2 none. An 18th test keeps a valid function from being refused. All 159 older releases we could run (0.3.1 to 0.92.1) fail at least 5 | RQ-93-VALUEHOME and the records under "Changes" |
| Each listed kind of start value is placed, refused, or left to the embedder as documented | a table of output kinds and start values, each cell compiled | RQ-93-STARTMATRIX |
| The tests can see each fault | Eleven repairs were taken out one at a time, and the test went red each time. A twelfth shows only when a second one is taken out too; that run was red as well | the same |
| Real modules still compile | 886 module files of our projects relay, meld, loom and gale, at most 4 MB each: no function that 0.92.1 compiled is refused, in five ARM modes without `--native-pointer-abi` | RQ-93-NEWREFUSAL |
| No difference in random programs | Three generators, six to eight modes each, about 259,700 functions compared with wasmtime, none different. On the same programs of one generator, 0.92.1 returned a wrong value for 183 of 522 functions in images | RQ-93-WRITECHECK |
| The official test suite | 11,666 checks of the suite run on Cortex-M4 and 24,123 on Cortex-M7 with a double-precision unit. All give the expected result except 27 on each, which all need `memory.grow` to succeed (see "Known limitations"); 0.92.1 has the same 27. The rest of the 57,588 checks could not run, mostly because synth refuses the module | RQ-93-NEWREFUSAL |

All figures come from emulation, not from hardware. We put 11 faults back on purpose. The new
checks in the compiler refused the test program for four of them. Of the other seven, random
programs found two on their own, and six when they started from the programs that belong to these
faults. One was not found. So "none different" does not prove that no fault is left.

Three separate AI reviewers read and ran the change and found no wrong result that is new. They did
not cover `--optimize`, the bounds modes `mask` and `mpu`, x86-64 or real hardware.

### Changes

#### What may change for you

- **The optimizing path is off by default.** Self-contained ARM images are built with direct
  instruction selection, as `--relocatable` objects always were. `--optimize` switches the path on
  and prints that it is not trusted yet. (RQ-93-OPTOFF)
- **Size:** four flight modules (43 to 105 KB each) grew by 4 to 12 bytes. Over 207 of our own test
  programs the total went from 140,854 to 139,062 bytes; one program can be between about 0.3 and 1.4
  times its old size. We did not measure run time.
- **`--optimize` with a self-contained Cortex-R5 image is refused.** Leave the option out.
  (RQ-93-OPTOFF)
- **`f32` without a float unit:** a few functions that only pass an `f32` through compiled on the
  optimizing path alone. They are refused by default now; `--optimize` still compiles them. In our
  own and the official test files these are 6 functions, in relay, meld, loom and gale none.
- **Some modules are refused that compiled before.** The message names the reason and, where there
  is one, the way out. Do not use the old object of such a module without checking it.
- **Some functions that need more registers than the target has are refused although 0.92.1 compiled
  them correctly.** We found none in relay, meld, loom and gale. In random programs built to run
  out of registers it was about 110 of 7,000; in programs shaped like compiler output, 2 of 5,580.
  The message then speaks of `register exhaustion`, a `spilled` value or a function that is `too
  complex`. Split the function. We advise against staying on 0.92.1 for it: the repaired faults occur
  in just such functions, without a message.

#### ARM code

- A value that waits while a block, an `if` or a loop runs is found where the code after it looks
  for it, on every path. (RQ-93-JOINSTATE, RQ-93-PARAMIF, RQ-93-ENDRELOAD, RQ-93-BACKEDGE)
- The result of a load, a call or an `if` no longer overwrites a register that is still in use.
  (RQ-93-ENDRESULT, RQ-93-CALLRESULT, RQ-93-PAIRMOVE)
- Assigning a local, also a 64-bit parameter, keeps the other values. (RQ-93-VALUEHOME,
  RQ-93-PAIRHOME, RQ-93-LOOPLOCAL, RQ-93-LOCAL255)
- A local that a path reads before it is set is zero. (RQ-93-UNSETLOCAL)
- A function returns its result, both halves of a 64-bit one. (RQ-93-RESULTVREG, RQ-93-RESULTLOW)
- When registers run out, waiting values go only into stack space that the function reserved.
  (RQ-93-SPILLAREA, RQ-93-CONSTEVICT)
- The register with the memory size is not used for other values, so a software bounds check
  compares with the right size. (RQ-93-FIXEDREGS)

#### New checks in the compiler

- synth checks its ARM code while it writes it and refuses a function when a value that is still
  needed is overwritten. It reads the finished code again and refuses a function when a store
  through the stack pointer goes outside its stack frame.
  (RQ-93-WRITECHECK, RQ-93-FRAMECHECK)

#### Start values

- A data segment whose address is computed is placed at the right address, or the module is
  refused when the address depends on an import. (RQ-93-SEGOFFSET)
- A Cortex-R5 image and a RISC-V object of one function cannot carry data segments. They refuse a
  module that has one, unless `--embedder-data-init` says that you write the data. (RQ-93-DATADROP)
- An image that cannot carry a global's start value refuses a function that reads it.
  (RQ-93-GLOBALDROP)
- A table with a start value for all entries, and an element segment outside its table, are
  refused. The official test file `elem.wast` is refused for this reason. Use an element
  segment to fill the table. (RQ-93-TABLEINIT)

#### Native pointers and test files

- With `--native-pointer-abi`, a constant between the stack pointer's start and the end of memory 0
  is refused where a number is expected, or in a comparison with a value synth cannot trace to an
  address. 0.92.1 turned such numbers into addresses without an error. This also refuses some
  correct modules that compare or align addresses; compile those without the option.
  (RQ-93-NPANUMBER)
- A `.wast` file with several modules is refused for ARM when a function calls an import that
  returns an `i64`. (RQ-93-WASTWIDECALL)

#### Docs

- Both embedding documents say that linear memory must be cleared before an object's code runs.
- `docs/embedder-abi-relocatable-arm.md` says what R9, R10 and R11 must hold in interrupt handlers
  and host functions, that R10 must be a power of two with `--safety-bounds mask`, and that
  `synth verify-embedder` refuses a correct object with a signed 64-bit division.

### Known limitations

- The start code of a self-contained image does not clear RAM (see "Who should act").
- Linear memory in a self-contained ARM image has a fixed size: `memory.grow` by more than 0 pages always
  returns -1. The WebAssembly specification allows this.
- The new checks cannot see everything: an address computed from the stack pointer into another
  register, two values that share a place inside the frame, and the scratch registers of a single
  operation.
- The optimizing path is tested far less than the default.
- With `--native-pointer-abi`, a number in the range named above that is only returned, stored,
  passed on or added still becomes an address without an error.
- `synth verify-embedder` can refuse a correct object (signed 64-bit division and remainder).
- Do not pass a list from scry 1.10.0 to 3.4.0 to `--proven-safe`
  (https://github.com/pulseengine/scry/issues/284).
- The modules of one `.wast` file share one linear memory of the largest size. Compile them one by
  one if they must not see each other's data.
- With `--native-pointer-abi`, a data segment past the end of memory 0 is not refused.
- synth guesses the width of some locals. When the guess is wrong, it refuses a valid function, in
  some cases with the untrue words `invalid wasm`, as 0.92.1 did.
- A Cortex-R5 image only warns about an exported global whose start value it does not carry.
- The default embedded build still emits no out-of-bounds trap.

### Verify

    cosign verify-blob --bundle SHA256SUMS.txt.cosign.bundle \
      --certificate-identity 'https://github.com/pulseengine/synth/.github/workflows/release.yml@refs/tags/v0.92.2' \
      --certificate-oidc-issuer https://token.actions.githubusercontent.com SHA256SUMS.txt

### Falsification statement

This release is wrong if a valid module that 0.92.2 compiles for ARM without an error returns
another result than a wasm engine, in a case that "Known limitations" does not name, if one of the
18 tests in `value_homes_oracle.rs` fails, or if `synth --version` does not print 0.92.2.

## [0.92.1] - 2026-12-19

This patch fixes three results that were wrong without any error. With `--native-pointer-abi`,
a module whose code uses more than one stack pointer was compiled to wrong code; it is now
refused. `--emit-stack-depth` reported too little stack for some 64-bit integer operations,
and the figure was used as a bound. A global whose start value is computed, such as
`1000 + 24`, got the wrong start value. Objects built without `--native-pointer-abi` are not
affected by the first fault. The second never changed the generated code.

### Who should act

- **You use `--native-pointer-abi`:** rebuild with 0.92.1. If it compiles, the new object is
  right in this respect, apart from the cases under "Known limitations". If it is refused
  with `npa-second-stack-pointer`, do not use the old object.
- **You size a stack from `--emit-stack-depth`:** read the figure again with 0.92.1.
- **A global in your module starts with anything but a single constant:** rebuild with 0.92.1.
  Compilers rarely write such values; the `global` lines in `wasm-tools print` show them. If it
  is refused with `npa-computed-global`, do not use the old object.

### Evidence

| Claim | Evidence | Record |
|---|---|---|
| Only one stack pointer was converted | `crates/synth-cli/tests/fixtures/mem707_three_used_sp.wat`, run by `multi_sp_707_differential.py` with address 0 unmapped: 12 releases from 0.12.0 to 0.92.0 were run and all fault; the releases in between were not run | RQ-93-MULTISP |
| The stack figure was too small | `stack_depth_ops_1341_oracle.rs`: 0.92.0 fails on 125 of 379 exports, 0.92.1 on none (2,401 runs) | RQ-93-STACKPEAK |
| A computed start value was read wrong | a global starting at `1000 + 24` was stored as 1000 by all 13 releases tested, from 0.11.40 to 0.92.0 | RQ-93-MULTISP |

All figures come from emulation, not from hardware.

### Changes

#### Native pointers

- A module whose code uses a second global that starts with a memory-0 address is refused
  (`npa-second-stack-pointer`). Before, accesses through that global went to the plain wasm
  address instead of `__synth_wasm_data` plus it. This includes modules that compiled since
  #707. (RQ-93-MULTISP)
- A module with a mutable i32 global whose start value is not a single constant is refused with
  this option (`npa-computed-global`). (RQ-93-MULTISP)
- On relocatable ARM, `call_indirect` is refused with `--native-pointer-abi`, because the
  function table has no native placement yet. It works without that option. A call that no
  export can reach does not matter, because synth does not compile it. (RQ-93-NPACALLIND, #1868)

#### Stack depth

- The stack use of a function is read from its emitted bytes. 64-bit division, remainder,
  rotate and popcnt used 12 to 48 bytes more than 0.71.0 to 0.92.0 reported.
  (RQ-93-STACKPEAK, #1341)
- Functions with float operations now get a bound instead of none. (RQ-93-STACKPEAK, #1341)

#### All modes

- A global's start value given as a constant expression, such as `1000 + 24`, is evaluated
  whole. Before, only its first operator was used. The same holds for the global start values
  synth reads to place the arena for `__cabi_arena_realloc`. A module that needs this arena and
  has a computed data offset is refused. (RQ-93-MULTISP)

### Known limitations

- The refusal is strict. A plain counter that starts inside memory 0 is refused too when the
  module also has a stack pointer. Start the counter at 0 and set only values below the
  stack pointer's start in code. A used stack pointer is refused as well if another, unused
  one starts higher, or starts at the same value and is declared later.
- A counter or index that has the highest start value itself is converted as if it were the
  stack pointer, as before. A constant between that start value and the end of memory may
  become an address even where the code means a number, as before.
- A data segment whose offset is computed or reads a global is still placed wrong or left out
  without an error, as before. Use a single constant as the offset.
- Not caught: a global that starts at 0 or outside memory 0 and gets a memory address in
  code, and a memory address in a global that is passed to the host. See
  `docs/embedder-abi-relocatable-arm.md`.
- On self-contained ARM, a global whose start value reads an imported global starts at 0
  without an error. The other paths refuse it.
- Do not pass a list from scry 1.10.0 to 3.4.0 to `--proven-safe`. synth removes the bounds
  checks such a list names, and those versions can call an access safe that is not
  (https://github.com/pulseengine/scry/issues/284). synth does not refuse these lists yet.
- The default embedded build still emits no out-of-bounds trap.

### Verify

    cosign verify-blob --bundle SHA256SUMS.txt.cosign.bundle \
      --certificate-identity 'https://github.com/pulseengine/synth/.github/workflows/release.yml@refs/tags/v0.92.1' \
      --certificate-oidc-issuer https://token.actions.githubusercontent.com SHA256SUMS.txt

### Falsification statement

This release is wrong if a module whose code uses two stack pointers for memory 0 that both
start inside it compiles with `--native-pointer-abi`, if a function's measured stack use is above
the depth `--emit-stack-depth` reports for it, or if `synth --version` does not print 0.92.1.

## [0.92.0] - 2026-12-17

This release puts Christof Petig's (cpetig) reports first and takes the first measured
performance steps on their Cortex-M4F benchmark, the cpetig/wasm-embedded wohl monitors
module. v0.91.0 refused to compile that module: function `func_25` passes a 64-bit call
argument, which was declined under #929, and #1102 then refused the object. v0.92.0
passes an i64 call argument where base AAPCS puts it (#1785) and compiles the module. On
the model the bounds-checked build now runs at 18,608 Cortex-M4 cycles per reading, down
from 25,756 at the v0.92 planning commit 32311983, with every one of 2,021 results equal to
native Rust.
**These are emulator MODEL figures, not silicon.** No v0.92 build has been run on
hardware. On a flash-wait-state model the same change moved only 7%. The release is
tracked in rivet: each record in `artifacts/release-v0.92/` carries one `line-*` tag. Fixes that
shipped in an earlier tag and are only closed here as bookkeeping are listed apart and
are not claimed as v0.92 work. **Visible changes:** an invalid module is now refused
before decode on every backend (#1207); `--target rv32i` refuses M-extension lowerings
(#1744); and ARM ELF output carries AAELF mapping symbols (#1831).

### Evidence

| Claim | Evidence | Record |
|---|---|---|
| The monitors benchmark compiles and runs equal to native at the candidate | 2,021 of 2,021 results equal native Rust under `software` and `none`; v0.91.0 exits 1 on the same command | RQ-92-PERFBENCH |
| i64 call arguments on Thumb-2 | `ORACLE i64-call-args-1785` lines pinned in oracle-kiln.yml (hosted: 400 steps, 4 legs x 10 signatures); every oracle module refused with #929 on the base | RQ-92-I64ARGS |
| A four-argument forwarding `call_indirect` compiles | `call_indirect_forward4_1798.rs`: 0 passed, 2 failed on 32311983; 36 + 12 steps agree with kiln on the branch | RQ-92-CALLIND4ARG |
| `memory.copy` / `memory.fill` move four bytes per iteration | copy768 in 973 instructions (1.267 per byte), fill768 in 784 (1.021 per byte); 137,544 calls agree with a memmove/memset model | RQ-92-BULKWORD |
| On the ARM `--relocatable` direct selector the software bounds guard takes no branch in bounds (the self-contained and optimized paths keep one taken branch per in-bounds access, was two) | `arm_bounds_guard_oracle.rs`: 1,674 calls agree with kiln, 1,402 of them traps; ordeal proves trap <=> addr+offset+width > size for both forms | RQ-92-GUARDSHAPE |
| No literal island inside a positional branch's span | `ORACLE island-1830: 2085 calls agree across 3 legs, 297 UDF traps` | RQ-92-ISLANDGUARD |
| i64 div/rem take one UDIV when both high words are zero | `ORACLE i64-udiv-fastpath: 6875 cases agree across 5 legs` | RQ-92-UDIVFAST |
| AArch64 integer locals live in registers | `aarch64_reg_locals_kiln_oracle.rs`: 5 of 7 tests fail on the base binary and 7 of 7 pass; 73 steps across 14 probes agree with kiln | RQ-92-A64REGLOCAL |
| Wrong code fixed since v0.91.0 | each row executed against kiln by the wrong-code census or its own oracle (#1826: against spec-derived expected values on unicorn, no kiln run), re-run on e9b4b726, the v0.92 planning branch head before it was squashed into 32311983 (not reachable from main) | RQ-92-CLOSE1789, -CLOSE1762, -CLOSE1763, -CLOSE1826, -CLOSE1761 |
| Invalid modules are refused | `ORACLE invalid-1207 curated: 273 refusals of 273`; valid twins: 0 refused as invalid | RQ-92-CLOSE1207 |

Where a record says its evidence is the merged PR's green CI and was not re-run for the
record, this notes section repeats that figure without re-running it either.

### Benchmark: the wohl monitors module on a Cortex-M4 model

Module sha256 `d673be3b8a876761ec5b1d65bec80dc53276e6cd12c8fba27f47c1192975c9dc`, built
from cpetig/wasm-embedded 81704be (wohl 03770de4, relay 42942f61). synth flags: `--target
cortex-m4f --relocatable --all-exports --embedder-data-init --embedder-global-init
--safety-bounds MODE`. The instrument is unicorn 2.1.4 priced with a Cortex-M4 TRM cycle
model (zero wait states, branch refill P = 2) and, separately, a flash model (5 wait states,
128-bit lines, sequential prefetch, a 64-line ART branch cache). Figures are per reading
over 1,000 readings of the boot benchmark, measured 2026-12-17. The candidate's code is
2be978bd: fc89f7d0 adds only a planning file, and a build of this release prep (`synth
0.92.0`) compiles the module to objects byte-identical to the measured ones, in both modes.
`.text` for synth is the object's section; for wasm2c and native it is the linked
contribution after `--gc-sections`, and wasm2c's includes its runtime glue. **wasm2c compiled
a rewritten module:** wabt 1.0.36 has no custom page sizes, so the harness rewrites `(memory
27232 27232 (pagesize 0x1))` to `(memory 1 1)` before wasm2c and the runtime then sets the
memory's byte size to 27,232, which is cpetig's documented method; the sha256 above is the
input of the synth rows only. Neither cycle model represents code placement (flash line
alignment of hot code); the flash model's line and branch-cache effects are an approximation.

One compliance difference favours synth in this table and is not priced out of it: wasm2c
runs with its call-depth check on, and synth emits no stack-exhaustion trap at all.
Spec-category conformance was **not measured** for any configuration in this table.

| Configuration | Bounds mode | OOB trap preservation | Stack-exhaustion trap | Instr. | M4 model cycles | Flash-model cycles | Taken cond. branches | `.text` B | = native (2,021) |
|---|---|---|---|---|---|---|---|---|---|
| synth v0.91.0, `software` or `none` | | | | refused: exit 1 (#929 on `func_25`, then #1102) | | | | | |
| synth 32311983 (v0.92 planning commit), `software` | every memory-0 access checked against R10 | traps (UDF) | none | 15,930 | 25,756 | 26,741 | 2,753 | 19,494 | yes |
| **synth v0.92.0 candidate, `software`** | every memory-0 access checked against R10; the floor form relies on the written R10 >= declared size obligation | traps (UDF); checked by `arm_bounds_guard_oracle` against kiln, not by this benchmark, which makes no out-of-bounds access | none: synth emits no call-depth or stack-exhaustion check | **13,684** | **18,608** | **24,905** | 526 | **17,354** | yes |
| synth v0.92.0 candidate, `none` | none | none: an OOB access reads or writes `R11 + addr` | none | 10,325 | 15,249 | 16,524 | 526 | 14,166 | yes |
| wasm2c 1.0.36 + clang 22 `-Os`, `WASM_RT_MEMCHECK_BOUNDS_CHECK=1` | software check against the memory's 27,232-byte size | unverified | on: wasm2c's conforming call-depth counter (`WASM_RT_STACK_DEPTH_COUNT`, the default with no signal handler), 51 `FUNC_PROLOGUE` sites; its cost is in wasm2c's figures | 12,332 | 18,524 | 19,646 | 523 | 13,734 | yes |
| native Rust (stable 1.96.1), reference | not wasm | not applicable | not applicable | 5,261 | 8,462 | 9,287 | 407 | 7,060 | reference |

- The `none` objects at 32311983 and at the candidate are byte-identical, so the whole
  change under `software` is the bounds guard: 25,756 to 18,608 model cycles (-28%) and
  2,753 to 526 taken branches, which is the `none` figure. RQ-92-GUARDSHAPE measured the
  same 18,608 on its own branch over 32311983. Before that, PR #1836 (the i64 unsigned
  divide fast path) measured 28,563 to 25,756 on its own change, from c840aef4.
- On the flash model the same change is 26,741 to 24,905 (-7%). The guard's win is mostly
  taken branches, and the flash model's branch cache absorbs most of their cost.
- The stretch target in RQ-92-PERFBENCH, synth `software` below wasm2c, is **not met**:
  18,608 against 18,524 on the model. The 18,513 in RQ-92-PERFBENCH's done-when is our own
  planning-log model figure at c840aef4, not an upstream one; the cpetig/wasm-embedded README
  at 81704be reports wasm2c at 30,846 cycles per reading on silicon, for that c840aef4 build.
- These are model figures. Christof's own silicon numbers at c840aef4 were 1.5 to 1.7 times
  the model, and the cpetig/wasm-embedded README reports bounds checks costing about 2% on
  silicon; we have not reproduced either. Silicon runs and model calibration are v0.93
  work (RQ-93-SILICONBENCH, RQ-93-MODELCALIB). The instrument is not yet in this repository
  (RQ-93-BENCHVENDOR).
- The figures describe one module that synth accepts. Acceptance across a corpus is the
  ladder in `docs/status/ACCEPTANCE_LADDER.md`, **re-measured for this release** on
  2026-12-17 at 930ee0fa (synth 0.92.0) over the 243-module corpus (manifest 243/243 OK;
  the corpus now sits at `$WORK/kept-from-work-scrub/corpora/wasm-243`). Per backend, the
  rungs default / +embedder-ack / +allow-skipped (partial objects, not accepts) / NEVER are
  arm 21 / +44 / +0 / 178, riscv 59 / +0 / +2 / 182 and aarch64 64 / +0 / +2 / 177. All 112
  components now decline (#1191). **ARM fell from 99 accepted at v0.88 to 65.** 56 core
  modules decline with an A32 branch-resolution refusal (#1639, `encode_operand2`
  non-rotated immediate) on the ladder's A32 rung, not Cortex-M Thumb-2. 4 of the 56 were
  sampled and the v0.91.0 binary already refuses each of them the same way, so this
  predates v0.92. The same arm command run with the v0.91.0 binary (06291e03) gives 21 /
  +41 → 62 / +0 / 181 NEVER: no module v0.91.0 accepts is refused by 0.92.0, and 0.92.0
  newly accepts 3, so the arm drop since v0.88 predates v0.92. The ladder's own page carries the full table and the attribution limits;
  cite it with its date and commit.

### WCET, reported apart from throughput

- **synth's own `memory.fill` loops are bounded** (PR #1853, #1846): on gale's fixture 12 of
  the 28 loops #1846 names are now proven; 16 still decline. With the word loops of PR
  #1859, the `fill40` bound falls from 509 to 123 cycles and gale's `gust:sched` state from
  1,369 to 357. `wcet_phase8_1846_fill_soundness.py`: 1,056 runs, 0 over a trip or a bound.
- **`--emit-wcet` on `cortex-m4f` prices integer code as the Cortex-M4 class** (#1829, PR
  #1833); every FP instruction declines `unmodeled-op` by name, and cortex-m7, cortex-m7dp
  and the bare `-eabihf` triple still decline `unsupported-core`.
- The i64 unsigned div/rem fast path (PR #1836) is not priced; i64 software div/rem still
  declines `looped-expansion`.

### Changes

#### Christof Petig's reports (line-cpetig)

- **i64 call arguments on ARM Thumb-2** (#1785; PRs #1791, #1824). An i64 argument of a
  direct call or `call_indirect` is passed in an even register pair or an 8-aligned stack
  slot, as base AAPCS places it, where v0.91.0 declined under #929. The issue's repro
  compiles; the reporter's fused module has no #929 decline left (on 0.91.0 the reporter
  saw 4). A refusal this change introduced on main for a ten-argument call (CALL10) was
  repaired before release (PR #1793); that shape compiled at v0.91.0.
- **A `call_indirect` forwarding four parameters compiles** (#1798, PR #1855), found in the
  reporter's fused module. It was refused with `register exhaustion`. In that module 0 of
  69 functions are now skipped, but the compile still exits 1 on module-level refusals
  (see Known limitations).
- **`memory.copy` and `memory.fill` move four bytes per iteration** on Thumb-2 and A32
  (#1828; PRs #1841, #1859), down from the byte loops the issue measured at 7 and 5
  instructions per byte. Copy keeps the memmove direction choice, and the software and mask
  range checks still run before any write. The ADDS/SUBS immediate encoding the loops need
  is fixed in the encoder (PR #1841); no shipped selector emitted that form before.
- **No literal-pool island inside a positional branch's span** (#1830, PR #1834). A
  multi-memory function longer than 4 KB under `--safety-bounds software` was refused by the
  branch-target gate; it compiles on cortex-m3, m4, m4f and m7dp. If no island site exists
  outside a span, the compile refuses with a `#345/#1830` diagnostic.
- **`--emit-wcet` on `cortex-m4f`** (#1829, PR #1833), above.
- **P3 async, three increments** (#1786; PRs #1802, #1799, #1825): `--embedder-runs-start`
  defines the start function as `__synth_start`; a legacy `pulseengine:async` import that
  nothing references is accepted with one warning (meld's current fused output has such
  imports); meld's `pulseengine:async-edges` payload is carried byte for byte on the ARM
  relocatable object. The issue's own reproducer, which CALLS `stream_new`, is still refused
  with the same `#80` decline.

#### Performance (line-perf)

- **The ARM software bounds guard** (PR #1860). On the `--relocatable` direct selector the
  guard takes no branch in bounds: `ADDS R12,addr,#k; BCS trap; CMP R12,size; BHI trap`, or
  a shorter `SUB`/`CMP`/`BHI` form when the embedder meets the written floor R10 >= memory 0's
  declared size (`embedder_r10_min_bytes` in the safety manifest, checked by `synth
  verify-embedder`), and every guard branches to one `UDF` per function. The self-contained
  `--cortex-m` image and the optimized path (`--target cortex-m4` without `--relocatable`)
  keep an inline trap, `ADDS; BCS; CMP; BLS skip; UDF`: one taken branch on every in-bounds
  access, where there were two. The benchmark below uses `--relocatable`.
- **i64.div_u / i64.rem_u take one UDIV when both high words are zero** on Thumb-2 (PR #1836).
- **AArch64 integer locals live in registers** (PR #1862): a loop-depth-weighted cost model,
  no search. A count-up loop's body goes from 6 `[sp]` loads/stores to 0.
  `SYNTH_A64_FRAME_LOCALS` restores the frame-slot model byte for byte.
- **`--proven-safe` elides the software guard on RV32 and AArch64** (PR #1851, VCR-MEM-004).
  Fixed with it (PR #1850): proven-safe and fact-spec keys were read as decoded operator
  indices while they are raw ones that count `nop`, so a key after a `nop` named the next
  operator and could strip an unproven guard. A key naming a `nop` or past the body is now
  dropped loudly.

#### Wrong code fixed (merged after v0.91.0)

- **ARM: a spilled operand was reloaded over a call's i64 result** (#1789, PR #1791).
- **RV32: a never-written i64 local returned an unwritten high word** (#1762, PR #1780).
- **AArch64: a never-written float local was returned in x0** and never in the FP result
  register (#1763, PR #1780).
- **AArch64: a 65536-page (4 GiB) memory reported 65535 pages** and refused its last byte
  (#1826, PR #1838).
- **The multi-module `.wast` merge bound a local call to another module's function** (#1761,
  PR #1780).

#### Reach (line-reach)

- **RV32:** memarg offsets past the 12-bit immediate (#1254) and calls inside a control frame
  with operands beneath the arguments (#1724), both PR #1796; the narrow i64 loads and stores
  (PR #1842); VCR-RA-003 accepts a local home written twice before it is read (#1803, PR
  #1806); `--target` declares an extension set and `e_flags` carry RVC exactly when C is
  enabled (#1744, PR #1792).
- **AArch64:** `memory.copy` and `memory.fill` on memory 0, an out-of-bounds range trapping
  before any byte is written (PR #1805); memory 0's active data segments, shipped inside
  `__synth_init_memory(base)`, which the embedder calls once (PR #1812);
  `--embedder-protects` hands the bounds trap to the embedder's page protection of the
  8 GiB + 6 B window above x28, recorded as `embedder-protects` in the safety manifest
  (PR #1827, #1811).
- **ARMv6-M (Cortex-M0/M0+):** the i32 core, structured control flow and direct calls are
  lowered, and `verify-embedder --target cortex-m0` refuses an ARMv7-M boot shim; support
  level 2 (#1301; PRs #1788, #1790). ARMv6-M stays experimental and compiles to
  `--relocatable` objects only; a self-contained compile is refused. The v0.91 records that called the i32 core delivered
  are corrected: the code first ships here (PR #1858).
- **x86-64:** `-b x86_64` compiles i32/i64 integer leaf functions, frames, division with trap
  guards and structured control flow into an ELF64 `ET_REL` (PR #1800); block params,
  multi-value, calls, globals, memory and floats are refused by name. The v0.91 x86-64
  records that called this delivered are corrected the same way (PR #1858).
- **AArch64 float locals** are read into and written from FP temps, so functions the
  selector skipped with `local.set: expected GP operand, got FP` compile (#1231, PR #1780).
- **`--local-export NAME`** keeps a wasm export out of cross-object resolution on ARM Thumb-2,
  A32 and AArch64 (#1726, PR #1823).
- **ARM ELF output carries AAELF mapping symbols** `$t`/`$a`/`$d` (#1831, PR #1835), so
  llvm-objdump no longer reads linked synth code as data.
- **synth runs as a wasm32-wasip2 component**, byte-identical to native over 279 corpus
  inputs (1,395 runs at merge; PR #1804).

#### New loud refusals

- **An invalid module** (#1207, PR #1787) is refused before decode on every backend and
  entry path: 273 of 273 curated refusals, and 0 valid twins refused as invalid.
- **`--target rv32i` refuses M-extension lowerings** (#1744, PR #1792).
- **`--local-export` on `-b riscv`** is refused by name (PR #1823).
- **An AArch64 data segment past memory 0's initial size** is refused by name (PR #1812).
- **A Thumb-2 function whose literal window closes inside a positional branch's span with no
  earlier island site** (PR #1834).

None of these was counted over the tracked corpus in its PR. The re-measured acceptance
ladder (above) shows the invalid-module refusal on the real-world corpus: 2 core modules
per backend are now refused before decode (`unexpected end-of-file`). The other refusals were not
separated out on the ladder.

#### Closed here as bookkeeping, shipped earlier, not claimed

Each has a `line-closeset` record that re-verified the fix on this release's tree:
#1205 (v0.65.0), #1210 and #1214 (v0.66.0), #1230 (v0.89.0), #1696, #1699, #1715, #1716,
#1745, #1747, #1752, #1754, #1755 and #1758 (v0.91.0). #1819 (tested docs snippets) closes
here because its last piece, `docs-inventory.json`, first ships as a signed asset with this
release (PRs #1820, #1821).

#### Gates, CI and records (line-process)

- Lockfiles, Bazel, third-party actions, the Rust toolchain and wasm-tools are pinned: every
  committed `Cargo.lock` checked and audited, Bazel with `--lockfile_mode=error`, third-party
  actions at full commit SHAs, the Rust toolchain at an explicit version on every step,
  wasm-tools from varve instead of apt's wabt, and grouped monthly Dependabot (PRs #1777, #1779, #1794, #1795, #1797, #1852). Every CI wasmtime oracle
  install names wasmtime 50.0.1 (PR #1861). Not every CI input is pinned: `unicorn`,
  `pyelftools`, `capstone` and other pip packages, the apt packages (llvm, clang, qemu,
  binutils-arm-none-eabi and others) and three `cargo install`s (kani-verifier, cross,
  cargo-cyclonedx) carry no version.
- ci.yml's comment narratives move to `docs/ci/` (495,626 to 248,567 bytes, PR #1816) and 17
  template oracle jobs run from one data file (250,040 to 234,882 bytes, PR #1818);
  `oracle-wiring-check` has a Rust port checked equivalent to the Python (PR #1817). Committed scratch files are
  deleted and a `ci-line-citations` gate added (PR #1839).
- Hosted macOS no longer gates merges; a red or no-show files a tracking issue, and
  concurrent reports share one concurrency group (PRs #1847, #1861).
- Each ORACLE summary line is written whole and pinned from its own file (#1848, PR #1849).
- The gates read YAML through rivet, and PyYAML is no longer installed; the Federated Graph
  job parses every release file (#1738; PRs #1781, #1813).
- Every VCR/RQ requirement states one need in one sentence with one deciding check (517
  requirements, PR #1822); CLAUDE.md holds the binding rules under a size ceiling (PR #1837);
  every `SYNTH_*` lever is documented and gated (PR #1840); docs snippets are tested and
  their blocks marked (PRs #1820, #1845).
- The executable wrong-code census reaches main (PR #1801): its snapshot has 40 wrong-code
  rows, of which it executes 34 (0 LIVE-WRONG, 30 FIXED, 4 NOW-DECLINES) and cites 6
  without executing them (RQ-92-WRONGCODE, partial).
- Private host names, volume paths and a LAN address are removed from tracked files (PRs
  #1782, #1810).
- The target-record job carries the fail-closed fork guard (PR #1814).
- The npm release stages the package for a maintainer's approval instead of calling
  `npm publish` (#1460, PR #1843).
- Seven v0.91 records that said DELIVERED for code first shipping here now say so (PR
  #1858).
- Dependencies: serde_json 1.0.157 (RUSTSEC-2026-0649, -0650, -0659; PR #1832), serde
  1.0.230 (1.0.229 yanked; PR #1844), ordeal 0.36.1 to 0.38.0 (PRs #1771, #1808), clap
  4.6.9 (PR #1783), and grouped minor and action updates (PRs #1784, #1807, #1809).

### Release assets

- `docs-inventory.json` is a signed release asset from this release on (PR #1821).
- Verify the checksum manifest of this release:

```
cosign verify-blob --bundle SHA256SUMS.txt.cosign.bundle --certificate-identity 'https://github.com/pulseengine/synth/.github/workflows/release.yml@refs/tags/v0.92.0' --certificate-oidc-issuer https://token.actions.githubusercontent.com SHA256SUMS.txt
```

### Known limitations

- **ARM acceptance on the ladder's A32 rung fell from 99 to 65 modules** between v0.88 and
  this measurement; 56 core modules decline on #1639 (`encode_operand2`), a refusal the
  v0.91.0 binary already makes on the 4 sampled. Not attributed further. RQ-91-CORPUS (#1643)
  is still `proposed`: its done-when also asks which modules v0.90 and v0.91 newly refuse,
  and this measurement does not answer that.
- **No silicon run of v0.92.** The benchmark is a model; the flash model moved 7% where the
  zero-wait-state model moved 28%. RQ-93-SILICONBENCH and RQ-93-MODELCALIB are the v0.93
  follow-ups, and the instrument is not yet in this repository (RQ-93-BENCHVENDOR).
- **The reporter's fused module still exits 1** (#1798, #1785): with every function compiled
  it stops on module-level refusals, the 2 active data segments (#1041,
  `--embedder-data-init` declares them), the global initialiser (`--embedder-global-init`),
  and, with both flags, two called imports `[resource-new]instance` from different modules
  that bind one undefined symbol (#1698).
- **#1785 residuals:** RV32 refuses the issue's repro; a `call_indirect` whose type has an
  f32/f64 parameter still declines #929; a callee with an i64 register parameter and i64
  arithmetic can still be refused by its own prologue (#518, #837).
- **#1786:** a module that calls a legacy `pulseengine:async` import is still refused
  (`#80`); the built-in descriptor section and stream/future values across components are
  not delivered.
- **#1846:** 16 of the 28 named loops still decline.
- **#1811:** two memories on AArch64 and the x86-64 plans are not delivered.
- **#1726:** `--local-export` is refused on RV32.
- **ARMv6-M:** gale's wdg-thin module was compiled once locally with its table, element and
  data sections stripped, not by a CI oracle; the whole module is moved to v0.93
  (RQ-92-WDGTHIN). ARMv6-M is EXPERIMENTAL and accepts `--relocatable` objects only.
- **The per-target record is not a signed release asset** (RQ-92-TARGETRECORD, partial):
  release.yml does not run `target-record`.
- **The wrong-code census population is not refreshed** to the issues open at the tag
  (RQ-92-WRONGCODE, partial).
- **The architecture-model step (#1136)** is filed for v0.92 and not performed; spar#445 is
  open (RQ-92-ARCHMODEL13).
- **npm is still at 0.69.0** (#1460). On 2026-12-17 the registry's latest is 0.69.0 and 0.91.0
  returns 404; the last Release NPM run (45005269837, 2026-11-22) failed, before the staging
  change.
- **Carried from v0.91, still `proposed` and not re-measured at this prep:** self-contained
  cortex-r5 images drop data segments and global initialisers (RQ-91-R5DATAINIT, #1640),
  the shared image builder (RQ-91-IMAGEBUILDER, #1645) and the ci-pool tripwire (RQ-91-TRIPWIREEXPR, RQ-91-TRIPWIREPROT, #1636).

### Compliance envelope

The default is unchanged: with `--safety-bounds none` synth emits no out-of-bounds trap, and
`--safety-bounds mpu` traps nothing from synth. New in this release: the ARM software
guard's shorter form is sound only when the embedder sets R10 to at least memory 0's
declared size, a written obligation recorded in the safety manifest; on AArch64,
`--embedder-protects` hands the trap to the embedder's page protection; and AArch64
functions that keep locals in x19..x27 restore them on every normal exit but not on a
trapping one, so an embedder that turns a trap into a return restores x19..x27 and SP
itself (docs/embedder-abi-relocatable-aarch64.md).

### Falsification statement

This release is wrong if any of these holds on the v0.92.0 tag:

- `synth --version` from a release asset does not print `0.92.0`, or `cosign verify-blob`
  above fails on the release's `SHA256SUMS.txt`, or that manifest does not list
  `docs-inventory.json`.
- The monitors module (sha256 `d673be3b…`) compiled with the flags above does not exit 0, or
  run through the same instrument it does not give 13,684 instructions and 18,608 model
  cycles per reading under `software` and 10,325 / 15,249 under `none`, or any of its 2,021
  results differs from native Rust.
- `cargo test -p synth-oracle --features exec` fails any of `i64_call_args_1785`,
  `call_indirect_forward4_1798`, `arm_bulk_memory_word_1828`, `arm_bounds_guard_oracle`,
  `multimem_island_guard_1830_oracle` or `aarch64_reg_locals_kiln_oracle`, or a pinned
  `ORACLE` line in oracle-kiln.yml does not match.
- An in-bounds access traps, or an out-of-bounds one does not, under `--safety-bounds
  software` on ARM, with R10 meeting the safety manifest's `embedder_r10_min_bytes` on a
  `--relocatable` object.
- A fixture of `crates/synth-cli/tests/invalid_module_refused_1207.rs` compiles on any
  backend.
- `issue_closure_check.py` at the tag closes an issue that no implemented
  `issue-scope: closes` record in `artifacts/release-v0.92/` authorises.

## [0.91.0] - 2026-11-21

This release fixes wrong code first. Silent wrong code is fixed on ARM, RV32 and the
native-pointer ABI; in each case the compile exited 0 and the program computed something different
from wasmtime. Each fix was checked red before and green after by execution against wasmtime or
kiln under unicorn, except the MPU encoding fix, which is unit-checked against ARM's CMSIS table,
and the export-alias fix (#1746, #1752), which is checked on the object's symbol tables; no
hardware was run.
Where supporting an input is out of scope, it is now refused loudly, and each new refusal is
counted below over the population its PR measured. **Visible changes:** a Cortex-M module that
calls a function import now compiles to the `--relocatable` object, and a single-function
Cortex-M compile of a function that makes any call is refused (#1767, below); a WebAssembly
component is refused instead of decoded (#1191); and no Intel macOS (x86_64-apple-darwin) assets
are built. How many real-world modules newly refuse was **not measured**: the 243-module
acceptance-ladder corpus was not mounted, so the ladder was not re-run (RQ-91-CORPUS).

### Wrong code fixed: ARM

Every figure is from the delivering PR's own differential, red on its base and green on its
branch, as recorded in its release artifact; PR #1767's import boundary, `select`,
`compile_module` and multi-result entries have no release artifact, and their figures are
recorded in the PR body.

- **The import call boundary** (#1696, #1755, #1699, #1758; PR #1767). On default flags a
  Cortex-M module that calls a function import was an `ET_REL` object built from functions
  compiled for two different models, and gave wrong values four ways: a value across a call
  (60 of 60 steps wrong), arguments (45 of 63 wrong), dispatch (9 call sites to
  `__meld_dispatch_import`, 0 of 33 linkable), and a store then load (12 of 30 wrong). Such a
  module is now the `--relocatable` compile, whole: an import is called directly by its bare
  wasm field name under AAPCS, with R11/R10/R9 set by the embedder, and the Meld dispatch
  fallback is removed. No synth output references `__meld_dispatch_import` and the `--link`
  script no longer declares it. Active data segments and global initialisers in such a module
  need `--embedder-data-init` / `--embedder-global-init`. A module whose imports are never
  called from a retained function is still a self-contained image, byte for byte. After the
  fix every leg agrees with the reference, and the default object equals the `--relocatable`
  object on 12 of 12 target and module pairs.
- **Export aliases** (#1746, #1752; PR #1767). The decoder kept only the last export name of a
  function, so a module exporting one function under two names lost exports at exit 0, and an
  export spelled `func_K` captured `call K`: on ARM it returned 222 where wasmtime returns 111.
  Every export name is now a global symbol at the same address on every relocatable writer, and
  a name that cannot be emitted is refused.
- **i32 `select` on the direct selector** (#1754; PR #1767). The in-place form wrote over a
  register still on the operand stack: `f(5,1,7)` returned 14 where wasm returns 12. 128 of 880
  cases were wrong on the base (32 of 176 on each of four legs), 0 after.
- **An i64 result lost its high word at an explicit exit** (#1710, PR #1718). 29450 of 52800
  cases correct on the base, 52800 of 52800 after, over 32 producers x 11 exits x 3 signatures
  on cortex-m4, m4f, m7dp, r5 and two self-contained images.
- **An i64 `select` on a fused compare picked the wrong half** (#1711, PR #1719). 3131 of 4188
  on the base, 4188 of 4188 after, on seven legs including cortex-r5 A32.
- **div/rem/rotl scratch temps landed on the op's own operands or on a pending value** (#1712,
  #1715, #1716, #1721; PR #1722). 21548 of 23056 on the base, 23232 of 23232 after; a second
  oracle over values pending below the op, 116016 of 117544 (64 declines) on the base, 117992 of
  117992 (0 declines) after.
- **An i64 local round trip dropped a word** (#1713, #1241; PR #1728). `local.get` of an i64
  param then `local.tee` lost the high word. 228 of 851 calls wrong on the base, 0 of 855 after;
  #1241's three boot-sweep pins now measure 0 and are deleted.
- **A param after a wide param was read and written at the wrong home**, on ARM and RV32 (#1714,
  PR #1725). 961 failures on the base, 0 after.
- **An `if` arm ending in a transfer left its dead values for the code after the `if`** (#1691,
  PR #1694). The refuting module returned 0 / -7 where wasmtime returns 99 / 93 on cortex-m4 and
  cortex-r5. 788 failures in 1392 emulations on the base, 0 after.
- **An ARM function did not return its wasm stack top** (#1450, PR #1697). The base was wrong on
  111 cells; after the fix 500 values equal wasmtime, with 76 refusals (below).
- **An imported global shifted every defined global's slot** (#1676, PR #1680). 14 of 32 compared
  values wrong on the base, 0 after; a read of an imported global now refuses.
- **A called import whose symbol collided with a defined name bound to the definition** (#1698,
  PR #1700). `use_import()` returned 7 where wasmtime returns 42, on all five configurations.
  Such an import is now refused on every backend.
- **A component was decoded as one flattened module** (#1191, PR #1687). 35 of 35 shape and
  mode cases were accepted or wrong; one export returned 2 where wasmtime's component runtime
  returns 101. A component is now refused, naming `meld fuse`.
- **The published MPU model encoded each PMSAv7 region at twice its size** (#1677, PR #1678). The
  RASR SIZE field is now log2(size) - 1, checked for all 28 sizes against ARM's CMSIS constants.
- **Workaround for older versions:** compile with `--relocatable` for the import boundary; none
  for the others.

### Wrong code fixed: RV32

- **A value pending below an i64 div/rem did not survive the long-division core** (#1717, PR
  #1727). 108 wrong vectors over 27 exports on the base, 1396 of 1396 after.
- **i64 `clz`/`ctz`/`popcnt` left the result's high word unwritten** (#1720, PR #1729). 54 wrong
  vectors over 9 exports and 15 declines on the base, 1752 of 1752 after.
- **Code after an `if` read a dead arm's value** (#1739, PR #1748). 137 failures in 395
  emulations on the base, 0 in 602 after; 11 functions newly compile.

### Wrong code fixed: the native-pointer ABI

The per-shape native-pointer guards are replaced by one address-provenance decision and one
validator over the emitted stream (#1672, #1568, #1604, #1661, #739; PR #1682). The `fn npa_*`
helpers fall from 15 to 6, and the three per-shape refusals and their call sites are deleted;
the change is a net addition of lines (+2554 / -1018 over `crates/`).

- **A constant static address reached through arithmetic or a `select`** (#1568) faulted; 4 of 4
  equal after, and 59 matrix cells refused on the base now execute equal.
- **A memory-0 static below the stack-pointer init** (#739) now executes equal or, with a
  run-time offset, is refused.
- **A memory-0 address stored in a data segment and dereferenced** (#1672) faulted where
  wasmtime returns `0x88776655`; it is now refused as `npa-data-pointer (#1672)`.
- **An access straddling into a data segment through a computed constant** (#1604) is now
  refused as `npa-region-straddle (#1604)`.
- **In-bounds memory-0 bulk ops trapped under `--safety-bounds software`** (#1661): 0 of 4 in-bounds
  calls were correct; the module is now refused.
- gale's censuses of its core modules found false-positive refusals on earlier revisions of the
  branch; after the fix, the four modules involved compile on cortex-m3 and cortex-m7dp
  byte-identical to the base 0185ba07.

### Reach

- **f32/f64 loads and stores on a non-default memory** are lowered (#1673, PR #1689): 0 of 1666
  calls compiled on the base; on cortex-m7dp all five fixture functions compile, and cortex-m4f
  declines f64 with memory 0's own refusal. Nothing newly refuses.
- **AArch64 compiles dead code that pops below its frame's entry height** (#1740, PR #1749),
  where it panicked or declined: 56 spec exports and 54 tracked-corpus functions newly compile,
  and 279 calls to the new or changed tracked exports match wasmtime.
- **ARMv6-M: `--target cortex-m0` and `cortex-m0plus`** (#1301, PR #1685), refuse-only,
  relocatable only, support level 3. There is no ARMv6-M lowering: every emitted instruction is
  checked against the ARMv6-M encoding table and a function with anything outside it is
  refused. Over 268 tracked inputs cortex-m0 accepts 83 of 1532 exported functions (cortex-m3:
  1247). The ARMv6-M oracle executes on unicorn's Cortex-M0 model (PR #1743), and nine
  flag-setting ops are their own variants under an NZCV-liveness verifier over the emitted Thumb
  bytes (PR #1750).
- **MPU isolation facts for the embedder** (#1145). `--emit-memory-facts` writes each function's
  direct memories and calls for gale's build-time MPU gate (PR #1681), and `--mpu-layout
  pmsav7|pmsav7-srd` pads each `.synth.wasm_mem_k` to a legal PMSAv7 region (PR #1683). synth
  still emits no MPU programming.

### New loud refusals

- **A single-function Cortex-M compile of a function that makes a call** (PR #1767):
  `--func-name`/`--func-index` on cortex-m of a function with any call, internal or import. It
  used to ship a `bl` to itself at exit 0, the Thumb twin of #1645. Over 268 tracked files, 86 of
  1492 `--func-name` compiles per Cortex-M target newly refuse (53 files). Compile the whole
  module or use `--relocatable`.
- **Multi-result entry points** (#1450; PR #1767): a function with more than one result that is
  exported, in a compiled element segment or named by a single-function compile, on ARM, RV32
  and AArch64. It used to compile and return only its last result. The spec census pins move by
  2 each (1491 / 1398 to 1493 / 1400).
- **A multi-result call or `call_indirect` on ARM** (#1450, PR #1697): over 268 tracked files one
  function newly refuses (`control_call_drop` `f`, the wrong one), and the spec compile census
  moves 7 `call.wast` functions.
- **A read of an imported global on ARM** (#1676, PR #1680): 22 of 256 spec invocations; 0 over
  the tracked corpus.
- **A called import whose symbol collides** (#1698, PR #1700): 13 spec invocations of 12,620; 0
  changed bytes elsewhere.
- **A WebAssembly component** (#1191, PR #1687): every component input.
- **RV32 functions that touch an i64 param** (#1714, PR #1725): 12 spec functions, some wrong on
  the base and some right only by chance. cortex-m7dp gains 7.
- **The native-pointer refusals above.** 0 newly refuse over the repo corpus. One stated cost
  (PR #1682): `while p != 0x2008`, where a segment starts at 0x2008, executed correctly on the
  base and is now refused as `npa-end-pointer-compare (#1604)`.

### Verification you can see

- **A Rust execution oracle on kiln and unicorn** (`crates/synth-oracle`, PR #1751). Its first
  oracle runs 22 probes on cortex-m3 and rv32imac: 6048 cases agree with kiln, and a planted
  reference (kiln running `i32.sub` for `i32.add`) disagrees on 120 of 144 per leg.
- **`target-record`** writes synth's half of North Star O1 as one schema-valid
  `north-star-input.O1.json`: reach, execution match, WCET and hardware run per target, each
  with an in-run negative control (PR #1766).
- **Backend support levels L1 to L3** are pinned in `claims.yaml` and held by
  `support_level_check.py` (#1286, PRs #1688, #1742). One L1 criterion is recorded as **not
  met**: the acceptance ladder's `arm` rung compiles A32, not Cortex-M Thumb-2. The RV32 and
  AArch64 selectors gained line-count ratchets.
- **The spec-execution ratchet reds on a corrupted `.wast` expectation** instead of filing it as
  not representable (PR #1695).
- **Each oracle's emulation floor is held against the base tree** by `oracle_wiring_check.py
  --floor-base`, replacing the summed pin that a compensating move could pass (#910, PR #1679).
- The x86-64 groundwork moves the relocatable object plan and ELF64 RELA writer to
  `synth-core` with per-site addends; 1180 of 1180 AArch64 invocations are byte-identical
  (PR #1765).

### Release assets

- **No x86_64-apple-darwin (Intel macOS) assets** from this release on (PR #1760). Intel Mac
  users: build from source (`cargo install --git https://github.com/pulseengine/synth
  synth-cli`). `npm install @pulseengine/synth` on an Intel Mac now fails with an
  unsupported-platform error. Five tarballs remain.

### Gates and tooling

- Three required gates fail closed: the Rivet Validation classifier, the Z3 verdicts and an
  empty claims ledger (PR #1730).
- Every self-hosted job's fork guard fails closed, and a check refuses the fail-open form;
  57 jobs moved (PR #1768).
- The workflows behind the 10 required contexts run on `merge_group` (PR #1759). GitHub-hosted
  jobs are pinned to `ubuntu-24.04` (PR #1753); 33 apt-free jobs moved to the self-hosted pool
  (PR #1708); a PR's superseded runs are cancelled (PR #1686).
- CI builds the synth binary once per run and 34 oracle jobs download it, checked against a
  fingerprint of the commit, `Cargo.lock`, profile and features; the mutation survey replay runs
  only when the diff can reach it, Fuzz Smoke is one job and cargo-deny is a pinned prebuilt
  (PR #1770).
- The pinned Python wasmtime oracle moves from 48.0.0 to 50.0.1 (PR #1764).
- `extract_r1_numbers` skips binary-name digits and merges thousands separators (#1575,
  PR #1690).
- Dependencies: ordeal =0.22.1 to =0.36.1, with synth-verify taught the five 0.28 derived-op
  nodes (PRs #1705, #1732) and the ordeal crates built optimized in the dev profile (PR #1706);
  the wasm-tools family to 0.263 (PR #1707); z3 0.21.1 to 0.23.0 (PRs #1702, #1733); object
  0.40.0 to 0.41.0 (PR #1734); chrono dropped, unmaintained per RUSTSEC-2026-0543 (PR #1736).

### Known gaps

- **Self-contained cortex-r5 images still ship `.text` only** (RQ-91-R5DATAINIT): active data
  segments and global initialisers are dropped with exit 0. Re-measured on 0.91.0 at release
  prep: 0 copies of the segment bytes.
- **The shared image builder was not built** (RQ-91-IMAGEBUILDER): 10 distinct builders remain.
- `compile_module` still reads the module-level tables from the caller on ARM and RV32 (#1745),
  and cortex-r5 and float or stack arguments at an import were not executed (#1696); stated in
  PR #1767.
- **npm is still at 0.69.0** (#1460). On 2026-11-21, 0.90.0 and 0.89.2 return 404; the last
  publish attempt (run 42434103438) failed with `E_STAGE_REQUIRED`. Carried.
- The ci_pool_tripwire still cannot resolve an expression `runs-on` (5 of 10 required contexts)
  and its drift cross-check still prints UNAVAILABLE in CI (RQ-91-TRIPWIREEXPR,
  RQ-91-TRIPWIREPROT).
- The architecture-model step (#1136) is filed for v0.91 and was not performed; spar#445 is
  still open.

### Compliance envelope

The default is unchanged: with `--safety-bounds none` synth emits no out-of-bounds trap, and
`--safety-bounds mpu` traps nothing from synth (it is accepted only on an ARM `--relocatable`
object with `--embedder-mpu`). `--emit-memory-facts` and `--mpu-layout` give the embedder facts
and a region layout; the embedder still programs the MPU. Under `--native-pointer-abi
--safety-bounds software`, a module with a memory-0 `memory.fill` or `memory.copy` is now refused
instead of trapping in bounds (#1661).

## [0.90.0] - 2026-11-07

This release fixes wrong code first. Three classes of silent wrong code are gone: A32 branches,
calls and entry state; `call_indirect` type identity; and a partial `f64.store` before a trap. In
each, the compile exited 0 and the program computed something different from wasmtime. Each fix
was executed against wasmtime before and after, under unicorn; no hardware was run. A fourth
change adds a trapping mode where none existed: `--safety-bounds software` now bounds-checks
memory k > 0. **One visible break:** a bare `synth compile x.wat`, with no `--target`, now
refuses (below); pass `--target cortex-r5` for the same A32 code. Where an input
is out of scope, it is now refused loudly, and every new refusal is counted below. The spec
suite now executes its assertions as a required check. The counts cover this repository's
fixtures and the vendored spec suite; how many real-world modules newly refuse was **not
measured**, because the 243-module acceptance-ladder corpus was not re-run.

### Wrong code fixed

Every figure is from the delivering PR's own differential against wasmtime. The current form of
each oracle was re-run on the 0.90.0 release-prep binary through `scripts/oracle_run.py` and
passed at its declared floor: `a32_control_flow_1639` 905, `a32_image_1645_1640` 54,
`call_indirect_type_1643` 160, `f64_store_partial_1642` 87 and `memk_bulk_oob_1619` 214.

- **A32 (`--target cortex-r5`, and ARM with no `--target`): branches, calls and entry state
  were wrong** (#1639, #1641, #1645, #1640). The Thumb-2 Cortex-M targets were not affected.
  - **Branches** (#1639, #1641). Every A32 branch to a label shipped as a placeholder that
    jumps one instruction ahead. So `br_if` landed one instruction past itself, a loop back-edge
    became a forward skip, and `br_table`/`if`/`else` took the wrong arm. Numeric branches were
    written in Thumb halfword units and read by the A32 encoder as words. A
    `--safety-bounds software` guard, and the trap guard of every i32 `div_u`/`div_s`/
    `rem_u`/`rem_s`, therefore branched to itself: a non-zero divisor spun forever. On v0.89.2's
    code base, 908 of 1471 A32 vectors were wrong or hung; with the fix, 1541 of 1541 passed
    (PR #1644, base c20d37b2). The oracle now runs 905 emulations, after #1662 dropped its
    no-target image leg, which is now refused (below).
  - **Calls** (#1645). A self-contained cortex-r5 image left every internal `bl` unpatched, as
    a branch-and-link to itself, and still printed "resolved in place". Calls are now patched;
    any call that cannot be patched is refused. The new oracle was 54 of 54 wrong on the base
    and is 54 of 54 correct, including a call inside a loop (PR #1662). A call inside a loop in
    #1644's control-flow oracle hung on 3 of 4 vectors before.
  - **Entry state** (#1640). A cortex-r5 image marked its entry point and functions as Thumb,
    so a core entered A32 code in the wrong state. They are now even (ARM state) (PR #1662).
  - **Workaround for older versions:** build for a Thumb-2 Cortex-M target. There is none on
    the A32 path.
- **`call_indirect` ignored WASM 3.0 type identity** (#1643). A function type declared in two
  different `rec` groups, or at a different depth of a `sub` chain, is a different type, and an
  indirect call through the wrong one must trap. synth compared types structurally and made the
  call. The type check now uses canonical type identity and declared subtyping. Where one
  equality compare cannot be sound, the dispatch refuses loudly. The new oracle runs cortex-m4,
  cortex-m7dp and AArch64: 95 divergences on the base (87 calls returned a value where wasmtime
  traps), and after the fix 146 calls match plus 10 expected refusals (PR #1658, base
  c20d37b2). 12 spec directives that were wrong now pass or refuse. **Workaround for older
  versions:** none.
- **An out-of-bounds `f64.store` wrote half its value before trapping** (#1642). This affected
  cortex-m7dp, the only target that accepts scalar f64, under `--safety-bounds software`. A store
  that straddled the end of memory wrote its low word, then trapped. The spec requires a
  trapping store to write nothing. One guard now covers all 8 bytes before either word is
  written. The new oracle compares the trap and the whole of linear memory: 24 of 87 wrong on
  the base, 87 of 87 after (PR #1659, base c365a154). `memory_trap.wast` lines 269 and 282
  now pass. `--safety-bounds none` and `mpu` output is byte-identical. **Workaround for older
  versions:** none.
- **New: memory k > 0 can trap out-of-bounds accesses** (#1619). This is a new trapping mode, not a
  fix of a compile that exited 0. Before this release, no
  configuration made an out-of-bounds access to a non-default memory trap. Under the default
  `none` (and `mpu`, which emits the same object), an out-of-bounds `memory.fill`/`memory.copy`
  wrote the in-bounds bytes and then past memory k's end, where wasmtime traps. `software` and
  `mask` refused every memory-k op. Now `--safety-bounds software` checks each memory-k
  load, store, fill and copy against that memory's own size, `__synth_mem_size_k`, and a bulk op
  checks every side's whole range before it writes a byte. The new oracle, over three memories
  of three sizes, passes 214 of 214; on the base both software legs refused to compile (PR #1660,
  base c20d37b2). Under `software`, 261 functions newly compile and 7 spec files go from rc 1 to
  rc 0; their directives were run against wasmtime, and 274 `assert_return` and 177
  `assert_trap` pass. `none` and `mpu` are unchanged and still do not trap on memory k.
  **Workaround for older versions:** none existed.

### New loud refusals

- **No-target self-contained ARM images** (#1640, the maintainer's decision). With no `--target`
  and no `--cortex-m`, ARM code is A32 but the image builder is the Cortex-M one, and no core can
  run the result. It is now refused, and the error names three alternatives: a Cortex-M target,
  `--target cortex-r5`, or `--relocatable`. Over the 268 tracked `.wat`/`.wasm` files, v0.89.2
  against 0.90.0, two different units newly refuse, and they are not added together: **133**
  module-level compiles, one per file whose image used to build (every `--all-exports` compile,
  and equally the default `synth compile x.wat`, which takes the same path); and **978**
  single-function compiles (`--func-name`, every exported function), in 185 files. That is 197
  distinct files in either mode. Every one of those images was unrunnable before.
  In-repo callers (the release smoke script, two verify tests, the wsc e2e script, the README)
  moved to `--target cortex-r5`. Source: PR #1662, whose 179 for `--func-name` compiled only the
  first export of each file; the counts here were re-derived over every export at the v0.90 cold
  review.
- **cortex-r5 single-function compiles of a function that makes a call** (#1645): **107**
  `--func-name` compiles newly refuse, in 65 files, because one function cannot hold its callee;
  use `--all-exports`. Across this refusal and the one above, 212 distinct files are affected.
  Source: PR #1662, whose 48 compiled only the first export of each file; re-derived over every
  export at the v0.90 cold review.
- **`call_indirect` where one compare cannot be sound** (#1643): `run` in `type-rec.wast`'s
  modules at lines 179 and 188 on ARM, and `run` at `type-subtyping.wast` line 318 on AArch64.
  2 spec directives per leg moved from executed-and-wrong to a named refusal. Source: PR #1658.
- **`--native-pointer-abi`: an access whose bytes span two data regions** (#1604). It used to
  read or write the wrong region: `i32.const 0x1ffe i32.load` returned 0 where wasmtime returns
  `0x32310000`. **0** gale-shaped fixtures newly refuse; over the repo corpus (581 inputs, 1162
  cells), 2 cells moved, both in one function that was already refused. The oracle: 88 of 88
  calls equal and 255 of 255 refusals, against 0 of 255 refused on the base 175af4f3. Source:
  PR #1664.
- **`--native-pointer-abi`: a dynamic access whose offset lands in the static region** (#1568
  shape 2), in a module with no stack-pointer global. It used to fault where wasmtime returns
  `0x44332211`. The whole module is now refused with `npa-dynamic-static-offset (#1568)`.
  **0** inputs newly refuse over the repo (241), spec (257) and gale-shaped (49) populations.
  Source: PR #1667.

Nothing newly refuses from #1639/#1641 (PR #1644's census), #1642 (PR #1659) or #1619
(PR #1660).

### Verification you can see

- **The spec suite executes** (#1636). A new job runs every top-level `assert_return` and
  `assert_trap` of the 257 spec files on cortex-m4 (default bounds) and cortex-m7dp
  (`--safety-bounds software`) and checks each result against the `.wast` file's expected value.
  Every one of the 57,588 directives is counted as pass, fail or not-representable with a named
  reason. At this release it executes 11,634 directives on cortex-m4 and 24,042 on cortex-m7dp.
  The 53 that still fail are pinned exactly: all are the #539 fixed-memory `memory.grow`
  envelope. `spec-suite execution (#1636)` is now one of main's 10 required checks. The job found
  #1643 and #1642, both above. Sources: PRs #1638, #1669, #1670; counts from the runner as
  re-run in PRs #1659 and #1667.
- **The falcon harness is committed** (#1318). `scripts/repro/falcon_exec_1318.py` re-derives the
  reporter's module result from the tree: 2204 of 2204 calls match wasmtime (`configure` 42 of
  42, `cabi_realloc` 60 of 60, `step` 1000 of 1000 on a garbage machine and on a zeroed one).
  Controls built at d4c0b232 and ce348045 fail. It is not run in CI: the reporter's module is
  not vendored and each fetch needs the maintainer's approval. Source: PR #1663.

### Gates and tooling

- `recurring_na_filing_check --self-test` now exercises the patch-release key; two mutants it
  missed now red it (#1653, PR #1666).
- `issue_closure_check` given a tag that does not exist prints one `REFUSED` line and exits 2,
  where it used to print a traceback (#1655, PR #1666).
- An open issue whose delivering record arrived after its release's tag, so no audit authorised
  it, now fails the closure gate as `DELIVERED BUT NO AUDIT AUTHORISES IT` (#1611, PR #1668).
- Two shipped fixes gained tests that go red when the fix is undone: the memory-k i64 local
  shape (#1654) and the Thumb-2 estimator landing check (#1656) (PR #1665).
- `ci_pool_tripwire` and `runner_redundancy_check` resolve required contexts across every
  workflow (PRs #1669, #1670).

### Known gaps

- **#1604 and #1568 stay open.** Not caught: a run-time base whose offset is not relocated; a
  bulk access with a non-constant length; a constant reached through arithmetic or through a
  local with a non-constant definition; an offset below the first segment whose base carries the
  access into the statics; a module with no data segments; and, with a stack-pointer global, a
  dynamic offset into data below its init. Sources: PRs #1664, #1667.
- **Self-contained cortex-r5 images ship `.text` only.** Active data segments and global
  initialisers are silently dropped, and no startup sets SP, R9 or R11. Found in PR #1662;
  no issue is filed.
- **`--target cortex-m3 --func-name` on a function that calls another still ships a `bl` to
  itself** and exits 0, the Thumb twin of #1645. Found in PR #1662; no issue is filed.
- **Under `--native-pointer-abi --safety-bounds software`, an in-bounds memory-0 `memory.fill`
  or `memory.copy` traps** (#1661, open). This predates v0.90 (PR #1660).
- The A32 path does not run the Thumb-2 estimator landing check. An estimator drift there would
  be mis-retargeted rather than refused; PR #1644 measured 0 occurrences over the corpus.
- **npm is still at 0.69.0** (#1460). On 2026-11-07, 0.89.0, 0.89.2 and 0.90.0 return 404. The
  last publish attempt (run 42084323724) failed with `E403 E_STAGE_REQUIRED`: the token can
  only publish to a staging area. Carried to v0.91.
- The architecture-model step (#1136) is filed for v0.90 and was not performed; spar#445 is
  still open.

### Compliance envelope

The default is unchanged: with `--safety-bounds none` synth emits no out-of-bounds trap, and
`--safety-bounds mpu` traps nothing from synth (it is accepted only on an ARM `--relocatable`
object with `--embedder-mpu`). What changed is under `--safety-bounds software` only: memory k >
0 is now bounds-checked (#1619), and an out-of-bounds `f64.store` writes nothing before it traps
(#1642). `--safety-bounds mask` still refuses every memory-k access. Required checks: for the
wrong-code differentials of #1573, the maintainer kept the required set as it is, so no ci.yml
job that runs them became required. The one context added this release, `spec-suite execution
(#1636)`, was a separate request, #1636's own acceptance criterion; main now requires 10 checks.
`scripts/merge_ritual.sh` refuses a merge
while any non-advisory check is red, but GitHub does not block a merge made outside it. Of 27
wrong-code scripts, 1 runs in a required context, 25 run in ci.yml jobs that are not required,
and 1 (the falcon harness) runs in no workflow.

## [0.89.2] - 2026-11-05

A patch release for two silent wrong-code defects on the Cortex-M path. In both, the compile
exited 0 with no warning and the program computed the wrong thing. Both were executed against
wasmtime before and after the fix. No other compiler change ships: the only crate files that
changed besides the version bump are the ones in these two fixes (`git diff --stat v0.89.1 HEAD -- 'crates/**/*.rs'`).
The compliance envelope is unchanged: the default build still emits no out-of-bounds trap.

### A parameter register was reused for a constant while the parameter was still live (#1635)

Reported by cpetig on 0.88.0 and 0.89.0. In a function whose first parameter (r0) is read only
after a forward branch rejoins, for example a Rust function returning its result through an sret
pointer, 0.89.1 and earlier could write a constant into r0 before that read. The stores through
the pointer then landed at linear-memory address 0 and 4 instead of the caller's slot.

- **Cause.** The constant-reuse pass (const-CSE) looks for a free register to hold a repeated
  constant. It accepted any register that was not read or redefined before the end of the
  straight-line segment. The reporter's segment ends at a forward branch, so r0 looked free while
  the code after the join still read it. A register is now free only if the segment redefines it
  after the constant's last use. The selector's parameter reservation was correct.
- **Where.** ARM only: const-CSE runs only in the ARM backend. The new oracle was red on every leg
  it runs: cortex-m3, m4f, m7, m7dp and m55 `--relocatable` with the embedder flags, cortex-m7
  `--no-optimize`, and cortex-m3 and m7dp self-contained. The pass runs on every Cortex-M target,
  so other profiles (cortex-m4, for example) change bytes too.
- **Workaround for older versions:** `SYNTH_CONST_CSE=0`. On the 0.89.1 binary the oracle passes
  64 of 64 with it set.

**Execution evidence.** `scripts/repro/r0_clobber_1635_differential.py` (new, wired in CI) runs the
reporter's `bump` from their bump.wasm, unchanged except for an added export, plus the reporter's
reduced `min`. Each runs on 8 legs x 8 vectors in unicorn against wasmtime, comparing all of linear
memory after every call. Re-run for this release:

    synth 0.89.1 (v0.89.1 tag):  #1635 differential: 32 of 64 mismatched
    synth 0.89.2:                #1635 differential: all 64 green

**Changed code.** PR #1637 measured 242 in-repo modules x 8 configurations: no module changed
compile status, and 29 functions changed bytes. Only three grow (`const_cse.wat` `large3`, `neg`,
`small3`); the rest use a different holder register. 28 of the 29 were executed against
wasmtime. The 29th, `store_below`, calls an import and was checked by diff only. This release
re-measured a different population: 552 in-repo source files x 13 configurations, see
`RQ-89-R0CLOBBER`. There, 29 distinct Thumb functions change from this fix:

- 26 change on self-contained images. They were executed on cortex-m4 self-contained against
  wasmtime, with return values compared.
- 3 change only under `--native-pointer-abi` (`anti_pinch` `init` and `set_target`,
  `stack_canary_687` `set_canary`). These were checked by diff only: each holder moves into a
  register the function saves and restores.

### Do-while loops whose condition landed in a high register hung (#1206)

On the default optimized path (self-contained cortex-m3, m4, m4f, m7, m7dp and m55: every
Thumb-2 Cortex-M profile `--target` accepts), a do-while loop's back-edge landed 6 bytes short whenever the loop condition was allocated to R8. It landed after
the loop's increment, so any loop that needed a second iteration never terminated.

- **Cause.** The optimized path places branches by summing an estimate of each instruction's
  size. That estimate is a hand-written copy of the encoder's rules, and it under-counted the wide
  forms: it sized a high-register `SetCond` at 6 bytes (the encoder emits 10) and `cmp r8, #0` at
  2 (the encoder emits 4).
- **Fix.** An operand-class sweep compared the estimate with the real encoder
  (`crates/synth-backend/tests/estimator_encoder_agreement.rs`, no allowlist). It sweeps the 70
  `ArmOp` variants that the test classifies as emitted by the optimized path, out of 224. The
  other 154, among them `B`, `Bcc`, `Mvn`, `Umull`, `Mla` and every `F32*`, `F64*` and `Mve*`
  op, are classified as not emitted there and are not swept; the test's own documentation calls
  that classification a claim it cannot prove. For the 70 it generates 291,779 instructions
  across register, immediate, offset, shift, condition and displacement classes (all of R0-R12
  for ops with up to three register operands, representative registers for the multi-register
  i64 expansions). The encoder accepts 244,092 of them, and the estimate now equals the encoder
  on every one. The sweep found further disagreements besides #1206's two, and each is fixed.
- **New compile-time check.** Every branch whose displacement came from the estimate is now
  checked against the real encoder's layout. If a branch would not reach the instruction it was
  resolved to, the compile is refused instead of shipping a misplaced branch. On the fixed tree
  the check fires 0 times across the corpus (PR #1646).

**Execution evidence.** `scripts/repro/optloop_backedge_1206_differential.py` (new, wired in CI)
runs 8 exports x 80 vectors x 6 targets (cortex-m3, m4, m4f, m7, m7dp and m55) on the
self-contained default image. Every export is asserted to take the optimized path, and each run
has a 100k-instruction budget. Re-run for this release with the cortex-m55 leg, added after the
cold review found that m55 hung too:

    synth 0.89.1 (v0.89.1 tag):  FAIL: 1914 of 3840 emulations differ from wasmtime or hang
    synth 0.89.2:                PASS: 3840 emulations match wasmtime

On 0.89.1 every target fails 319 of its 640 runs, all of them hangs, cortex-m55 included; the R7
control passes on every target.

The spec-suite parity oracle had pinned this defect as a known wrong answer
(`control_loop.wast` `countdown`). That pin is removed. In PR #1646 the oracle failed with the pin
still in place, because the pinned wrong answer had vanished. It passes without the pin
(re-run for this release).

**Changed code.** Measured for this release (552 files x 13 configurations): with
`SYNTH_CONST_CSE=0` on both sides, exactly 8 functions change on each self-contained Cortex-M
target, cortex-m55 included: `countdown` and the 7 loop shapes of the new oracle. The new oracle
executes the 7 loop shapes on cortex-m3, m4, m4f, m7, m7dp and m55, and the parity oracle
executes `countdown` on cortex-m4 only, so `control_loop.wast` `countdown` is not executed on the
other profiles. PR #1646 measured 0 changed functions on
cortex-m4 `--relocatable`, RV32 and AArch64.

**WCET.** In PR #1646, of 530 `--emit-wcet` sidecars, 6 functions' bounds rose by 10 cycles and
none fell. Each contains an i64 comparison into a high register, which the old estimate sized at
12 bytes against an encoded 16. Those earlier bounds were computed from an under-sized
expansion. Whether one was exceeded at run time was not measured.

Re-measured for this release, both fixes together: 910 sidecars over the 552 files on cortex-m3
and cortex-m4, self-contained and `--relocatable`. 900 are identical, and no bound fell.

- From #1206: 5 functions rise by 10 cycles each (`select_i64cmp_973.wat`'s four, and
  `vcr_reach_001_i64_pair.wat` `cmp64`).
- From #1635: `const_cse.wat` `neg` rises 21 -> 23 cycles and `small3` rises 25 -> 26. In both,
  a constant is now materialized again where the hoist was declined.

### Also in this release

- **A new compile-time refusal:** Thumb-2 `CMN` with a shifted-register operand used to encode as
  a 16-bit NOP. It is now refused. No code path in synth builds that form today, so no module is
  affected. Measured for this release: 0 modules and 0 functions newly refuse, across the 13
  configurations.
- **cortex-r5 (A32) is not fixed.** Both fixes change A32 bytes:
  - #1206's 8 functions are wrong on A32 both before and after. The cause is the optimized
    path's numeric branch offset, a Thumb halfword count that the A32 encoder reads as a word
    count. That is the offset-unit mismatch #1641 names, and open PR #1644 (for #1639 and #1641)
    retargets these numeric branches too. Measured with this release's fixture on cortex-r5,
    entered at each function's symbol under unicorn (not booted, #1640), by a scratch harness
    that is not in the repo (see the v0.89.2 review's disposition): 383 of 640 runs are wrong on
    0.89.1 and on 0.89.2, and 0 of 640 with PR #1644's code commit applied to 0.89.2. PR #1646 had judged the defect distinct from #1639 and did not file it; it is #1641's
    mechanism.
  - #1635's change removes the same r0 clobber on A32 and changes 20 A32 functions, none of them
    executed.

  A32 control flow is tracked in #1639, #1640, #1641 and #1645, with the branch-offset fix in open
  PR #1644.
- **Release tooling.** The status-evidence anchor moves to v0.89.1. The spec-parity pin for #1206
  is removed, and `stale_pin_check.py` now books a suppression table whose every entry carries a
  declared reason. Previously, closing the last issue-charged pin in a table turned it red.

Records: `artifacts/release-v0.89.2/RQ-89-R0CLOBBER.yaml`, `RQ-89-EST1206.yaml`.

## [0.89.1] - 2026-11-05

A patch release for one downstream user. gale's two-domain image (#1622) was refused by 0.89.0;
it compiles with 0.89.1, and the code it produces was executed against wasmtime. Every other
change since 0.89.0 is tooling or CI configuration: apart from the version bump in each crate's
`Cargo.toml`, the only crate files that changed are the four in the #1622 change
(`git diff --stat v0.89.0 HEAD -- 'crates/**/*.rs'`). The compliance envelope is
unchanged: the default build still emits no out-of-bounds trap, and memory k > 0 still cannot be
bounds-checked inline on any profile.

### For gale: i64 loads and stores on a non-default memory now compile (#1622)

gale fuses a supervisor domain into memory 1 and compiles with `--relocatable
--native-pointer-abi`. That domain has 12 i64 accesses on memory 1. 0.89.0 lowered only the i32
load/store family on memory k > 0, so the functions holding those accesses were skipped and the
object was refused (#952). Measured in PR #1623 on v0.89.0 (dd2b791a): a two-memory
`(pagesize 1)` module with gale's 12 accesses in 11 exports skipped 11 of 12 functions and exited
rc 1. With the change all 12 compile with 0 declines, and `__synth_mem_size_0` /
`__synth_mem_size_1` are `0x820` / `0x1500`, the declared extents.

- **What now lowers on memory k:** `i64.load`, `i64.store`, `i64.load8/16/32_s/u` and
  `i64.store8/16/32`, on the same `__synth_wasm_data_<k> + offset + addr` base as the i32 family.
  Each i64 access is two word accesses, never LDRD/STRD, so `align=4` and byte-unaligned i64
  accesses are correct on Cortex-M3. A narrow load fills the high word by sign or zero extension.
- **A second defect, silent wrong code, found by the new oracle and corrected in the same
  change:** `infer_i64_locals` did not look inside a multi-memory access, so an `i64.load` from
  memory 1 feeding `local.set` promoted the local as i32 and **dropped the high word**. On 0.89.0
  every function that could reach it holds a memory-k i64 access, and was refused before this
  point.
- **Still refused, by name:** inline `--safety-bounds software|mask` on any memory-k access, i64
  included (memory k has no size register), and f32, f64 and v128 on memory k. The f32/f64/v128
  decline message now says what is lowered.
- **Cosmetic:** the CLI's memory INFO line prints the declared page size and the initial size in
  bytes, instead of pages x 64 KiB.

**Execution evidence.** The new wired oracle `scripts/repro/memk_i64_1622_differential.py` runs
gale's `(pagesize 1)` shape and a 64 KiB-paged one, under `--native-pointer-abi` and the plain
embedder path, on cortex-m3, cortex-m4f and cortex-m7, in unicorn against wasmtime. After every
call it compares both memories byte for byte, requires every access to land inside memory 1's
region, and requires R4-R11, SP and the caller's frame to be preserved. Re-run for this release on
the `synth 0.89.1` debug binary:

    SYNTH=./target/debug/synth python3 scripts/repro/memk_i64_1622_differential.py
    compared: 5484
    ORACLE: PASS

The CLI tests in `crates/synth-cli/tests/multi_memory_406.rs` pass 23 of 23 on the same tree
(`cargo test -p synth-cli --test multi_memory_406`), including the two #1622 tests: the i64
family lowers on memory 1, and inline bounds checking on it is refused.

0.89.0 is RED on the same oracle: every fixture refuses to compile and 0 calls execute (PR #1623).
In PR #1623, a store mutant with its two words swapped failed 2796 of 5484 calls, and removing the
`infer_i64_locals` change made a function refuse on every leg. An i64 carried over `br`/`br_if`
(#509) and an i64 call argument (#929) are loud declines on every memory, so the oracle does not
test them.

**Reach, measured in PR #1623** by a symtab byte census over 2704 modules (the spec testsuite,
`tests/` and `scripts/repro`) on cortex-m3 `--relocatable`, plain and NPA:

- **0 newly refused.** 0 functions changed bytes; all 5266 single-memory cells are identical.
- **65 newly compiling spec functions per path**, all in five spec files with an i64 access on a
  non-default memory. Each file's own rows, plus one direct in-bounds call where no row ran in
  bounds, were executed against wasmtime on both paths: **268 of 268 bit-identical**, covering 58
  of the 65. The other 7 are `address1`'s `*_bad` exports, whose offset 4294967295 puts every call
  out of bounds, so none can run in bounds.
- 208 out-of-bounds `assert_trap` rows do not trap in the default configuration. That is the
  documented no-trap envelope the i32 memory-k family already has, not a change.

These census figures were not re-run for this release; they are cited from PR #1623.

**What this does not do.** #1145 (per-memory isolation) stays open: its remaining obligations are
recorded in `RQ-89-MEMLAYER6` and are not touched here.

Record: `artifacts/release-v0.89.1/RQ-89-MEMK64.yaml`.

### Other changes since 0.89.0

None of these changes compiler output.

- **The release tooling reads a patch release as its own release** (`RQ-89-PATCHVER`, PR #1624).
  `status_evidence_check`, `issue_closure_check`, `loop_conformance_check` and
  `recurring_na_filing_check` keyed a release by major and minor only, so `release-v0.89.1/` was
  read as v0.89. They now share one release key: `vX.Y` and `vX.Y.0` behave exactly as before,
  and `vX.Y.P` with P >= 1 is its own release, with its window opening at `vX.Y.0`.
- **`mutation_survey.py` no longer mutates the working tree** (`RQ-89-SWEEPMUTANT`, #1611, PR
  #1612). Mutants are applied only to a shadow copy, an orphaned survey stops when its parent
  dies, and a residue check keeps a surviving mutant from being committed.
- **The spec-suite compile census covers ARM float code** (`RQ-89-CENSUSFLOAT`, #1609, PR #1610):
  new cortex-m4f and cortex-m7dp legs with exact pins. #1609 stays open for its execution half.
- **CI configuration** (`RQ-89-ACTIONPIN`): most GitHub Actions references are pinned to commit
  SHAs (PR #1626), and dependabot groups version-locked families and all action pins into one PR
  each (PR #1625, PR #1627). Two release tags are still referenced by tag; the record lists them.
  As merged, that config did not parse: Dependabot rejects a top-level `groups:` key, and no
  grouped update applied. Its `.github/dependabot.yml` check failed on both commits that wrote that
  config (#1625 and #1627); #1610, merged between them, does not touch the file and carries no
  Dependabot check.
  This release defines each group under the updates entry it belongs to (`github-actions-all`
  under github-actions; `wasm-tools-family`, now including `wast`, and `wasmtime` under cargo), and
  Dependabot's own check parses it (folded in from PR #1628).

## [0.89.0] - 2026-10-28

The theme of this release was solving serious issues. A module that compiles cleanly and returns a
different answer from the reference is the defect this compiler exists to prevent, so this release
handled those first. Each wrong-code fix below is execution-verified against wasmtime: red before,
green after. The compiled code was executed in unicorn (ARM, RV32 and AArch64); no hardware was
run. Where supporting an input is out of scope, the fix is a loud refusal
with a diagnostic. Every refusal a fix added is counted below. Those counts cover this
repository's own fixtures and the vendored spec suite. The 243-module acceptance-ladder corpus was
not available on the measuring machine, so how many real-world modules newly refuse is **not
measured**.

### The falcon module compiles and runs (#1318)

The external reporter's optimized `opt.wasm` (sha256 `7065f112…cfd00df`), built with the reporter's
own command (`--target cortex-m7 --relocatable --all-exports --embedder-data-init
--embedder-global-init`), now compiles all **17 of 17** functions with rc 0. v0.88.0 skipped one of
them, `controller@0.10.0#step`. The object was linked against the stock hard-float libgcc and run
under unicorn against wasmtime: `step` matches **1000 of 1000** calls with a garbage stack and
1000 of 1000 with a zeroed stack, `configure` matches 42 of 42, and `cabi_realloc` matches 60 of 60.
The same harness still catches the bug: the old object built at `d4c0b232` matches only 334 of
1000 `step` calls. This was measured on the 0.89.0 release-prep binary, so it is an emulated
result, not a run on the reporter's hardware.

**The execution figures above cannot be re-derived from this repository.** The sandboxed harness
(`falcon_exec.py`) and the reporter's module are not committed. The compile figure can be
re-derived: the cold review re-ran the reporter's attached `opt.wasm` with their command, and
v0.88.0 exits rc 1 where 0.89.0 compiles 17 of 17. **#1318 stays open** (maintainer decision,
2026-10-29). It closes once the execution harness is committed, which is planned for v0.90.

It took four changes, and the second one fixed a regression the first one introduced:

- **#1439**: the `vfp-wide-file` recovery rung handed out S0..S15 under the names S16..S31. The
  slot-to-register map wrapped modulo 16, so the 17th grant came back as S0, the parameter's home.
  With the pool-grow retry applied to the v0.88 selector, a 60-local product returned 6 of 14 rows
  wrong, each time in the sign bit. Both maps now read one 32-entry table, and the retry is back.
  The extended #1069 differential runs 98 emulations, all bit-identical. The two 60-local shapes it
  measures were declined by v0.88.0, not miscompiled.
- **#1593, a v0.89 regression fixed before shipping**: that change made a second site of the same
  wrap reachable. Float call arguments on the wide-file rung were staged from `s(n mod 16)`, into
  slots past the 16-word staging area. On main, a synthetic module was wrong in 148 of 210 rows.
  v0.88.0 refused the same shape. Arguments are now staged from the real S16..S31 into a 32-word
  area, and the new differential passes 210 of 210. Narrowing: the synthetic 58- and 60-local
  versions of the shape now refuse, because the larger area pushes a frame slot past the
  1020-byte VSTR range. No corpus function newly refuses.
- **#1594**: see the next section. On the reporter's module it left 32 of 1000 garbage-stack
  `step` calls wrong after #1593 was fixed.
- **VCR-RA-003 now models S16..S31** (#1318). Once the staging was correct, the spill-slot
  validator refused it. Its register map had no entry for S16..S31, so it read a same-value
  re-store as a second value. Mapping the high bank also lets the validator see a high-bank store
  over a live slot, which it previously missed entirely. This change is to the validator only;
  emitted bytes are identical across 1936 corpus and 1028 spec-suite compile configurations.

### Wrong-code fixes

- **A float local written on only one path read stale contents at the join** (#1594). WebAssembly
  starts every non-parameter local at 0.0. synth zero-initialised integer locals that could be
  read before they were written, but never float ones. A float local written in one `if` arm, or
  skipped by a `br_if`, read whatever its VFP register or frame slot held: `r_cond(1.0, 0)`
  returned 9.0 where wasmtime returns 4.5. **This was live in v0.88.0 on the default ARM path.**
  The frame-slot half sits on the `vfp-frame-locals` rung, which has existed since v0.60; older
  binaries were not re-measured. One spec-suite function was a live instance: `align.wast`
  `f32_align_switch` was wrong in 12 of 140 runs with garbage registers. The new differential
  covers 30 shapes in three machine states: 1362 of 10080 emulations wrong before, 13680 of 13680
  correct after. Nothing newly refuses. 3 spec-suite symbols that used to be refused now compile
  (`local_get.wast` type-local-f32/-f64 and `loop.wast` nesting): 14 symbol×leg pairs over
  cortex-m4f, cortex-m7 and cortex-m7dp, each self-contained and `--relocatable` (10 of them on
  m4f and m7dp, the scope the lane measured, and 4 on cortex-m7). Execution against wasmtime
  covers all 14, from three sources: the lane ran the 10 on m4f and m7dp, the cold review ran the
  2 cortex-m7 `--relocatable` legs, and the review corrections ran all 7 self-contained legs at
  the release commit (the 2 on cortex-m7 for the first time). Every run was correct.
- **An integer local rewritten on one path of an `if`/`block` was read stale on the other**
  (#1566). This is the integer twin of v0.88's #1436. The #989 copy ran inside the branch that
  writes, so the path that skipped the write read a register that was never filled. Operand-stack
  entries that name a local's home register are now copied at every `if`/`block`/`loop` entry.
  Differential: 32 of 80 executed vectors wrong before, 88 of 88 after.
- **A value-carrying `br`/`br_if`/`br_table` in an operand position gave wrong results** on both
  selectors (#1215). There were two causes. Dead code after a branch left values on the simulated
  stack. A function-level `br_table` edge overwrote the index in R0 before dispatching. Eleven
  spec assertions across five functions were wrong on the default, `--no-optimize` and
  `--relocatable` legs; the new differential goes from 57/144 to 144/144. Nothing newly refuses.
  `labels.wast` now compiles fully, and three functions that used to be refused compile and
  execute correctly.
- **`--relocatable` was silently ignored on the ARM single-function path** (#1565). `-n`/`--func-index`
  with `--relocatable` wrote an `ET_EXEC` image with its own `Reset_Handler`, byte-identical to the
  same command without the flag. It now writes the `ET_REL` object `--all-exports --relocatable`
  would produce for that one function. **Narrowing:** over 206 `scripts/repro` modules, 19 Cortex-M4
  and 44 Cortex-R5 `-n --relocatable` compiles that used to exit 0 now refuse. Every one of them is
  also refused by `--all-exports --relocatable`.
- **`--native-pointer-abi`: a constant pointer routed through a local** (#1568, shape 1). In a module
  with no stack-pointer global, such an access read raw linear memory: 7 of 7 probe rows were
  wrong. It is now relocated when four conditions hold together, and refused on every other path
  that would bake an address. The differential covers 38 calls, all matching after. 0 of the 180
  inputs that compile under the flag newly refuse. **Still open:** shape 2, a dynamic access whose
  `offset=` lands in the static region of a module with no stack-pointer global. Six options were
  measured; none is both sound and narrow, so the choice is the maintainer's. This lane also found
  a new wrong-code class in modules that DO have a stack-pointer global; it is #1580, fixed below.
- **`--native-pointer-abi`: a relocated constant plus a memarg offset read the wrong region**
  (#1580). In a module with a stack-pointer global (the shape gale ships), the selector relocated a
  constant address by only one of its two parts. When the offset moved the access out of that
  part's data region, it read the wrong region. When both parts qualified, both were relocated and
  the access faulted. The constant and offset are now folded and relocated on the effective
  address. A constant reached through a local, which cannot be folded, is refused when the offset
  would leave its region. The new differential runs 42 calls. Before the fix, 29 of 32 cortex-m3
  calls were wrong and the cortex-m7dp module was refused; after it, 42 of 42 match and 5 of 5
  refusals hold. Nothing newly refuses over the corpus, and an f64 load or store at a constant
  base plus offset now compiles. **Still open on #1568:** a constant offset reached through
  arithmetic (`i32.const 0x1900 i32.const 0x704 i32.add i32.load` returns 0 where wasmtime
  returns 0x38373635).
- **`i64.reinterpret_f64` returned garbage, and an i64 local fed by a float conversion lost its
  upper word** (#1603). **This was live in v0.88.0 on every cortex-m7dp path.** The direct selector
  had no lowering for either f64/i64 bit-cast. Both fell to a fallback that moved the value into
  registers the result was never read from, so a function returning `i64.reinterpret_f64` handed
  back unrelated R0:R1. While mapping that, the lane found a second, older defect. An i64 local
  written from `i64.reinterpret_f64`, or from any `i64.trunc`/`i64.trunc_sat` of a float, was
  treated as 32-bit and lost its upper word; this was also live in v0.88.0, on cortex-m7dp and on
  cortex-m7's AEABI conversion route. Both casts are now lowered as register pairs, and those nine
  float-to-i64 producers make a local 64-bit. The new differential was 1128 wrong of 1652
  emulations before and is 2512 of 2512 bit-identical after. **Narrowing:** `endianness.wast`
  `f64_load` now refuses on cortex-m7dp, because it passes the cast as an i64 call argument, which
  #929 refuses everywhere. Before, it compiled and returned 0 of 18 correct.
- **An f32 carried over a branch was stored in an unreserved frame slot** (#1614). **Live in
  v0.88.0 on cortex-m4f and cortex-m7dp, self-contained and `--relocatable`.** An f32 carried over
  `br`/`br_if`/`br_table` to a block join goes through a frame slot, and that slot was drawn from a
  spill pool the function had not reserved. In a function with no other frame use, the slot was
  the prologue's saved R4, so the caller got callee-saved R4 back holding the float's bits. In a
  function with a call before or after the join, it was a parameter-backing slot and the result
  value was wrong (60 of 72 vectors per leg). The slot now comes only from a reserved pool, at a
  cost of 64 bytes of frame in each such function. The new differential was 1784 of 3608 wrong
  before and is 3608 of 3608 after. Nothing newly refuses or newly compiles over 28380 functions.
- **An imported `memory64` compiled and was wrong** (#1209). A module that *defines* `(memory i64
  1)` has been refused since v0.66. The *imported* form slipped past, because the decoder discarded
  imported memory types. It compiled with rc 0 on 13 of 21 legs. A booted self-contained Cortex-M
  image of it read 0 from an `i64.const 16` data segment where wasmtime reads 42, on both selectors.
  It is now refused, and the diagnostic names the import. All 14 spec modules that import a
  memory64 were already refused for another reason.
- **Imported memory 0 plus defined memory 1 took memory 1's size** (#1582, found by the #1209
  work). `memory.size 0` returned 2 where wasmtime returns 1, and out-of-bounds accesses under
  bounds checking returned data. The module is now refused on every path except ARM
  `--relocatable`, where the embedder's R10 already gave the right size. **Narrowing:** 17 spec
  modules mix an imported memory with another. None of their 68 module-level legs went from
  accepted to refused. On the merged `.wast` path, four spec files move to `module_decline` on
  every backend. Before the fix, 3 functions in 2 of those files compiled on every backend:
  `memory_size_import.wast` `size1`, and `memory_grow.wast` `size1` and `grow1` (the module at
  line 81, which defines its own memories). Both `size1`s were wrong: they returned 4 where the
  spec asserts 2 and 1. `grow1` returned -1 for every delta, which wasm permits but which differs
  from wasmtime and breaks synth's own #539 rule that `grow(0)` equals `size`. Executed on Cortex-M
  under unicorn against wasmtime. The `memory_size_import` shape, compiled on its own, gave rc 0
  on all 3 backends before the fix, so the refusal replaced wrong code that shipped. The
  `memory_grow` functions compiled only inside the merged spec file, where #952 already refused
  the partial object.
- **An imported memory 0 was sized as zero pages on RV32 and AArch64** (#1584). `memory.size`
  returned 0 and bounds-checked accesses inside the memory trapped. On self-contained ARM, an
  imported `(memory 2 2)` was given one page. The new differential found 41 disagreements before
  the fix and 0 of 128 after. Memory 0 is now the true memory 0 of the wasm index space, which is
  the import when there is one. **Narrowing:** RV32 and AArch64 bake memory 0's size into the
  object, so an imported memory whose limits do not pin its size (no maximum, or max ≠ min) is
  refused there. In the spec suite this moves `linking2.wast` from partial to `module_decline` on
  riscv and aarch64. The one export that used to compile in that file returned the wrong value for
  `grow(0)`. ARM is not refused. **How many real-world modules this refuses is unmeasured**, because
  the 243-module corpus was not available.
- **A custom page size was ignored by the published library API** (#1339). Calling
  `Backend::compile_module` directly on a `(pagesize 1)` module returned Ok, with `memory.size`
  computed as if pages were 64 KiB. The CLI had the same defect on `-b riscv --relocatable` and
  `-b aarch64 --relocatable`, which emitted `memory.size = 0` where wasmtime answers 20000. ARM
  `--relocatable` now honours `(pagesize 1)` through the API as well as the CLI. Every other path
  refuses it, naming the page size. **Narrowing:** one repository fixture on the two non-ARM
  relocatable paths. In the unwired custom-page-sizes spec proposal, `custom-page-sizes.4` refuses
  on both of those paths and `custom-page-sizes.11` on RV32 `--relocatable`. An imported
  `(pagesize 1)` memory is now refused or honoured exactly like a defined one (#1584). With both
  halves in, every ask on #1339 is delivered, and the release record now authorises closing it.

### Multi-memory under `--native-pointer-abi` (#1145)

gale's two-domain modules have two memories and need `--native-pointer-abi`. The combination is
now accepted on ARM `--relocatable`, layered per memory. Memory 0 stays native. Memory k stays a
wasm offset into its own region. A new module-level pass tracks which values may be addresses in
which memory, and refuses, by name, any value that may address both. Cross-memory `memory.copy`
and `memory.fill` on memory k now lower on ARM `--relocatable`; this is the form `meld --memory
multi` produces at a component boundary. A custom page size is honoured per memory under the
layering: two `(pagesize 1)` memories report `__synth_mem_size_N` in bytes, and their MPU regions
are aligned to their own sizes. The new differentials run 51 and 72 calls, with every load and
store checked to land in the memory its function is allowed to touch. All 72 bulk calls and 49 of
the 51 layering calls match wasmtime bit for bit. The other 2 are required to diverge: they run a
module that breaks the `--embedder-copies-carry-no-pointers` assertion, and the oracle fails if
they match. The layering oracle also asserts 9 refusals. Together the two oracles move the exact
emulation floor by +123 (51 + 72). On the build that lifted the refusal with no layering, 34 of
the 43 calls over the five original fixtures diverged or left their region. That build is not in
the repository, so this figure was not re-derived.

- **The opt-in `--embedder-copies-carry-no-pointers`.** The pass cannot tell which bytes of a memory
  are pointers. So by default, a module that keeps pointers in both memories and copies across
  them is refused. The flag asserts that no cross-memory copy carries a value later used as an
  address in the destination memory. That is the Canonical ABI's property: meld adapters copy
  payload bytes and re-derive pointers. **synth cannot check it.** The module's producer must
  guarantee it, and if it is false a copied pointer is silently dereferenced in the wrong memory.
  The obligation is written down in `docs/embedder-abi-relocatable-arm.md`. The flag is refused
  without `--native-pointer-abi`.
- **Envelope:** out-of-bounds `memory.copy` and `memory.fill` on memory k do not trap. That is the
  same as memory 0 under the default `--safety-bounds none`, but memory k has no trapping mode at
  all yet, because `software` and `mask` refuse every memory-k access (#1619, for v0.90). In the
  spec suite, `memory_fill0.wast` `fill` now compiles on both relocatable legs. Its out-of-bounds
  row writes where wasmtime traps, exactly as memory 0's fill does under the same default.
- **Still open on #1145:** the reporter's own fused module, which is unpublished, was not compiled;
  `__synth_mem_used_N`; the per-memory data-base contract (gale#398); and used-extent sizing,
  which the reporter says is not needed if meld#530 declares exact extents through `(pagesize 1)`.

### Known open: wrong code that ships in 0.89.0

- **#1604, `--native-pointer-abi`:** an access whose bytes start in the zero reservation below a data
  segment and run into it reads the reservation for the whole access. With data at `0x2000`,
  `i32.const 0x1ffe i32.load` returns 0 where wasmtime returns `0x32310000`. It compiles with rc 0,
  and the static-data validator does not see it. The refusal for it is carried to v0.90.

### Refuted

- **#1189** (an if/else join register aliasing a local's home): this was fixed in v0.64.0 and never
  closed. Re-run on the 0.89.0 binary, the issue's own repro returns 9 where it used to return 18.
  The #1189 differential matched 149 of 149 live vectors, and the class differential matched 999 of
  999 with 0 known-open. #1566's fix did not move it.
- **#1213** (an optimized-path i64 `select` feeding `i32.wrap_i64`): correct, because the optimized
  path has declined the shape since v0.65 and the direct selector lowers it. The optimized lowering
  was not repaired. The issue's distinguishing probe agrees with wasmtime in 18 of 18 rows; it was
  re-checked at release prep.

### Instruments

- **The WAST parser now counts what it drops** (#1570). `synth_test::WastParser` used to discard
  every `assert_return` it could not represent, without a counter. Over the 256 parseable spec
  files that was **37,499 of 52,139** assertions: 24,085 involve v128, 13,135 involve f32/f64, 268
  involve references and 11 are `exec get`. Every drop is now counted by reason, and `seen = kept +
  dropped` holds by construction. Float assertions are still not kept, because no consumer has a
  float calling convention yet.
- **The #1568 matrix generator is committed** (#1574). The figures v0.88 published came from an
  uncommitted script. `scripts/repro/npa_const_addr_matrix_1568.py` is the recovered generator; it
  re-derives them exactly (162 cells: 81 wrong before; after the fix 0 wrong, 99 correct, 63
  refused) and is now wired with exact expectations. The decomposition v0.88's notes gave for the
  162 cells, 19 families × 4 shapes × 3 module kinds, **was false**. The real split is 73 + 73 + 16:
  the three `memory.*` families take no memarg, and the third module kind uses a fifth shape. The
  v0.88.0 section below is left as it shipped.
- **The review number extractor** now reads hex quantities and stops leaking the end line of a
  ranged citation and the digits of finding labels (#1575).

### Blind spots in our own gates, for the record

Each of these let a defect above through:

- The #1069 VFP-pressure differential ran on a zeroed stack only. #1594's frame-slot half needs
  garbage to show.
- The #1439 execution check (wide60/wsum60) made no call, so it never exercised float
  call-argument staging, where #1593 lived.
- The ARM leg of the spec compile census compiles with `--cortex-m`, which is a Cortex-M3 with no
  FPU, so the census never exercises the VFP register file.
- VCR-RA-003 had no entry for S16..S31. It reported false positives on correct high-bank staging
  and missed real high-bank aliasing.

### Carried, and re-measured rather than carried

- **npm** (#1460) is still not published: the registry's latest version is 0.69.0, and 0.86.0,
  0.87.0 and 0.88.0 all return 404 (re-read 2026-10-29). The blocker has moved. The organisation's `NPM_TOKEN` was
  replaced on 2026-10-22. The next Release NPM run got past the auth preflight and failed at
  publish with `E403 E_STAGE_REQUIRED`: the new token can only publish to a staging area.
- **Required checks for the wrong-code differentials** (#1573) is awaiting the maintainer's
  decision. None of the v0.88 or v0.89 wrong-code oracles runs in one of the nine required contexts.
- **Architecture model steps** (#1136) are filed for v0.89 and were not performed. spar#445 is
  still open.

### Gates and tooling

- The issue-closure self-test's v0.70 held-open case read the live repository's artifacts, although
  its docstring called it offline. It went red as soon as v0.89 delivered #1318. It now runs on a
  frozen fixture, and added cases show the verdict moves only with a later delivery inside the
  fixture.
- The issue-closure gate now reports an issue a person closed as **not planned** as a named warning
  (#1608), not as an unauthorised closure. A closer keyword closes as completed, and a not-planned
  closure that overrides a release's `outlives` hold is still a failure.
- The wasm-tools family moved to 0.262 (#1591). Over 965 compile jobs, every object is
  byte-identical and every refusal is unchanged.
- The maintainer tightened the CI workflows (#1606). npm now publishes only from a release run
  started by a push to this repository. Fork PRs run on hosted runners. Actions in jobs that hold
  secrets are pinned to commit SHAs. This does not change the npm publish blocker above.
- Housekeeping: the v0.89 planning PR moved the anchor to v0.88.0 (#1576); rivet went from 0.40.0
  to 0.41.1 (#1555, #1588); and taiki-e/install-action had two bumps (#1562, #1587).

## [0.88.0] - 2026-10-21

### Wrong-code fixes

- **A float local rewritten while its old value was still on the stack read the new value**
  (#1436). `try_lower_f32` and `try_lower_f64` pushed a reference to a float local's home
  register, and a second `local.tee` rewrote that register while the first value was still in
  use — the float twin of #989, which the integer snapshot never covered. In the reporter's ekf
  module a gravity term that should cancel to 0 stayed at +9.81 and integrated into the measured
  drift. Aliased stack entries are now copied before the write and at every `if`/`block`/`loop`
  entry. On the reporter's own module every return word and all 16384 linear-memory words match
  wasmtime at 16 and 1024 ticks, and the unfixed binary reproduces the reporter's own QEMU trace
  exactly. Gated by `vfp_home_alias_1436_differential.py` (88 of 136 vectors wrong before, 0
  after). Elsewhere, 382 module builds and 4177 functions are byte-identical.
- **`--native-pointer-abi` baked a raw linear-memory offset for many constant addresses**
  (#1568). Under that ABI R11 is 0, so `movw r0,#addr; ldr r0,[fp,r0]` with no relocation
  read and wrote the wrong memory, and the static-data validator could not see it. Over a
  162-module probe set (drawn from 19 access families, 4 address shapes and 3 module kinds; it is
  not the full 19 × 4 × 3 product, and its generator is not committed), 81 compiled cleanly
  and returned wrong values. i32 constant addresses now relocate past 0xFFF, and every access
  that cannot be relocated is refused with a diagnostic naming the op and the remedy. The same
  matrix after: 0 wrong, 24 newly correct, 57 newly refused, 0 previously-correct changed.
  **If you compile with `--native-pointer-abi`**, modules that used to compile may now be
  refused: each refusal replaces code that was wrong. Outside that flag the output is
  byte-identical. Two shapes are still wrong and stay open under #1568: a constant pointer
  routed through a local, and a dynamic access with `offset=` into the static region of a module
  with no stack-pointer global.
- **The static-data validator no longer refuses a correct 1-byte access next to another
  segment** (#1563). VCR-VER-003 assumed every relocated access might be 8 bytes, so a
  `load8_u`/`store8` guard byte packed directly before another segment (gale's composite fused by meld
  0.62.0–0.63.0 with `--pack-rebase`; meld 0.64.0 pads after each provider) read the neighbour
  and was refused. Each relocation now carries the width
  proven from the instruction that uses it; unproven widths keep 8 bytes. The wrong-segment class
  (#757) is still refused at every width, and a 4-byte load past a segment end that was
  previously accepted is now refused.

### Found and filed, not fixed here

- **#1566**: the integer twin of #1436 — the #989 snapshot is emitted inside the branch that
  writes, so the path that skips the write reads a register that was never filled.
- **#1567**: two CI jobs break on the ubuntu-26.04 runner image; pinned to 24.04 until ported.

### A blocker is a measurement too

Three dispositions carried from earlier releases were re-measured, and two of them were wrong.

- **The acceptance ladder** (#1432) was recorded as blocked on a remote host's keys. The
  243-module corpus was on this machine at its last-known path the whole time. Re-measured at
  `897dbf69` (synth 0.87.0): every rung on every backend is identical to v0.63, and the ladder
  header now carries the measurement instead of the blocker.
- **Compliance on release** (#1453) was recorded as blocked because bot-published releases do
  not trigger `on: release`. That is still true, but v0.81's `workflow_call` path has attached a
  compliance report to every release since; v0.85.0, v0.86.0 and v0.87.0 all carry one.
- **npm** (#1460) is still blocked: the publish preflight rejects the `NPM_TOKEN` secret, and the
  registry's latest version is 0.69.0.

### Gates

- **Release notes and workspace version move together** (#1550): a PR whose CHANGELOG heads a
  version the workspace is not at now fails Claim Check. v0.87's release-prep PR, which shipped
  0.87.0 notes over a 0.86.0 workspace, is in the check's own self-test as a required failure.
- **Workflow strictness runs where it can see the failure** (#1552): every other workflow is
  checked from Claim Check, and `ci.yml` itself from a separate workflow, because a `ci.yml` that
  cannot parse runs no step that could report it.
- **The multi-memory width pin reads the dispatch by position** (#1551), so narrowing the
  dispatch now fails the pin.
- **The round-two number extractor** no longer leaks file line numbers from citations, and
  reports spelled-out counts separately (#1553).

### Refuted

- **Lifting the `--native-pointer-abi` multi-memory refusal** (#1145) was tried in a scratch
  build: the reporter's shape compiled silently and returned 0x0 where wasmtime returns
  0xaaaaaaaa. The refusal stays. Evidence is under `scripts/repro/memlayer5_1145/`. This is not
  progress on #1145.

### Falcon

- The reporter's optimized module still skips one function (#1318, `controller@0.10.0#step`,
  float register exhaustion); the fused module skips none. Not lowered in this release.

## [0.87.0] - 2026-10-16

### The theme, and where it landed

"A gate says nothing outside its window — and a primed reader finds what they expect." v0.86
found a gate that was potent, wired and green but asked only after the tag, where it could no
longer block anything. This release asked where each gate sits, not only whether it can fail —
and twice watched a gate catch this programme's own work because it had been moved into a
position where it could still block.

### A gate moved into its window, and what it caught there

- **The issue-closure gate now runs in a required context on every PR** (#1478). Before this it
  ran only in the tag ritual, after the push. Two lanes later it refused an artifact this same
  release had written: RQ-87-BASEMOVE declared `issue-scope: outlives` over #1269, which closed on
  2026-09-24 — three weeks before this release's window opened. That is exactly the v0.86 defect
  the gate exists to catch, and this time it blocked a PR instead of printing to a log after the
  tag. The field was removed and the reason recorded in the artifact.
- **The recurring steps 1–2 filing had lapsed without anyone seeing it** (#1136). Deriving the
  ordinal by artifact identity gives 25 filings from v0.63 to v0.87, and exactly one of the 25 —
  v0.87's own — lacked the `aadl`/`spar` tag the matcher needs. Asked for v0.87, the matcher
  returned a stale filing from 24 releases earlier. The conformance slot that reads it only ever
  runs at the tag. It does block there, but only after every lane has merged, so the same check
  now also runs on the PR. It imports the shipped matcher rather than re-implementing it, and it
  refuses when two independent derivations of the release under cut disagree.

### A workflow that could not parse ran nothing

Four pushes of the lane branch ran no `CI` workflow at all. The run was named by its file path instead of
`CI`, failed within seconds, and created zero jobs — which reads exactly like a starved runner
pool. The cause was a splice: a rewritten step dropped its `- name:` line, so its `run:` attached
to the preceding step, which ended up with two `run:` keys. `yaml.safe_load` keeps the last value
on a duplicate key and reports nothing; Actions rejects the file. `scripts/workflow_strict_check.py`
now refuses duplicate keys and steps that have neither `run` nor `uses`. Where it can run matters:
a check inside `ci.yml` that validates `ci.yml` can never catch this failure, because a workflow
that does not parse never runs its own steps. It is not yet wired into any workflow or hook; it is
run by hand before a push.

### Refutations of this programme's own work

- **RQ-87-RUNNERSHAPE4 reversed its own first answer** (#1451). The first attempt pinned the
  no-show/cancel split as non-derivable. Re-measuring found its sample numbers were wrong: a
  helper that swallowed API failures turned a failed page into an empty job list, so two passes
  over immutable data disagreed (HTTP 502s on that endpoint were observed afterwards; that the
  failed pages were 502s is not shown). Correctly counted, it is 68 cancelled jobs, 67 never served. The first
  attempt had also left a measured candidate separator (the job's span) out of the field set, and
  missed a third cause of cancellation entirely (fail-fast cascades). The no-show case itself was
  never measured, so the split is now recorded as not established. What is settled: a no-show
  can be told apart from an ordinary queued job.
- **RQ-87-MEMLAYER4 half-refuted its premise** (#1145). The accesses in the reporter's thread and
  fixture, and in the two-tenant module the thread names, are i32 widths phase one already handles,
  so the width refusal never reaches them. `--safety-bounds software|mask` on memory k is refused
  whatever the access width, because the bounds guard reads memory 0's size. Neither is what the
  reporter's latest comment names as blocking them: that is the `--native-pointer-abi` refusal,
  which has no per-memory layering for the static-data region. The real kernel was
  checked as well: it declares a single memory. The lift worth costing is a per-memory size
  source, not wider width coverage.
- **RQ-87-BASEMOVE's criterion was narrower than its hazard** (#1269). No open PR had auto-merge
  enabled, so the hazard as stated was not live. But branch protection's `strict` is false, so
  the serialization between lane PRs comes from the loop's own base-currency check, not from the
  platform. That check stays, because a stale base can merge cleanly as text and still break
  behaviour. The cost it imposes scales with the number of PRs, so the lanes were consolidated.

### Records and provenance

- **The record-provenance ancestry check now reports citations it cannot resolve instead of
  skipping them** (#1540), and every figure it prints names the checkout it was measured in.
  Across all 25 shipped records, the authoring checkout tests 243 citations and flags 105, while a
  full fresh clone of the remote tests 139 and flags 1 (a blob-filtered clone varies between runs,
  because git fetches missing commits on demand).
- **A crash on a relative `--record` path is fixed** (#1539).
- **The forward-only citation obligation is written down** in `docs/reviews/README.md` (#1516).
  The issue stays open: squash merging guarantees a lane head is never an ancestor of main, so a
  figure pinned to a pre-squash head stays uncheckable.

### Populations derived instead of inherited

- **The wide-file recovery rung** (#1439): the float-bearing fixture population is 24, not the
  four reported before, and the rung is reached by none of them. The ladder demonstrably runs —
  75 tries across five other rungs — and of 18 purpose-built probes on two separate pressure axes,
  15 are rescued by pool growth and 3 (f64 on a single-precision target) decline before recovery. Accepted as not observable from committed fixtures. The defect itself
  is unchanged.
- **Suppression tables** (#1428): a table added under a name the ledger's pattern does not match
  still escapes it. A paired control confirmed this. A new scan narrows the escape: tables shaped
  like suppressions must be classified. None of the 13 it finds is unaccounted pin debt.
- **The self-test vacuity sweep** now derives its population, with each exclusion reasoned
  (#1541). The "eight" undetected figure reproduces on its own nine files, and the derived
  population raises it to 47 (#1515).
- **The disposition vocabulary**: both gates now accept the full set the release files use (#1458).
- **The artifact floor** is raised from 526 to the live figure, so losing an artifact source turns
  it red (#1064).
- **The selector-rule count**: the figure stays held, and the stale copies of it were removed from
  prose rather than re-pinned (#242).

### Falcon

The reporter's own modules were re-measured at this release's binary (#1318): the optimized
module skips one function of 17 and the fused module skips none — the same as the previous three
releases. The recovery ladder shows the slot pool growing to 218 and failing anyway on VFP
register exhaustion, so the remaining skip is register pressure, not a constant to raise. **No
lowering ships.** This release only re-measured the defect, which is not progress on it, and the
issue stays open.

### Still blocked outside this repository

- **npm** (#1460): the package is not published past 0.69.0. Publishing needs a credential, and it
  is also gated on the compliance job.
- **Compliance on release** (#1453): releases published by the bot do not trigger `on: release`.
- **The acceptance ladder** (#1432): it still describes v0.63. This was recorded as blocked on a
  key only the maintainer can add, but the review found the corpus already present on the release
  machine (243 of 243 manifest entries OK), so it is no longer blocked. The re-measure is deferred
  to the next release.

## [0.86.0] - 2026-10-14

### The theme, and what it found inside this release's own instruments

**"The instrument is part of the evidence."** A check's own potency, population and
spelling are part of what it claims, and a check that cannot be shown to fail has
not yet said anything. The theme was chosen from v0.85's sharpest findings, which
were not prose slips but instruments that could not fail. It then found the same
class three times inside v0.86's own working, each time in an instrument this
release had just written:

- **A vacuous case inside a new self-test.** The statistics scan's self-test
  asserted that its probe line was MATCHED by the word scan — but it checked the
  reported LINE, and that line contains a second number word. Removing the figure
  from the pattern left the self-test green at zero failures. Found by negative-
  controlling the self-test rather than by reading it; it now asserts on the tokens
  the instrument matched.
- **A sweep whose every case skipped.** The self-test class sweep returned a 100%
  skip rate across all of its subjects, which would have read as "nothing could be
  measured". The cause was in the sweep: walking a function's syntax tree yields an
  argument node carrying no line number, and a broad handler swallowed the error as
  an unparseable mutation. An empty positive control is the finding.
- **A positive control that silently read an empty file.** A control probing a
  figure through a release window reported zero at every commit. The shell had read
  the colon in an unbraced variable as a parameter modifier, mangling the
  revision-and-path argument; a redirect of standard error hid the failure and the
  count came back zero. Braced, the control fires at three of the five commits.

### A guard that was potent only where it never runs

The release-notes anti-vacuity guard fires only on a totally empty added set.
Measured against the previous release, the synced checkout reported **3219** added
artifacts and a clean checkout **18** — only the 18 are this repository's, the other
**3201** being the federated sibling checkouts.

The positive control is what makes it a potency finding. Simulating a total breakage
of this repository's own extract, the clean checkout **fires and exits non-zero**
while the synced checkout stays **silent, exits zero, and emits a notes section
claiming 3201 added artifacts of which none are ours**. Same breakage, opposite
verdicts — and no workflow invokes the generator, so the inert venue is the only one.

The cause was an asymmetry, not a missing check: the base side is an archive of the
configured source roots and can never contain the sibling cache, while the head side
was the whole working tree. Bounding the head the same way delivers all three parts
of the remedy at once. Both environments now emit identical lists.

### Every conformance slot states which tree it read

Within one step, on one invocation, a ref-reading slot passed beside a
worktree-reading slot failing about the same subject — the failing one's entire
detail being its exit code. `add()` now takes a required source from a closed
vocabulary, rendered beside the status in both the printed line and the JSON, and
all **62** call sites declare one. The split is per slot and not per step, so a
source is a tuple: one step alone draws on the release ref, the working tree and the
GitHub API, and another reads its record from the ref while taking ancestry from the
commit graph. The pre-tag slots are deliberately statements about the working tree,
so they are **labelled, not moved**. Behaviour is unchanged: the original four
fields are identical to the pre-change baseline in both modes.

### Statistics are now caught in both spellings

The release-file check was an ad-hoc digit scan typed into a commit message, and it
was blind by spelling: a figure a previous round had already proven false survived
in that file spelled as a word, through three commits where the digit scan read
clean at every one. Over every release file — a population of **26** release
directories, **25** carrying one, stated by the new `--all` mode in its own output —
the word scan returns **300** hits across 24 files and the digit scan **234** across
20, at this commit — and that figure moves with any edit to any release file, which
is why it is re-derived by the mode rather than quoted from memory.

One earlier figure in this entry is withdrawn, and precisely. It read "the digit
scan returns **0** hits and the word scan **560** across 29 of 30 files" — so the
file count belonged to the WORD half, and that half was RIGHT: driving the shipped
scan over that thirty-file set (five flat release files plus the twenty-five
nested ones) gives **558** across 29, which is 560 less exactly the two hits this
change-set removed. Only the digit **0** was false; the digit half is non-zero in
25 of the 30 and zero in 5. Thirty is the wrong DENOMINATOR for a rule about
comments-only files, since the five flat ones carry artifact bodies — a different
objection from the figure being unreproducible, and an earlier draft of this
paragraph conflated the two, moved the file count onto the digit half, and so
retracted a sentence nobody had written. The **302** that draft also retracted
was never in this entry at any commit: it was an uncommitted working value,
narrated as a shipped past state of a file that never held it.

The word hits are overwhelmingly idioms, which is why the scan **reports and the
operator records the judgement** rather than pretending a token match is a
statistic. Two of the five in this release's own file were NOT idioms, though:
they were classified by part of speech, and on the test the scan's own output
states they are unsourced counts of a shipped release's outcomes. The report's
instruction is that a statistic is REMOVED, not reworded, so both are gone and
the file now reports three. CI gates the self-test.

### A shipped record's method is as checkable as its figures

A cold-review record cites commits and tool paths as evidence and nothing tested
either. The absent-tool half is clean everywhere — the earlier defect of records
citing a script that was in no commit on any branch is fixed by tracking it — while
the ancestry half is not clean. **How unclean is VENUE-DEPENDENT BY
CONSTRUCTION, and that is the sharper finding.** The check gates each sha on
whether the LOCAL object store resolves it, so a citation whose object is gone is
SKIPPED rather than failed — and this repository squash-merges and deletes
branches, which is exactly what removes those objects. Measured in both venues:
in a checkout still holding the deleted branch heads the three records before
this one flag **12**, **1** and **2**; in a fresh `git clone --no-local`, which
is what CI checks out and what a reader following the record would have, they
flag **0**, **0** and **1**. This entry first said **seven**, **one** and
**two**, and seven matches neither venue. So the half goes blind precisely when a
citation becomes unfollowable. Both halves carry a positive control, because a
check that passes everything is indistinguishable from one that tests nothing.

### The tool that derives round two's queue ran in no workflow

Round two of the cold review attacks the numbers round one introduced, and it
derives that queue with a script rather than reading for importance. That script
was in **no workflow at all**. Its self-test existed, carried a vacuity guard and
a leave-one-out derivation of which scrubbers are individually necessary, and
nothing ever ran it — defined but not enforced, which is not a gate. It is now a
step in a required context.

The audit then went both ways, which is the part worth recording. **Refuted:** the
worry that the sha scrubber swallows an uncommaed seven-digit byte count. Every
all-digit token it removes across the six records shipped before this one is an
identifier, with every one of the eight read in context — GitHub run ids, two job
ids, a comment id, and two genuine all-digit eight-character git shas — so the
obvious narrowing, requiring a hex letter, would have leaked two real shas into the
queue as quantities. Not one is a quantity. The blind spot is real and has no observed
instance; the previous release's repair of that scrubber stands.

**Confirmed:** the version scrubber necessarily eats a bare two-component decimal,
because a ratio and a crate version share that shape exactly. One record carries
**23** such removals over **17** distinct tokens and the newest **15** over **13** —
occurrence and distinct counts are different numbers and this programme has confused
them before, so both are stated — and reading them in context settles that
the class is mixed rather than noise: durations, percentages and a ratio on one
side, crate and operating-system versions, a section number and an IEEE literal
quoted in prose on the other. No pattern separates them, so widening trades one
error for the other. The case that forced the decision is a ratio the previous
round one rounded up to produce a headline word — the number the word came from was
invisible to the tool whose whole job is to queue round one's numbers for attack.

Auditing the extraction itself then found three more defects, all measurable on
those same six records and all in the direction that matters. Its regex absorbed
any comma, which broke two different ways that an earlier draft of this section
summed into one figure: **15** distinct tokens were MERGES, where `92,11` became a
single token naming a figure nobody claimed while hiding the two that were; and
**7** more carried a TRAILING COMMA, so one quantity counted in two buckets. That
is the **22** the draft reported as merges alone, and the split matters because the
two halves are fixed by different changes. Quoted **git diff hunk headers** leaked
their four coordinates as numbers — tool output, not claims — and account for
**10** of the 15 merges; they are now scrubbed. The remaining **12** are fixed by
absorbing a comma only as a proper thousands separator, asserted in both
directions, because either half alone permits the opposite error: a
thousands-separated byte count must stay WHOLE, and a comma that is not a separator
must SPLIT. And the extraction pattern was written out twice, in the shipped path
and in the leave-one-out primitive, so the thing measuring the scrubbers could
drift from the thing using them; there is now one. After both changes the count of
merged and trailing-comma tokens over those records is **0**, with the three
legitimate thousands-separated figures preserved.

So they are neither dropped nor asserted: the withheld decimals are printed in
their own labelled bucket for hand triage — and that bucket is now ENUMERATED FROM
THE SCRUBBER'S OWN MATCHES rather than from a second pattern beside it. The first
version did mirror the scrubber by hand, and the mirror was already wrong in the
one way that mattered: it rejected a decimal that ENDS A SENTENCE, so the ratio
behind the headline word — the exact case the bucket exists for — yielded nothing,
and the positive sample happened to end without a period, so it was shaped around
the blind spot. Restoring that mirror now reds the sample, which is what makes the
replacement worth gating. A false positive costs round two one
glance; a false negative means an unreviewed figure is never reviewed. Both halves
of the new bucket are negative-controlled — an inert bucket reds the positive half,
a bucket widened to eat prefixed versions reds the negative half — and an empty
bucket is a legitimate observation here rather than a refusal, which is measured
too: two of those records carry no bare decimal at all.

### Measurements that corrected this programme's own records

- **The multi-memory re-scope was withdrawn before merge.** The reporter's fit
  objection was read as refuting the premise that the layering is the whole
  remaining blocker. The dates settle it the other way: their comment names the
  version they measured, and the release honouring a declared byte page on the
  relocatable path was tagged three days later, credited to them. The premise holds.
  Reading the issue state would also have misled — the sizing issue is still open
  although its capability shipped.
- **The pin-debt name-scoping claim is corrected.** A three-way control with only
  the name differing: renaming a listed table out of the pattern **reds**; adding a
  new table under a non-matching name stays **green with the pin counts unchanged**;
  the identical table under a matching name reds. The escape is addition, not rename.
- **Two disposition words are unusable, not merely unused.** One gate advertises five
  non-delivery dispositions and another accepts three; planting one of the extras
  reds the stricter gate by name while the looser one passes. That word is the one
  this release's three blocked lanes would have reached for.
- **A recurring filing was invisible to its own matcher.** It carried two tags where
  the matcher requires a third, so the matcher reported a failure naming a filing
  from twenty-three releases earlier — the exact lapse its own documentation records.

### Reach and declines

No lowering ships in this release. The falcon gap's remaining skip is float register
pressure rather than a raisable constant: both terminal recovery rungs are spent.
The wide-file rung is reached **zero** times by every local fixture, against a frozen
reading of two from the reporter's own module — the rung is still in the ladder and
its own test passes, so this is not reached rather than removed, and the committed
reduction of the reporter's declines reaches no float rung at all because its
declines are selector declines of a carried value over a branch.

### Still blocked outside this repository

The npm publish (the registry's highest published version is **0.69.0**, with
**16** git tags after it), the compliance backlog decision, and the acceptance
ladder's corpus mount. Each was re-read at the source rather than from a record, and
none had its surroundings re-measured and presented as progress.

## [0.85.0] - 2026-10-13

### The theme, and the instances this release produced about itself

**"A correction is an unreviewed claim."** The theme was chosen because it is the
only property this programme has measured identically in two consecutive
releases: each of the last two cold reviews found twelve false statements.

**The attribution figure this paragraph first carried was itself false, and this
release's own round 1 found it.** It said "nine of the twelve" in each case. Neither
source record publishes that figure in any form: both state twelve as seven plus
five, and the only attribution count either one gives is FOUR OF FIVE, in its round
two; round one's seven findings carry no attribution count in either record. The
"nine" is traceable to v0.84's round-one line *"if each site were counted separately
the total would be 9"* — a per-SITE total read as an attribution count. Two
populations compared, in the sentence naming that exact failure as this release's
theme. What is measured identically in both releases is the TWELVE.

It did not wait for a cold review this time. Every item below was found inside
v0.85's own working, and most of them are the loop correcting itself:

- **A classifier that was right by accident.** The no-show lane's first pass
  grouped unstarted cancelled jobs by exact completion timestamp. One cancel wave
  spread its members across fifty-five seconds, so the straggler fell out of its
  own cluster and read as a lone no-show — in a run whose own conclusion is
  cancelled with dozens of jobs cancelled. The classifier's population was "jobs
  sharing an exact timestamp"; its subject was "jobs cancelled by one action". The
  corrected total is the same and **neither instance is one the first pass
  named**. A right answer for wrong reasons is not a measurement.

- **A grep line count read as a call-site count.** A helper's grep returns more
  lines than there are call sites, because the population includes the definition
  and two comments. The carried figure was right and the correction would have
  been wrong. Caught before it was written.

- **A hex pattern that swallows a decimal identifier.** The provenance check
  reports a workflow run identifier as a broken commit citation, because decimal
  digits are valid hexadecimal. The obvious narrowing would make the check silent
  on a genuinely mistyped identifier, so out-of-population must be reported
  rather than dropped.

- **A wrong path that looks exactly like a deleted assertion.** A bounding design
  assertion was cited at an abbreviated path. Reading it literally would have
  concluded the constraint was gone and rewritten a lane's scope on a typo.

- **A blocker priced against the wrong operation, and against the wrong disk.**
  Three must-lanes had recorded unproven or unrun across multiple releases "for
  want of a full build" against a multi-gigabyte disk budget. That figure prices a
  full test build — all targets plus dev-dependencies — while every one of those
  lanes needed a binary, which costs a fraction of it: measured, the
  version-matching binary is 0.87 GiB of target and builds in seconds, and its
  reported version was checked against the workspace rather than assumed. The
  cost and the requirement were two different populations, inside the constraint
  this programme repeated most often. **And the second premise was stale too**:
  the free-space figure the blocker was argued against was itself out of date, so
  even the operation that was priced wrong would have fitted. One `df` refutes it
  without any argument about which build was meant — the cheaper check was never
  run because the expensive conclusion was already written down.

- **A guard that was about to fire with the wrong diagnosis.** The release
  window's anti-vacuity guard reds when the window holds six or more commits and
  none is recognized as delivery-shaped, and its message says, in those words,
  that the recognizer has gone stale rather than the release. Measured here: the
  window held three commits and zero delivery-shaped, and the tail reaches six at
  cold-review round two, so it was going to fire mid-release. But the recognizer
  was healthy — confirmed by running it over the previous window, where it finds
  the single delivery commit by which that release passed the same floor. What was
  actually true is that seventeen lanes' outcomes had all landed under subjects
  that name no lane. So the guard would have been right to fire and wrong about
  why; lowering the floor and "fixing" the recognizer were both available, and
  both would have been the unreviewed correction this release is named after. The
  guard's own message does NOT ask for the third option, and saying it did put
  words in the guard's mouth: its only imperative is "teach the new shape rather
  than lowering this floor", which is the recognizer fix — the very option this
  paragraph rejects as an unreviewed correction. A real delivery is what shipped,
  and it is the right answer for reasons the message does not state.

- **An oracle whose prose its own pins refute.** The class oracle for the
  reporter's float blocker is wired and green. Its header called a value-carrying
  branch at float type a loud decline on ARM; the pinned matrix three dozen lines
  below it has recorded that cell as compiling for several releases, and only the
  f64 width still declines. The same header carried a count — six of seven
  declines in the reporter's module — that re-measurement reduced to one, and the
  one is not a float cell at all. The pins were right the whole time and nothing
  checks the paragraph that explains them.

- **The warning about noise numbers misclassified a claim as noise.** The
  previous release's review record ends its number-derivation note by listing six
  tokens as timestamp fragments rather than claims. Five of the six are. The sixth
  is a job count, appearing in four separate claims in that same record, and a
  round that trusted the note would have skipped a live number. The note was
  written to protect the next round from unreviewed numbers and it is itself an
  unreviewed claim about them.

- **A record counted the file it was being written into.** The same note states
  how many distinct numbers its tool found in that record. Writing the figure
  added a numeral to the file it had just counted, so the count was false the
  moment it was recorded — and the figure now appears in its own list.

- **A shipped record cited a method nobody can run.** ONE review record (v0.84)
  names the script as the method its round-2 queue was derived with; the claim that
  two did is this entry's own error, found by round 1 — v0.83 mentions the script
  only in a list of untracked paths, and its round 2 worked from round 1's "what
  round 2 should attack" section instead. It was in no commit on any branch until
  the commit that added it; the LATER record's residue note, not the earlier's,
  calls it a tool copied in for the session. That record's figures were checkable
  and its METHOD was not, which is the same defect one token class over from the one a lane of this
  release opened to measure. The script now exists, with a per-scrubber self-test
  and a positive control proving real claim numbers survive it.

- **An exit code that was silence.** Reading a gate's result through a shell array
  that does not exist in this shell returns the empty string, which is
  indistinguishable from success until it is checked directly.

### Delivered

Every artifact in the release directory records an outcome; none is silent. Two
lanes refuted a premise the plan shipped with, which is the lane working rather
than failing.

**The verdict-prose lane's remaining part is refuted.** There is no dead code
branch: every red branch is unreached over the live population, *which is what a
green tree means* — a reached red branch is a defect, so "never reached" is true
of every working guard and discriminates nothing. Synthetic reachability shows
every branch reachable by a legal artifact and behaving correctly, with passing
controls. What is actually dead is a **vocabulary**: one gate admits two
non-delivery dispositions the stricter gate forbids, and the tree uses neither.
That makes two separately-scoped lanes one defect seen from two sides.

**The no-show decline is refused.** The population is non-empty once the window is
widened and the classifier stops splitting cancel waves. "Empty across two
releases" was a window-and-classifier artifact rather than a property of the
system.

**The suppression-table escape is confirmed with a byte-identical control.** A
twelve-entry table under a non-matching name leaves the ledger green; the same
bytes under a matching name red it. Only the name differs, and both layers are
name-scoped, so one rename defeats the explicit list and the tripwire together.

**The conformance gate's source split is wider than previously recorded.** One
step answers from three source kinds — the git ref, an external check-run API,
and the live working tree — and which of the last two applies depends on the
mode. A two-valued source label cannot describe those slots. An absent check-run
conclusion maps to not-derived rather than to a failure, so an API outage makes
that slot abstain.

**A recovery rung was reached for the first time.** The lane that had stalled for
five releases could not be root-caused from repository fixtures because the
ladder rescues every function before the suspect rung is tried. With a real
reporter module the rung is reached, and its reach has halved since an earlier
release while a lower rung now rescues a function it did not before. If a later
release rescues that last function earlier, the defect becomes unobservable while
remaining live — which is an independent argument for giving the rung its own
execution differential.

**The one shipped change is a record correction.** The float class oracle's
header was corrected to agree with its own matrix and with the re-measurement:
on ARM only f64 still declines, on AArch64 nothing does, on RISC-V both widths
do, and the reporter's module now skips one function of seventeen rather than
seven. No pin moved — twelve of twelve cells, five pinned declines and seven
pinned compiles, identical before and after, with a byte-identical verdict
table — so the change narrows nothing and lowers nothing. The lane's artifact
stays at its partial disposition: a correction is not a completion.

### Not delivered, and why

Three lanes are blocked outside this repository on actions only the maintainer can
take: a registry credential rotation, a coverage-backlog scope decision, and a
one-line key append so a corpus volume can be mounted. Attempting passwords stays
declined and was not attempted. Each is reported as blocked rather than
re-measured as progress.

One lane is gated on correspondence approval rather than on measurement: its
analysis is finished and its reply is drafted and held. The conduct rules override
throughput, and an unapproved reply to an external reporter is what they forbid.

The recurring architecture-step non-applicability is filed again rather than
waived, with its ordinal derived by artifact identity from the git tree and stated
with its commit. The upstream blocker is open and is itself a defect of this
class: the tool accepts property associations from undeclared property sets
silently, so a mistyped property is indistinguishable from a satisfied one.

## [0.84.0] - 2026-10-09

### "A check and its subject drawn from different populations — neither side wrong about its own set, and the comparison between them meaningless"

v0.83's theme was an instrument taking its reference *from* its own subject, so the
comparison was decided before it ran. This release narrows to the form that produced most
of those instances: two populations, each correctly measured, compared anyway. The rule is
not "stop deriving" — the North Star says derive what you check against from the artifact
you ship. It is that the **check and the thing checked need independent populations, and
that independence is a property to be proven rather than assumed.**

The theme was not asserted. As of this cut v0.84 produced **seven measured instances**,
and the cold review then corrected that claim: **five of the seven were already named in
the scoped artifacts at the plan commit `0c84a3b9`** — NOTESPOP's "the two sides do not
share a population definition", TWOSOURCE's `Path("Cargo.toml")`/`tree_read` split,
DISPVOCAB's "three values ... another five", PINDEBT9's paired-controlled name scope,
and RUNNERSHAPE's two-shape measurement. **Two were not**: the wiring hole behind
instance 5, whose lane was scoped as a DECISION about refusing a fourth time, and
and instance 6. Round 2 then refuted the REASON first given for instance 6 — "nothing in
the plan reads an issue's state" is false: `RQ-84-ARCHMODEL3.yaml:16` at `0c84a3b9` says
"check the upstream issue's STATE before its BODY. If it is CLOSED this is a DELIVERY
lane", which is the exact read instance 6 was credited with inventing. The five-of-seven
BOUNDARY still holds — all five quoted plan strings are present at `0c84a3b9` and
FIRSTTOKEN3's genuinely does not name the wiring hole — but the justification was wrong.
What was genuinely new in the predicted five is the DETAIL, not the defect: instance 2's
recurrence on this release's own commit, instance 1's `schemas/` leg, and instance 3's
refutation of its own harm claim. Instance 7's cluster brittleness is NOT in that list:
it was retracted in the same commit that first claimed it, 107 lines below.

**1. The notes generator is bounded by what the diff compares, not by what rivet needs to
load — and its anti-vacuity guard is one-sided.** Both figures below were measured at the SAME commit, `b0395b69`, which is an ancestor of
`main`. They were first pinned to `4785e61c` — the pre-squash lane head, which SQUASH
MERGING leaves OUT of main's history, so a reader on main could not check them. Same
figures, checkable provenance. The generator reports `3215 added, 0 removed, 0 modified, 722
unchanged`, and the entries it lists carry `loom:`, `scry:` and `meld:` prefixes. A
symmetric extraction — both sides from `git archive` over the declared sources *plus*
`schemas/` and `rivet.yaml`, with rivet run **inside** each tree — gives base **722**,
head **736**, added **14**, removed **0**, unchanged **722**, the 14 being exactly this
release's lanes. `3215 − 14 = 3201`, which is the untracked externals cache: 535 MB,
seven entries, zero tracked files. And the two instruments **agree exactly on
`unchanged`** — 722 either way — because that field is an intersection, which externals
cannot inflate since they are absent from the base, while `added` is head-minus-base and
they inflate it entirely. The disagreement is structurally confined to one field. Two legs, not one. The
recorded leg: `rivet diff --base <extracted> --head <live root>` lets the head resolve
`externals:` out of `.rivet/repos` while the base cannot. The new leg: `schemas/` is absent
from rivet.yaml's `sources:`, so the extracted base **cannot be loaded standalone** — a
symmetric attempt fails on both sides with `Schema error: schema 'stpa-aspice.bridge' not
found on disk` — and the generator only survives this because it invokes rivet with no
`cwd=`, resolving `./schemas/` from the live repo for both sides. And the guard is
one-sided: it refuses an **empty** population with a written reason, and has nothing in the
other direction, so 3215 where 14 are expected prints under the banner *"do not hand-edit
the lists"*. **Zero is refused; bloat is published.**

**2. One gate, two sources of truth — and it demonstrated itself on this release's own
commit.** `loop_conformance_check.py` reads step 0 from `Path("Cargo.toml")` (the working
tree) and step 8 from `tree_read(self.ref, ...)` (the git ref). Paired control in a
detached worktree: with an uncommitted bump and CHANGELOG section, step 0 reports
`DERIVED-PASS workspace version 0.84.0 matches` while step 8 reports `DERIVED-FAIL topmost
section is [0.83.0]`; committing the **same bytes** flips step 8 alone. **Committedness is
the sole discriminator.** It then recurred unprompted: after writing the fourteen artifact
outcomes, `verdict_prose_check` reported 109 artifacts with 0 disagreements while step 3
reported `14/14 artifacts record NO outcome`, because one reads the worktree and the other
the ref. Committing — changing nothing else — flipped step 3's two slots to `DERIVED-PASS`.

**3. The two disposition vocabularies answer different questions, and the harm claim was
refuted.** `status_evidence_check.DISPOSITIONS` is `{partial, refuted, deferred}`;
`verdict_prose_check.NON_DELIVERY_DISPOSITION` is that set plus `{blocked, superseded}`.
`A − B` is **empty**, so this is strict containment rather than partial overlap, and an
operator can only err in one direction. But the sets were never meant to be equal: the
first is used in exactly one place — R11, an allow-list of what may be **written** — while
the second is a semantic test of what **means** non-delivery. Controlled: planting
`disposition: blocked` yields `FAIL R11 … is not one of ['deferred', 'partial',
'refuted']`, so the gate that refuses an operator **names the legal set**. AND THEN THAT CONCLUSION WAS ITSELF WRONG, in exactly this release's shape. A first
version of this paragraph said the two extra members are unreachable on any tree passing
R11 — dead rather than dangerous. The cold review measured the two populations: R11's is
**300 artifacts across 245 release files** and is version-gated `>= (0, 67)`, while the
classifier's loader ITERATES all 594 artifacts in 270 files, though its membership test
is actually reached by **109** — so the contrast is real but smaller than first written.
AND THE FIRST CORRECTION MIXED POPULATIONS IN ITS TURN, which round 2 caught: it
computed the green set as `594 - 300 = 294`, subtracting ALL 300 release artifacts while
the same sentence states the version gate that exempts most of them. Only **177** of the
300 are R11-active, so the green set is **417**, and the additive clause "and on every
pre-v0.67 release file" then DOUBLE-COUNTED — `RQ-60-A64IMPORT` is one of the artifacts
subtracted away. Where `blocked` lands it is consequential — planted on `RQ-60-A64IMPORT` (v0.60), `status_evidence_check` is rc=0
while `verdict_prose_check` is rc=1 with `prose claims VERIFIED beside disposition
'blocked'`. Reachable, and live. The denial compared R11's population against the
classifier's as though they were one population: the theme, inside the sentence denying
it. What is true is narrower — `blocked`/`superseded` have zero sites TODAY, in a sweep
whose positive control found 594 artifacts carrying an id.

**4. The pin tripwire is name-scoped while the ratchet is list-derived.** Paired control in
a detached worktree, destroyed after and verified absent: baseline `75/75`; a
byte-identical suppression table planted as `SUPPRESSED_CASES` leaves both pin claims `ok`
with `known_open_pins` at 84; the **same bytes** renamed `KNOWN_EXTRA` flips
`SYNTH-KNOWN-OPEN-PINS-RQ66` to `FAIL`. Only the name changed. The ratchet stayed blind in
**both** runs, so the two layers are blind for different reasons rather than being one
guard spelled twice. Confound named: planting by duplicating a 9,964-char live body also
moved an unrelated claim, so the pin claims were read **by name** and not off the `x/75`
total — which would have read as the gap having closed.

**5. A gate defined its own escape detector and never called it.** `unclassified_lead`
exists to name the #1476 hole, and `classify()` called `leading_verdict` instead, so a
verdict-shaped lead in no set left the population of the very module that names the defect.
The enforcement that did catch one lived in `loop_conformance_check` step 3 — which imports
the shipped function rather than mirroring it, and fails closed on a failing import, but is
scoped to the **release being cut**, so at plan time it ran over an empty population and
refused instead of checking. Three populations for one check, **each stated with its commit** because this gate's
printed figure rises as lanes record outcomes: at `v0.83.0` and at the plan commit
`0c84a3b9` it was 216 tree-wide `verified-by` strings against the gate's own 95; at
`2123f729` — the commit that wrote the fourteen outcomes, and therefore BEFORE the lane
reporting them landed — it became **230 against 109**; and step 3's population was
14-scanned-0-eligible. Wiring it in is this release's delivery, with a three-way control
re-run at this cut: wired-and-clean `109/0/rc=0`, wired-with-escape `109/1/rc=1`,
**unwired**-with-escape `108/0/rc=0`. That last reading is the defect's whole signature
— the escaping artifact *leaves* the population, and the only trace is a count
decrementing from 109 to 108 that nothing watches. A first version of this paragraph
quoted the `v0.83.0`-era 216/95 and a 95/95/94 control as though they were this cut's,
nine paragraphs after instance 2 quotes the live 109 for the same gate: two readings of
one gate at two commits, presented side by side.

**6. Four of fourteen lanes named an already-retired issue, two of them MUSTs.** Derived by
reading each artifact's `issue:` **state before its body**: #1259 retired 2026-09-16,
#1183 2026-09-09, #1458 2026-10-07, #1484 2026-10-08 — every one of them *before* this
release measured its defect, and all four defects are live on evidence of four different
shapes: TWOSOURCE and PINDEBT9 by genuine paired controls, DISPVOCAB by a plant-and-restore
of `disposition: blocked`, and NOTESPOP by the symmetric-versus-asymmetric comparison in
instance 1. NOSHOW2 is the exception and is recorded as one: its refuting command is **not
runnable** — the no-show population in the window is zero — so what is confirmed there is NEITHER of the two things first written here. Round 2
found this sentence SURVIVING after the F2 correction fixed only the other site: the
"field-identity premise" is false for one of the 13 jobs, and the "brittleness of the
cluster test" was itself retracted. What NOSHOW2 actually establishes is that the no-
show population in the window is EMPTY, so its refuting command is unrunnable — and
nothing more. Exactly two assertion sites existed and the first pass corrected one: the
rule is to sweep for the FACT, not the cited site. The
closer-keyword audit found zero adjacency in all three vectors and the timelines show
`commit=none`, so nothing in this release retired them. "The issue is retired" and "the
defect is fixed" are different claims about different populations, and nothing in the plan
checked the second.

**7. `runner_name` has three states, so a two-valued test is wrong either way.** Over a
sampled window of the 30 most recent runs and 676 jobs, 26 jobs carry `steps == 0` and
**zero** have a runner assigned. In that same window the field is `None` for one queued
advisory job, `''` for the other queued and cancelled jobs, and a real name when assigned.
A null test and an empty-string test are each wrong on a different subset, and `jq`'s `//`
catches only the null. A SECOND CLAIM IN THIS INSTANCE WAS REFUTED BY THE COLD REVIEW, and the refutation is
the better finding. A first version said the no-show discriminator fails because
`completed_at` spreads 12 jobs at `09:57:26Z` plus 1 at `09:57:58Z` — "a 32-second
spread inside a single cancellation" — and concluded "cluster by a time window, not by
equality". Measured: run 37907716195 has 71 jobs and 13 cancelled, but only **12** carry
`steps == 0`. The thirteenth, `fact-spec elision oracle (#494 ...)`, carries `steps=33`,
`runner_name='rust-cpu-runner-9'`, `runner_id=10495` and `started_at != created_at` —
a job that RAN on a named runner and was cancelled mid-flight. It is the sole job at
`09:57:58Z`. So the `steps == 0` population is **uniform**, 12 of 12 at one timestamp,
and the spread was manufactured by admitting a 33-step job into a population defined by
`steps == 0`. A no-show test keyed on `steps == 0` with an empty `runner_name` excludes
it before any clustering. The remedy this instance claimed was justified by a mis-
specified population — the theme once more, and this time against us.

## [0.83.0] - 2026-10-09

### "An instrument that takes its reference from what it measures is blind in exactly the direction that matters"

v0.82's theme was two rules whose conjunction is false — satisfying one armed the
other. This release turns that coupling **inward**, onto a single instrument: not
two gates disagreeing, but one gate whose reference point comes from its own
subject, so the comparison is already decided before it runs. The rule is not
"stop deriving" — the North Star says derive what you check against from the
artifact you ship. It is that the **check and the thing checked need independent
sources, and that independence is a property to be proven rather than assumed.**

The theme was not asserted. v0.83 produced **five measured instances**, and none
was predicted when the release was scoped.

**1. The release-notes generator's population comes from untracked local state.**
`release_notes_from_rivet.py` exists so that nobody re-types which artifacts
landed, and its output carries the banner *"do not hand-edit the lists"*. At the
v0.83 cut it reported `3218 added, 705 unchanged`. Measured composition: gale
1052, meld 505, sigil 485, kiln 429, jess 266, loom 242, scry 222, and **17**
belonging to this release — 99.5% foreign. `rivet.yaml` declares `sources:` as
`artifacts` and `safety/stpa` only; the script extracts the BASE from
`git archive` over those paths and diffs it against the LIVE root, which
additionally resolves `externals:` out of `.rivet/repos` — 535 MB with **zero
tracked files**, gitignored. Base and head therefore do not share a population
definition. The arithmetic closes exactly: `rivet list` totals 3923, of which 722
are own (705 unchanged + 17 added) and 3201 are `repo:`-prefixed externals.
Extracting BOTH sides from tracked sources gives 17 added, 0 removed, 0 foreign.
Same commit, two answers, decided by whether the operator ever synced externals.

**2. A scope audit took its sentinel from the vocabulary of its own subject.** An
audit classifying artifacts as landed tested `"PENDING" not in landed` and
reported the MUST artifact `RQ-83-CANCELGAP` as unlanded. CANCELGAP had landed;
its `landed:` names the four check-run states its own remedy enumerates —
`PASSING/RED/PENDING/UNVERIFIED`. The only artifact in the population whose
subject matter *is* check-run states was the only one misread.

**3. The status-evidence gate counted more failures than it printed.** On the
pre-fix base, `failures.extend(_r15)` sat AFTER the print loop, so a tree with
four failures printed two. Both orderings agree whenever the list is empty, which
is why every green run hid it. Verified on one tree either side of the fix: 2
printed / 4 counted before, 4 / 4 after.

**4. The pin-debt tripwire is scoped by NAME, paired-controlled.** A 12-entry
suppression table whose body is byte-identical to a live `KNOWN` table enters the
tree silently as `SUPPRESSED_CASES` — `claim_check` stays 75/75 rc=0 and
`known_open_pins` stays 84. The same bytes as `KNOWN_EXTRA` red it 74/75 rc=1
with `count drifted: derived 13 != documented 12`. The two layers fail for
different reasons: the ratchet derives from an explicit `tables:` list, so any
unlisted table is invisible to it; the tripwire exists to catch exactly that and
is name-scoped.

**5. A no-show is field-identical to an operator cancellation.** The standing
instruction to "distinguish a NO-SHOW (`steps=0`, no runner) from a genuine
cancellation" is not executable on the job object: `conclusion`, `runner_name`,
`runner_id`, `runner_group_name`, `labels`, `steps` and `started_at ==
created_at` all match across both. What separates them is the SHAPE — an operator
cancel produces a cluster of unstarted jobs sharing one `completed_at` to the
second; a no-show is a single unstarted job inside a run whose other jobs ran to
completion.

### And a correction is itself an unreviewed claim

This release logged **four** corrections that introduced or nearly introduced a
false statement, three of them caught before shipping:

- A triage note asserted that `steps=0` implies no attributable runner, and
  concluded an issue's attribution was unfounded. `steps=0` is **two** shapes —
  runner assigned (attributable) and never assigned (not) — and the issue was
  filed on the first. Corrected publicly. What caught it was reading the durable
  record, not any measurement: the window contained no instance of the shape.
- A draft inverted the direction of a near-miss it was citing, having the corpus
  nearly declared present when the source says it was nearly declared
  *unobtainable*. Caught by reading the line instead of a paraphrase.
- Seven artifact outcomes were first written with the lead words `FILED` and
  `CONFIRMED`, which the verdict-prose gate's own `unclassified_lead` reports as
  escapes. That would have taken `RQ-83-FIRSTTOKEN2`'s refutation — merged hours
  earlier, and resting on the hole it declined to widen being **empty** — from
  zero escapes to three, in the same release.
- A commit subject `v0.83 OUTCOMES:` made the gate derive artifact id
  `RQ-83-OUTCOMES`, which no release file defines. Measured against the real
  `lane_artifact_id` rather than guessed.

### Also measured

- Two gates carry **different vocabularies for the same field** and the stricter
  one wins silently: `DISPOSITIONS = {partial, refuted, deferred}` against
  `NON_DELIVERY_DISPOSITION = {deferred, partial, blocked, superseded, refuted}`.
- The `rust-cpu` pool is shared across the **org**, not with one sibling. Sampled
  at 04:26Z its occupants were rivet, relay, spar and varve; meld held nothing.
  A sequential scan over the 54 org repos also takes longer than the pool's churn
  interval, so a point reading reports a state that existed at no instant — two
  samples 90 seconds apart disagreed, and that disagreement is the evidence.
- cpetig's #465 ("Many versions of wasm-tools mixed") is **closed and settled**,
  so by the conduct rules its finding belongs here: the wasm-tools graph now
  collapses from three upstream trains to two, and the surviving 0.252 pin is a
  sibling's dev-dependency (`scry-sai-core v3.3.0`), not synth's declaration.

### What landed

<!-- DERIVED at 6f0bcd7e from a SYMMETRIC `rivet diff`: BOTH sides extracted from
     the tracked `sources:` paths (`git archive v0.82.0` and `git archive HEAD` over
     artifacts, safety/stpa, rivet.yaml), so locally-resolved `externals:` cannot
     inflate it. The asymmetric run of release_notes_from_rivet.py reports 3218 added,
     3201 of them foreign; this is 17, with zero foreign. -->

- **RQ-83-ARCHMODEL2** — The twenty-first recurring N/A filing, ordinal DERIVED by artifact identity and stated WITH its commit
- **RQ-83-ATTRIB** — No gate enforces TWO-SIGNAL attribution, and a prefix-only sweep is blind in both directions
- **RQ-83-BLINDSIDE** — For every required gate, the direction it CANNOT see — and whether that silence is distinguishable from a pass
- **RQ-83-CANCELGAP** — A CANCELLED check-run satisfies BOTH merge gates while providing no evidence
- **RQ-83-COMPLIANCE3** — Verify the externals-sync step fired at the v0.82.0 tag, and act on the backlog decision
- **RQ-83-FIRSTTOKEN2** — The widening is refused again, and this time because the hole it would close is EMPTY
- **RQ-83-JESSDIVERGE5** — The gravity triple READ OUT OF THE OBJECT: three slots are the DIRECTION, the discriminating operands are the ACCUMULATORS, and vel-d is a bit-exact fit
- **RQ-83-LADDER5** — The acceptance ladder, or the auth blocker stated as the human action it is
- **RQ-83-LANDEDBOTH** — `landed:` must satisfy TWO `prs[-1]` derivations and nothing enforces naming both
- **RQ-83-NPM2** — The npm gap, after the compliance conclusion stops skipping the publish job
- **RQ-83-PAGESIZE5** — (pagesize 1) is HONOURED on --relocatable: the declared extent, the PMSA region beside it, and memory.size shifting by the declaration (EXTERNAL/fathom)
- **RQ-83-PINDEBT8** — The pin-debt ratchet, re-derived, and whether a case-preserving merge still passes silently
- **RQ-83-RANGEWIDEN** — The wasm-tools 0.261 bump lands behind a checked narrowing, and the downstream surface MEASURED is ZERO
- **RQ-83-SWEEP** — The board CAN answer 'is this still broken?' — and the answer for the pinned set is YES, which refutes verify-and-close as a strategy
- **RQ-83-VARVEBUMP** — The varve layer moves 2026.09.2 -> 2026.10.9, and the advisory job's 'flake' is a deterministic anti-rollback refusal
- **RQ-83-WASTTRAIN** — The wasm-tools graph collapses from THREE upstream trains to TWO, and the survivor is a sibling's pin rather than synth's declaration
- **RQ-83-WIDEFILE6** — The newly-accepted function DISASSEMBLED: no VABS is emitted, sign cannot come from reassociation, and the named oracle never ran the shape

## [0.82.0] - 2026-10-08

### "Satisfying one gate can arm another"

v0.81's theme was that a case OUT OF POPULATION is indistinguishable from a compliant one.
This release is that one level up: a case that SATISFIES TWO RULES WHOSE CONJUNCTION IS FALSE.
The motivating instance was v0.81's own near-miss, and **neither gate was wrong**. R3 reds a
non-claiming status whose done-when evidence exists; `authorised_close_set` reads a CLAIMING
status as permission to close the issue. Two artifacts that delivered a refutation and a
narrowing were therefore set `implemented` for R3's sake, which silently placed an externally
reported live blocker in the authorised close set. An operator caught it by running the closure
gate before tagging. No gate did.

**The release was scoped from one instance of that shape and found three more that were live.**
That is the finding, and none of the three was predicted:

1. **R14, the rule written to stop conjunction defects, was one.** As first shipped it keyed on
   the whole `INCOMPLETE` set — seven tokens — while its sibling `verdict_prose_check` accepts
   exactly one, `REFUTED`. R11 forbids the `disposition:` that would satisfy verdict_prose beside
   a claiming status, so for the other six tokens there is no legal claiming shape at all, and
   R14 told authors to add a declaration when the only correct answer was to stop claiming. It
   reddened `Claim Check`, a required context, on this release's own PR.
2. **Removing a defective idiom DISARMED a different gate.** `status_evidence_check` derives
   R13's enforced field-key set by ast-walking its consumers for `fields.get("literal")`.
   Replacing that idiom with a normalising accessor silently dropped `issue-scope`, `landed` and
   `disposition` from R13's population. Three of R13's four unit tests went red while the
   module's own anti-vacuity guard stayed GREEN, because it tests only emptiness — the exact
   defect that function's docstring already named, reached through the fix for a different one.
3. **The compliance fix stopped the npm publish.** `release-npm.yml` gates its only job on
   `workflow_run.conclusion == 'success'`, and v0.81 deliberately gave `compliance.yml` the
   power to fail the release path. At v0.81.0 the Release run concluded FAILURE for the first
   time in four releases — its only failing job being compliance — so the npm job SKIPPED with
   zero steps and never reached its preflight. A credential blocker that announced itself loudly
   every release now announces nothing.

And a fourth was **measured and refused** rather than shipped: widening the verdict rule from
its first token to its opening sentence would have closed a real hole on 3 artifacts with a
day-one red count of zero — and INVERTED negation, reading `NOT LANDED yet` as the COMPLETE
verdict `LANDED`, because the only negated phrase in the vocabulary is `NOT DELIVERED`. Three
variants were implemented and measured; the safest drops 13 artifacts out of population.

**A maintainer-requested lane was REFUTED by the suite it named as its own oracle**, and the
refutation is the lane working rather than failing. Five held dependabot PRs were consolidated
into one change — four of them one upstream wasm-tools train to 0.261.0 — and the lane shipped
saying plainly that it did NOT claim synth's source compiles against the newer API, because no
local build is possible at 99% disk. THE FULL SUITE WAS NAMED AS THE ORACLE. It refused: 0.261.0
widened wasmparser's section ranges from `Range<usize>` to `Range<u64>`, and `synth-core` indexes
a `&[u8]` with them directly at four sites in `arena_bind.rs`. The four cargo bumps were withdrawn
and the seven unrelated lanes landed; the rivet compliance ACTION bump, a surface touching no Rust
source, was retained.

**Two instrument lessons came out of diagnosing it, and both corrected a first reading of mine.**
The first failures visible on the run were four, on `ubuntu-24.04-arm` and `macos-latest`, and I
hypothesised a leg-specific fault — then declined to assert it and named the decisive test:
whether an x86 leg also fails. Grouping the jobs BY LABEL answered it — the run finally failed
**63 of its 71 jobs across FOUR labels** (69 of the 71 were non-cancelled), 46 of them
`ubuntu-latest` and 13
`self-hosted … rust-cpu`. The five survivors are all metadata-level and NOT ONE compiles synth
(Format, Version Pin Sweep, Claim Check, Rivet Validation, Advisories), two of them on the same
`rust-cpu` pool as 13 of the failures — so the discriminator is what a job DOES, not which pool
it runs on. An API break
fails every leg; a leg-specific fault spares x86. The second: the log's **4 errors** are not the
size of the job. `synth-core` is the base crate, so the compiler stopped there and the consumer
surface downstream of it never compiled and is UNMEASURED. An error count measures where
compilation stopped, which is why the bump was withdrawn rather than fixed in place — a
fix-forward had no measurable budget, and seven lanes were queued behind it.

### What landed

- **RQ-82-CLOSEARM** (#1484) — R14 added, and the safer non-claiming shape identified: a
  `proposed` status with a `disposition:` and a `landed:` naming the delivering PR places the
  issue in no close set at all. The `str(None)` population derived at 32 sites.
- **R14NARROW follow-up** (#1484) — R14 narrowed to the carve-out, its vocabulary IMPORTED and
  asserted by object identity rather than equality, and the safer shape pinned by a test because
  nothing in the repo pointed at it.
- **RQ-82-JESSDIVERGE4** (#1436) — the carried ask named three stack slots; each gravity block
  reads TWO operands, so the three named were only the multiplicands. Six words and the six PCs
  that load them are now derived from the module's own disassembly. The runtime values were NOT
  obtained — no emulator on the release machine — and #1436 remains open and unexplained.
- **RQ-82-WIDEFILE5** (#1439) — the sign surface was scoped by instruction NAME rather than by
  EFFECT: an abs needs no `VABS`, and two `AND`/`BIC #0x80000000` splices inside the copysign
  expansions were new to the enumeration. Two mechanisms refuted, including `movt` immediate
  truncation, which predicted the observed failing set exactly and is nonetheless not what the
  code does. The emitter is still not named.
- **RQ-82-VALUELESSKEY** (#1458) — one shared accessor, 26 call sites across four gates, and a
  declared-subset shrinkage floor so R13's population cannot narrow silently again. v0.81's own
  remedy, `str(x.get(k) or "")`, is wrong in the other direction — it reads a legitimate `0` or
  `False` as absent — and a `claims.yaml` waiver with a bare `reason:` read as JUSTIFIED.
- **RQ-82-PINBYVALUE** (#1439) — the premise said SEVERAL oracles assert over float tables;
  measured, it is ONE. Every row of the #1439 fixture is now pinned by bit pattern: 8 of 14 were
  unpinned, now 0 of 14, each proven by its own firing mutation. The NaN row was protected by
  nothing, and membership could never have pinned it.
- **RQ-82-FIRSTTOKEN** (#1476) — REFUTED with numbers. Three variants implemented and measured
  against the live tree; the refusal ships with three guard tests proven potent by mutation.
- **RQ-82-LADDER4** (#1432) — four releases recorded that the corpus host "refused every offered
  auth method". It does not: sshd OFFERS publickey, so this is an `authorized_keys` problem and
  not a server-configuration one, and the remedy differs. The action is now specific enough for
  someone else to execute.
- **RQ-82-COMPLIANCE2** (#1453) — v0.81's wiring worked and the job now runs and fails. Its
  externals are gitignored clones of seven sibling repos that one `actions/checkout` cannot
  supply; a runtime-derived sync step was added, using the proven authenticate-for-quota pattern.
  Proven end to end on the same tree with the same rivet: resolution gives 1032 cross-repo
  backlinks where absent externals give none.
- **RQ-82-BAZELPOTENCY** (#1456) — the gate stays UNPROVEN, and the gap is narrower: the
  artifact's cost model was wrong by an order of magnitude. The job runs in 2.0-2.3 minutes on a
  GitHub-hosted runner, so the control is cheap and the blocker is scheduling.
- **RQ-82-ARCHMODEL** (#1136) — the twentieth filing, ordinal derived by ARTIFACT IDENTITY and
  stated with its commit, spar#445 re-checked STATE-first, and the filing shown SEEN by running
  the step 1-2 matcher rather than by reading its tags.
- **RQ-82-PAGESIZE4** (#1441) — the mandated pre-read ran BEFORE any code was considered, and
  the relocation a downstream refused in writing was not attempted a third time. The capability
  is declined on its own done-when, which demands execution evidence no build on this machine
  can produce.
- **RQ-82-NPM** (#1460) — the registry gap re-derived against the live registry, the credential
  action named exactly, and the second blocker above found. Rotating the token alone would have
  changed nothing.
- **RQ-82-DEPS** (#965) — maintainer-requested and **REFUTED**. The four wasm-tools 0.261.0 bumps
  are withdrawn: `synth-core` does not build against the widened `Range<u64>` section ranges, at
  four sites in `arena_bind.rs` (493, 501, 520, 554). The withdrawal is proven by EQUALITY —
  `Cargo.toml` and `Cargo.lock` byte-identical to main — and not by a `0.261` grep, which would
  have read as a half-revert because that version was already in the lock transitively. The rivet
  compliance action bump to v0.40.0 is retained, evaluated at its interface. The four cargo
  dependabot PRs stay OPEN with the measured reason, because dependabot does not re-raise a
  manually dismissed version.

## [0.81.0] - 2026-10-07

### "Out of population is indistinguishable from compliant"

v0.80 shipped a gate that reds when a `verified-by:`'s leading ALL-CAPS verdict
contradicts its own `status`/`disposition`. It is potent on real history. It was
**blind to the strictly worse case** — an artifact writing no verdict at all —
because R11's failure branch keys on `landed:` being non-empty. The evidence was
in v0.80's own history: two artifacts reached the release candidate silent, every
structured gate green, caught by a human re-reading the exit condition. A gate
that needs an operator to remember it is not a gate.

**The gate this release shipped caught this release**, and the arc is derivable on
main's own first-parent history rather than asserted. `artifacts_reporting_nothing`
over `artifacts/release-v0.81/` at each commit: **11 of 11 silent** at the planning
merge, **6 of 11** after the first lane wave, **4 of 11** after the second, and
**0 of 11** at the candidate. Every one of those reductions is a lane recording an
outcome it would previously have been free to omit — and v0.80 shipped two silent
artifacts to its own release candidate with every structured gate green, caught by
a person re-reading the exit condition. This is the first release where the machine
asked.

### What landed

- **RQ-81-SILENT** (#1458 + #1476) — an artifact reports an outcome if it carries
  any of `verified-by`/`disposition`/`landed`, asserted at the tag rather than per
  PR, because a `proposed` artifact has no outcome fields by construction and the
  same rule on every PR reds every planning PR. One level in, `unclassified_lead()`
  separates "not a verdict" from "unknown verdict word" — a conflation that made
  `NOT_A_VERDICT` inert — and the census is now read by a gate.
- **RQ-81-SHEXIT** (#1474) — `merge_gate.py`'s `sh()` discarded every exit code, so
  a FATAL command returned `""`, indistinguishable from success with no output.
  Measured before the fix: `branch_currency` returned `(False, 0)` — a verdict —
  from a `git rev-list` that exited 128. And `base_agrees` could not be `False`,
  because `""[:8]` is `""` and `str.startswith("")` is always true.
- **RQ-81-R11CONFLICT** (#1430) — two committed gates instructed opposite actions
  for one refuted artifact. The v0.77 audit went **8 failures to 0** with R11's
  rule unchanged. Direction one turned out to be a WINDOW bug: `closed:>={tag}`
  had no upper bound, the same defect `prior_attribution` patches at the lower edge.
- **RQ-81-PINSWEEP** (#1457) — the required pin gate got its first test in nine
  releases; 3 of 6 new tests failed against the pre-fix gate.
- **RQ-81-COMPLIANCE** (#1453) — `compliance.yml` has run **19 times ever**: one
  `workflow_dispatch` and 18 `release` events, every one of the 18 for a release a
  *user* published. GitHub raises no workflow runs for `GITHUB_TOKEN` events, and
  this repo publishes with it. 129 of 148 releases carry no report, 44
  consecutively. `release.yml` now calls the workflow; the CLASS is gated.
- **RQ-81-WIDEFILE4** (#1439) — the MECHANISM CLASS is settled: the sign loss is an
  **abs**, not a neg, derived from v0.78's own data, because the oracle has 7 positive
  rows and the failing set was exactly the 6 negatives. The EMITTER is not identified
  — `0xEEB00AC0` has three emitters, two of them `ArmOp::F32Abs`, and the fixture
  contains no `f32.abs`, `f32.copysign` or `f32.neg` at all. Cause not named; the
  pool-grow retry stays out and the tripwire stays armed.
- **RQ-81-JESSDIVERGE3** (#1436) — the gravity-compensation lowering is FAITHFUL
  instruction-for-instruction. All three named mechanisms refuted. **#1436 itself
  remains open and unexplained.**
- **RQ-81-PAGESIZE3** (#1441) — REFUTED. One of the two remedies this plan offered
  is one the downstream consumer had already asked for in writing not to be
  shipped. It was built, then reverted.
- **RQ-81-RUNNERBLAME** (#1451) — REFUTED by its own refuting command.
- **RQ-81-LADDER3** (#1432) — DEFERRED, with the human action named.
- **RQ-81-ARCHMODEL** (#1136) — the nineteenth recurring N/A filing.

### Trace graph

`rivet diff` against v0.80.0: **errors +0 / -0**, warnings **+33 / -0**. The 33
decompose exactly as 11 + 11 + 11 — three per new artifact: an `RQ-NN-NAME` id is
not commit-trailer shaped, `req-type: process` is outside the schema's enum, and a
process requirement gated by CI carries no `verifies` link. A constant
per-artifact cost of the filing convention, not a degradation.

## [0.80.0] - 2026-10-06

### "The sentence no gate can read" — and now one class of sentence is read

v0.79 shipped with **`claim_check` holding 75/75 at its cut** while its own
cold-review record enumerated TWENTY defect items in PROSE — `**1.`–`**10.` in
round 1, `N1`–`N8` introduced BY a correction, `P1`–`P2` pre-existing.
`claim_check` held 75/75 throughout. The gates read fields, counts and
populations; a sentence is none of those.

The citable instance reached main. At `28196ec7`, `RQ-79-ORDEAL.yaml` carried
`status: proposed` + `disposition: partial` while its own `verified-by:` opened
with `LANDED.` — and **R11 was not blind to it, R11 was SATISFIED BY IT**,
because R11's only obligation is that a disposition be PRESENT.

**Two of six `must` lanes delivered, one partial, three recorded as NOT
DELIVERED with evidence.** That is the honest shape of the release and it is
stated first.

### The theme lane: a gate that reads the verdict (#1461)

`scripts/verdict_prose_check.py` requires the leading ALL-CAPS verdict of a
`verified-by:` to agree with that artifact's own `status:`/`disposition:`. It is
wired into Claim Check as **three** steps — `--self-test`, the verdict run, and
its own unit tests — because the verdict run alone would go green the moment the
rule stopped reading prose.

The census decided shippable-over-refutable rather than assuming it, and its
figures are quoted from `RQ-80-SENTENCE` where they were measured rather than
restated here (a second copy of a measured number is how it goes stale — #1286).
Exactly **two** artifacts disagreed — `RQ-66-PINDEBT` and `RQ-66-UNWATCHED`,
both `status: implemented` with `landed:` naming PRs verified MERGED, while their
prose still opened `PENDING.` because that was the planning-time instruction
nobody rewrote when the work shipped. Both corrected. The live population and
disagreement count are printed by the gate on every CI run; read them there.

Potency is pinned on real history, not a planted fixture: the rule REDS at
`28196ec7` and PASSES at `f8809521`.

### Three gates that could not fail, and now can

**The closure gate's vacuous path (#1454).** A vacuous close set used to RETURN
before the per-issue closure loop, collapsing every verdict into one generic
line. The early return is gone; `prior_attribution` is built from every earlier
release, so "a prior release held this open and someone closed it anyway" is
derivable with nothing authorised in the current one. The red-first used the
worst LIVE instance available: v0.80 was vacuous on main, and
`check(root, "v0.80", closed={1318})` returned one generic line that never named
the external reporter's still-open issue and never said "Reopen it".

**Step 7's cold-review bar (#1456).** Step 7 computed `merge-base
--is-ancestor` and then returned DERIVED_PASS on BOTH branches, varying only
the prose — so the effective bar was "the declared object exists". The
replacement bar: the declared sha must not be an ancestor of (or equal to) the
PREVIOUS release tag. A legitimate post-squash reviewed head lives on a deleted
branch and is NOT such an ancestor; a prior release's commit is. Five for five
inside the real checker: v0.79's genuine squashed-away head passes, a branch
head passes, and v0.79.0's, v0.78.0's and v0.63.0's release commits all red.
`previous_release_tag` is IMPORTED from `status_evidence_check.py`, not
re-derived — re-deriving it would be the hand-written mirror the North Star
forbids.

**The tag script had no test and no CI reference for nine releases (#1440).**
`scripts/tag_release.sh` is the script every release tag goes through. Four
weaknesses are now guarded: a failed `git fetch` used to leave every later
`HEAD == origin/main` assertion true about a stale tree; a pre-existing tag not
at HEAD was never checked; the tag was created BEFORE the G1/G2/G4 decision, so a refusal left it
behind for the next run to find and push at the wrong commit (GATE 3 was *relocated* after
creation as a consequence, not because it inspected a nonexistent tag); and
GATE 5's exit code was discarded behind `|| echo`. `scripts/test_tag_release.py`
(wired into CI) runs the REAL script against a throwaway bare origin and clone
with stub gate scripts — 32 assertions, each static one proven non-vacuous by
mutating a copy. A refusal leaves no tag, and a leftover tag not at HEAD is
refused.

### Which compiler graded the job (#1459)

The Clippy job now writes the resolved `rustc`, `cargo` and `clippy` versions
plus the runner name to `$GITHUB_STEP_SUMMARY`. The step asserts nothing and
cannot fail the job.

**The characterization in the issue title was corrected by measurement.** Over a
26-run Clippy sample spanning six of the seven runners that served Clippy on
2026-10-01..02, EVERY sampled runner transitions exactly once from 1.98.1 to
1.99.0 and never back — 6 of 6 monotone, with no single log ever containing two
versions. The window holds 46 Clippy jobs over those seven runners; which 26 were read is
not recorded, so it is a sample. The seventh runner, `rust-cpu-runner-5`, has
exactly ONE usable observation (1.99.0) because its other Clippy job in the
window failed at `Set up job` with one step — and one observation cannot exhibit
or refute a transition. Not because its jobs never compiled: the job that ran
succeeded with 11 steps and did run clippy. `@stable` resolves per-runner from that
runner's own cache, so this is a bounded convergence window after a rustc
release, not a persistent split. A narrow five-run sample read as "fleet
converged, nothing to see" and would have justified a more expensive fix than
the hazard warrants; widening to 26 observations WITH the time axis is what
produced the real shape.

### npm is ten releases behind, and now something says so (#1460)

A `npm live` slot in `loop_conformance_check.py` step 8 derives the package NAME
and VERSION from the ref's own `npm/package.json` and requires
`registry.npmjs.org` to serve that exact version. Pretag reports NA-BY-MOMENT —
demanding publication before the tag would invent evidence — and RETRO is where
it bites. Red-first was free rather than planted: retro on v0.79.0 reports `npm
live DERIVED-FAIL @pulseengine/synth@0.79.0 does NOT resolve on npm (HTTP 404)`
directly beside `crates live DERIVED-PASS 12/12 crates resolve at 0.79.0`. That
juxtaposition IS the finding — cargo shipped, npm did not, and only cargo was
ever asked. The remaining gap is a credential owned outside this repo.

### #1436 — the mechanism was wrong TWICE, and the withdrawal is the increment

PARTIAL, and the part delivered is a WITHDRAWAL. This release's plan asserted a
LAGGED ATTITUDE mechanism and required an oracle built on a loop shape. The
reporter then built a QEMU TCG memory tracer and **retracted that mechanism on
their own evidence**: the persistent quaternion at wasm offset `0xac18` is
BIT-IDENTICAL between ARM and wasmtime at ticks 1, 2, 3, 15 and 16. The attitude
STATE agrees across every tick boundary; only what is computed FROM it diverges.
So the oracle this release was scoped to build would have searched where the
defect is not.

What the signature actually is, from a whole-memory diff of both runtimes: SIX
fields differ in the return area and ALL SIX disagree in SIGN, over exactly the
translational sub-vector (pos-n/e/d, vel-n/e/d). What AGREES is exactly the
quaternion, the gyro passthrough and the innovation. Classified rather than
counted: 744 masked (ARM holds the harness's `0xdeadbeef` paint where wasmtime
zero-inits — neither wrote them, and counting them would be a vacuous positive),
**0 omitted stores** (the lowering is not dropping stores; it computes different
values), 11 ULP-close, 217 divergent. The fit `vel-d(n)/(n·g·dt)` = 1.0000…1.0003
over sixteen ticks says ARM's vel-d is **uncompensated gravity** — and the reporter then extended
the horizon 64x: at n=1024 the ratio reaches 1.0086, the lowered estimator believes it is descending
at 10.1 m/s having fallen 5.18 m, against the free-fall integral 1/2*g*t^2 = 5.14 m, with the
quaternion still bit-exact. **The mechanism they name is ONE MISSING OR ZERO-VALUED ADDEND**, not a
sign inversion: the magnitudes differ too, so "the sign is wrong" is an inference they explicitly
declined. Whether the addend is absent, zeroed or landing on another axis needs synth's disassembly.

**synth's own contribution is the derived link base.** The reporter supplied
program counters and explicitly refused to guess the function mapping.
`D = +0x2e4`, so `linked_addr = cascade.o .text offset + 0x2e4` — derived by
requiring all nine pcs to land on instructions whose KIND matches their stated
role (6 reads must be loads, 3 writes must be stores): 285 offsets land on
instructions and the kind filter leaves exactly ONE. Confirmed independently by
the operands — the code computes `movw r12, #0xac10`/`#0xac14`/`#0xac18` then
`ldr.w r3, [r11, r12]`, and those literals ARE the traced offsets. All nine pcs
fall inside `ekf@0.10.0#estimate`.

Eliminated: the return-ABI class (#1450), the VFP frame-slot class (byte-level
132/132), and now the lagged attitude. The defect is NOT named, so this is an
increment and not the lane.

### Three `must` lanes recorded as NOT DELIVERED, with the evidence

**The acceptance ladder (#1432)** still reads v0.63 and the blocker is unchanged:
the 243-module corpus lives at `$WORK/corpora/wasm-243` on an unmounted
volume whose host refuses key, password and keyboard-interactive auth, and
attempting passwords stays declined. Every reach statement in this release is
scoped to a 2026-09-06 tree, which the file says rather than implies.

**`(pagesize 1)` (#1441)** is deliberately not half-delivered. A half-delivery
would ship a SILENT OVER-GRANT, which is #1315's own defect class:
`crates/synth-core/src/wasm_decoder.rs:118` computes `self.initial_pages * 65536`
and ignores `page_size_log2` entirely, so a `(pagesize 1)` module accepted today
would be handed 65536× the memory it declared, with no diagnostic. Four
`memory.size` lowering sites shift or divide by a hardcoded 65536 (ARM `LSR #16`,
RV32 `li rd, bytes / 65536`, AArch64 `limit_bytes / 65536`), so honouring a
declared page size CHANGES EMITTED CODE on three backends. Scope measured at 28
shipped sites and 6 test sites; the broad 233-site figure an earlier pass
produced is recorded as a trap, dominated by false positives. The legal set is
settled at exactly `{1, 65536}`.

**The wide-file sign error (#1439)** is not root-caused, and the retry is
correctly still absent — nothing was accepted that cannot be checked. **One
mechanism is eliminated:** the VABS-instead-of-VMOV hypothesis is DEAD.
`VMOV.F32 Sd,Sm` is `0xEEB00A40` and `VABS.F32 Sd,Sm` is `0xEEB00AC0`, a
difference of bit 7 — and for a VFP 2-register op the register fields are
`D`=bit22, `Vd`=15:12, `M`=bit5, `Vm`=3:0, so **bit 7 is structurally
unreachable from any register field**. The positive control came back empty and
the reason WAS the result.

### Also

- **RQ-80-ARCHMODEL (#1136)** — the eighteenth consecutive filing of the same
  recurring N/A, PARTIAL. The ordinal is derived by ARTIFACT IDENTITY, and the
  artifact keeps BOTH its `feature-loop` tag and a spar/aadl tag, because
  v0.69's lost `feature-loop` tag made the filing that exists to keep a deferral
  VISIBLE invisible to the conformance gate.

### Falsification statement

The verdict-prose rule is falsified by any `verified-by:` whose leading ALL-CAPS
verdict contradicts its own `status:`/`disposition:` while `claim_check` stays
green — run `python3 scripts/verdict_prose_check.py` at the ref and compare its
population count against the artifacts that actually open with a verdict word.
A population of zero is a REFUSAL, not a pass. It is NOT falsified by prose that
contradicts something other than its own structured fields: the rule reads one
sentence against two fields, and the great majority of v0.79's twenty defect
items were outside that class.

## [0.79.0] - 2026-10-01

### "Reach you can trust" — and reach did not move

The theme pinned reach as a FLOOR that must rise against emitted-code cost as a
CEILING that must fall, both slack-free so neither could be bought with the other.
**v0.79 pinned NEITHER, and accepted no input it previously refused.** That is the
honest headline, stated first because the alternative is a release that reads as
progress on a number nobody measured.

What the release did instead was find out that its own headline was not
implementable as scoped, and then measure three further reach gaps precisely enough
to be fixed.

### The capability lane refuted its own scoping

(Not the headline. The headline is #1436 below: the maintainer promoted that lane
over this one on 2026-10-01, on the ground that an external silent miscompile
outranks a capability gain. An earlier draft of these notes gave the slot to
PAGESIZE, which contradicted the decision recorded in `RQ-79-JESSDIVERGE`.)

**RQ-79-PAGESIZE** was scoped — by the REPORTER, not by this lane — to honour
declared page sizes for powers of two >= 32 bytes, on the ground that ARMv7-M PMSA
requires an MPU region to be a power of two >= 32 B anyway. The hardware reasoning
is sound and the proposal forbids it. From this repo's OWN vendored suite — not a
third-party validator — `custom-page-sizes-invalid.wast` asserts `(pagesize 32)`
INVALID by name, under its own heading "Power-of-two page sizes that are not 1 or
64KiB". The legal set is exactly {1, 65536}, and 65536 is the default, so the
entire capability is `(pagesize 1)`: byte-granular sizing. That is a FINER lever
than the one asked for, and it still answers the board that motivated the ask — two
~20 KiB tenants fit in a G474's 96 KiB where two 64 KiB pages cannot.

The oracle landed and the capability did not. `pagesize_oracle_1441.py` DERIVES the
permitted set from the vendored suite rather than hardcoding it, asserts that every
spec-invalid size is refused and that the #1145 region table reports 0x10000 per
memory, and AUTO-STRENGTHENS when the capability arrives because its mode is probed
rather than switched. PMSA does not go away: an MPU region must still be a power of
two >= 32 B, so the reservation must round up while the declaration does not, and
the decision taken for that is a SECOND symbol — `__synth_mem_size_N` keeps
carrying the declared byte count, a new `__synth_mem_region_N` would carry the
MPU-legal rounded extent — rather than one number meaning both. **Neither symbol
exists in the emitted output today.** `grep -rn __synth_mem_region crates/` is
empty. Outside these notes the name appears in two places, both scaffolding rather
than output: `scripts/repro/pagesize_oracle_1441.py`, as an assertion that begins to
bite when the capability lands, and `.github/workflows/spec-suite.yml:103`, which greps
for it. An earlier draft said "only inside" the oracle — a quoted command result that
was not re-run after the sentence around it was narrowed. Recording a decision is
not shipping it, and the sentence that said this "is now resolved" was contradicted
by this paragraph's own first line.

### A soundness advisory in the verification engine

**RQ-79-ORDEAL.** Every published ordeal from 0.2.0 through 0.22.0 mis-encoded
shifts and rotations at non-power-of-two widths, and could answer `unsat` to a
satisfiable goal WITH A CERTIFICATE THAT RE-CHECKS — a verification outage shaped
exactly like a verification success, in the engine synth's translation validation
depends on. Pinned `=0.22.1`, the minimal fix.

Affectedness was MEASURED, not reasoned: 276 passed / 0 failed / 6 suites,
IDENTICAL at both pins on one tree. That is decisive rather than suggestive because
the encoding is byte-identical at power-of-two widths and synth shifts only at
32/64 — its non-power-of-two widths (11, 23, 31, 52, 63) occur solely as `extract`
results in IEEE-754 field classification, never under a shift. Dependabot's open PR
proposed `=0.22.0`, the LAST AFFECTED version; closed with that reason.

### Two reach gaps bisected, and one ABI gap that is not a reach gap

The two REACH gaps are each filed with a minimal reproducer, a must-compile control
and a must-decline control, so each boundary is a measurement rather than an
impression. The third, #1450, is classified separately and deliberately: the module
COMPILES, so nothing about it declines and a "must-decline control" would have no
meaning. It is an ABI/correctness gap. It also has no rivet artifact OF ITS OWN: no artifact names it in an
`issue:` field, so unlike the other two it carries no typed record and no committed
reproducer, and that is a gap in this release's own bookkeeping. (An earlier draft said
`grep -rn 1450 artifacts/` is empty. It is not — `RQ-79-JESSDIVERGE` mentions #1450 in
prose at `:104`. The substantive claim survives; the quoted command did not.)

- **#1447** — a float-typed `if`-result is CATEGORICALLY unreachable on all THREE
  FPU-bearing Cortex-M targets it was measured on — `cortex-m4f`, `cortex-m7` and
  `cortex-m7dp` — at zero parameters with two constant arms. (Not "every FPU-bearing
  Cortex-M": `has_single_precision_fpu` is `M4F | M7 | M7DP | M55` and `cortex-m55` was
  never tried, so the earlier universal covered a population a quarter of which was
  unmeasured.) The i32
  and i64 twins at the identical shape compile, and AArch64 compiles it. The
  diagnostic says "function too complex" about a two-constant function.
- **#1448** — TWO OR MORE float locals mutated inside a loop decline; one does not;
  the same arithmetic without a loop compiles; the f64 twin declines; the i32 twin
  compiles. That shape is what control and estimation math IS — a quaternion
  integration is four accumulators.
- **#1450** — multi-result functions return by an UNDOCUMENTED, UNEXERCISED
  convention: results land in `s2..`, the LAST one is duplicated into `s0`, and the
  caller-supplied return area is never written at any arity. The embedder ABI doc
  specifies `R0-R8, LR` and says nothing about VFP returns; no oracle runs a
  multi-result export on ARM.

**#1448 alone** declines at a WILDCARD match arm (`pop_float`,
`instruction_selector.rs:3215`, message on `:3216`) whose message asserts "the stack
top was an integer value — invalid wasm or an unlowered mixed int/float sequence".
An earlier draft said #1447 and #1448 SHARE that arm. They do not, and that draft
contradicted its own previous paragraph, which had already quoted #1447's message
correctly: #1447 declines at `instruction_selector.rs:1398` with "if/else result
reconciliation with a spilled arm result is not supported by the current register
allocator (#313) — function too complex". Two sites, two messages; attaching `:3215`
to both made a wrong attribution read as a measured one. **The claim this release first made about
that arm was itself wrong, and a cold review caught it.** The witness offered was a
two-float-locals loop with an `f32.gt` exit condition, described as containing "no
integer anywhere". It does: `f32.gt` YIELDS an i32 and `br_if` consumes one. And the witness was badly chosen: `pop_float` matches `Float`
first and then the spilled float variants, so `Some(_)` is reachable only via `Reg`,
`Spilled` or `Double`, and in a module with no f64 values `Double` cannot be on the
stack — leaving exactly the two variants for which "an integer value" is right. A
later draft then called the message "plausibly accurate" on that witness, which
concedes too much: accuracy attaches only to the message's FIRST clause. Its second
disjunct, "or an unlowered mixed int/float sequence", is falsified by the same module,
which VALIDATES under `--features all` — the real cause is a selector defect, which
that disjunction excludes.

What survives is the STATIC argument, which is narrower and sound: the `Double` arm
reaches the same message, and an f64 value on the stack is not an integer, so the
message is wrong for that variant. The empirical refutation is withdrawn. No
correction to the arm landed, and no test pins its wording.

### An external silent miscompile: ruled out, not solved

**#1436** (jess) reports a synth-lowered falcon `ekf#estimate` diverging from
wasmtime — 10 of 14 state words bit-exact, four wrong, and the four are exactly the
ones the accelerometer reaches THROUGH the quaternion rotation. THREE independent ARM
implementations now agree bit-for-bit — Renode 1.16.1, QEMU 11.1.1, and the ACTUAL
i.MX RT1176 on a Pixhawk 6X-RT, loaded over SWD after these notes were first drafted.
The reporter's conclusion is the right one: neither "it is an emulation artefact" nor
"two emulators share a bug" survives that.

The obvious hypothesis — the home-register alias class on the VFP path — is
NOT REPRODUCED, and the weaker verb is deliberate: its evidence is a sweep that is not
committed (below), so "refuted" would claim more than anyone can currently check. Every f32 join shape probed accepts and agrees with wasmtime: `select` with
a re-read, a `block` result with a re-read, a `br_if`-carried value,
`get`-`set`-`use`, a local carried through a loop, and a local live across a call.

**That sweep is NOT COMMITTED, and the refutation rests on it.** It was run in
this session and nothing in the tree reproduces it: `grep -rl 1436 scripts/repro/
crates/*/tests/` is empty, and the shipped differentials have no f32 leg at all:
`join_alias_1189_*` carries main, i64 and call fixtures, while the `promo` fixture
belongs to the separate `home_alias_class_1189_*` family. An earlier draft attributed
promo to the join family, collapsing two families into one. So nobody else can re-run the
measurement that rules the hypothesis out. Committing that oracle is a v0.80
obligation, and under rule 4 landing it would still not count as progress on #1436 —
it would make the refutation checkable, which is a different and smaller thing.

An excuse for the missing f32 leg was drafted and is WITHDRAWN, because a cold
review refuted it. The draft said the gap was a CONSEQUENCE rather than an oversight,
on the ground that `(if (result f32))` does not compile (#1447), so an f32 port of
the fixture would be entirely `EXPECTED_SKIPS` — a green oracle measuring nothing.
That is false. `scripts/gen_home_alias_class_1189.py` enumerates NINE
control-flow join shapes and exactly ONE is an `if` (`:89`); the rest are three
`select` forms, a function-level `br_if`, a `br_if` into a value-carrying block, a
`br_table` on a home index, a block fall-through result and a loop. TWO of those eight
cannot take an f32 home for a SPEC reason rather than a synth one — `sel_cond` uses the
home as `select`'s condition and `brtab` as `br_table`'s index, both i32 by definition —
so the honest figure is six or seven executing join legs, not eight. "Nine" is also the
count of JOIN shapes rather than of what the generator emits, which is three modules
carrying 117 exported FUNCTIONS (120 `(export "` lines less one `(memory (export …))` per
module). And of the two unportable shapes, `brtab` has no f32 form at all rather than a
skipped one — the home IS the `br_table` index.
The missing leg is a real gap in the oracle, and it sits exactly where the reported
defect lives.

**The cause was not found.** Under rule 4 this release made no progress on #1436:
narrowing a search space is not a fix. **What this release did add, at the cut and from
the reporter's own data rather than from any new oracle, is one mechanism and one
elimination.**

THE MECHANISM IS ARITHMETIC, not merely a mismatch. Decoding the four diverging words:
`vel-d` = `3c20ba20` = 0.0098100007 = 9.81 x 0.001, one tick of UNROTATED gravity, and
`pos-d` = `36a495a2` = 4.9050004e-06 = the matching one-tick free-fall distance, while
north and east receive nothing. That is what an identity rotation does and nothing else
does, so the reported "the quaternion integrates correctly, then the rotation sees
identity" is confirmed numerically rather than inferred.

THE RETURN-ABI CLASS IS ELIMINATED. #1450 was the live candidate — multi-result returns
land in `s2..` with the LAST duplicated into `s0` and the caller-supplied return area
never written, measured at arity 14, which matches the 14-field record. It does not
survive the reporter's 10-of-14: any marshalling defect, whether wrong register, wrong
order or unwritten buffer, corrupts most or all of a record and cannot leave ten words
bit-exact IN PLACE while four are wrong in a semantically coherent pattern. Ten exact
means the marshalling delivered faithfully whatever was computed, so those four values
were already wrong before they were stored. #1450 remains a real and open defect; it is
not this one.

WHAT IS STILL NOT NAMED is the step between a correctly integrated quaternion — the
record's quaternion words are among the ten that are exact — and a rotation behaving as
though it read the initial one. Naming the instruction needs synth's output read against
its input, and the module is not in the thread; it has been asked for.

### Machinery

- **The pin-debt figure compares two denominators.** `known_open_pins` at 84
  against `baseline: 27` is not accumulated debt: four of six waivers record pins
  CLOSED BY FIXES (~120 in total), both rises are labelled measurement expansion in
  the ledger's own words, and the baseline was set when the population was
  NARROWEST. The re-ask the artifact asked for is ALREADY performed on every push,
  because every pin is exact in both directions and its oracle runs green. The real
  gap is attention. In #1373's own words, measured 2026-09-24 on the v0.72.0
  tag and NOT derivable from this tree, "28 of 40 open issues have not been touched since
  the day they were filed". An earlier draft wrote "28 of 40 open PINNED issues", which
  inverts the issue's point — #1373 says the opposite: "28 open issues have NO pin, so the
  method above says nothing about them". The pinned population it reports separately is 85
  entries over 158 cases. Nothing committed covers the attention gap either way.
- **The release-window recognizer deadlocked every PR** and has been taught the
  lane-subject shape, the remedy its own message named. The window scan walks
  `--first-parent` from the PR MERGE COMMIT, so a PR's own commits are invisible to
  it; with no id-leading subject already on main the floor fired on every PR and no
  PR could fix it. `LANE_SUBJECT` now recognizes `v0.79 PAGESIZE lane:` in both
  loops, held to the same acknowledgment and attribution demands. It was exercised
  by hand in both new directions at the cut, and that is the honest limit of the
  claim: `grep -rn "R4-lane\|R10-lane\|lane_artifact_id" scripts/` finds the code
  only in `status_evidence_check.py` itself, and `scripts/test_status_evidence_check.py`
  has no test for either direction. So the release's ONLY substantive instrument
  change ships with no committed test and no negative control — in a repo whose
  recorded rule is that a gate is proven only by being made to go red. One detail
  worth knowing rather than discovering later: the commit that ADDED the recognizer
  is not matched by it, because `pindebt` is lower-case and the pattern requires
  `[A-Z][A-Z0-9]*`.
- **#1459 — a REQUIRED check graded the same source differently on two runners, and
  that is the only Rust change in this release.** `Clippy` passed on `main` and failed on
  all three heads of the release branch with ZERO Rust files changed between them.
  Cause: `dtolnay/rust-toolchain@stable` resolves to whatever stable each self-hosted
  runner has already cached — both logs say `stable-x86_64-unknown-linux-gnu
  **unchanged**` — and the two runners disagreed. `main`'s job ran on `rust-cpu-runner-12` at
  rustc **1.98.1** and passed; the branch's ran on `rust-cpu-runner-11` at rustc **1.99.0** and
  failed. The 1.99.0 runner was RIGHT: that release adds
  `needless_borrows_for_generic_args`, which fires three times in
  `crates/synth-synthesis/src/liveness.rs` (`:5793`, `:9614`, `:9621`), all `&closure`
  where `closure` suffices. Fixed by taking clippy's own suggestion, and VERIFIED RED-FIRST against that exact
  toolchain rather than hoped: `cargo +1.99.0 clippy -p synth-synthesis --all-targets
  -- -D warnings` gives rc=101 with exactly those three errors on the pre-fix commit
  and rc=0 on this one. Character-level,
  line-count neutral, and it does not change the accept set, so the headline above still
  holds. **`main` was latently red and passed only by landing on the older runner**, so
  any PR reds or greens on this lint by lottery. It is the same shape as this release's
  own VARVE finding — a check whose verdict is not a function of its subject — this time
  in the required-check path. No fix is proposed for the lottery itself: pinning a
  toolchain changes a REQUIRED check's behaviour, and the options are enumerated in the
  issue rather than chosen here. One cheap thing is independent of that choice: the
  resolved `rustc` version appears ONLY in the job log today, so nothing can answer
  "which compiler graded this PR?" without downloading logs.
- **#1451** — a self-hosted runner failing every job with `steps=0`, which reddened
  a REQUIRED context on a clean PR. Filed with the discriminator, because
  `gh pr checks` shows only `fail` and cannot separate a wedged runner from a real
  content failure.

- **#1454 — a vacuous close set collapses every per-issue verdict into one generic
  line, in the one path that discards its exit code.** Found at the cut, deriving
  v0.79's close set, and the first version of this finding was itself wrong in the
  way this release is named for. It said the guards were "off" and fired "NOTHING".
  A review of the machinery corrected that: the vacuous state is LOUD-RED — `check()`
  returns a `VACUOUS` failure and `main()` exits 1 either way. The original wording
  was true per-guard and false about the gate's verdict.
  What is really lost is the INSTRUCTION. `issue_closure_check` returns on the empty
  set BEFORE the loop that compares the window's closures against what earlier
  releases declared, so every per-issue verdict collapses into one remark about
  artifact hygiene. Measured in that state, closing #1318 — an external reporter's
  blocker, held open by `RQ-77-FALCON2` — produces no `reopen it`; on the live tree
  it produces exactly that, by name. R12 independently forbids `issue-scope:
  outlives` on a non-claiming artifact, with a sound reason: an undelivered
  artifact's issue stays open anyway. So a release of refutations and partials is
  forced into that state. And `tag_release.sh:94-95` runs the gate behind `|| echo`, so
  there the red stops nothing. An earlier draft added "and no CI job runs it on the real
  artifact tree at all", which is FALSE: the `Issue-closure gate tests (#1250)` step of job `claim-check` in `.github/workflows/ci.yml` runs
  `scripts/test_issue_closure_check.py`, and that suite calls `check()` against the LIVE
  `artifacts/release-v0.70/` — its own comment at `:378` says it is "not frozen". The
  defensible statement is narrower: no CI job runs the gate FOR THE RELEASE BEING CUT,
  against that release's own close set; the only invocation that does is the advisory one
  in `tag_release.sh`. Both checkers are correct alone; the composition is the defect.
- **RQ-79-ORDEAL said `partial` while its own evidence said LANDED.** Its
  `verified-by` opens "LANDED", its done-when is met in full, and #1431's ask —
  upgrade to 0.22.1, re-run cached verdicts — is discharged, with `ordeal-lrat`
  also at 0.22.1 in the lock. The `disposition: partial` was wrong, and it was
  load-bearing: it kept the artifact non-claiming, which is what made the close
  set vacuous. Corrected to `implemented`, so #1431 is the one issue this release
  authorises closing, and the cross-release guards are live again.

<!-- DERIVED by scripts/release_notes_from_rivet.py from `rivet diff` -->
<!-- base v0.78.0 · rivet 0.37.0 · do not hand-edit the lists -->

### Artifacts (11 added, 0 removed, 0 modified, 659 unchanged)

- **RQ-79-ARCHMODEL** — Recurring N/A, seventeenth filing: feature-loop steps 1-2 (spar AADL -> WIT) skipped again, blocker still open
- **RQ-79-FEATURESET2** — The flag-off capability count is DERIVED but not PINNED — so it can grow back silently
- **RQ-79-FLOATREACH** — Two minimal float reach gaps, bisected — and one wildcard match arm that misdescribes the f64 value it also covers
- **RQ-79-JESSDIVERGE** — An externally reported SILENT MISCOMPILE: the quaternion integrates correctly, then the rotation sees identity
- **RQ-79-LADDER** — Re-measure the acceptance ladder — reach has now had no live number for fifteen releases
- **RQ-79-ORDEAL** — A soundness advisory in the verification ENGINE — bump it, and measure that no verdict moved
- **RQ-79-PAGESIZE** — No backend reads the declared page size — and the >=32 B scoping asked for is SPEC-INVALID, so the whole capability is (pagesize 1)
- **RQ-79-PINDEBT7** — The pin-debt figure compares two different denominators, and the re-ask it asks for is already performed on every push
- **RQ-79-RITUAL2** — tag_release.sh's two known weaknesses are guarded BY HAND every release — commit the guards
- **RQ-79-VARVE** — varve install refuses the pinned layer on 2 of 5 REPORTED runs — the reporter also locates it in the rollback CHECK, and BOTH halves are unconfirmed: this lane's own fleet data shows nothing flickering
- **RQ-79-WIDEFILE2** — Root-cause the wide-file sign error, give #1267 the execution oracle it never had, and only THEN extend the ladder

### Trace-graph delta

- errors: **+0 / -0**
- warnings: **+33 / -0**

> 33 new warning(s), 0 new errors. Listed so the release says whether it improved the trace graph or degraded it — v0.69 shipped 22 unseen (#1337).

## [0.78.0] - 2026-09-30

### What does it compile, and what does that code cost?

Five releases asked epistemic questions about the machinery — *is it still broken*
(v0.73), *can the gate tell* (v0.74), *why is it tested one call short of where it
runs* (v0.75), *is the input real* (v0.76), *is the subject right* (v0.77). That arc
paid for itself and is not finished. This release asks something else: **two numbers
about the product rather than about the tools.** Reach is a floor that must rise;
emitted-code cost is a ceiling that must fall. They are one lever measured twice, so
pinning them slack-free together is what makes the trade impossible to take
silently.

**Neither is pinned this release, and that is a finding rather than an omission.**
The reach floor cannot be pinned because the 243-module corpus the acceptance ladder
is measured over lives on an unmounted external volume, so the live figures are
still v0.63's. And pinning the cost ceiling ALONE is exactly the alternating this
theme forbids: it would let a release buy cost wins with reach losses and stay
green. So neither half moved, both artifacts say which and why, and the release
reports it here instead of shipping the reachable half.

### The delivered binary is not the full feature set

**FEATURESET (#1437).** The maintainer asked whether the binary we deliver is our
full feature set, or whether capability hides behind flags. Answering it meant
reading 128 source files, and three hand censuses in one sitting gave three
different answers: 15, then 9, then 5. `scripts/shipped_feature_census.py` now
derives it, with its `--self-test` (39 assertions) wired into the required **Claim
Check** job.

Measured at the cut, on two axes because the word "features" names two mechanisms:

- **Runtime flags.** 38 distinct `SYNTH_*` flags in shipped code, read at 61
  sites. **Four** are capabilities
  the binary does not execute with no environment set — `SYNTH_GRAPH_ALLOC`,
  `SYNTH_FACT_SPEC`, `SYNTH_SPILL_ON_EXHAUST`, `SYNTH_RV_ADDR_FOLD` — plus 2
  modifiers of those, 1 measure-only, 15 opt-outs that ship on, 2 solver budgets,
  14 instrumentation. Zero undetermined.
- **Cargo features.** Two different binaries are delivered and they are not the same
  set: `release.yml` builds `-p synth-cli --features verify`, while `cargo install
  synth-cli` takes `default = ["riscv"]` only — so **`synth verify` is not compiled
  into the crates.io binary.** It loud-declines, which is correct behaviour, but
  that the two published artifacts answer differently was recorded nowhere.
  `awsm` and `wasker` are in neither.

**Why the hand counts disagreed, and it is one mechanism: the polarity of the
boolean is not the polarity of the feature.** Two live sites in `arm_backend.rs`
settle it, because their booleans are *opposite* when unset and both capabilities
ship **on** — `let promote = var("SYNTH_NO_LOCAL_PROMOTE").is_err()` (true) and
`let islands_disabled = var_os("SYNTH_NO_LITPOOL_ISLANDS").is_some()` (false). What
closes the gap is the *binding name*, so the rule is one line with no special
cases: `ON ⟺ (boolean when unset) XOR (binding name is negative)`. A first draft
special-cased the `SYNTH_NO_` prefix and **its own self-test rejected it** — the
prefix rule gets every `is_err` site backwards, and it was a hand-written mirror of
a naming convention rather than a reading of the code.

**The count was five until this release's own number was checked against source, and
that error ran the opposite way from every other one here: it OVER-reported.**
`SYNTH_SHADOW_ALLOC` is measure-only — its own source calls it "the measure-only
bridge … side-effect-free either way" and groups it with the diagnostics — and it
was filed as a capability because it is *named* like one, with no DEBUG/STATS/DUMP
suffix for the name rule to catch. A derived discriminator was tried and rejected
with its measurement: scoring each guarded block by prints-versus-mutations finds it
but also flags `SYNTH_GRAPH_ALLOC`, whose read sits in a tiny `fn enabled()` whose
block is the boolean rather than the effect — two false positives in three hits, and
a gate that noisy gets routed around. So the census **prints its own limit** on
every run: it derives polarity mechanically, and decides whether a flag changes
emitted bytes **by name for 17 of 38 flags**.

### The reach fix that would have shipped a silent miscompile

**WIDEFILE (#1439).** The recovery ladder's last rung (`vfp-wide-file`) is the only
one with **no pool-grow retry**, and the two halves each fix exactly what the other
hits: the grown pool dies on VFP register-file exhaustion, which the wide S16–S31
file relieves, and the wide file dies on slot-pool exhaustion, which a grown pool
relieves. The combination had never been tried. This is the "twin does not inherit
the fix" shape already recorded here from v0.71 — stage 3 was added after stages 1
and 2 already had their retries.

**Adding the retry extends reach**, measured on a synthetic family whose locals are
consumed by a right-leaning nest so all stay live at once: the last compiling case
moved from **60 to 66** locals — six of them. On the shipped tree 59 compiles at
2040 bytes and 60 declines; with the retry applied in a probe, 60–65 compile
(1956 … 2136 bytes) and 66 declines on the genuine `[sp,#imm]` 1020-byte VSTR/VLDR
ceiling, loudly. **An earlier draft said 72, which was never measured** — round 2
derived 66 and also showed the grow formula is not the variable (identical at the
stage-2 size, at the 120-slot cap, and with the cap lifted to 400). The cost half moved the right way too
— 1956 bytes at 60 locals against 2040 at 59, because 32 allocatable S-registers
instead of 16 means fewer values need a frame slot at all.

**And the newly-accepted code is wrong.** Through the #1069 execution differential
(unicorn vs wasmtime, bit-exact), every negative input disagreed and every
non-negative one agreed, with `got ^ want == 0x8000_0000` on **every** failing row —
precisely the sign bit. All 60 factors share the param's sign, so 60 of them
multiply to a positive result; an odd number of sign contributions means one factor
is not the value it should be. The defect is in the **wide-file path, not pool
growth**, derived: `live24` in the same differential exercises
`vfp-frame-locals+pool-grow` and is bit-exact.

It survived because **#1267 is the only rung with no execution oracle.** It has
encoding tests — the VPUSH/VPOP pair, its position relative to the frame `sub sp`,
the #1273 stack-param refusal — and nothing in `scripts/repro/` covers it.

**Latent, not active, and the distinction is load-bearing:** the rung currently
rescues nothing, so no shipped binary miscompiles through this path today. What made
it urgent is that the obvious reach fix would have made it live, converting two loud
declines in a real customer module into possibly-wrong code — "accept more and check
less" by name. **So the rung is not in the tree.** What is committed is a test
pinning the honest state, whose last assertion is a tripwire that fails the moment
someone adds the rung, forcing them to add execution coverage in the same change.
Proven potent by applying the rung and watching it go red.

### Two `must` artifacts had predicates that could not be evaluated

**LADDER (#1432)** required re-measuring the ladder, and **BLOCKERCLASS (#242)**
required re-deriving the ARM NEVER set "from LADDER's fresh ladder". Both are
blocked on the same unmounted corpus, so BLOCKERCLASS's `done-when` could never be
checked and would have read as merely undone. Both are rescoped to what is
derivable, with the blocked half named.

**LADDER's delivered half is a provenance defect** that is why the block took so
long to diagnose. The ladder header cited its manifest as
`corpora/wasm-243/MANIFEST.sha256` — a bare relative path that reads as
repo-relative. It is not: `corpora/` is absent from this repo, tracked by zero
files, and not even gitignored, and `partial_census_1017.py` took the corpus as a
positional argument helped only as ".wasm files or directories". **The path the
ladder cited was defined nowhere in the tree**, and this release was one command
from publishing that the corpus was unobtainable. It is not lost, it is unmounted.
Both the ladder header and the script's own `--help` now say so, with the last known
location.

**BLOCKERCLASS's delivered half is a naming and a refutation.** The top ARM NEVER
class is register exhaustion, **70 of 141 modules**, labelled with its provenance
(the RQ-64-HISTOGRAM re-attribution, v0.64 — *not* a v0.78 measurement). Then the
inference writes itself: two of the four flag-off capabilities are
register-allocation capabilities, so "the fix for half the NEVER set is built and
not shipped" is one sentence away. **It is refuted.** The two "register exhaustions"
are different sites — `free_callee_saved` at `instruction_selector.rs:9238` on the
selector path, versus `SYNTH_SPILL_ON_EXHAUST` — read at `optimizer_bridge.rs:784`
and consulted at `:3719` — gating
the optimized path's #496 allocator. Two files, two code paths, one shared name.
v0.63's lesson bounds it independently: RQ-63-ARMI64OFF cleared a 46-module primary
blocker and gained **zero** modules, so the honest ceiling on clearing the 70 is
unknown, not 70.

### The cost model exists, derives from the real encoder, and does not ship

**COSTMODEL (#1433).** The premise survives its own refuting command — CLAUDE.md
still prices "a 2-byte register copy and a 4-byte frame reload identically" — but
locating the metric showed the lane was about to build a cost model that already
exists and is not shipped. Three cost notions on the ARM path:

1. **The shipped spill decision prices no bytes at all.** It is Belady next-use
   distance (`optimizer_bridge.rs:7522`, `:7611`). Belady is not wrong; it is
   optimal for reload *count* under a known future, and it optimizes a different
   objective than emitted size — so on the byte axis every candidate is priced
   identically, which is stronger than the recorded wording.
2. **A byte-size function exists** (`estimate_arm_byte_size`, `:371`) but serves
   branch displacement, and its own doc comment calls it "a *hand-maintained
   mirror* of the encoder" — the #498 structural cause.
3. **The real-encoder cost model exists and does not ship**: `graph_alloc.rs:583`
   prices each web as `enc(op) * weight` — the real encoder's own byte length —
   normalized `W / (span * degree)`. Behind `SYNTH_GRAPH_ALLOC`, default off.

So the finding is the North Star's own rule one layer down: of three cost notions,
the one that *derives from the shipped encoder* is the one that is not shipped.

### A second live instance of the digit-class floor

**FLOORREGEX2 (#1435).** `1[0-9]{2,}` accepts 100–199 and 1000–1999 and **rejects
200–999**, so a required context went red when the population grew past 199.
Replaced by `scripts/ci_citation_floor.py`, arithmetic rather than a character
class, with 15 self-test assertions including a negative control that pins the OLD
regex rejecting the live line.

### The script every merge goes through had no test

**RITUAL (#1440).** `scripts/merge_ritual.sh` runs four checks and performs the
merge inside its own `&&` chain. It had no test, no CI reference and no shellcheck
anywhere in the tree, and its CHECK3b wait loop was `while :; do … sleep 60; done`
with **no bound at all** — so its failure mode was a *hang* rather than a signal.
Three releases have already had to repair it.

The loop is now bounded (`MAX_WAIT_MIN`, default 180, overridable because runner
capacity is a fleet property and not a property of this script). On exhaustion it
prints `TIMEOUT` and exits **2 — a refusal**, never a fall-through to a verdict,
because timing out tells you nothing about whether the PR is mergeable.

`scripts/test_merge_ritual.py` is the first test for it — 11 assertions in the
required `claim-check` job — and it does two different things without conflating
them. **Execution:** the timeout is tested by *extracting the shipped loop text*
and running it against a stub `gh`, so the lines under test are the lines that
ship; with nothing pending the same loop exits normally, and that positive control
is load-bearing because otherwise "it exits 2" would be equally consistent with a
loop that can never succeed. **Structure:** the rest are static and each is proven
non-vacuous by a mutation — the merge sits inside an `&&` chain, `merge_gate`'s
exit code is read from the process and not through a pipe, the wait floor is
derived from branch protection.

**The test found two defects in itself**, both this release's own class: the
merge-chain assertion matched a *comment* containing `gh pr merge` and reported the
shipped merge as unchained, and two mutations used `replace(…, 1)` so the mutant
was rejected by nothing. Both surfaced only because each assertion is required to
reject its mutant.

### Carried, and each measured rather than waved off

- **PINDEBT6 (#1373).** `known_open_pins` is **84** and
  `known_open_pinned_cases` **157**; the delta across v0.78 is **zero**, derived by
  reading `git show v0.77.0:claims.yaml` rather than quoting prose. The tool's own
  columns say it last moved at v0.74.0 and is now held for five releases. The ground
  is short and derived: `git diff --name-only v0.77.0..HEAD -- '*.rs'` returns
  exactly one file and it is under `tests/`, so no emitted byte can move. Two
  candidates were rejected, and unlike previous PINDEBT lanes one was *attempted* —
  WIDEFILE built a reach increment, measured a real gain, and reverted it because
  the execution oracle refused it.
- **VARVE (#1422).** A recorded **non-action**, on the maintainer's decision after
  CI infrastructure supplied fleet data. `varve.toml` is untouched
  (`git log v0.77.0..HEAD -- varve.toml` is empty), `VARVE_ROOT` is set on no job.
  Across the 12-runner fleet there are four different answers for the `2026.09`
  line, and `hwm=4` fails 100% while `hwm=3` passes 100% across 29 runs — nothing
  flickers. **The inversion:** if the true high-water is 4 the reds are the only
  informative runs; if it is 3 they are false positives. Either way the check is not
  authoritative anywhere, and a per-job `VARVE_ROOT` would make every run first
  contact — silencing the alarm by blinding the detector. The open question is
  upstream, not synth's.
- **ARCHMODEL (#1136).** spar#445 re-verified: OPEN, `updatedAt` equals `createdAt`
  at 2026-09-03T10:57:37Z with zero comments — untouched for 27 days. Steps 1–2 are
  N/A for the **sixteenth** consecutive release, derived **by artifact identity**
  rather than by today's tag vocabulary (v0.77's tag-keyed census undercounted a
  15-release run as 14) and confirmed with the gate's own
  `find_filed_steps12_decision` across every release directory.

### Trace-graph delta — reported, and this time verified rather than repeated

**errors +0 / −0; warnings +30 / −0.**

Previous releases called this "structural, not a regression". That was checked here
rather than copied: the 30 new warnings are **10 artifacts × exactly 3 classes** —
`RQ-*` ids are not commit-trailer shaped, `req-type: process` sits outside the
loaded schema, and each system requirement wants an incoming `verifies` link — the
same three classes at the same per-artifact rate as v0.77's +24 over 8 artifacts
(9 each at 9 artifacts, then 10 each at 10 — re-derived after this release's last
artifact landed, because a figure taken from files the release edits is true only
at a named commit),
produced by the same rivet 0.37.0. A peer session was working on rivet
schema-validation warnings; it has not landed, and `req-type: process` is still
outside the loaded schema.

<!-- DERIVED by scripts/release_notes_from_rivet.py from `rivet diff` -->
<!-- base v0.77.0 · rivet 0.37.0 · do not hand-edit the lists -->

### Artifacts (10 added, 0 removed, 0 modified, 649 unchanged)

- **RQ-78-ARCHMODEL** — Recurring N/A: feature-loop steps 1-2 (spar AADL -> WIT) deferred again on spar#445 — filed, not waived
- **RQ-78-BLOCKERCLASS** — Census the ARM NEVER set by PRIMARY blocker and name the top class — scope the reach fix, do not start it blind
- **RQ-78-COSTMODEL** — Reproduce the cost-metric mispricing as an executable differential — a 2-byte copy and a 4-byte reload are priced identically
- **RQ-78-FEATURESET** — The delivered binary is not the full feature set — derive which capabilities ship off, on BOTH axes
- **RQ-78-FLOORREGEX2** — A SECOND live instance of the digit-class floor — it rejected 200-999 and failed a REQUIRED context because the population grew
- **RQ-78-LADDER** — Re-measure the acceptance ladder — reach has had no live number for fourteen releases
- **RQ-78-PINDEBT6** — Pin debt, sixth consecutive measurement — and this time the count itself is known to include five non-debt entries
- **RQ-78-RITUAL** — The script every merge goes through had no test and an unbounded wait loop that failed by hanging
- **RQ-78-VARVE** — The varve high-water refusal is a RECORDED NON-ACTION — the check is not authoritative anywhere, and the open question is upstream
- **RQ-78-WIDEFILE** — The reach fix that would have shipped a silent miscompile — the ladder's last rung has no pool-grow retry and no execution oracle

### Trace-graph delta

- errors: **+0 / -0**
- warnings: **+30 / -0**

> 30 new warning(s), 0 new errors. Listed so the release says whether it improved the trace graph or degraded it — v0.69 shipped 22 unseen (#1337).

## [0.77.0] - 2026-09-30

### What is this green ABOUT?

v0.73 asked *is it still broken?* v0.74 asked *can the gate tell?* and answered by
mutation. v0.75 asked why the answer kept being "no, in the same way". v0.76 asked
**is the input real?** — because every recording v0.75 built was hand-written by
the same author as the gate.

v0.77 asks the question v0.76 kept running into by accident. Not whether the input
is real, but whether the **subject is right**. A check can consume real input,
execute real code and return a real pass — **about something other than the thing
you meant**. The pass is not a lie about its own subject; it is a true statement
about the wrong one.

**This is a blind spot in the two techniques this project relies on most.**
Mutation testing cannot find it: the mutation is applied to the subject the author
*intended*, which the check never reads. Red-first cannot find it either — the
check does go red when you break what it actually looks at. v0.76 hit it five
times in its own release machinery, each found by accident rather than by a gate.
Filed as #1418.

**The scope rule, stated because it is the reflex:** this is not "add more
assertions". An additional assertion about the wrong subject is another true
statement about the wrong thing, and it reads as hardening. It was refused in
review by name. Nor is it "audit every check in the repo". **The acceptance case
is a subject mismatch being REFUSED**, never a subject being printed — a check
that prints its subject and carries on has moved the problem into prose.

### The merge ritual now refuses, instead of judging the wrong PR

**SUBJECT (#1418).** `merge_gate.py` gained a distinction it did not have: the
difference between *judging and saying no* and *being unable to judge*. A new
`GateRefusal` exits **2** with `GATEREFUSED`, which the ritual cannot mistake for
the `GATEOK` literal it greps for. Two subjects are now refused rather than
counted:

- **A rollup holding zero non-advisory checks.** That is not a green PR, it is a
  PR whose checks have not registered, and every count below it would be about
  the empty set.
- **A head that is not the one the gate was asked about.** `merge_ritual.sh`
  derives the subject itself (`git rev-parse origin/<headref>`) and passes it as
  `--expect-head`, so a complete green set belonging to a *previous* head — the
  precise shape that fooled v0.76's waiter after a force-push — refuses.

The ritual also derives its **population floor** from the branch protection API
rather than a hardcoded number, and refuses if that returns zero.

### A refusal's reason now reaches the log

**STDERR (#1419).** `oracle_run.py` drives **206 oracles** in CI and had no tests
at all. An oracle refusing via `sys.exit("REFUSE: …")` had its reason **discarded**
— the log showed only `VACUOUS … measured 0`.

**The issue named the wrong mechanism, and fixing what it said would have changed
nothing.** It reported that the driver "discards stderr". The driver runs oracles
**in-process** via `runpy`, and there is no stderr redirection anywhere in the
file. (It *does* import `subprocess`, to monkeypatch `Popen.__init__` and count
compilations — so the precise statement is that no oracle is run in a subprocess
and no stream is redirected, not that the module never mentions one.) What actually happens is that `sys.exit(str)` puts the
string in `SystemExit.code` and the handler coerced a non-int to `1` without
printing it. CPython prints a non-int exit code itself — but the driver catches
`SystemExit` first, so it never gets the chance. The exit code always propagated,
so this was never a false pass; what CI lost was *why*.

**188 of the 206** oracles refuse via `sys.exit(<non-int>)`, derived by walking
the paths that appear after `oracle_run.py` in `ci.yml`. A plain grep for
`sys.exit(` over `scripts/**/*.py` gives **244 files and 660 sites** — a true
count of the **wrong population**, which is this release's theme in one line.

**And the first published version of this very figure was an instance of it**,
caught by round 1 of the cold review. It said "170 of 188", derived by reading
only the paths on the *same line* as each `oracle_run.py` invocation. Eighteen
invocations continue onto a `\`-continuation line, so the driver's real
population is **206**, of which **188** refuse — and the collision is what made it
hard to see, because the true refusing count equals the previously claimed
denominator. The eighteen in the blind spot were not incidental: they include
**five of the six pin tables** RQ-77-PINDEBT5 audits and `falcon_opt_1318_dif‑
ferential.py`, the external reporter's own oracle. Corrected in all six places
that carried it.

### Two premises were already dead when the release was planned

Both were `must` priority, and both dissolved on contact with a refuting command.
The pattern is about the **board**, not the code: a fix that ships without closing
its issue leaves a scoping trap for whoever plans next.

- **FLOORREGEX (#1243)** — recorded `disposition: refuted`. The defect it
  describes was fixed in **v0.66.0** (`1bfade3d`), eleven releases before it was
  scoped.
- **PROSEBLIND (#1319)** — the refutation had already shipped in **v0.69**. So
  this lane delivered what v0.69 lacked instead: a **positive control**. The
  census now pins a known-contradictory commit and artifact, and **refuses** if
  its control text cannot be read — a census that silently loses its control
  reports "no contradictions found" and "I checked nothing" with the same output.

### The population where no single number existed

**CENSUS (#1403).** v0.76 asserted "353 module-level literal tables across 173
files" from a predicate described only in prose. A cold reviewer implemented that
stated predicate at the same commit and got **362 across 190**; looser readings
gave 493 and 649. The figures were marked UNVERIFIED.

The defect is not the arithmetic. It is that **a hand-asserted count of
hand-written tables is itself a hand-written table**, and the prose never pinned
the predicate. So this lane does not report one number. It reports **five named
readings** — 41 / 200 / 200 / 320 / 414 tables — and **the spread is the finding**,
a factor of 10. Anyone citing a figure must name which reading. A single number
here would have recreated #1403's own defect one level up.

### The external reporter: the residual did NOT move, and this says so

**FALCON2 (#1318, cpetig — external reporter).** Conduct rule 4 binds by name: for
an externally reported defect still open, a release whose only work on it was
**hardening the oracle around it** does not count as progress. A fifth hardening
is not delivery.

**Measured, not assumed.** Re-downloaded the reporter's `errors.zip` and confirmed
`opt.wasm` at sha256 `7065f112…`. With the literal command line from his report,
on the shipping tree: **1 of 17 exported functions still skipped** —
`controller@0.10.0#step`. v0.76's delivery holds; six of his seven declines moved
and stayed moved.

**Not attempted, with the reason.** The recovery ladder is fully spent:
`vfp-spill + vfp-frame-locals+pool-grow(218)` reaches `GI-FPU-002` *"VFP register
file exhausted"*, and `vfp-frame-locals + vfp-wide-file` reaches the pool
exhaustion. Not a missing rung — the rungs are insufficient for this function's
float-local pressure, making it register-allocator work in the area this project
guards against miscompiles. **Filed as #1426** with the measurement rather than
half-done.

**What did land: the diagnostic stops sending him to the wrong defect.** Citing a
*closed* issue is this repo's documented convention and is **not** the defect —
93% of citation sites point at closed issues. The defect is that #1069 is
**titled** about the `GI-FPU-002` class v0.76 *fixed*, and its thread never
mentions the pool: grepping body plus every comment for `spill.slot pool|pool
exhaust|slot pool` returns **zero**. A reporter following it is sent to a thread
saying the gap is elsewhere. It now cites #1426. The control-flow substring is
untouched — `arm_backend.rs` matches that message as a **string** to rerun the VFP
frame stage with a grown pool, so the text is control flow, not prose.

**#1318 stays open** (`issue-scope: outlives`): his ask is a module that compiles,
and one function still declines. The tag does not close it.

### Two artifacts report non-delivery, deliberately

**PINDEBT5 (#1373).** The pin debt has not moved since v0.74.0, and v0.77 changes
no emitted byte, so no pinned wrong answer could move; the candidate that could
have closed one is #1426, rejected with its ground recorded. But the lane added
the question no previous PINDEBT had asked: **would a pin going stale even be
noticed?** `stale_pin_check.py` checks a *different subject* — that the pin's
ISSUE is open. Audited: **all six non-empty tables are exact in both directions**
and go red when a pinned defect is fixed. So the count is live debt, now measured
rather than hoped. Two qualifications filed as **#1428**: five entries pin
*correct* behaviour (regression guards wearing debt's clothing), and the parity
VANISHED check is gated on a corpus glob, so a pin whose fixture leaves the corpus
is neither confirmed nor refuted.

**ARCHMODEL (#1136).** spar#445 is OPEN and **untouched** — `updatedAt` equals
`createdAt`, zero comments — so the **fifteenth** consecutive N/A.

### The theme kept firing, inside this release's own work

Recorded because a theme that only finds instances in the *previous* release is a
theme nobody is using:

- A re-measurement of the reporter's module returned rc=1 with **zero skip lines**
  because the module file had been purged. "No skip lines" is indistinguishable
  from "nothing skips any more" — reported carelessly it would have told an
  external reporter his blocker was fixed, on a measurement whose subject was a
  missing file.
- A classifier splitting the selector ratchet's delta cut the region at the
  **first** `#[cfg(test)]` — line 308 of a 19,905-line file, one of five — and
  measured one file where the population is a family of three. It reported "0
  added, 0 removed": true, about a 307-line prefix, and it would have justified a
  waiver with fabricated composition.
- A tag-keyed census of the ARCHMODEL run returned **14** filings where the answer
  is **15**, because v0.65's filing predates the five-tag vocabulary the census
  keyed on. The undercount would have been reported from a green derivation, by
  the artifact whose entire purpose is keeping a deferral visible.
- A walk counting benign pins matched only `ast.Assign` and located just **one**
  of the ten declared tables — nine are `AnnAssign` — and that one is empty, so it
  reported "0" having inspected no entries. Zero benign pins and zero tables
  inspected are the same output with opposite meanings.

Each was caught the same way: by refusing to accept a figure until it was tied to
something independently derived — the gate's own numbers, the checker's own region
function, an expected shape. **A derived population of zero is a refusal, not a
pass.**

### Artifacts, derived from rivet rather than remembered

<!-- DERIVED by scripts/release_notes_from_rivet.py from `rivet diff` -->
<!-- base v0.76.0 · rivet 0.37.0 · do not hand-edit the lists -->

**8 added, 0 removed, 0 modified, 641 unchanged** — the list below is the tool's own output, pasted unedited.

- **RQ-77-ARCHMODEL** — Recurring N/A: feature-loop steps 1-2 (spar AADL -> WIT) deferred again on spar#445 — filed, not waived
- **RQ-77-CENSUS** — The literal-table census is prose, not a script — v0.76 marked it UNVERIFIED and an independent reconstruction disagreed
- **RQ-77-FALCON2** — The falcon residual is a DIFFERENT defect from the one v0.76 moved, and its diagnostic cites an issue titled about the opposite thing
- **RQ-77-FLOORREGEX** — `[4-9][0-9]*` means 'first digit 4-9', not 'at least 4' — a CI floor whose subject is a digit rather than a magnitude
- **RQ-77-PINDEBT5** — Pin debt, fifth consecutive measurement — no pin closed, and an audit of whether a CLOSED pin would even be noticed
- **RQ-77-PROSEBLIND** — status_evidence R11 reads the structured fields, so a false status claim in an artifact's own PROSE is invisible to it
- **RQ-77-STDERR** — A refusal's REASON never reached the log — and #1419's stated mechanism (discarded stderr) was not the cause
- **RQ-77-SUBJECT** — A green can be TRUE ABOUT THE WRONG SUBJECT — the release machinery's five instances, and a refusal that makes the class loud

This list is derived because it was once remembered and got it wrong: v0.66 filed
two of its own artifacts under `[Unreleased]` (#1337). It is also pasted **unedited**
— round 2 of the cold review found the first version reordered and paraphrased every
title while carrying the tool's own "do not hand-edit the lists" comment, which made
the provenance claim false even though all eight ids were present and the counts
byte-matched.

### Trace-graph delta — reported, not silently shipped

**errors +0 / −0; warnings +24 / −0.**

A release that cannot say whether it improved or degraded the trace graph is not
reporting on itself — v0.69 shipped 22 unseen warnings and v0.70's own planning PR
added 21 more. So: the 24 are **three per artifact across the eight**, in exactly
three classes, and all three are pre-existing convention mismatches rather than new
defects:

1. `RQ-77-*` ids are not commit-trailer shaped (rivet wants an all-digit suffix).
2. `req-type: process` is outside the loaded schema's allowed set — **107**
   occurrences across **100** artifact files, and `rivet validate` reports exactly
   107 warnings of that class, so the two agree. (Round 2 of the cold review
   corrected this from 97, a figure no predicate I could construct reproduces;
   `v0.76.0` carries 99.)
3. Each system requirement wants an incoming `verifies` link from a verification
   artifact.

**Measured as structural, not as a regression:** v0.76's eight artifacts carry
exactly the same 24. Every release in this programme adds this constant, and the
honest statement is that v0.77 neither improved nor worsened the graph while adding
its share of a known, unaddressed debt. Naming the three classes is the first step
to retiring them; none is fixed here, and pretending the delta is zero would be the
misreport this section exists to prevent.

### Numbers

Every figure here is re-derived on the shipping tree at the cut. Mutation tallies
are reported per lane and never summed — they count different things against
different denominators.

## [0.76.0] - 2026-09-29

### The input no live call ever produced

v0.73 asked *is it still broken?* v0.74 asked *can the gate tell?* and answered by
mutation. v0.75 asked why the answer kept being "no in the same way" — gates were
tested one call short of where they run — and fixed it by **driving real entry
points against recorded input**.

v0.76 asks the question those deliverables force. **Every recording v0.75 built
was hand-written by the same author as the gate.** So the driver asserts the
author's *model* of the input, not the input; when the model is wrong the gate
and its test agree, the suite is green, and the failure is invisible **by
construction** — the one property a gate must not have.

This was not a prediction. The release that shipped those drivers wrote it down,
in `test_merge_gate_callsite.py`, and named a captured recording as the v0.76
candidate. Three more instances were then found independently, in different
files, by different lanes.

**The scope rule, stated because it is the reflex:** this is not "write richer
recordings". A hand-written recording with more fields is still authored; it
moves the fiction one field further out and reads as progress. That is this
theme's version of v0.75's "extract another function", and it was refused in
review by name.

### The external reporter came first, and his build moved

**FALCON (#1318, cpetig — external reporter).** Four releases had sent him
detailed status about gates, oracles and replay stubs while his module still did
not compile. Measured on his own `opt.wasm` (sha256 `7065f112…`, from the `errors.zip` on the
issue) with the literal command line from his report — `--target cortex-m7
--relocatable --all-exports --embedder-data-init --embedder-global-init` — across
the two adjacent commits whose only `crates/` delta is this fix:
**7 of 17 functions skipped before, 1 of 17 after.** `fused.wasm` is rc=0 at 21 of
21 exports on both, so nothing that compiled stopped compiling.

The cause was an absence, not a bug. `edge_value_move` lands a branch's carried
value in a **core** register, so a carried f32 fell through to the *integer*
peek and refused with *"invalid wasm or an unlowered float op reached the
integer path"*. The module is valid and the ops were lowered — only the
carried-value path was missing, so the diagnostic **blamed the reporter for a
gap in this function**. Three lines above it, the i64 sibling had been declining
honestly since #509.

There is no standalone S-to-S move in `ArmOp`, so rather than add an instruction
to both encoders, the estimator, WCET pricing and the parity tables, the branch
edges and the fall-through **rendezvous in a frame slot**. The path only runs
where the compile previously refused, so no existing output moves a byte.

Executed, not merely compiled: 60 emulations under unicorn, bit-exact against
wasmtime, with **-0.0 in the argument set** because the cheap no-new-instruction
copy is an arithmetic identity and `-0.0 + 0.0` is `+0.0`, which `==` cannot
see. Two mutations — reloading before the join label, and a slot mismatch —
each turn it red.

**An apology was posted** on #1318 for correspondence that was harsh, and four
conduct rules now bind this loop. The skill-level cause is filed upstream: the
methodology models an issue comment as an audit trail and never as a message to
a person.

### Four recordings stopped being fiction

- **GHSHAPE (#1403)** — a real `statusCheckRollup` entry carries **8** keys; the
  fixture carried **2**. The fixture now inherits a **real captured entry**, so
  refreshing the capture propagates new fields without anyone typing them.
  Capture age is printed and deliberately **not** gated: a check that reds on a
  calendar fires for something unrelated to correctness.
- **RECORDSHAPE (#1062)** — the job factory could only build a 3-key job with a
  2-key step. The guard now **derives the live key population from `ci.yml`** and
  reds when the real file carries a key no recorded shape can produce.
- **CAPTURE (#1255)** — the anchor table is read from the golden instead of
  copied. **The issue's own proposed remedy was vacuous**, and this is measured:
  the golden holds 15 sha256 values across 10 test blocks, 4 are anchors, so 11
  satisfy its grep without being one.
- **MUTRETIRE (#1257)** — the survey had **zero** references to the `retired`
  list it was supposed to maintain; its four entries were added across v0.66 and
  v0.68, and it was then hand-kept with zero tool references for **ten tags**,
  v0.66.0 through v0.75.0.
  The tool reads it now, and reports **drawn = live + retired** so retiring a
  site moves it between two visible columns instead of shrinking the denominator.

**CLOSUREMAIN (#1404)** drove `main()`'s exit code and added a refusal: an empty
live-state read made one direction vacuous and the other assert *of a live issue*
that it is not open.

### Two artifacts report non-delivery, deliberately

**PINDEBT4 (#1373)** — the pin debt has not moved since v0.74.0. FALCON was a
genuine candidate and is **refuted on two grounds**, not waved off. **ARCHMODEL
(#1136)** — spar#445 is open and untouched since it was filed; the fourteenth
consecutive N/A, with the count derived and the shared cause checked across all
fourteen.

### Numbers

Every figure here is re-derived on the shipping tree at the cut. Mutation
tallies are reported per lane and never summed — they count different things
against different denominators.

## [0.75.0] - 2026-09-25

### The call site that no test has ever reached

v0.73 asked *is it still broken?* v0.74 asked *can the gate tell?* and answered by
mutation — most mutations walked through. v0.75 asks the question that evidence
forced, and which no single lane could see because **each instance was found by a
different one**: why do these gates keep being tested one call short of where they
run?

The shape is identical every time. A function is extracted **because** something
untested consumes it. The extraction gets a test. The consumer keeps its zero
coverage. The tested boundary moves one call outward and the gap moves with it —
so the next release extracts another function and reports progress.

| release | extracted | tested | never reached |
|---|---|---|---|
| v0.73 | `decide()` out of `gate()` | `decide()` | `gate()` |
| v0.74 | `fidelity_exit()` out of `main()` | `fidelity_exit()` | `main()` |
| v0.74 round 1 | — | — | **10 of 10 mutations to `gate()`/`main()` passed `--self-test`** |
| v0.74 at the cut | — | — | `closed_since()` — network path, no offline driver |
| v0.74 (#1318) | — | header checks | the emitted **code** — a recorded ELF replays forever |

**The scope rule, stated because it is the opposite of the reflex:** this is not
"write more tests", and emphatically not "extract more functions so they can be
tested". Both are the failure mode wearing the fix's clothes. For each gate:
drive its **real entry point** against recorded input, or **disclose** that the
entry point is undriven. Acceptance is the mutation that used to survive going
red, shown to have applied.

**Mutation tallies are reported per lane and never summed.** They count different
things against different denominators — arms of a fold, adversarial stubs,
assertions in a suite — and one combined figure would assert a coverage claim no
lane made. v0.74 made that mistake in its own release notes and corrected it
before shipping.

**CALLSITE (#1269)** — `merge_gate.py --self-test` builds a real git repository
and exercises the arithmetic across 25 checks. It never calls `gate()` or
`main()`, which are the two functions the merge ritual actually runs. All **10**
of v0.74's surviving mutations — including forcing the whole status rollup to
SUCCESS and returning 0 instead of `fidelity_exit(verdict)` — now go **red**, and
all ten still leave `--self-test` green, which is the measurement that justifies a
driver rather than an eleventh extraction. The seam is `subprocess.run`, not `sh`:
two calls bypass `sh` entirely, so patching it would have produced a driver that
looked thorough and missed a third of the surface. An unrecorded call **raises**,
and one of the checks asserts that it does. The driver ends the release at **34**
checks, having grown twice under review — 18 at the lane, 26 after round 1, 34
after round 2 closed two holes v0.74 had already recorded.

**CLOSEWINDOW (#1391)** — v0.74 fixed `closed_since`'s day-granular window and
did not test it, and said so. Now driven against a recorded `gh` response, with
the pre-fix truncation as the red-first case. **No assertion reads the qualifier
string** — proven necessary, because a `date.split("T")[0]` rewrite spells
midnight differently and is still midnight. Both mutations red, naming #1341 and
#1349 exactly: the two v0.72 closures a midnight window swallows.

**FLOORBIND (#1331)** — the floor `emulations >= 15` was `3 fixtures × 5 ARGVALS`
written out, so a fourth fixture would restore the skip v0.74 closed. The header
stays a literal, because `oracle_wiring_check.py` reads it statically without
importing the module, and the module now **refuses to run** when the literal
disagrees with the derivation. Three further defeats closed: comparing the
compiler with itself, an all-zero argument set, and a spanning fixture shrunk
below the 4,095-byte `LDR(literal)` reach. **4 mutations, 4 red for their own
reasons** — and the distinction is load-bearing, because the shrink mutation's
first form broke the WAT so the module failed to *compile* and red on the
pinned-refusal check, proving nothing about reach.

**REPLAY (#1318, cpetig — external reporter)** — v0.74 disclosed in prose that a
stub replaying pre-recorded ELFs would pass forever. Prose does not go red. Built,
and it was true: a short script compiling nothing produced `CHECKS=12/12,
RESULT: PASS`. **A decode alone does not close it**, and measuring that shaped the
lane: `0xDE` filler decodes at 1.00 on the ARM leg — the leg this issue was
reported against — and 0.00 on riscv and aarch64, because `0xDEDE` decodes as
`UDF #0xde`, a *permanently undefined* encoding that is nonetheless decoded and
counted. A decode shipped as "the fix" would have closed two legs and left the
reported one open while reading as complete.

Freshness then took two further attempts, both recorded under the cold review
below: a nonce on a *separate* module proved nothing about the fixture, so **the
fixture itself now carries a per-run export**. The two invocations are also
cross-checked (`declined ∩ symbols = {}`), the adversaries are **rebuilt from the
binary under test on every CI run**, each is credited only to the mechanism that
actually refused it, and the ARM decode blindness is a **pinned assertion** so it
cannot quietly change.

**APTSHAPE (#1062)** — the detector was blind to a **position, not a word**. Both
scans read `str(job)`, a dict repr, where a newline renders as `\` + `n`, so
`\bapt` could not match an installer that was not the first token of its `run:`
value: the `n` of the escaped newline sits directly before `apt` and both are word
characters. **Widening the alternation would not have touched this** — the pattern
was already correct and was being handed text that could not match it, which is
why v0.74's nine enumerated spellings are not what this fixes. Its decision had
also never been driven: the tripwire only ever ran against the live `ci.yml` —
one input, which changes underneath you and cannot express a job that *would* be
blocked. (An earlier draft said "no required context is self-hosted today". That
is false: **five are**, and `ci_pool_tripwire.py` refutes it 240 lines below the
sentence the claim was copied from. What is empty is the *intersection* the apt
guard exists for — self-hosted **and** needs apt.)

**PROBEINPUT (#1223)** — probed each shape at one value (`x=7`), and for these
identities the coincidence is the value the buggy fold returns. Now six inputs,
**deliberately including the hiding values 0 and 1**, with the anti-vacuity
assertion derived from wasmtime's own answers rather than declared. **And per-arm
potency did not improve: still 4 of 5.** Reverting arm D changes the emitted
`.text`, so the arm fires — the value survives in the register the result is read
from, so the masking is in **register allocation**, not the input. Two
higher-pressure shapes failed to break it. Arm D's coverage therefore rests on a
unit test, not on this oracle, and the docstring now says so instead of leaving it
inferable from a clean "0 of 5" line.

### Two artifacts report non-delivery, deliberately

**PINDEBT3 (#1373)** — `known_open_pins` is **84**, the value v0.74 left it at. No
pin closed and none added, so the ratchet is **green while the debt stands** —
precisely the comfortable state it was created to expose. Every one of those pins
is an oracle observing a live wrong answer, so each is closed by a compiler fix
and nothing else. The cheapest by pin count is #1206, one pin, which the parity
oracle's own note calls a class without a statable predicate; attempting a
loop-lowering change in the release about instruments that cannot see their own
blind spots is how the miscompiles this programme prevents get introduced.

**ARCHMODEL (#1136)** — spar#445 open, unchanged since 2026-09-03. The
**thirteenth** consecutive N/A for the architecture-model step. Filed, not waived:
an N/A that stops being recorded becomes an exemption by habit.

### Two rounds of cold review, and what the second did to the first

Round 2 was briefed to **attack round 1's corrections**, with the measured reason:
across v0.72, v0.73 and v0.74, the second round kept finding its false statements
inside the first round's fixes. It held again — **eleven of round 2's eighteen
prose findings sat inside round 1's corrections**, and two blocked the release.

**The replay defence took three attempts.** v0.74 checked what the emitted file
*is* and disclosed that a recorded ELF replays forever. v0.75's lane added a nonce
probe — and round 1 found the nonce was **always exactly 26 bytes**, so it was a
fixed-offset byte patch into a recorded string table. Round 1 made the names
variable-length — and round 2 built the corner neither adversary covered:
**delegate the probe module to the real compiler and replay the fixture
verbatim.** Everything passes; `CHECKS=12/12`; nothing about the fixture is
compiled.

What finally closed it was not a fourth check on the output. **The fixture itself
now carries a per-run export**, so no recording can answer for it and a replay
must *delegate* the fixture compile — and delegating it means compiling it.
*Replay forever* is closed by making the **input** unrepeatable.

**And the regression test for round 1's fix could not fail on the bug it named.**
It refused in both regimes, because the recorded object's only symbols are 6 and
7 bytes and no equal-length donor existed for a 26-byte name either. A regression
test that cannot fail on its own bug is worse than none: it reads as coverage.

**A gate can be invisible to the gate that consumes it.** `RQ-75-ARCHMODEL`
carried `[process, feature-loop]`; the conformance matcher requires
`tags & {aadl, spar}` as well, so the filing whose whole purpose is keeping a
deferral visible was **not seen at all**. Third occurrence of that class
(v0.65, v0.69, v0.75) — and the artifact's own body says *"v0.69 already lost
this artifact once … Carry the tag."* It carried that one and lost the other two.
**The tag set, not the prose, is what the gate reads.**

**Three of round 1's new checks tested the wrong surface**: the corpus check
compared basenames (three renamed copies passed), every `SCRIPT_RE` assertion
started at offset 0 (anchoring the pattern at `^` passed all eight while killing
the real indirection), and one "end to end" block was *unwireable* — it computed a
path it never read and asserted only that a source file contains a string. The
`SCRIPT_RE` case is the same position blindness APTSHAPE fixed in `APT_RE`, one
function away.

**Two holes v0.74 explicitly recorded as "v0.75 candidates" shipped through
v0.75's own lane.** Narrowing `red` to exclude `ERROR` left all 26 driver checks
green while giving `GATEOK` on a red job; dropping the advisory filter from
`CHECK3b` left them green while deadlocking on an advisory. Recording a candidate
is not scheduling it. Both closed; the driver is at 34 checks.

**And a false statement survived inside a green ledger.** "The first reduction
since the ratchet was created" was corrected in the artifact's body and left
standing in that file's *title*, in `claims.yaml`'s waiver reason — inside a
75/75-passing `claim_check` — and in the previous release's own notes. Read
directly at each tag the value is 127 at v0.66.0, 85 at v0.67.0, 85 through
v0.73.0, then 84: at least the **third** movement. The first hedge about it was
evasive, and the grep-hazard warning added alongside was itself false.

### Falsification statement

Every gate this release touched carries the mutation that used to survive it, in
its own docstring, with what fired. Where a mechanism could not be reached from
the adversary — #1318's leg cross-check — it is driven directly rather than left
as dead code, which is what happened to v0.74's own INV2 for a whole release. The
disclosed residuals are v0.76 candidates, not closed work: the #1318 recordings
are hand-written rather than captured from a live call, arm D is unmasked by
neither input nor pressure, and the `apt` spelling question is settled only by
executing the install step under `no_new_privs`.

## [0.74.0] - 2026-09-24

### The gate that cannot tell a compiler from a shell script

v0.73 asked "is it still broken?" and answered it mechanically. v0.74 asks the
question one level in: **can the gate tell?** Not "is the code right" but "would
this instrument notice if it were not".

The answer, measured by mutation rather than asserted: **often, no.** Round 1
applied **40 attacks** to this repository's own gates, beside 4 positive
controls, and 11 bit. Round 2 applied **54 mutations**, and 21 bit. **62 walked
through.** The two totals are reported separately rather than as one figure,
because round 1's doc splits its 44 into controls-plus-attacks and round 2's
states no such split — a single summed denominator would assert of round 2
something its own record does not say, which is the error this paragraph made in
its first draft. The headline specimen is the one
that gives this release its name — the CI step gating cpetig's **#1318** was
satisfied by a **16-line shell script that printed the expected warning lines and
compiled nothing at all**, controls included. It could not tell a compiler from a
shell script.

The scope rule this release worked under, stated because it is the opposite of
the reflex: **this is not "add more gates"**. This programme has measured that
verification machinery becomes its own defect surface when nothing is retired.
So for each gate a mutation walked through, either **make it bite** or
**disclose what it cannot see, in its own docstring, beside what it does check.**
Six holes ship as written disclosures with their mutations recorded, not as
six new gates.

**STUBPROOF (#1318, cpetig — external reporter)** — the null-stub defeat above.
The gate now asks what the file *is*: ELF magic, the right `e_machine` **per
leg**, a non-empty `.text`, and a symbol for every export the compiler did not
decline — plus a second invocation under `--allow-skipped-exports` so a decline
cannot be mistaken for an absence. Floor 3 → 6.

**Disclosed, not fixed — and measured against the repaired gate:** it still asks
what the file *is* and never what it *contains*. A **30-line** successor stub
that copies three pre-recorded ELFs — right machine, right symbols, `.text`
overwritten with `0xDE` filler — and prints the canned warning lines passes the
entire repaired step: rc=0, `CHECKS=12/12`, `RESULT: PASS`, both CI greps
satisfied. A recorded artifact replays forever. The two invocations are also
never cross-checked (nothing asserts the symbols in the object are disjoint from
the exports leg 1 just reported as declined), and the floor move bought nothing,
because `mode=compiles` counts subprocess *invocations* — doubling the
invocations doubled the floor, and a stub satisfies both. Closing this needs the
emitted **code** checked, by a decode or an execution differential, not another
header field.

**ISLANDREACH (#1331)** — the whole class rested on **one fixture**, whose header
credited a generator that **had never been committed** (`git log --all
--diff-filter=A` matched nothing, on any ref, ever). The generator now exists and
`--check` reds on a hand-edit for the TWO fixtures it generates — the spanning one
is not regenerated, which is precisely the gap round 2 exploited (see below). The
class rests on three fixtures. The floor moved
from `compiles >= 4` to **`emulations >= 15`**, which closes a silent skip: a
fixture reverting from "executes bit-exact" to "refused" used to score green,
because a refusing compiler still makes the subprocess call the old floor counted.

**PINDEBT2 (#1373)** — `known_open_pins` **85 → 84**: the first movement in seven
releases. (v0.74 called this "the first reduction since the ratchet was created"
and v0.75's round 2 refuted it: read directly from the ledger at each tag, the
value is **127** at v0.66.0 where the ratchet was created, **85** at v0.67.0 —
a fall of 42, by fixes, per that release's own waiver reasons — 85 through
v0.73.0, then 84. v0.74's was at least the third movement, and the charitable
reading "first by a fix" is false too.) v0.73 built the attribution and closed no
pin. The pin closed is **#1223** — five algebraic-identity arms in `synth-opt`
marked their result `is_dead` with the comment "would need copy propagation",
which does not exist, so `(x - x) + x` folded to the constant 0. They now emit
`Opcode::Copy`.

**STALEMSG (#345)** — the planned tripwire was **refuted by its own census**.
The claim was that the compiler points users at a closed issue; the measurement
found **93% of diagnostic issue citations (363 of 389 sites) already cite a
closed issue**, and always have — closure here means "fixed and pinned red-first",
so a citation pointing at a closed issue is the normal, correct state. A refusal
would have red 363 sites the day it landed. What ships is the census, the
convention written down in CLAUDE.md, and **no gate** — recorded as the shape of
a finding that survives contact with its own refuting command.

**GATEOFFLINE (#1269)**, **APTBLIND (#1062)**, **FIELDSHAPE (#1319)** — three
gates made to bite. `merge_gate` grew a `DIFF UNAVAILABLE` verdict (it previously
mapped a failed `git diff` onto a pass) and its self-test went 19 → 25 checks;
the CI-pool tripwire's `apt` detector, blind to `apt` without `-get` and to apt
inside a script file, now sees both, with **nine enumerated walk-arounds** in its
docstring; and the artifact-field derivation, which saw one syntactic shape of
one binding in one module, now reads a **declared list** of consumer scripts.

**ARCHMODEL (#1136)** — spar#445 unchanged since 2026-09-03. The **twelfth**
consecutive N/A for the architecture-model step, filed so the deferral stays
visible to the conformance gate rather than becoming an exemption by habit.

### Two rounds of cold review, and what the second round did to the first

Round 2 was briefed to **attack round 1's corrections**, and every one of the six
false statements it found, and both defects, are inside round 1's own corrections
or the files it edited.

The one that changed a shipped gate: the algebraic-identity probe oracle round 1
committed was **2/5 potent for its own stated population**. Every shape was
wrapped in `(i32.add <shape> (local.get 0))`, and the wrapper masks three of the
five arms the oracle names. That wrapper is also why round 1 got the underlying
disagreement backwards — it measured "2 of 5 wrong pre-fix", a reviewer measured
4 of 5, and round 1 **adjudicated in favour of its own weaker probes**. Bare
shapes reproduce the reviewer's figure exactly; the oracle now reds on **4 of 5**.
Its harness signature was also inverted, sending every argument down the 64-bit
pair branch and clobbering the canary that exists to make an undefined-register
read visible.

And arm A — the arm #1223 was actually *reported* against — **had no unit test**,
one arm away from the commutation gap round 1 did find and fix. Reverting it
passed `cargo test --workspace` in full.

### Found at the cut: the closure audit was reading its own window to the day

Not one of the eight planned artifacts — this was found by **running** the
release's own closure gate instead of trusting it, minutes before the tag.

`issue_closure_check.py` built its search qualifier as `closed:>={date[:10]}`,
truncating the tag's timestamp to `YYYY-MM-DD`, which GitHub reads as
**midnight**. The window therefore opened up to 24 hours before the tag and
swept in the *previous* releases' closure waves. Measured live against the API,
both halves on one tree:

```
closed:>=2026-09-24            -> #1341, #1349, #1269, #1331   (4)
closed:>=2026-09-24T15:02:41Z  ->               #1269, #1331   (2)
```

`15:02:41Z` is v0.73.0's own commit. #1341 and #1349 closed at 03:34Z — v0.72's
wave — and the gate reported both as `CLOSED BUT NOT AUTHORISED`, whose
prescribed remedy is **"Reopen it"**. **#1341 is an external reporter's issue,
correctly closed by v0.72.** The gate built to prevent v0.69's wrong *closure*
was one step from causing a wrong *reopening*, for the same root reason it
exists: a timestamp not read at the precision it was written.

It had been correct for every prior release because releases were more than a
day apart. The defect did not change; the **cadence** did — v0.72, v0.73 and
v0.74 all land on 2026-09-24. **Disclosed, not fixed:** `closed_since` takes the
network path and no offline test reaches it, so the table above is a recorded
measurement, not a gate. Extracting the qualifier into a tested helper would
repeat exactly what GATEOFFLINE records one file over, so it is left as a v0.75
candidate rather than done a third time.

### Falsification statement

If a future change makes any of these gates green on input they should refuse,
the mutation that proves it is written down: each disclosure in this release
carries the exact mutation that walks through it. The six recorded-not-fixed
holes are v0.75 candidates, not closed work — in particular the #1318 replay
defeat, the islandpass floor's hard-coded `3x5`, and `APT_RE` seeing only an
installer that is the first token of its `run:` value.

## [0.73.0] - 2026-09-24

### "Is it still broken?"

The maintainer's own question after v0.72, asked of a board carrying 42 open
issues at this cut: "we have a lot of issues and I have no clue if we fixed
them". Every
oracle-found divergence in this repository is pinned red-first, so the pin count
IS the still-broken count — and this release is about making "open" mean
something. Eight artifacts, ordered by who was blocked.

**PINDEBT (#1373)** — a pin says "this function returns this wrong answer today,
issue #N". `known_open_pins` makes the COUNT a ratchet. Nothing made a pin's
ISSUE mean anything: an issue can close while its oracle goes on observing the
divergence on every run, and nothing looks. `scripts/stale_pin_check.py` looks.

It found exactly one specimen in the whole population, and it is the question in
miniature: **#1229 was closed while its oracle was observing 130 false
rejections of valid WASM on every CI run** — 12 (file, backend) cells, exact in
both directions, so the oracle being green IS the statement that nothing moved.
It was auto-closed by the very PR that shipped that oracle, from a sentence
describing what a HYPOTHETICAL future fix would achieve; two lines below, the
same PR says "filed as watched, not fixed". Merge at `02:37:11Z`, close at
`02:37:12Z`, no comment — and the other three issues in that PR are all still
open. Evidence posted, issue reopened.

**Deliverable (a) was not achieved, and the theme obliges saying so:**
`known_open_pins` ends at **85**, the value it began at. No pin was closed by any
lane. What shipped is the tripwire and the attribution that makes the number
mean something — 8 issues carrying 68 pins, plus 17 charged to a documented
reason rather than an issue, reconciling to 85 by an assertion the gate refuses
to skip.

**ISLANDPASS (#1331 — cpetig)** — 4 KB+ functions with spanning control flow
compile now. v0.72 placed literal pools inline, but branch offsets were
byte-resolved BEFORE the encode loop, so an island between a branch and its
target moved the target and not the branch; v0.72 refused such placements, which
was correct and meant the shape did not compile at all.
`place_literal_islands_fixedpoint` resolves branch offsets against
ISLAND-INCLUSIVE positions. The circularity is smaller than it looks: an island
only moves code AFTER it, so one left-to-right walk decides every placement, and
the iteration that remains is the branch-encoding one that was always there. The
emit loop no longer decides anything — it obeys the plan, and refuses if the
pending-literal count at a planned placement differs from the prediction.

Measured: the fixture that had refused since v0.72 compiles; **5/5 arguments
bit-exact against wasmtime**; **165 byte-identical, 0 MOVED**; 306 objects clean
on the invariant oracle. The audit census is unmoved with the new fixture held
aside, so the change is confined to the modules that need an island.

**And measured on the reporter's own modules, which is the part the corpus
control structurally cannot cover** — it compares only modules needing NO
island, while the affected ones previously REFUSED and so have no baseline in
it. Both attachments on #1331, run with cpetig's own command line, against a
v0.72.0 binary as the potency control:

| module | v0.72.0 | v0.73 |
|---|---|---|
| `inv-a-dist-leaves.wasm` | rc=1, `imm12=5088 > 4095`, `position#tick` skipped, no object | rc=0, **0 skipped**, 22 functions |
| `cascade-v1139-fused.wasm` | rc=1, `imm12=10940 > 4095`, `controller#step` skipped, no object | rc=0, **0 skipped**, 21 functions |

236 and 577 local branch targets in those objects were decoded by Thumb-2 rules
independently of the compiler; none is mis-targeted. Per-symbol, the fused
module is **22 of 22 byte-identical**; the other moves exactly one function,
`ekf#estimate`, by **+4 bytes** — and the delta is derived rather than excused:
the instruction COUNT is identical (1339 either side) and exactly two
conditional branches re-encode from narrow to wide (`B<c>.N` 25 → 23, `B<c>.W`
7 → 9, 2 × 2 B = 4 B). The pool moved earlier, two branches left ±254 B range,
and the fixed point widened them. That is the pass converging, not drifting.

`label_branch_spans` and the `island_declined_for_branch` refusal are DELETED —
that refusal's own message ended "serving this shape needs branch resolution and
island placement in one fixed point", and keeping it would have made it a false
statement.

**FALCONFIXTURE (#1318 — cpetig)** — the lane opened with "the reporter's module
is an issue attachment and not in this repository". **It was in the issue's
`errors.zip` the whole time**, along with `fused.wasm`. Measured here rather than
by spending the reporter's time: `fused.wasm` clean (0 of 21 skipped),
`opt.wasm` **7 of 17 skipped** — 1×`#1069` and 6×`GI-FPU-002`, identical to the
v0.70 status because both emit sites are untouched since.

Each of the six reduces to an **eight-line module** that wasmtime validates and
runs: a value-carrying `br_if` at f32. ARM compiles the i32 form, declines i64
with a named message, and gives `GI-FPU-002` at float — a message naming the
wrong subsystem, which is why six declines in a real flight-control module were
never connected to a known gap. AArch64 compiles all four.

**SC5 (#345)** — `validate_branch_targets` claimed to gate "the final stream"
while running BEFORE island insertion. It now measures in post-island
coordinates, and `sc5_postisland_345.py` DECODES the emitted `.text` by Thumb-2
rules to build the instruction-start set independently of anything the compiler
recorded. It carries a frozen mis-targeted stream it must flag, so it is a gate
that has been watched fail.

**STEP8 (#1269)** — `squash_fidelity` existed and was reachable only from its
own self-test. It is now called from the merge ritual after every merge, so the
post-merge diff is recorded without a human producing it. The artifact asked
whether head refs are durably fetchable: via the branch they are not
(`--delete-branch`), via `refs/pull/<N>/head` they are.

**GATETRUTH (#1319)** — three v0.72 corrections that did not do what they said.
The census pin was a tautology (`max()` over the same set it counts); CHECK1
compared cardinality, so nine contexts named `Bogus 0..8` returned `GATEOK`; and
`FIELD_KEYS` claimed a mechanism it did not have. Each is fixed WITH its
demonstration, and `merge_gate --self-test` goes from 9 checks to 19 on a new
offline seam. The artifact's own proposed fix for the rivet step was REFUTED and
replaced: a bare `pipefail` there would have turned a required context red and
deadlocked every merge.

**CIPOOL (#1062)** — the 40 candidate jobs could not have moved: every one ran a
bare `pip install` against PEP 668 containers. `PEP668_POOL_READY` derives the
movable set with that as a precondition. ubuntu-latest **52 → 46** (73% → 65%).
The artifact's claim that the four required contexts can never move because of
`no_new_privs` holds for only two of them.

**ARCHMODEL (#1136)** — spar#445 unchanged; the eleventh consecutive N/A, with
the ordinal WALKED from the `carried-from` chain rather than incremented.

### What this tag closes, and what it deliberately does not

The theme applies to the release's own bookkeeping. The close-set is DERIVED
(`authorised_close_set`, the same function CI prints and the tag audits), and
derived first it authorised **seven** closures with **nothing** held open —
the exact shape that, one release earlier, would have closed an external
reporter's live blocker. Reading each issue's actual text against what shipped
left **four** held open:

- **Closed: #1331** — verified on the reporter's own modules, with a v0.72
  control that still refuses them.
- **Closed: #1269** — both asks delivered; ask 2's verdict is now produced by
  the merge ritual itself rather than by hand.
- **Held open: #1373** — its ask 1 was "drive `known_open_pins` DOWN" and the
  number ends where it started.
- **Held open: #1318** — the declines were measured and named, and still
  decline.
- **Held open: #1062** — ubuntu-latest fell 52 → 46; the issue asks for more.
- **Held open: #1319** — three v0.72 corrections shipped under this number;
  the issue's own ask is a different gate, and no rule implements it.

**#345 is a case worth naming**, because this release got it wrong twice in
opposite directions. It was first read as untouched and marked to be held open
— but #345 has been CLOSED since 2026-06-14, verified on real G474RE silicon
(`MOVW_ABS` relocs 22 → 0, `.data` 65548 → 4). Its asks shipped in v0.11.43.
The reason it keeps resurfacing is that the modern decline message
`LdrSym literal pool out of range (#345)` REUSES the number for an unrelated
function-size limit. Reading an issue's body without reading its STATE is how
that mistake is made; the audit caught it.

An issue closed because a lane cited it is how a board stops meaning anything,
which is the thing this release is about.

### Reviewed

Two fresh-context cold reviews before the tag. Round 1 found **9 false
statements and 8 gate findings**, including a typo'd issue reference that a
tripwire silently absorbed while its own accounting still balanced, and a
quotation attributed to the compiler that `git log -S` proves it has never
emitted. Round 2 attacked round 1's corrections. `docs/reviews/v0.73-cold-review.md`
records both, and what neither could settle.

## [0.72.0] - 2026-09-24

### "Built, and out of reach"

Eight artifacts, ordered by who was blocked. The theme is not decoration: in
every lane something EXISTED and the party who needed it could not reach it.

**ISLANDS (#345, tail of #1331 — cpetig)** — a Thumb-2 `LDR(literal)` has a
12-bit UNSIGNED offset, and synth emitted ONE literal pool per function,
appended at the end. In a 50722-byte function every `LdrSym` more than 4 KB
from that end was unreachable BY CONSTRUCTION, and the compile refused. The
refusal was correct and stays; what changed is placement. Inline constant
islands (the LLVM `ARMConstantIslandPass` shape) now flush the pool before the
window closes, gated by an execution differential with byte-identity on every
module whose pool already fit — 165 byte-identical, 0 moved, 6/6 arguments
bit-exact against wasmtime.

**The lane then twice traded a loud refusal for a silent wrong answer, and both
were caught before the tag.** Branch offsets are byte-resolved BEFORE the encode
loop; inserting an island between a branch and its target mis-targeted it by
exactly the island's size (measured: an 8-byte island, a `br_if` landing 8 bytes
early, inside the block it was meant to skip). The first fix refused such
placements — and missed that the same loop records four OTHER offsets from
`code.len()`: the `Bl` relocation, `MovwSym`, `MovtSym`, and `LdrSym`'s own
`ldr_offset`. A relocation pointed at the island's branch-over instead of a BL;
an `imm12` patch landed inside the island and its `LDR` loaded code as a
pointer. Both compiled at rc=0 on shapes v0.71 refused loudly.

Encoding and island placement now happen ahead of every recording site, and
`island_offset_invariant_345.py` reads both invariants off the EMITTED ELF —
a relocation must land on a BL, a literal load must resolve to a relocated word.
304 objects checked, 304 clean. Neither existing leg could see the class:
byte-identity compares only modules needing NO island, and those are precisely
the ones that previously refused.

**#1331 stays open.** The literal-pool half shipped; a function whose branches
span every candidate placement still refuses, and the native-pointer f32
static-data half is untouched.

> **CORRECTION, added at the v0.73 cut.** The last clause is FALSE and was
> false when published: the native-pointer f32 static-data lowering shipped in
> **v0.70.0** (RQ-70-NPA). It is corrected here rather than rewritten, because
> the sentence reached an external reporter on #1331 and a retraction that
> edits only the thread leaves the published notes still saying it. The
> statement that was true of v0.72 is the other one — the branch-spanning
> literal-pool limit — and v0.73 fixes that too.

**STACKDOC (#1341 item 3 — cpetig)** — v0.71 emitted a per-export maximum
native stack depth and the page an embedder actually reads never named it. The
**Stack** bullet in `docs/embedder-abi-relocatable-arm.md` now names
`--emit-stack-depth`, says what the number covers, what LOUD-DECLINES rather
than under-reporting (`call_indirect`, recursion, external calls — so an absent
number is itself information), and what the embedder must add ON TOP: the
interrupt and exception frames the RTOS pushes on the SAME stack, which synth
does not model and cannot see. Sizing the region to synth's number exactly
would re-introduce #1341's own failure under interrupt load.

**CIPOOL (#1062)** — raised by the maintainer mid-cut and then measured rather
than assumed. `ci_pool_tripwire.py` pins the `ubuntu-latest` share of ci.yml
structurally (ceiling, ratchet, and a deadlock guard that refuses a required
context which is undefined, has no `runs-on`, or carries an `if:`), and three
pure-cargo jobs moved to the self-hosted pool in the same change. **#1062 stays
open**: this is increment 3 of a programme, not the answer — under a
three-PR burst the pool measured 201 `ubuntu-latest` jobs queued against 3
running.

**ISSUEGATE (#1250)** — the closure gate had no invocation site anywhere; it is
now run by `tag_release.sh`, R12 has unit coverage, and the gate stopped making
a false statement about issues closed BEFORE the tag.

**RITUAL (#1269)** — the four-check merge ritual and the tag ritual now live in
the repository instead of a session scratchpad, with both defects #1269 names
fixed: branch currency is `git merge-base --is-ancestor` plus a zero
`rev-list --count`, not `baseRefOid`; and the squash-fidelity question is
separated from "how far did main move?".

**ARM64MUSL (#1349)** — `aarch64-unknown-linux-musl` joins the release matrix,
built and EXECUTED natively on an arm64 runner: no emulator, no GNU sysroot.
Both triples #1349 names now ship.

**VEX (#1359)** — a CycloneDX VEX is published with each release, inside the
signed sums. Every `not_affected` comes from a human-written `{ id, reason }`
in `deny.toml`, copied verbatim into `analysis.detail`; NO CycloneDX
`justification` enum is emitted, because a generated one asserts a mechanism no
human chose — which the issue calls "a false statement signed into a release".
The emitter refuses an unreasoned exemption, and refuses to emit at all when
the advisory check did not actually run. **#1359 stays open**: the re-issue
obligation is declined, and that decision is disclosed inside every document.

**ARCHMODEL (#1136)** — the tenth consecutive N/A, spar#445 unchanged.

### Fixed

- `docs/embedder-abi-relocatable-arm.md` gains the stack-depth region guidance
  (#1341 item 3).
- Literal pools reachable in functions larger than 4 KB, where no local branch
  spans the placement (#345).
- The v0.71.0 notes above said the stack number was "recorded in the object".
  It is not: it is written to a `synth-stack-v1` sidecar BESIDE the object, and
  the ELF carries no such section. Corrected there rather than left standing.

## [0.71.0] - 2026-09-23

### "The number the consumer needs"

Eight artifacts. Two musts, both from cpetig, both about a number an embedder
has to have and synth would not tell them.

**STACKDEPTH (#1341)** — a `--relocatable` object said how much LINEAR MEMORY to
reserve and nothing about NATIVE STACK. Guessing low does not fail loudly: the
reporter's export returned the bit-exact correct answer every time and then
overwrote an RTOS pointer. `synth compile --emit-stack-depth` now emits a
per-export maximum native stack depth into a `synth-stack-v1` sidecar written
BESIDE the object, at `<output>.stack.json`. (This section originally said the
number was also "recorded in the object". It is not — the ELF is untouched, and
`git grep 'synth_stack' -- crates/` matches no section or note. Corrected during
the v0.72 cold review, because sending an embedder to look in the ELF is
precisely #1341's own failure mode, and these notes are what a consumer reads.)

The reporter proposed reusing `--emit-wcet`'s call-graph walk. **The traversal
was right and the arithmetic was not**, which is what shaped the lane:
`wcet_compose.rs` composes `own + Σ multiplier × callee_total` where multiplier
is the proven EXECUTION COUNT, so a callee invoked 1000× in a loop would be
charged 1000× the stack it uses. Stack depth is a MAX over the call tree, not a
trip-weighted sum — and over-reporting is not the safe direction, because an
embedder told 2 MB for a 2.3 KB requirement stops believing the number. The new
pass is a sibling sharing the DFS, with the same honest declines (recursion,
`call_indirect`, external calls, unknown SP moves).

**Residual, stated rather than discovered:** #1341 asks for three things and
this release delivers items 1 and 2. Item 3 — a stack line in
`docs/embedder-abi-relocatable-arm.md` under "Region requirements" — is NOT
delivered: that document is untouched by v0.71 and still names no number and no
`--emit-stack-depth`. So the number now exists and the page an embedder reads
does not yet point at it. #1341 stays OPEN on this tag
(`issue-scope: outlives`); carried to v0.72 as STACKDOC.

**ISLANDS (#345)** — the literal-pool wall cpetig hit on a 50 KB function is
reproduced in-repo and the refusal is pinned, with the fix deferred and measured.
`arm_backend.rs`'s `imm12 > 0xFFF` refusal is CORRECT; what breaks is ONE pool
per function, appended at the END, so any `LdrSym` more than 4 KB from that end
is unreachable by construction.

### Also shipped

- **VFPALIAS (#1354)** — the plan expected a refutation; the red was buildable.
  synth REFUSED a legal wasm program — a frame-homed float local, redefined —
  from 14 homed f32 locals and 8 homed f64. v0.70 narrowed the INTEGER allocator
  check for exactly this class; its VFP twin never received the narrowing. The
  fix mechanism did not transfer: frame homes and spill slots come from the SAME
  pool, so a range cannot separate them and the selector now enumerates the
  homes. Backed by 84 emulations bit-identical to wasmtime, a potency gate that
  rejected its own first input list, and byte-identity on the negative control.
- **ISSUESCOPE (#1250)** — an artifact can now declare `issue-scope: outlives`
  when its scope shipped but its ISSUE asks a wider question, and a release-time
  check compares the issues actually closed on the tag against the set the
  artifacts authorise. Proven by replaying v0.70, which closed exactly five and
  deliberately held two open.
- **MUSL (#1349)** — a statically linked `x86_64-unknown-linux-musl` asset now
  ships alongside the gnu ones, which carry a GLIBC_2.39 floor that excludes
  Ubuntu 22.04, Debian 12, RHEL 9, Amazon Linux 2023 and Alpine. Additive: the
  gnu assets keep their names, consumers and attestation path.
  **Residual, stated rather than discovered:** #1349 names TWO triples and only
  `x86_64-unknown-linux-musl` ships. There is still no
  `aarch64-unknown-linux-musl` asset, so an arm64 Alpine / `distroless-static`
  consumer is not yet served. #1349 stays OPEN on this tag
  (`issue-scope: outlives`); carried to v0.72 as ARM64MUSL.
- **MUTANTDRIFT (#1189)** — REFUTED. The remedy already existed (`reanchor`);
  what was missing was that CI never ran it and the resulting red reads as a
  coverage regression. Documented at the step, and exercised for real when this
  release's own edits drifted nine sites.
- **PAGELIB (#1339)** and **ARCHMODEL (#1136)** deferred with measurements
  re-taken at the cut. PAGELIB's deferral changed KIND: gale answered on #1145
  asking that the refusal NOT move into `synth-core`.

### Where the +20 warnings come from

The derived `Trace-graph delta` section below reports **+20 warnings / +0
errors**. That number is attributed here rather than left to be read as a
regression — `rivet validate`: **40 errors -> 40 errors** (unchanged), **485 -> 505
warnings** (+20). The +20 is fully attributed — it is the standing cost of
adding eight artifacts in this naming and typing convention, not a new defect
class:

| class | count |
|---|---|
| "needs an incoming `verifies` link from a verification measure" | 8 — one per new artifact |
| `req-type: process` outside the schema's allowed set | 4 — ARCHMODEL, ISSUESCOPE, MUSL, MUTANTDRIFT |
| id not usable as a commit-trailer reference (`RQ-71-X` has no all-digit suffix) | 8 — one per new artifact |

8 + 4 + 8 = 20, derived by diffing the full warning set against the v0.70.0
worktree rather than inferred from the totals. This is the accounting #1337
added the delta for: v0.69 shipped 22 new warnings nobody looked at.

The last two classes are SYSTEMATIC — every process-typed artifact and every
`RQ-NN-NAME` id trips them, so the count grows by roughly this much every
release. That is a naming/schema decision to make deliberately, not a defect to
fix per-artifact; recorded as a v0.72 observation.

### Corrected in this release

`docs/release-process.md` said the `verify` feature is not enabled in release
builds. That decision was taken in v0.58 (#1000) and the sentence had been false
for thirteen releases; the shipped v0.70.0 binary carries ordeal and none of the
degraded-path message.

Two cold reviewers ran against a simulation of the merged tree before the tag.
They returned 88 verified / 8 false / 8 misleading / 4 unverified plus 14
gate-potency findings, and named three tag-blockers — including a gate this
release itself had built that **could not pass**. All are corrected, with the
corrections recorded in the artifacts rather than in next release's prose. See
`docs/reviews/v0.71-cold-review.md`.

<!-- DERIVED by scripts/release_notes_from_rivet.py from `rivet diff` -->
<!-- base v0.70.0 · rivet 0.37.0 · do not hand-edit the lists -->

### Artifacts (8 added, 0 removed, 2 modified, 591 unchanged)

- **RQ-71-ARCHMODEL** — The AADL/spar step is N/A for the NINTH consecutive release — spar#445 re-verified at the cut, and the chain WALKED rather than recalled
- **RQ-71-ISLANDS** — synth emits exactly ONE literal pool per function, appended at the end — so any LdrSym more than 4 KB from the end is unreachable by construction and a large function cannot compile
- **RQ-71-ISSUESCOPE** — Nothing connected `this artifact is implemented` to `this issue must NOT be closed` — now a field says it and a gate compares the tag's actual closures against it
- **RQ-71-MUSL** — Linux release assets were glibc-2.39-only, so one payload set the portability floor for the whole varve pinned layer — a static musl asset now ships alongside
- **RQ-71-MUTANTDRIFT** — A mutant pinned by file:line:col is silently invalidated by any edit ABOVE it, and the resulting red reads as a coverage regression
- **RQ-71-PAGELIB** — The custom-page-size refusal is CLI-only — and the downstream consumer has now ANSWERED: do not move it into synth-core
- **RQ-71-STACKDEPTH** — A --relocatable object says how much LINEAR MEMORY to reserve and nothing about native stack — guess low and the failure is silent memory corruption with a bit-exact correct result
- **RQ-71-VFPALIAS** — The #881 VFP twin refused a LEGAL wasm program: a frame-homed float local, redefined — the same class as v0.70's headline, and the red WAS buildable
- *(modified)* **RQ-70-FALCONCORPUS** — field changed: issue-scope
- *(modified)* **RQ-70-NPA** — field changed: issue-scope

### Trace-graph delta

- errors: **+0 / -0**
- warnings: **+20 / -0**

> 20 new warning(s), 0 new errors. Listed so the release says whether it improved the trace graph or degraded it — v0.69 shipped 22 unseen (#1337).

## [0.70.0] - 2026-09-22

**"Evidence you can re-derive"** — nine artifacts: **seven implemented, two
deferred with their measurements recorded.** Both `must` lanes came from
**cpetig**, an external reporter, and both of their blockers are measurably
better on their own modules and their own command lines. The rest of the release
is about a single question asked of synth's own machinery: *can this number be
derived again, or was it only ever typed?* **Four** gates turned out to be unable
to fail — three named below plus the `policed` predicate in `liveness.rs`, whose
empty-area guard covered an empty *list* but not a list of empty *ranges* — one
release-notes pipeline had no derivation at all, and the headline fix was refuted
by a test written to attack it.

Every figure in this table is **[REPORTER-ONLY]**: it is measured on cpetig's
modules, which are issue attachments and are not in this repository. The
re-derivable evidence for both fixes is the committed reduction fixtures
(`scripts/repro/spill_slot_alias_1321.wat`, `scripts/repro/npa_static_f32_1331.wat`)
and the corpus sweep, not these numbers.

| [REPORTER-ONLY] | before | after |
|---|---|---|
| `fused.wasm` (#1321) | rc=1, 1 of 21 skipped, **no object** | **rc=0, 0 skipped, 69584-byte object** |
| native-pointer ABI (#1331) | 6 of 22 skipped, **4 of 6 exports** blocked | 2 of 22, **2 of 6** |

**Both were independently confirmed by the reporter on 2026-09-19**, on their own
module and toolchain, rebuilt from `c18c185e`: `rc=0`, `Compiled 21 functions`
with 0 skipped, 68374 bytes of code and `verify-embedder OK: 0 reserved-register
writes in 19140 instructions across 21 symbols` — *"Previously this was rc=1, 1
of 21 functions skipped with `SpillSlotAliased`, no object — i.e. the #1321 fix
lands"* — and *"the f32 static-data declines are gone."* The byte counts differ
from the table because it is a newer build of their component; both are recorded
rather than reconciled. They also name the next wall on the native-pointer route
themselves — `LdrSym literal pool out of range (#345)` in a single 50722-byte
function — which is the wall RQ-70-NPA predicted, so **#1331 stays open on the
reporter's own evidence.**

### The headline is a fix that was thrown away (RQ-70-ALIAS, #1321)

`VCR-RA-003` policed a wasm **local's frame home** with a rule that only holds
for **allocator spill slots** — one value per slot — so a legal re-store to a
local's home read as a #331 aliasing miscompile and cpetig's exported entry point
declined.

The first fix was read off the emitted instruction stream, produced exactly the
table above, and passed **all 34** `ra003` tests. **It is unsound.** A value can
have two uses, one from a register and one from the slot; **one added
instruction** to the existing red-half test makes the validator return
`Consistent` on a genuine #331 miscompile. The old test passed only because its
filler happened not to read the stored register — a green suite measuring an
accident of its own fixture.

What shipped narrows the check's **scope** (police allocator spill areas, not a
wasm local's frame home) and leaves the **rule** untouched. "Areas unknown" means
police everything, so no caller loses a bit of detection — and that degradation
now lives in the predicate itself: an empty area **list** and a list of empty
**ranges** are one case, not two, because a guard written only for the first
polices nothing when handed the second.

The narrowing was checked for reachability rather than argued: the **five**
non-test `spill.alloc()` call sites are each dominated by a guard, at **eight**
distinct guard sites (three of the five allocators are helpers reached from more
than one guarded caller). An `assert!(self.area_reserved)` planted in
`SpillState::alloc` fired **zero** times across the 766-test synthesis suite and
the corpus sweep's 3428 executed vectors, while a `should_panic` control confirmed
the same assert **does** fire when reached unreserved. That probe was reverted, so
this last piece of evidence is **not reproducible from the shipped tree** — the
static argument and the guard line numbers are; a permanent `debug_assert!` is a
v0.71 candidate.

### Static-data f32 under the native-pointer ABI (RQ-70-NPA, #1331)

`f32.load`/`f32.store` against static data now relocate via `emit_wasm_data_addr`
instead of declining, the way the i32 (#744) and i64 (#746) arms have since #739.
**Disclosed, not discovered later:** those new branches bypass
`generate_load_with_bounds_check`/`generate_store_with_bounds_check`, so under
`--native-pointer-abi --safety-bounds software|mask` an f32 static-data access
that previously **loud-declined** now emits **unguarded** — a class extension of
#744/#746, written at both call sites.

### Three gates that could not fail

- **`artifact_citation_check` had never scanned a single release artifact**
  (RQ-70-CITEGAP, #1333). A non-recursive `artifacts/*.yaml` glob saw 30 of 136
  files; it read only `run:` keys where release artifacts use `done-when:` and
  `verified-by:`; and it knew one citation form where two are in use. A fabricated
  citation in an `implemented` v0.69 artifact passed with rc=0. Now: **136 files,
  33 citations** (15 target, 18 filter) over **7242** test names, 0 false claims.
  It also no longer skips a file it cannot parse — a gate that silently ignores
  unreadable input cannot fail on it.
- **`status_evidence`'s delivery window matched ZERO commits for two releases**
  (RQ-70-WINDOWVAC, #1334). The subject convention became `RQ-NN-NAME (#issue):`
  around v0.67 while the window loop still matched only `type(scope):`. CI could
  not catch it: the floor regex was `[0-9]+`, which matches `0`. Replaying
  `v0.68.0..v0.69.0` now reports **8 delivery-shaped, 8 attributed** (was 0).
- **`loop_conformance_check` counted done-when DECLARATIONS and printed them as
  evaluation** (RQ-70-DONEWHEN, #1335). Four releases at 100% `manual:` printed
  the same line as a release with everything machine-checked. It now prints
  DECLARED vs EVALUABLE: this release is **9/9 declared, 7 mechanically
  evaluable, 2 `manual:`**.

### Release notes are derived, not typed (RQ-70-RIVETNOTES, #1337)

The artifact list and trace-graph delta below are generated by
`scripts/release_notes_from_rivet.py` from `rivet diff`. The generator **refuses
a rivet older than the CI pin** — 0.32 reports "0 broken cross-refs" on a tree
where resolution never ran, which reads as a clean bill of health — and
**refuses a zero-added diff** as a broken derivation rather than emitting a
section that reads as "nothing shipped". Both refusals are now pinned by tests
with a negative control, not merely demonstrated by hand.

This release reports the **trace-graph delta for the first time**: **+26
warnings, 0 new errors**, none fixed here. Reporting them is the deliverable.
The count is also the generator's first catch on its own artifact — it had been
recorded as 25, in three-plus-one classes, with the fourth attributed to an
artifact v0.70 never touched. Re-derived on the cut tree it is 26, and that
fourth class is two warnings on two of **this release's own** artifacts.

### What this release does NOT claim

- **[REPORTER-ONLY]** `opt.wasm` still skips 7 of 17 functions (#1069 pool
  exhaustion, GI-FPU-002) — measured, unchanged, and not what this release fixed.
  **#1318 stays open.**
- **[REPORTER-ONLY]** `position#tick` and `ekf#estimate` now reach the **#345
  literal-pool wall**, a pre-existing function-size limit the f32 decline had been
  hiding. **#1331 stays open** — and the reporter independently hit that same wall
  on 2026-09-19.
- `check_vfp_slot_aliasing` (#881) carries the same single-value-per-slot model
  over the VFP word file and is **not known to be clean**.
- "The corpus" names **three** different populations across thirteen scripts,
  which is how two figures differing by 70 compiles were both "the corpus" in one
  release (RQ-70-FALCONCORPUS, #1318). The ambiguity is measured, not resolved.

### Deferred, with their measurements

- **RQ-70-PAGELIB** (#1339) — the custom-page-size refusal is CLI-only; where it
  belongs depends on a downstream answer that does not exist yet (gale on #1145).
- **RQ-70-ARCHMODEL** (#1136) — feature-loop steps 1–2 are N/A again on spar#445,
  unmoved since 2026-09-03, re-verified at the cut.

### Verification

`cargo fmt --check`, `clippy --workspace --all-targets -D warnings`, `cargo test
--workspace`; ARM corpus sweep **PASS** (175/195 compiled, 3428/3428 vectors, 0
mismatches); `claim_check` **75/75**; `status_evidence`, `check_version_pins`,
`oracle_wiring` and `artifact_citation` all exit 0.

<!-- DERIVED by scripts/release_notes_from_rivet.py from `rivet diff` -->
<!-- base v0.69.0 · rivet 0.37.0 · do not hand-edit the lists -->

### Artifacts (9 added, 0 removed, 0 modified, 584 unchanged)

- **RQ-70-ALIAS** — VCR-RA-003 policed a wasm LOCAL'S frame home with a spill slot's single-value rule — cpetig's export now emits, and the candidate fix that looked right was refuted by its own potency test
- **RQ-70-ARCHMODEL** — Feature-loop steps 1-2 (spar AADL -> WIT) are N/A again, carried on spar#445 — re-verified at the v0.70 cut, and the gate that could not SEE this filing is fixed in the same release
- **RQ-70-CITEGAP** — artifact_citation_check globs artifacts/*.yaml NON-recursively, so it has never scanned a single release artifact since v0.61
- **RQ-70-DONEWHEN** — Every done-when has been `manual:` since v0.66, so R3 cannot fire — and the conformance gate counts declarations, not evaluations
- **RQ-70-FALCONCORPUS** — v0.69's headline numbers were not re-derivable, and "the corpus" names THREE different populations — two reduced fixtures land, the ambiguity is measured
- **RQ-70-NPA** — Static-data f32.load/f32.store now relocate under the native-pointer ABI — cpetig's blocked exports go 4 of 6 to 2, and the two that remain hit a DIFFERENT, named wall
- **RQ-70-PAGELIB** — DEFERRED to v0.71 with the measurement: the custom-page-size refusal is CLI-only, and where it belongs depends on a downstream answer that does not exist yet
- **RQ-70-RIVETNOTES** — The CHANGELOG is hand-written prose about a typed artifact set rivet can diff — and the diff nobody ran reports 22 new warnings v0.69 shipped unseen
- **RQ-70-WINDOWVAC** — status_evidence's delivery window has matched ZERO commits for two releases — the anti-vacuity anchor is itself vacuous

### Trace-graph delta

- errors: **+0 / -0**
- warnings: **+26 / -0**

> 26 new warning(s), 0 new errors. Listed so the release says whether it improved the trace graph or degraded it — v0.69 shipped 22 unseen (#1337).

## [0.69.0] - 2026-09-18

**"The failure a user can see"** — two downstream reports arrived within three
hours of the v0.68 tag and set this release's order: an external reporter could
not compile their component, and an integrator's declared memory sizes were
silently wrong. Both are failures a user meets before any checker does. Nine
artifacts: **six implemented, one partial with the ceiling named, one published
as a REFUTATION with no gate, one deferred on a cut-verified external blocker.**
The findings are a **class with several distinct mechanisms** — a spill-slot
ceiling, an unread decoder field, a truncated scan, hand-counted ELF offsets, a
stale library alias, shared test fixtures and 88 dead selector arms. This
release does **not** claim a shared root cause.

### Loud declines a user hits — ARM `--relocatable` (RQ-69-FALCON, #1318, PR #1322)

cpetig reported a falcon-cascade component that would not compile. Reproduced
with their own command line: `fused.wasm` skipped 1 of 21 functions — the
EXPORT `…/controller@0.10.0#step` — and `opt.wasm` skipped 7 of 17. The
OPTIMIZED module failed *more* than the unoptimized one, so these were two
reproductions, not one defect seen twice.

- The recovery ladder now **reports every rung it tried**, deduped, behind
  `SYNTH_RECOVERY_STATS`. The frame is re-laid once with the VFP call-spill
  area up front when it would otherwise fall outside the `VSTR`/`VLDR`
  `[sp,#imm]` window; `VFP_SP_IMM_MAX` (1020) replaced three hand-copied
  literals. Byte-identical over the corpus: 826 identical / 209 identically
  failing / 0 changed.
- **The capacity ceiling is raised and the new wall is named.** On the
  reporter's module the ladder now reaches `vfp-frame-locals+pool-grow(194) ->
  ok`; what stops `step` is `VCR-RA-003` refusing a spill-slot-aliased stream
  (#1321), not a pool limit.
- **`status: proposed`, `disposition: partial`.** Function counts are
  unchanged — still 1 of 21 and 7 of 17. #1318 stays open; this release does
  **not** claim the module compiles.

### Silent acceptance of what no backend reads (RQ-69-PAGESIZE, #1315, PR #1323)

`(memory 1 1 (pagesize 1))` compiled rc=0 with no diagnostic and reported
`__synth_mem_size_N = 0x10000` for a one-byte memory — the number an embedder
programs an MPU region from (#1145). `page_size_log2` had zero readers.

- **Refused** on every path that silently accepted it, with the declared size
  decoded so the refusal can name it. `(memory 1 1 shared)` — the second member
  of the class, measured — is refused the same way. gale asked for the refusal
  first and the capability second; this is the refusal.

### A checker that reported the clean answer (RQ-69-VFPUNKNOWN, #1303, PR #1325)

v0.68's #1275 fix stopped 25 MVE variants claiming an empty VFP footprint —
correct — and thereby routed them into a scan that `break`s on an unmodelled op
and then returns "no violation". The dishonesty had moved, not gone. The
across-call check now distinguishes **Undecided** from **Clean** and reports
`RaFinalVerdict::NotAttempted { reason: "vfp-across-call-unmodeled-effect" }`.

### Two sections unnamed in every object (RQ-69-ELFNAMES, #1307, PR #1326)

`.strtab` and `.symtab` took their `sh_name` from hand-counted expressions and
both pointed one byte early, so a consumer looking them up **by name** concluded
"no symbol table". Offsets are now derived from the `.shstrtab` blob, and a new
gate asserts **every** emitted section header resolves to a non-empty name —
over the whole table, not the two known-bad entries.

### A published library still aliased a refused flag (RQ-69-PMPLIB, #1317, PR #1327)

The CLI refused `--safety-bounds pmp`, but `synth-core`'s `SafetyBounds::parse`
— a **published** library — still mapped `pmp` to `Mpu`, with a unit test
pinning it. Closed at the layer that was wrong, using #1284's wording verbatim
so the nine tests that pin user-visible phrasing pass unedited.

### Shared test fixtures, now measured failing (RQ-69-TESTISO, #1309, PR #1329)

The #901 fixtures built paths from fixed names under `temp_dir()`, so every
process running them wrote the same files. The artifact said this was **not yet
observed failing**. It is now: 8 concurrent processes × 6 rounds = **48 runs,
16 failed (33 %)**. Fixtures are unique per process and per call (pid +
counter) and removed on drop; a wired probe spawns the binary N times and binds
the **printed** process count, so a run that spawned nothing cannot pass green.

### A gate that was measured and NOT shipped (RQ-69-PROSEGATE, #1319, PR #1328)

R11 reads an artifact's structured `status:` and cannot see its prose claiming a
different one. The rule that would is **refuted**: on the live tree it scores
**0 true positives against 1 false positive**, and that false positive is a
record correctly narrating its own history. Its only demonstrated true positive
is one a fresh-context human read had already found.

- **No gate ships.** The measurement ships instead, re-derivable by one command.
- The naive stage flags the artifact itself four times, for quoting the false
  positives in order to explain them — it cannot tell a claim from a mention.

### The fourth lever, and the first that existed (RQ-69-SUBTRACT, #242, PR #1330)

v0.68 measured 88 `if self.has_helium` arms production-dead **by construction**
and did not delete them. This release deletes them.

| ratchet | before | after |
|---|---|---|
| `selector_lines_code` | 20284 | **19428** (−856) |
| `selector_lines_total` | 31297 | 30021 (−1276) |
| `selector_wildcard_arms_code` | 56 | **55 — at its all-time baseline** |

- Gated on **byte identity**: 193 modules × 5 ARM configs = **965 compiles, 0
  changed**, `cortex-m55` included deliberately.
- No decline was lost — the surviving catch-all covers all **91** of the same
  ops, compared mechanically.
- The cascade was enumerated by the compiler, not predicted: the `has_helium`
  field, the public `set_helium` setter, and an orphaned Q-register allocator
  went with the arms.

### Deferred, on a blocker re-verified at the cut (RQ-69-ARCHMODEL, #1136)

`spar#445` observed **2026-09-18T16:49:14Z**: OPEN, `updatedAt
2026-09-03T10:57:37Z`, 0 comments — unchanged since the v0.68 cut. Feature-loop
steps 1–2 stay N/A. The count is the `carried-from` chain, derived: RQ-69 → 68 →
67 → 66 → 65 → 64 → 63 — **seven consecutive releases**, seven records joined
by six links. No larger ordinal is asserted because RQ-63-ARCHMODEL is the first
record carrying no `carried-from`, which is what the chain supports. (A draft of
this paragraph gave the reason as "release artifacts only exist from v0.63";
the cold review refuted it — `artifacts/release-v0.56.yaml` onward exist.)

### Corrected in this release

`RQ-69-FALCON` first recorded slot 184 as f32 local 45. It is **i32 local 31**;
the original reading came from the pre-#1322 frame, which #1322's own VFP area
shifts. The verdict (a checker-model gap, not a miscompile) survives; the
mechanism does not. Corrected on #1321, #1318 and in the artifact.

## [0.68.0] - 2026-09-17

**"No success without the work"** — relay built the same drone software to wasm
and through synth twice and got two different files. The audit that followed
looked for things built but never tested and things claimed but not done, and
filed 23 issues (#1272–#1294). Every one maps to an artifact below; none is
dropped silently. Nine artifacts: seven implemented, one published as a
measurement without a deletion, one deferred on a cut-verified external
blocker. The findings are a **class with several distinct mechanisms**; this
release does **not** claim a shared root cause.

### Behaviour change — `--safety-bounds mpu` (RQ-68-MPUHONEST, #1284, PR #1310)

Before v0.68, `--safety-bounds mpu` and an undocumented alias `pmp` produced
bytes identical to `none` on self-contained ARM images and on every RV32 path,
with no warning: synth emits no MPU or PMP programming.

- **Refused** on self-contained ARM images and on every RV32 path, with a
  diagnostic naming #1145 and #1284. The CLI refuses `pmp` on every backend.
  Two residuals remain: on AArch64 the refusal is the existing
  mask/mpu one, whose message names `mpu`; and the `synth-core` library's
  `SafetyBounds::parse` still maps `pmp` to `Mpu` (#1317).
- **ARM `--relocatable`** now requires the acknowledgment flag
  **`--embedder-mpu`**, for single- and multi-memory objects alike. With it the
  object is byte-identical to the previous `mpu` object, and the safety
  manifest records `"mpu_programming": "embedder"`. `--embedder-mpu` without
  `--safety-bounds mpu` is refused.
- Each `.synth.wasm_mem_k` section is aligned to its MPU region size in every
  multi-memory relocatable object (a 1-page memory: 4 → 65536).
- The plan said "refuse everywhere" on a premise that turned out to be stale;
  the scope was agreed with the downstream on #1145 before implementation.
  Containment is embedder-programmed and was **demonstrated by gale on Renode
  and on STM32WB55 silicon**, including from an object built on this release's
  `main`. That is a demonstrator on one part, not a discharge of gale's own
  MPU requirement. `docs/embedder-abi-relocatable-arm.md` carries gale's
  findings (alignment, per-context granting, placement on RAM-constrained
  parts, and why initial contents are the startup's job and not the flasher's).

### Fixed

- **RQ-68-NOPCLASS (#1272, #1289, #1275; PR #1304)** — the plan named one
  catch-all; there were **seven** silent-NOP sites in the Thumb-2 encoder, and
  all now return a typed error. That makes the WCET loop analysis's premise
  ("the encoder refuses `Call`") true. 25 MVE ops stop claiming an empty VFP
  footprint. Byte-identical over the corpus; see the artifact for the triage
  counts, which were re-measured at cut after a collision in the triage tool
  was found and fixed (the zero held).
- **RQ-68-REPRO (#1291, #1292, #1293; PR #1305)** — codegen was never
  non-deterministic; what was missing was proof and a gate. CI now builds two
  compilers independently and compares object **and** SBOM over the fixture
  set (284 pairs, 0 differences when measured), and fails below 100 compared
  pairs. The SBOM honours `SOURCE_DATE_EPOCH` and records every `SYNTH_*`
  variable set at build time. 37 are read outside tests (36 by literal name,
  one through a constant); of the 36 the census set, at least 14 change bytes
  (a lower bound).

### Changed — claims corrected, evidence pinned

- **RQ-68-CLAIMSDRIFT (#1285, #1294, #1286, #1287, #1279, #1288, #1306; PR #1313)**
  — seven documents stop claiming what the code does not do.
  - `--link` on an already-linked image is refused; it always failed.
  - f32 `min`/`max` and rounding are listed as declining on ARM.
  - CLAUDE.md cites the acceptance ladder instead of superseded rates.
  - The PoC page's "0.85x native" was an estimate. Measured against gcc -Os,
    synth is **larger**; the figure lives in the generated
    `artifacts/parity-benchmark.md`.
  - `synth-memory` builds without `std` in CI.
  - The Spectre policy cites symbols and states that it covers Thumb-2 and RV32
    only.
  - CLAUDE.md stops naming a test-only peephole as a shipped load elimination.
- **RQ-68-ORACLEABI (#1276, #1277, #1278, #1281, #1282; PR #1312)** — oracles
  and ledger evidence stop asserting what they do not check.
  - The WCET harnesses set R10 to a size, not a base.
  - The linear-memory base is pinned on both halves (20 literal copies in 13
    scripts).
  - Verus is presented as a count of declarations, never verified.
  - Fixture generators are staleness-gated.
  - Four crates the binary does not link (0 symbols) are re-scoped rather than
    cited as compiler verification. Filed downstream: kiln#510, meld#417.
- **RQ-68-ONESOURCE (#1270, #1273, #1274, #1280, #1283, #1290; PR #1311)** — the
  register contract is declared once, byte-identical over the corpus at every
  rebase.
  - #1273 was measured first and found latent.
  - The pool-order assumption is now asserted.
  - **`selector_lines_code` fell, 20224 → 20201.**
- **RQ-68-STATUSGATE (#1250; PR #1302)** — a delivered artifact left `proposed`
  is no longer invisible (R11, plus R4 on squash subjects). It caught this
  release's own SUBTRACT record before merge.

### Measured, not deleted

- **RQ-68-SUBTRACT (#242; PR #1314)** — `select_default.rs` executes 34 of 1616
  executable lines over the shipped CLI and corpus. The unexecuted lines are an
  **upper bound, not a deletion set**, because the fallthrough forwards any
  unmatched op. 88 Helium-guarded arms are production-dead by construction:
  `set_helium` is test-only, and the decoder refuses every SIMD operator.
  Deleting them is a v0.69 candidate. The selector's fall this release came
  from ONESOURCE, not from this artifact.

### Deferred, with measurements

- **RQ-68-ARCHMODEL (#1136)** — spar#445 re-checked at cut on 2026-09-17:
  OPEN, last updated 2026-09-03. Deferred again; the count is the
  `carried-from` chain (RQ-63 → RQ-68, plus two recurrences RQ-63 records in
  prose).
- **Found this release, named for later:**
  - #1307: ARM ELF `.strtab`/`.symtab` sections are unnamed (an off-by-one in
    two hand-written offsets).
  - #1308: the advisory federated-graph job saw a new varve PATH shadow (`spar`)
    on a shared runner.
  - #1309: the proven-safe #901 unit tests share a fixed temp dir.
  - #1315 (reported by gale, reproduced on this release's candidate): a
    declared custom page size, `(memory 1 1 (pagesize 1))`, is accepted
    and ignored on every path measured, so the memory is sized in 64 KiB
    pages. It has the same accepted-but-dropped shape as #1284.
  - rivet#972.
  - gale's requests: a used-extent symbol `__synth_mem_used_N`, and the
    per-memory data-base contract (gale#398).
  - #1303: the across-call VFP checker stops at an op it does not model, and
    reports nothing past it. The 25 MVE ops NOPCLASS stopped calling
    VFP-free now take that path.
  - #1301: there is no ARMv6-M (Cortex-M0/M0+) target profile; its 256 B
    MPU minimum region is one part of it.

## [0.67.0] - 2026-09-16

**"One root cause, not five symptoms"** — and the release's own headline claim
is the one its measurements refused. Seven artifacts: five implemented, one
delivered as a **measured refutation** of its own plan, one deferred a seventh
time on a cut-verified external blocker.

### The theme, inverted by its own negative control

The plan argued that the release's integer and float defects were one root
shape in two register files: the prologue saves R4-R8 while the allocator hands
out R9-R11 (a **silent wrong answer**), and nothing saves D8-D15 so the
allocator refuses them (a **loud decline**). That half held.

The plan also treated `i64.clz/ctz/popcnt` returning the operand's high word as
possibly the same mechanism, and made it the release's **negative control**: if
it closed when the callee-saved set was fixed, the attribution was wrong
somewhere. It did not close. After RQ-67-CALLEESAVE landed, all 23 of its
vectors were still wrong, and the fix that closed them touches no
register-saving code. **Two mechanisms, stated as two**, because the control
was run rather than assumed.

### Fixed

- **RQ-67-CALLEESAVE (#1204)** — the optimized path writes R9, R10 and R11 and
  saved none of them. R11 is the direct selector's linear-memory base and R10
  backs the software bounds guard, so these were never spare. Three distinct
  sites hand them out, each found by a different oracle failing. Closed 38
  pinned wrong-answer entries across three oracle tables.
- **RQ-67-HIGHWORD (#1240)** — `i64.clz`, `i64.ctz` and `i64.popcnt` returned
  the operand's high word on the optimized path. **The issue named the wrong
  mechanism.** There was never a missing zero-fill; `movw rd_hi, #0` is emitted
  correctly and always has been. The epilogue returned a *different* register:
  it resolves an i64 result's high half through a field assigned `Some(..)` in
  25 places and `None` in none, so after any earlier i64 op the intended
  fallback was dead code. Five emitted instructions change, each a register
  field; the direct selector is byte-identical.
- **RQ-67-VFPREACH (#1267)** — reported by a user against shipped v0.66.0. The
  encoder now emits `vpush`/`vpop {d8-d15}` (llvm-mc-verified, with
  `vpush {d8}` assembled separately as the size-field control), and a
  last-resort rung admits the callee-saved half for a function that would
  otherwise decline with `GI-FPU-002`. **621 of 621 corpus compiles
  byte-identical.** Disclosed honestly: *no module in the corpus reaches the
  new rung* — the existing #881 and #1069 rungs rescue every shape we hold,
  including two built to defeat them — so it is exercised by test, and the
  reporter's own module remains unobtainable, so their count is unpublished
  rather than estimated.

### Added

- **RQ-67-NOTESGATE (#1259)** — the release notes were the one load-bearing
  surface with no gate, and in v0.66 carried two defects to the tag candidate
  past the release PR, a clean-room review and 67 green checks. A
  `changelog structure` slot now fails when an `## [Unreleased]` heading
  survives at cut carrying entries, or when the topmost section is not the
  release being cut. Its red-first cost nothing: `0cfcc160` (the v0.66 tag
  candidate) reds and `2e1a8287` (the tag) greens — two commits that already
  existed. `claim_check --metric` now prints each ratchet's last-change tag and
  releases-held; the derivation independently reproduces the figure v0.66 got
  wrong.

### Measured

Provenance, stated precisely because this release added the gate that demands
it: the **v0.67.0**, **last changed** and **held** columns are printed by
`claim_check --metric`. The **v0.66.0** column is read from
`git show v0.66.0:claims.yaml`, and **delta** is the difference between the
two — a previous-release comparison `--metric` does not print (its own `delta`
column is against the ratchet *baseline*, not the previous tag). `held` counts
releases carrying the value **including this one**, the same convention as
"ninth release without a fall" below.

| ratchet | v0.66.0 | v0.67.0 | delta | last changed | held |
|---|---:|---:|---:|---|---:|
| `known_open_pins` | 127 | **85** | **−42** | (this release) | 1 |
| `known_open_pinned_cases` | 505 | **158** | **−347** | (this release) | 1 |
| `selector_lines_code` | 20097 | 20224 | +127 | (this release) | 1 |
| `sel_dsl_rules` | 80 | 80 | +0 | **v0.59.0** | **9** |
| `selector_wildcard_arms_code` | 56 | 56 | +0 | v0.66.0 | 2 |
| `mirror_marker_files` | 60 | 60 | +0 | v0.64.0 | 4 |
| `mirror_obligation_files` | 24 | 24 | +0 | v0.58.0 | 10 |
| `mutants_untested` | 4 | 4 | +0 | v0.65.0 | 3 |

**RQ-67-PINDOWN (#242): the pin debt ends below where it began**, which it did
not last release — start 127, end 85, net −42, every one moved in the PR that
closed it. v0.66's waiver argument ("the debt did not grow, its *measurement*
did") was not invoked a second time; no new finding raised the count.

### Refuted

- **RQ-67-SUBTRACT (#242)** — `selector_lines_code` does not fall, and the
  reason is that **the named lever does not exist**. The plan reasoned from a
  manifest asymmetry (**15** i32 `_imm` rules — the plan said 16, and that was
  also wrong — against 0 i64) to hand-written i64 arms
  awaiting replacement. The i32 rules were paid for by a const fold that
  already existed; the rule increment deleted only the *emission*. **There is
  no i64 fold anywhere**, so there is nothing to delete, and building one would
  *add* selector lines. A sweep of all 60 rule-covered ops flagged four arms as
  still hand-emitting; all four are false positives that say "the only path" in
  their own comments — RQ-58-RETIRE and RQ-59-SUBTRACT already took this lever.

  This is the ratchet's **ninth release without a fall**. Both this plan and
  v0.66's named a target from an asymmetry in a manifest without checking the
  code the target lives in. The next candidate is named with its evidence, and
  its size is marked *unmeasured* rather than reported from a parser that had
  just been wrong four times.

### Deferred

- **RQ-67-ARCHMODEL (#1136)** — feature-loop steps 1-2 (spar AADL → WIT) N/A a
  **seventh** consecutive time. spar#445 (spar accepts property associations
  from undeclared property sets silently, rc=0) re-verified at cut on
  2026-09-16: still OPEN, last updated 2026-09-03. Generating WIT from a model
  spar will silently mis-validate would manufacture the unearned confidence
  this programme exists to prevent. The loop's own rule is that three N/As make
  a backlog item, not an exemption; this is more than twice that, and it is
  stated here rather than left green in an artifact nobody reads.

## [0.66.0] - 2026-09-10

**Watched, fixed, or deleted**

v0.65 asked what fraction of the code generator any oracle would catch being
wrong, and answered with a list: 21 defects, ten wrong-answer classes pinned
known-open, four mutants no oracle watches, four nothing reaches. v0.66's rule
was that every one of those gets exactly one of three dispositions and there is
no fourth. "Still pinned known-open" is not a disposition.

### The scorecard, unflattered

| metric | v0.65 | v0.66 | |
|---|---|---|---|
| `selector_lines_code` | 19896 | **20097** | +201; **eight releases since v0.58, not one fall** (21 waivers) |
| `selector_wildcard_arms_code` | 55 | **56** | +1 (2 waivers) |
| `known_open_pins` | 104 | **127** | rose against a baseline of 27, 3 waivers |
| `sel_dsl_rules` | 80 | 80 | unchanged since v0.59.0 — eighth release at 80 |
| `mutants_untested` | 4 | 4 | flat, deliberately |

Both "since" counts are derived, not remembered, and an earlier draft of this
table got each of them wrong. `sel_dsl_rules` last CHANGED at v0.59.0 (50 at
v0.47-v0.57, 74 at v0.58, 80 since) — counted over `coq/vcr_sel_rules.manifest`
at every tag, the file `claims.yaml` derives the pin from; the draft said
"thirteenth release". And `selector_lines_code` has risen at seven of the eight
releases since v0.58, not eight: v0.63 was exactly +0, so "never fallen" is the
claim the history supports and "consecutive rise" is not.

Every one of those +201 selector lines is RQ-66-BOTHWRONG's, and every one is a
real fix for a real miscompile. That is exactly the tension v0.58's correction
named: a rule is not done when it is proven, it is done when the hand-written
arm it replaces is DELETED. This release fixed hand-written arms rather than
replacing them, so the arm count grew.

`known_open_pins` went **104 -> 27 -> 127**. It CLOSED 77 wrong-answer pins and
ADDED 100 newly-measured ones, ending +23 above where it began. The pin debt did
not grow; its MEASUREMENT did — ten findings that previously had no oracle at
all now have counted pins. Three waivers, each bound to the value the tree
actually holds, record the rise rather than moving the baseline.

`mutants_untested` did not fall, and that was a decision. Reclassifying the four
UNTESTED records needs a suite replay that is invalid on a host without a bare
`python`, where the harness scores exit 127 as a KILL. Inventing a `killed_by`
nobody verified would have been the fabricated-evidence failure this release
exists to prevent.

What did move:

- **77 of 103 pinned parity entries — 567 of 622 assertions — went from a WRONG
  ANSWER to correct-or-refused.** (Corrected by this release's own cold review:
  the first published figure said "84 of 89 / 585 of 595", which contradicted
  the scorecard fifteen lines above it and was wrong in every term. Re-derived
  by `ast.literal_eval` over the parity `KNOWN` table at the v0.65.0 tag and at
  HEAD.)
- **`known_open_pins` recorded its first fall ever**, 104 -> 27.
- **Ten findings that had no oracle at all are now watched.**
- **Two new silent miscompiles found (#1240, #1241)** by EXECUTING the
  self-contained corpus images — compiled 400 times per survey run and never
  once run until this release.
- **The emulation floor rose 346751 -> 367759** on the released tree (three
  new `# ci-checks: emulations` declarations), re-derived by
  `oracle_wiring_check.py` and enforced as an EQUALITY, never summed by hand.

The compiler got materially more correct, the instruments got materially more
honest, and the subtraction metric this project installed as its own scoreboard
has not fallen once in the eight releases since v0.58. All three are true.

### RQ-66-DELETE (#242, #1238) — nothing deleted, and that is the result

All four "DEAD" mutants v0.65 offered as a deletion list are REACHABLE. Three
VFP-retry-ladder rungs fire under `--target cortex-m7dp`; the graph-colouring
arbiter's `literals > 0` fires on 171 of 203 modules under `SYNTH_GRAPH_ALLOC=1`.
"DEAD" was a property of the corpus CONFIGURATION — three soft-float `cortex-m4`
runs, no flag-on run — not of the code. v0.65's published "4 DEAD (deletion
candidates)" is false, 4 of 4; each ledger record now carries a `published_as`
field naming the false claim and where it appeared.

Deleting them could not have moved `selector_lines_code` regardless: that
ratchet's population is the `instruction_selector` family and all four sites are
in `arm_backend.rs`. Only ONE of the survey's five regions lies inside the
ratchet's population at all. `reach` became a subcommand and a CI gate.

### RQ-66-BOTHWRONG (#1210) — five classes, four root causes

- **#1210 and one slice of #1215 are the SAME defect**: `call` pushed a phantom
  operand-stack result for every callee regardless of arity, so a call to a VOID
  function corrupted every later depth-dependent operation.
- **#1211 was TWO independent bugs**, and the issue's own title
  ("call_indirect ignores the table index") was wrong: a register-liveness
  failure in `free_callee_saved`, and an extended-const decode gap in the
  element-segment offset reader. Confirmed fixed by THREE independent oracles —
  the parity table, the ARM corpus sweep, and the boot sweep, the last written
  against the pre-fix tree by a different lane.
- **#1214** an initialisation-contract gap: a declared-i64, never-written local
  invisible to dataflow-only width inference.
- **#1209 memory64 is REFUSED, not fixed.** The acceptance delta was NOT
  measured — the 805-module corpus is absent from the build sandbox — and is
  reported as unmeasured rather than estimated. Five real memory64 spec files
  move to `module_decline`; the census `arm: ok` 16 -> 15 is `load64.wast`
  alone, a module that previously compiled while computing wrong answers.
- **12 entries / 28 assertions stay pinned as live wrong answers**, across
  THREE issues, not one: #1215 (11 assertions, a branch used as a
  value-producing operand to another branch — one coherent unaddressed
  mechanism), **#1204 (15) and #1206 (2), both untouched by this release**. The
  first published residual said "5 entries / 11 assertions" and named only
  #1215; #1204 and #1206 still compute wrong answers and were undisclosed.
  Caught by the cold review. The parity table's full residual is 26 entries /
  55 assertions; the remaining 14 entries / 27 assertions are the
  `#539-grow-fails` envelope — `memory.grow` legitimately failing in a
  fixed-SRAM image — not miscompiles.

### RQ-66-UNWATCHED (#1207/#1229/#1230/#1231) — the fourth disposition

Auditing the plan against its own rule found four findings with none of the
three dispositions: no oracle, no CI assertion, no pin, no test, present only as
issue prose. Each now has a red-first pinned oracle, 58 pins.

- **#1230's verdict: the allocator is wrong, the validator is right.**
  VCR-RA-003 caught a genuine constant-materialization bug at a control-flow
  join, proven with a poisoned-register replay. RQ-66-BOTHWRONG then fixed 2 of
  its 5 declines — the two whose functions contain a call — and the other three
  are byte-identical, verified 220/220.
- **#1207 and #1229 share one missing capability** but close very differently:
  #1229 fully, #1207 only 1 of 13.

### RQ-66-WATCHED (#1189) and RQ-66-POTENCY (#1189)

Four oracles written to the survey's own UNTESTED mutants, each proven red on
its recorded mutant before wiring. The **silent-subset rule is mechanized for
the first time** (`is_loud_effect`), reproducing the published **27 %** exactly
from the v0.65 cold review's own written rule — loud is a property of the
MUTANT's corpus effect, not of which oracle caught it. The review's named 25 %
alternate, hinging on one borderline record, is pinned beside it. Two
independent attempts to re-derive that figure had failed before the rule was
found; the number was never wrong, its definition simply did not travel with it.

`mutation_survey.py` now REFUSES to start when any suite step is unrunnable
rather than scoring exit 127 as a KILL, and locks the sampling frame on first
draw so a later read cannot overwrite it with argparse defaults.

### RQ-66-VARVE (#1236) — RECORDED, a disposition the rule did not have

The pin rotated to layer 2026.09.2 with a re-derived digest and a >=0.33.0
client floor. Making one CI job dispatch through it surfaced a real cross-job
PATH-shadowing hazard on the self-hosted runners — and five real runs showed it
is NON-DETERMINISTIC, the same runner shadowed once and clean once. An
exact-match gate on that observable would be flaky, and a flaky gate is worse
than either a hard red or a clean green. So it reports rather than gates, with
the known observation pinned: **RECORDED, not WATCHED**, and nothing in CI
drives that pin toward zero. Closure needs a runner-side change.

### Known residuals this release does NOT claim to have closed

- #1215's five remaining entries (11 assertions).
- #1207 closes 1 of 13.
- #1230's allocator bug is WATCHED, not FIXED.
- The varve PATH-shadowing hazard is RECORDED, with no CI pressure toward zero.
- **RQ-66-ARCHMODEL defers a SIXTH consecutive time** on spar#445, re-verified
  OPEN at cut on 2026-09-10. The feature loop's own rule is that three
  consecutive N/As make a backlog item, not an exemption (#1136). This is twice
  that.
- **#1250**: `status_evidence` exits 0 with an artifact whose work SHIPPED still
  marked `proposed` — R3 cannot see a `manual:` done-when, R4's subject
  convention no longer matches this repo's commit style, and R10 passes anyway.
  Found while deriving these release notes.
- **#1243**: a CI floor written `[4-9][0-9]*` meant "first digit 4-9", not "at
  least 4", so it reddened when the pinned subset GREW past 9. Fixed here.

## [0.65.0] - 2026-09-09

**How much of this is correct by accident?**

v0.64 ended with a silent miscompile found by a lane *strengthening an oracle*,
not by anything failing — it survived because the then-arm was correct by
accident. That raised the question nobody here had asked: **what fraction of the
code generator is covered by an oracle that would notice if it were wrong?**

v0.65 answers it, and the answer arrived with a bill attached.

### The number

**19 % of byte-changing mutants survive** — 4 of 21, seed 1189, 38 mutants drawn
from 1,538 candidate sites across five anchor-located selector regions, relative
to a NAMED suite. All three red-first controls were KILLED, without which the
rate would measure nothing. Survivors classified 4 UNTESTED / 4 DEAD / 5
EQUIVALENT / 2 UNRESOLVED — only the first is a gap; the DEAD four are deletion
targets and give the subtraction ratchet its first principled target list. The
rate is an **upper bound**: more oracles can only kill more.

### 21 defects, all from this release's own work, none from a user report

| n | source |
|---|---|
| 12 | **RQ-65-PARITY** — the first EXECUTION of the spec suite through both shipped selectors (#1203-#1215) |
| 4 | **RQ-65-ALIASCLASS** — the home-register write audit (#1221, #1222, #1223, #1226) |
| 4 | **RQ-65-MVPCORE** — the census re-derived on the executed path (#1225, #1229, #1230, #1231) |
| 1 | coordinator review — a CI comment claiming a gap was closed (#1217) |

**20 came from running something new, one came from reading something old.** No
oracle would ever have flagged #1217, because prose is not in any oracle's corpus.

### What the instruments themselves got wrong

The theme turned on the measuring apparatus more than on the compiler:

- the spec-suite census compiled `.wast` through a path that types every parameter
  i32, so `i64.add` on two i64 params summed the two halves of the SAME argument —
  `exit 0`, counted `ok` (#1225). "MVP core 14/114" was wrong in BOTH halves;
  re-derived on the executed path it is **12/80** on arm, and the reach increment
  shipped alongside it gained **zero files**, reported as zero.
- `SYNTH-ARCH-LOUD-DECLINE` pinned "declines loudly" to a function in the DECODER
  while the failure was one layer down in lowering — green by construction.
- the home-register audit's first full-corpus run produced 12 hits, ALL walk
  defects; fixing them exposed that `vfp_defs` claimed calls do not clobber
  s0-s15, so a MISSING caller-save restore would also have been invisible.
- `DELIVERY_FLOOR` sat at 28 against a live 67 and passed at EXACTLY its floor on
  a checkout missing 39 of 67 delivery commits (#1183).

### RQ-65-PARITY (#197) — the second engine we already shipped, used as an oracle

synth ships TWO ARM selectors — the optimized `ir_to_arm` path and the direct
`select_with_stack` (#197 forces the latter for `--relocatable`) — and had never
compared them. `scripts/repro/selector_parity_197_differential.py` now compiles
every spec-corpus module on BOTH, boots both images through their own shipped
`Reset_Handler` under unicorn, and compares against wasmtime.

First run, MEASURED at authoring: **328 modules both-accepted, 19,145 assertions,
11 defects** (#1204-#1215), each pinned by exact (file, module, function, kind)
count so a fix MOVES the pin and the pin moving is the evidence. #1203 — the
startup seeding R11 with the raw SRAM base while compiled code addressed wasm
byte 0 — was fixed in the same PR. The CI gate pins a SHAPE and FLOORS rather
than these counts (`>=1000 assertions over >=100 modules`; script floors 300 /
14,500), so the corpus can grow without churning a pin. The reference engine is
pinned (`wasmtime==48.0.0`, `unicorn==2.1.4`): exact-count pins are
engine-version dependent, which the first CI round proved by disagreeing with a
lane's local wasmtime 46.

### RQ-65-FUNCN (#1180) — symbol binding lives in the shared ObjectPlan

aarch64 emitted every `func_N` as `STB_GLOBAL`, so two synth objects could not be
co-linked: both defined `func_0`. Binding now lives in v0.64's shared
`ObjectPlan`, closing ELF and Mach-O together rather than implementing
locals-first twice (#656 did it for ARM). The collision class was wider than
`func_N` alone — `__synth_globals` and `__synth_func_table` had it too.

Verified by a real linker, not by reading: two objects each containing `func_0`
link with `ld.lld -r`, both instances `STB_LOCAL`, only the exported names global.


### RQ-65-ALIASCLASS (#1189) — the home-register alias class, enumerated on all four legs

`local.get` of a register-homed local pushes THE HOME REGISTER uncopied; #677,
#989 and #1189 were three consumers that wrote it, each a silent wrong answer
found one at a time. This artifact asks how many others exist and answers
mechanically rather than by re-reading selector arms:

- **Static audit, ARM direct selector** — `synth_synthesis::home_alias`: an
  exhaustive (222-variant, no-wildcard) register-writes table for `ArmOp`
  plus a loop-back-edge-extended liveness walk, run inside
  `select_with_stack` under `SYNTH_HOME_ALIAS_AUDIT` (byte-invisible
  otherwise). Any write to a live local's home other than its own set/tee or
  a straight-line-to-epilogue `return` move is a loud decline naming the
  instruction. Swept over the pinned spec testsuite + local corpus on
  {relocatable, self-contained} x {cortex-m4, cortex-m4f}, submodule present:
  **8,317 functions, 8,776 homes, 261,440 instructions on 1,045 (module,
  leg) pairs, 0 hits**; the same audit on the pre-#1190 compiler flags
  exactly #1190's 10 wrong functions and none of its clean ones
  (`home_alias_audit_corpus_1189.py`, job `home-alias-audit-1189`). The
  first run over the FULL corpus (the lane's 4,628/2,372 figures were a
  suite-only run — the script's corpus root resolved one level too shallow)
  reported 12 hits, all false positives of the walk, fixed in the walk: the
  inline epilogue `pop {r4-r8, pc}` restores a promoted local's r4 and
  returns in the same instruction (8: mid-function `return`, function-level
  `br_if`), and the caller-save restore `vldr s0, [sp, #n]` of an f32 home
  after a `bl` (4) — the audit had not stated the AAPCS VFP caller-saved
  clobber (s0–s15) on calls, so the clobber was invisible and its restore
  looked like the write. Calls now carry the clobber (a missing restore is
  a hit; none on the corpus) and the save/restore round trip is proven on
  the stream; each fix's negative variant reproduces exactly its own shape.
  POTENCY is wired, not remembered: the sweep's self-test plants one
  synthetic home write per function of three fixtures
  (`SYNTH_HOME_ALIAS_AUDIT=verbose,plant`, `home_alias::plant_probe`) and
  EXACTLY the pinned number must decline per (fixture, leg) — 192 planted
  writes reported, 0 without the plant — so a detector that goes quiet is
  red, not green. The selector's audit hook collapsed to one call into
  `home_alias.rs` (`selector_lines_code` 19945 -> 19896).
  - **#1226 (open; mechanism CORRECTED, pinned red-first)** — surfaced BY
    the #1222 fix as 16 audit hits on the 64-bit bulk-memory `checkRange`s.
    Not the merge: the synth-cli `.wast` driver path threads NO declared-
    width tables (`Vec::new()` for params/returns i64/f32/f64, "WAST fixture
    suite is i32-only"), so on ANY `.wast` — single-module too — an
    i64/f32/f64 param or result whose width body inference cannot recover
    is homed as i32 (`second3` as `.wat`: `mov r0, r2; mov r1, r3`; as
    `.wast`: `mov r0, r1`). A mis-HOMING this audit cannot see as a write
    (it trusts the selector's home table); the 16 hits were a symptom the
    `declared_wide_params` gate removed by changing the emission, not the
    walk. Pinned red-first on the `homes=` count of the same module text as
    `.wast` vs `.wat` (6 < 8 relocatable, 4 < 8 self-contained), flipped by
    the fix. CONSEQUENCE: the #1222 pair-write is gated on the declared
    width, so on `.wast` input it never fires — the spec-suite functions the
    #1222 entry names are NOT fixed by it and stay wrong until #1226 is.
- **Execution oracle, four legs** — 117 consumer-family functions (i32, i64,
  promoted-local) re-reading their homes after every op, on ARM relocatable,
  ARM self-contained (the optimized selector aliases too), RV32 and AArch64;
  expected values from wasmtime; declines pinned per leg EXACTLY
  (`home_alias_class_1189_differential.py`, job
  `home-alias-class-1189-oracle`, 1,629 emulations). Its first run on main
  found **three silent wrong answers**:
  - **#1221 (fixed)** aarch64 `i32.rotl`/`i64.rotl` negated the count IN
    PLACE — the #776 fix's "now-dead register" is a param's home in a leaf
    function, so the param read back as `-count` (`rotl(a,b)+a+b` returned
    `rotl+a-b`). A param count is now negated into a scratch chosen with
    `n`, `k` and `dst` held live; a temp count keeps its bytes.
  - **#1222 (fixed)** the direct selector's `local.set`/`local.tee` of a
    register-homed **i64 param** wrote only the LO half, at `index_to_reg(i)`
    rather than the AAPCS pair, with the #989 alias snapshot reserving only
    `val_lo`. Every leaf function that assigns an i64 param was affected —
    including spec-suite functions the census counted as compiled
    (`fac.wast fac-opt`, `loop.wast while`, `local_set/local_tee.wast
    type-param-i64`, the 64-bit bulk-memory `checkRange`s). Fixed by
    `write_i64_param_home`: both halves, at the `local_to_reg` home, ordered
    for partial overlap, both halves of the value reserved — for
    `.wat`/`.wasm` input. The `.wast` instances just named are NOT fixed:
    see #1226 below (their declared widths are empty, the arm never fires).
  - **#1223 (open, pinned)** the optimized path folds `(x - x) + x` to the
    constant 0 — an IR fold/DCE defect, not an alias; its recorded wrong
    value is pinned in the oracle until the fix flips the pin.
  The oracle keeps main's own objects for the five affected (module, leg)
  pairs as a permanent red half (10 pinned wrong vectors reproduce every
  run). Byte-identity of the two fixes over 1,419 compiles / 10,725
  functions: 58 changed, every one an aarch64 `rotl` function or an ARM i64-
  param set/tee; 0 newly declined, 0 newly accepted.
- **Structural pins for the clean legs** — RV32 params COPY on `local.get`
  (the accident of implementation, now a test a future "alias params on the
  vstack" change must get past) and a promoted `s8` is written only by its
  own set and the epilogue; AArch64's temp pool is disjoint from x0..x7 and
  21 families never write a param home; the optimized path's local vregs are
  never freed (18 families walked with the same `gp_defs` table).
- The full per-leg, per-consumer table with each site's disposition and the
  stated bound of the search: `docs/analysis/HOME_REGISTER_ALIAS_CLASS_1189.md`.

### The floor that could lose half its history and stay green (#1183, RQ-65-FLOORSHAPE)

`status_evidence_check.py` guarded its own scan population with two hand-pinned
lower bounds, and both had only ever lagged: `DELIVERY_FLOOR` sat at **28
against a live 67**, `PROGRAMME_FLOOR` at 379 against 408. Measured on `main`:
a `git clone --depth=79` kept the gate **green** while dropping 39 of the 67
delivery commits — every one from v0.56 through v0.61. (The issue's canonical
`--depth=30` case was already red on the old gate — 4 hits — so the
demonstration was run at the depth where the old gate was actually blind.)

Equality at HEAD, the RQ-63-FLOOREQ / RQ-64-SCOPEGAP fix, was measured and
rejected for these two: across v0.56.0..v0.64.0 the delivery count moved **65
times in 11 release intervals** and the programme count 31 times (against the
2-in-7 that made equality cheap for `STALENESS_CITATIONS`), so it would cost a
`claims.yaml` bump in essentially every delivery PR.

What ships instead pins the part of each count that is **constant between
releases** — delivery commits reachable from the previous minor's tag,
artifacts in the tree at that tag — as an equality **re-derived from git on
every run** (`ANCHOR_TAG = "v0.64.0"`, 67 / 401): a shallow checkout, a missing
tag, or a regex/glob that finds less than the tag held is red; the live floors
are *derived* from the anchor, so slack is one release's growth instead of
unbounded; and the anchor must be the release window's own previous tag (one
minor of lag warns with the lines to paste, two is red), so the once-per-release
move is forced rather than remembered. The programme count additionally gets
per-file rules (P3: every yaml under `artifacts/` is one the glob scans; P4:
every scanned yaml contributes an artifact) because a sum floor structurally
cannot see one file going invisible. Red-first transcript, churn table and
mutation counts: `scripts/repro/floorshape_1183_gate.md`.

### RQ-65-DECLINE (#1208) — silent wrong answers on the optimized path become loud declines

Three optimized-path miscompile classes that RQ-65-PARITY found by EXECUTING
the spec suite — every one exit 0, no warning, no decline — now decline to the
direct selector with a machine reason, in the #120/#372/#374 pattern:

- **#1208** the nine narrow i64 memory forms (`i64.load8/16/32_{s,u}`,
  `i64.store8/16/32`). The six loads lowered to an EMPTY body (`bx lr`); the
  three stores computed the value and DROPPED the store. The #372 guard had
  fixed the same failure for the full-width pair and its own comment
  predicted this one ("it would drop them to a stub"). 90 spec assertions
  (`address.wast` m1) wrong -> `ok`.
- **#1213** an i64 `select` (register-pair operands): `Opcode::Select` moves
  one register, so the result was a stray half of the first operand.
- **#1205** a value-`if` with simple arms and a COMPUTED condition: the
  select rewrite moved the condition past the arm values, so it compared the
  constants and selected between the condition's operands (`check_jam`
  returned its first parameter for every input). Correct only when the arms
  happened to be those operands.

Every optimized-path-only defect from RQ-65-PARITY is classified, each by the
bytes and executed result for its own shape: (a) decline sufficient — #1208,
#1213, #1205, landed; not decline-shaped, left pinned with a measurement —
#1204 (an unsaved R9-R11 write: the covering predicate diverts 0.9 % of
optimized functions on the spec corpus but 5.3 % on the repro fixtures, and
those are the memory-heavy shapes the optimized path exists for; the fix is
the prologue save) and #1206 (a loop-carried non-param local whose class
boundary is not statable: `sum_to_n` has the same shape and is correct).
Wrong on BOTH selectors and not this artifact — #1209/#1210/#1211/#1214/#1215
stay pinned; #1207 is an acceptance bug.

Reach: no module and no function newly declines in any configuration (the
fallback is per-function and the direct selector accepts every re-routed
function): 205 repro inputs x 3 ARM configs, the parity corpus (optimized
routing 1267 -> 1211, byte-differing functions 1479 -> 1423)
and the local real modules (221 loom/kiln/relay inputs — default config 37 identical / 0 differing / 0 newly declined (184 decline on BOTH binaries: import-carrying modules need `--relocatable`), `--relocatable` 23 / 0 / 0 (198 both-declined); function and fallback counts equal on both binaries). Byte identity: every module without one
of the three shapes is byte-identical in all three configurations; the one
fixture carrying narrow i64 ops (`mem746_wide_static.wat`) changes exactly its
three narrow-op functions plus one `Reset_Handler` immediate that tracks the
grown `.text`.

The structural finding: `SYNTH-ARCH-LOUD-DECLINE` was green while the sentence
it guards was false — its evidence was `fn is_intentionally_ignored` in the
DECODER, one layer above the lowering that emitted `bx lr`. It is re-pointed at
the lowering layer (the exact count of optimized-path decline sites, and the
exact count of pinned optimized-path wrong answers in the parity oracle), with
sensitivity proved by mutation and the ARCHITECTURE.md sentence now stating
how it is enforced and what remains pinned.

### How much of this is correct by accident — measured by mutation (#1189, RQ-65-MUTANTS)

The v0.65 headline number. #1189 survived every oracle because the then-arm
was correct by accident; nobody had measured what share of the code
generator's emitted-code DECISIONS the apparatus (~19,740 selector lines, 190+
repro scripts, 61 CI jobs, 645 Qed) would catch being wrong. Now measured:
`scripts/mutation_survey.py` flips one decision at a time (register swap,
condition inverse, dropped `Mov`, immediate +1, guard negation, bound
off-by-one), rebuilds, triages by emitted bytes over 200 corpus modules × 3
ARM configurations, and runs a suite DERIVED from `ci.yml` (five named
execution-oracle jobs + `cargo test --workspace`) only on mutants that
changed bytes. **Sampled 38 mutants (seed 1189) across five anchor-located
regions supplied by RQ-65-PARITY; 6 uncompilable, 32 compiled, 21
byte-changing: 17 KILLED (**2** by an execution differential observing a
WRONG VALUE against wasmtime, 8 by unit/integration tests, 2 by frozen-byte
goldens ONLY, 1 by a compiler hang, and **4 by the compiler REFUSING or a
non-vacuity floor firing**) and 4 of 21 byte-changing mutants survived —
19 % survival, an UPPER bound under the full CI board** (a broader suite
cannot un-kill a mutant).

  **"81 % caught" means CI GOES RED, not "an oracle noticed wrong code."**
  Restricted to the **15** mutants that changed bytes SILENTLY — no decline,
  no panic, no floor — **4 survive (27 %)** and an execution differential
  caught only **2**. The apparatus is better at noticing that the compiler
  stopped than at noticing that it lied. Corrected here from the v0.65 cold
  review, which found the original wording counted refusals and floors as
  execution differentials. The 11
byte-identical mutants are classified by a reach probe: 5 EQUIVALENT, 4 DEAD
(deletion candidates for the subtraction ratchet), 2 UNRESOLVED and declared.
Three red-first controls (the #1189 copy disabled; the select operands
swapped; the startup R10 seed written into R9) all came back KILLED — and
the third only by frozen-byte goldens, because no execution oracle in the
suite boots the shipped `Reset_Handler`. The four survivors are enumerated
with their exact diffs in `docs/status/MUTATION_SURVEY.md` (an `ir_to_arm`
result `Mov` dropped; the `I32Eq` residual compare inverted on the direct
selector; R2 removed from the AAPCS dead-at-return set; the startup
data-copy count register moved) — that list is what v0.66 is scoped from.
The instrument's discrimination is CI-pinned without re-running the survey:
the `mutation-survey-discrimination` job replays the ledger's `ci_subset`
(3 controls that must die by their recorded killer, 4 non-killed mutants
whose byte-triage and reach verdicts must reproduce) and the eighth
`kind: ratchet` pin, `mutants_untested`, is a ceiling over the committed
ledger `docs/status/mutation_survey.json`.

### RQ-65-MVPCORE (#1017) — the MVP-core row, re-derived: 14 / 114 was measured on a path nothing executes

**Delta stated plainly, per backend, on the corrected 80-file MVP-core set:
arm 13 → 12 `ok`, riscv 10 → 9, aarch64 18 → 18. The reach increment that
landed alongside moved ZERO files.** The number went down, and every move is
a refusal of an object that was wrong or the first real compile of one the
old path had mis-typed.

- **The instrument measured the wrong object (#1225).** `synth compile
  file.wast` — the census's invocation — took the multi-module MERGE branch,
  written for synth's i32-only fixture suite, which handed the backends empty
  data segments, empty globals, i32-only signature tables and a default
  aarch64 substrate. Measured on one module compiled as `.wast` vs `.wat`:
  the `.wast` image had no data bytes and a `Reset_Handler` that never wrote
  R9 while `get_g` was `ldr.w r4, [r9]` in both; `tests/wast/i64_arithmetic
  .wast`'s `i64.add` on two i64 params was lowered as `adds r3, r0, r1` —
  param 0's low half plus its own high half. Exit 0, counted `ok`. The
  execution oracle (`selector_parity_197_differential.py`) compiles per-module
  `.wat` — the other path — so v0.63's `14 / 114` was a property of objects
  no oracle runs (the shape #1217 asks to sweep for).
- **Fix, oracle first:** a single-module `.wast` now compiles on the
  single-module path, gated byte-for-byte against its module compiled alone
  by `scripts/repro/wast_single_module_path_identity_1225.py` (wired into the
  `Spec Suite` workflow; red on the pre-fix driver — arm 49 / riscv 33 /
  aarch64 56 of 140 mismatched — 140 / 140 / 140 identical after). The
  multi-module merge REFUSES a module carrying active data segments, accessed
  globals or an i64/f32/f64 parameter or result, naming the count (the
  #1041/#1046 shape).
- **The denominator was wrong too:** 31 multi-memory-proposal twins
  (`address0`, `load0..2`, `memory_size0..3`, `data0/1`, `imports0..4`, ...,
  content-verified at 2..21 memories per module) and 3 relaxed-SIMD lane
  files sat in MVP core because the family regexes predate the Wasm 3.0
  merge (and `^data\b` cannot match `data0`). MVP core is 80 files;
  `multi-memory` is a family row now. v0.63's top arm blocker (17 files sole)
  was a multi-memory decline mis-filed as scalar-core.
- **Reach increment, oracle first — start-function invocation on the
  self-contained Cortex-M image** (the #1046 follow-on): `Reset_Handler` BLs
  the `(start ...)` function after the data copy and the R9 table, before the
  entry `BLX r0`; the closure is seeded with it. The parity oracle stopped
  declining start modules and gained a floor that was RED on the compiler
  before (4 start modules seen, 0 both-accepted) and is green after (2
  both-accepted and booted, 10 assertions ok, 0 divergences — `get` observes
  three `inc`s from the start function on both selectors and in wasmtime).
  File-level delta on the census: **zero** on all three backends —
  `start.wast`/`annotations.wast`/`binary.wast` are multi-module and
  `start0.wast` is a multi-memory twin — exactly the file-vs-module gap v0.63
  said to measure rather than predict. `--relocatable`, an ET_REL degradation
  via imports, an imported start, the single-function path, RISC-V and
  AArch64 (neither emits a startup) keep the #1046 refusal.
- **Declined with measured reasons** (`docs/status/SPEC_FAMILY_CENSUS.md`
  carries the ranked table): GI-FPU-002 f32/f64 is the census's no-FPU target
  (17 / 22 on `cortex-m7dp` vs 12 / 21); the 22 multi-module files the merge
  now refuses are the next lever (per-module compilation, a census-shape
  change); `call_indirect` self-contained dispatch stays silicon-gated (#717);
  multi-memory in a self-contained image is a multi-memory decline (#1145, no
  memory-k oracle). Filed: ARM "stack underflow" on VALID modules (6 files /
  74 functions, 0 sole, #1229), `VCR-RA-003 JoinValueNotAvailable` (a caught
  would-be miscompile, #1230), aarch64 GP/FP operand-class confusion (#1231).
- Census pins moved with the measurement: whole-suite `ok` 22 / 12 / 27 →
  16 / 9 / 21, at-least-one-export 84 / 74 / 57 → 47 / 43 / 47 (README,
  FEATURE_MATRIX template, claims.yaml, `FAMILY_OK_PINS` together); the
  VCR-MEM-002 `multi-memory (#406)` decline family, reaching the census for
  the first time, is classified by its tag; the summed emulation floor is
  unchanged (the new oracle declares a `compiles` floor, which that sum does
  not include).

### The subtraction metric went the WRONG WAY, and this release says so

v0.58's correction was that a verified rule is not done when it is proven, only
when the hand-written arm it replaces is DELETED — so the metric became
subtraction, CI-pinned so it can go the wrong way visibly. Measured at the
v0.64.0 tag against this tree, parsed from `claims.yaml`:

| metric | v0.64.0 | v0.65.0 | delta |
|---|---|---|---|
| `sel_dsl_rules` (must **RISE**) | 80 (0 waivers) | 80 | **+0** |
| `selector_lines_code` (must **FALL**) | 19740 (17 waivers) | 19896 (20) | **+156** |
| `selector_wildcard_arms_code` (must FALL) | 55 (1) | 55 | +0 |

**The selector grew 156 lines across three new waivers and the verified-rule count
did not move.** That is the wrong direction on the metric this project holds
itself to, and the ratchet worked as designed: every one of those lines needed a
waiver naming the value and the reason, in the PR that caused it. One waiver moved
the number DOWN — 19945 to 19896 — when an audit hook collapsed to a single call.

What the growth bought, so the trade is legible rather than excused: two silent
miscompiles fixed (#1221 aarch64 `rotl` negating its count in place, #1222 an i64
param's `local.set` writing only the low half in every leaf function), and a
home-register audit watching 7,191 functions across four legs with a wired
potency probe. No verified rule was added, so no hand-written arm was deleted. By
the standard v0.58 set, that is the finding.

### Deferred

**RQ-65-ARCHMODEL (#1136)** — spar#445 re-verified AT CUT TIME and still OPEN
(last updated 2026-09-03). An external blocker in another repository; generating
WIT from an AADL model spar will silently mis-validate would produce exactly the
unearned confidence this programme exists to prevent. Fifth consecutive N/A for
the same reason, filed rather than waved.

Its second half was discharged and found a live defect: `loop_conformance_check`'s
steps-1-2 slot matched the first programme-scoped artifact rather than the release
under test — for a v0.65 run it returned RQ-63-ARCHMODEL, two releases back, while
v0.65's own artifact was invisible for want of a tag. The recurring N/A could have
lapsed entirely with the slot green forever. Fixed in #1224, release-scoped, with
an older match returned marked `stale` so the caller fails loudly naming it.

### Falsification

If a mutation this survey records as KILLED ever survives its recorded killer, the
`mutation-survey-discrimination` job fails and the 19 % is void. If the home-register
audit's planted-probe count (192) changes, the instrument moved. If the two shipped
selectors stop diverging exactly where `selector_parity_197_differential.py` pins
them, a pin moved and must be explained. All three are CI-pinned; none is asserted
in prose alone.

An acceptance cost is stated where it is measurable: #1232 makes the multi-module
`.wast` merge REFUSE modules it would mis-handle, and the home-register audit's
corpus shrank with them — 1045 to 940 (module, leg) pairs, 8317 to 7191 functions.
That is decline-honesty's bill, and it lands on a correctness oracle's population.

## [0.64.0] - 2026-09-07

**The number you plan from.**

The theme was the ranked histogram a release is scoped from — and the release
found that the instrument was wrong in a way that had already shaped a previous
plan. But the most important thing v0.64 did was not planned at all: while a
lane was *strengthening an oracle*, it found a **silent miscompile on `main`**,
and that outranked everything else in the queue.

Scope grew 9 → 10 artifacts mid-release for that reason. Nine closed, one
deferred with its reason recorded.

### The unplanned finding — a silent wrong answer (#1189, fixed in #1190)

An `if`/`else` join register could **be** a register-homed local's home
register, so the join `mov` overwrote the local:

```
 c: mov  r0, r1      ; join writes r0 — which IS local 0's home
 e: adds r2, r0, r0  ; local.get 0 + join, BOTH r0
```

`f(0)` returned **18** where wasmtime returns **9**. Exit 0, no decline, no
warning.

**Why it survived:** the *then*-arm is correct **by accident** — `r0` already
holds the value the join wants, so the aliasing write is a no-op on that path.
Every test taking the then-branch, or not re-reading the local after the join,
passed cleanly.

**How it was found:** not by a failing test. A lane strengthening the #1097
oracle had its own first `if`-lowering inherit the same defect, and the sharper
oracle caught it red. The base binary was only examined because of that.

The blast radius was measured **before** anything was fixed (18 shapes × 4
legs), and it corrected the issue's original scope **twice, both times wider**:
the self-contained path is affected wherever the optimized selector declines and
falls back; the class covers i64 params (both halves), nested ifs, and
if-inside-block/loop. Clean rows were pinned with their *structural* reasons, so
"these happen to work" became "these work for a stated reason a test watches".

The fix copies a then-result into a fresh temp when it is a live local's home.
Cost: one `mov` (+2 bytes i32, +4 i64). Byte-identity over **467 modules**: only
the two new fixtures differ, 0 newly declined, 0 newly accepted, zero allocator
cost. The oracle keeps **main's own wrong bytes** as a permanent red half
(14/149 divergent, each named) alongside the live half, so a regression cannot
quietly restore the old behaviour.

**Forward-looking, and the best thing in the release:** RV32 has the same
`mv rd_then, rd_else` join and is clean **only because `local.get` copies**. A
future RV32 "alias params on the vstack" byte win would recreate this exact
miscompile — and the oracle's RV32 legs now guard it. A trap set for an
optimization nobody has written yet.

### The instrument was wrong (#1159)

The census blocker histogram masked decimal payloads but not hex, so
`immediate 0x624` and `immediate 0x5dc` were separate rows while their decimals
collapsed. A cause with a varying payload was systematically **under-ranked**.

Measured on arm: `encode_operand2` non-rotated immediate went **4 modules at
rank 5 → 9 at rank 3**, overtaking two other causes — in the very table v0.63
was scoped from. More than 2× understated. riscv and aarch64 were identical
before and after.

Three distinct loss mechanisms are now named and separated: the **cut** hides
rows, **fragmentation** misranks them, and **transcription** drops them outside
the tool (v0.63's doc listed 7 of 12 rows). Only the second was the tool's.

### Reach: the container, not the ISA (#242)

- **arm64-Linux** was true by accident and is now claimed and gated: the
  `--relocatable` object is linked by a real host linker and **executed** —
  natively on `ubuntu-24.04-arm`, under qemu-user, and under unicorn — against
  wasmtime-first values, with red-first controls that refuse an `EM_ARM` object
  and an `elf_x86_64` emulation *by name*.
- **Mach-O** now emits an `MH_OBJECT` for `CPU_TYPE_ARM64` that Apple's `ld`
  links and macOS executes 17/17 vs wasmtime. Both containers render **one
  `ObjectPlan`**, so for everything the plan carries — text, data, symbol order,
  values and placement, relocation targets — a second writer cannot disagree.
  The `.text` bytes are literally identical in both containers (the oracle
  derives the count on each run; it reported 144 on the release tree).

  **Scoped honestly, after the cold review:** the plan does **not** carry symbol
  *binding*. `elf.rs` hard-codes `STB_GLOBAL` and `macho.rs` marks every symbol
  `N_EXT` independently, so a #1180 fix applied to one writer alone would make
  them diverge with nothing structural preventing it. Calling this "the
  structural answer to #1180" was an overstatement — #1180 *is* binding, which
  is the one thing the shared plan does not cover.

### Gates that could not fail, and one that caught its author

- **#910 (FLOORPROSE):** a live pinned value could be restated in artifact prose
  where nothing checked it. The new rule derives the live floor from `ci.yml`
  and fails on any release artifact restating it — proven in three directions,
  including **blinding the rule** (renaming the gate flag), which makes it
  *fail* rather than report a clean tree. And a fourth nobody constructed: **the
  rule fired on its own author**, because the obvious way to write the
  artifact's `verified-by` quoted the live floor.
- **#1085 (SCOPEGAP):** 293 unscoped artifacts. Two counts, distinguished here
  because an earlier draft blurred them (cold review): the rule's red-first run
  flagged **23 undated citations across 13 artifacts**; of those, **nine** are
  the shape the artifact is named for — one acceptance title plus **eight**
  artifacts restating the repo's own proof counts as undated present-tense fact,
  six months stale behind a green gate. Now pinned as an **equality** after the churn was measured (two
  moves in seven intervals), so drift in either direction is a visible diff.
- **#1057 (CFOBLIG):** the WASM half of the Block/End obligation landed
  (630 → 645 Qed, zero new admits, nothing named `*_correct`), and the ARM half
  was **deliberately refused**: the fragment that *is* statable against today's
  `ArmSemantics` would have been green across every closed control-flow
  miscompile (#483, #500, #509, #740, #930). A proof that passes over five known
  miscompiles is misleading evidence, not weak evidence. The obstruction is
  stated and kernel-pinned instead. It also pinned a falsehood the model already
  asserted: that a counting loop's body runs once.

### Dependencies: a hold that finally caught something (#965)

The MINORHOLD rule *did* have an exit — "merge by hand once the full suite is
green" — but it said nothing about **the tree the suite ran on**, which is what
made it unusable. Three things were added: base freshness is part of "green";
the refresh mechanism can be **permanently** gone (merging main *into* a
dependabot branch destroys the ability to freshen it); and a bump nobody
evaluates needs a disposition, because "still open" is not one.

Three bumps landed, each with its reason recorded. The fourth (z3 0.20.2 →
0.21.0) is **undetermined**, and the story I first published about it was wrong.

**Retracted before the tag, by this release's own cold review.** I closed that
bump as "breaks the required Bazel build", attributing it to `z3-sys` linking the
system libz3. `crates/BUILD.bazel:167-170` says there is **no z3-sys in the Bazel
graph at all** — the mechanism I described could not occur. The actual failure
was a **504 Gateway Time-out** fetching `bazel-skylib`; Bazel never compiled
anything and the log contains zero occurrences of "z3". My "three siblings on the
same base" was also wrong; their merge-bases differed.

The job logs were not retrievable through the API, and rather than record the
honest verdict — *unattributable, needs a re-run* — I reasoned from the job's
**name** plus a plausible mechanism and wrote it up as measurement. This repo
already has a "read the failure name, not the count" rule; the correction is that
it extends to the failure's **content**, and when that is unavailable the answer
is "unknown", not an inference.

**RESOLVED IN v0.65, and the answer is the opposite of what I first published.**
Two further things went wrong before it was settled, both recorded rather than
tidied away: `@dependabot recreate` on a **closed** PR does nothing, so the
"sent for recreate" written here was itself an unkept promise — a smaller
instance of the same defect. The bump was therefore raised by hand (#1202) with
**no prediction attached**, and CI answered: `Bazel Build & Proofs` **pass**,
`Z3 Verification` **pass**, 9/9 required, zero failures. **z3 0.20.2 → 0.21.0
does not break the Bazel build**; the 504 fetching `bazel-skylib` was the whole
story. It is merged.

So the hold has still never caught a breaking 0.x-minor. The rule remains
unfalsified — which is the honest state, and is why claiming otherwise mattered.

### The subtraction metric moved the wrong way (#242)

Stated because the North Star says it must be, and an earlier draft of these
notes omitted it — found by the cold review.

`selector_lines_code` went **19227 → 19740 (+513)** against a baseline of 17897
that the ratchet says must FALL. Every increment is waivered with a written
reason (the #1189 fix had no handling to delete — the class *miscompiled*; the
param-block lowering added a policy read; the Mach-O work added a container
writer), and the wildcard count in the lowering code held at 55. But the
direction is the direction: this release ADDED hand-maintained selector lines and
deleted none, which is exactly what the ratchet exists to make visible rather
than comfortable.

### Corrections

- The release plan claimed `VG-009` had drifted to a superseded 1.6 % figure.
  **It had not.** Its only "1.6" is the tail of `41.6 %`, a line-coverage figure
  correctly dated "measured at v0.54.0". The claim came from a grep for `1.6`,
  which returns occurrences and cannot return framing. `VCR-REACH-002` had
  drifted; `VG-009` had not.
- The #1189 issue as filed listed the self-contained path, other backends and
  other shapes as **unmeasured** under "Not claimed"; the lane's measurement
  filled that in and found the self-contained path affected. An earlier draft of
  these notes said the issue had claimed `--relocatable`-**only**. It had not —
  it declined to claim either way, which is a different and better thing.

### Deferred, with the reason recorded

**`RQ-64-ARCHMODEL`** stays `proposed`. spar#445 — "spar accepts property
associations from UNDECLARED property sets silently" — is still open with no
activity since 2026-09-03, re-verified at cut time. This is an **external**
blocker, not a scope deferral: nothing went stale and nothing got harder. It
cannot proceed because the tool it depends on silently accepts input it should
refuse. Fourth consecutive release recording feature-loop steps 1–2 as N/A,
tracked by #1136.

## [0.63.0] - 2026-09-06

**Raise the percentage, and say which percentage.**

The theme was acceptance. What the release found is that *acceptance is not a
number* — it is a function of how you invoke the compiler, and the figure v0.62
published was measured with one invocation out of four. Correcting that turned
out to matter more than any capability added, and the capability work itself
produced the release's most useful negative result.

Four defects surfaced along the way, none of them planned work, all found by a
gate going red for a reason nobody expected. Counted precisely, because the
cold review found an earlier draft generous here: **two silent miscompiles**
(#1167's wrong address, and a `.wast` call binding to an ambiguous label), **one
silently-broken object** (#1168 — unlinkable rather than wrong, so the linker
catches it one step later), and **one non-determinism** (#1171 — the outputs
were semantically equivalent, so it is a reproducibility defect, not a
miscompile).

### Measured — acceptance is a ladder (#1017)

Full 243-module reachable corpus, measured at `e3a09ac2` (no Rust source
changed between it and the release commit — only version strings), rungs
reported **separately and never summed** (`docs/status/ACCEPTANCE_LADDER.md`):

| backend | default | +embedder-ack | +allow-skipped | NEVER |
|---------|---------|---------------|----------------|-------|
| **arm** | 27 (11.1%) | **+72 → 99 (40.7%)** | +3 *(partial, not accepts)* | 141 |
| riscv | 50 (20.6%) | +0 | +11 | 182 |
| aarch64 | 49 (20.2%) | +0 | +1 | 193 |

**Acknowledging the embedder obligation nearly quadruples arm — 27 → 99
modules.** `--embedder-data-init`/`--embedder-global-init` are not a feature
switch; they are the `#952`/`#1041`/`#1052` honest-refusal pattern, and those
modules compile today. Counting the refusals as "cannot compile" said synth
cannot do work it demonstrably can.

**The `+no-optimize` rung is structurally inert, and the harness now says so.**
Every rung runs `--relocatable`, and `arm_backend.rs:990` picks the direct
selector on `no_optimize || relocatable || …`, so the flag changes nothing
under this base; riscv and aarch64 never read it at all. "+0" is the only
value that rung can report, which makes it a tautology rather than a negative
result — **a rung that cannot move, which is this release's own
checker-that-cannot-fail class appearing in a measurement harness.** Found by
the cold review; the rung is now labelled `INERT` with the reason at its
definition rather than deleted, and the inference an earlier draft drew from
it ("the two selector paths differ in output, not in acceptance") is
withdrawn — the optimized ARM selector is never reached by this ladder, so
nothing about the two `#197` paths follows from it.

**And the correction that matters more than the headline: a blocker count is
not a reach estimate.** `RQ-63-ARMI64OFF` cleared a 46-module blocker and
gained **zero** reach — all 46 landed on the next rung. The census records only
the *first* decline per function, so clearing a top blocker reveals the next
layer rather than adding its count. All three capability lanes reported this
independently before the full corpus confirmed it, most starkly in **aarch64's
`MemoryCopy` going 45 → 106 modules without anyone touching `MemoryCopy`.**

Net reach: arm 27 → 27, riscv 40 → **50**, aarch64 46 → **49**.

### Fixed — compiler

- **A32 silently masked linear-memory offsets (#1167).** `i32.load offset=5000`
  emitted `ldr r0, [ip, #904]` — that is `5000 & 0xFFF` — and
  `i32.load16_u offset=256` dropped the offset entirely. **Exit 0, wrong
  address, no decline.** Thumb-2 was unaffected; `cortex-r5` and the no-target
  `-b arm` default were not — and that default is the exact invocation the
  acceptance census uses. `encode_mem_addr`/`_imm8` are now typed `Err`
  tripwires rather than masks, and out-of-range offsets are materialized. A
  mask cannot fail, which is why no oracle could see it.

- **The `.wast` path skipped reachable-callgraph closure (#1168).** It compiled
  exports only, so a non-exported callee was never built and **three of four
  backends shipped an object with a dangling `func_N` at exit 0**. A real
  linker rejects it. Found by chasing why the census moved by one file. The
  refusal is now keyed on "not placed in this object, *whatever the reason*" —
  `#1102`'s guard keyed on the *declined* set, which is why it could not fire.
  The **aarch64 ELF builder's** refusal, which did fire (for the unrelated
  `#851` reason), cited "the preceding warning" when nothing had been declined
  and no such warning existed.

- **A `.wast` merge could bind a call to the wrong module's body.** The merge
  shares one `func_N` label space, so two modules defining function index 0
  produce **two local `func_0` symbols in one object** and a caller's `bl`
  relocates against an ambiguous label the linker resolves arbitrarily.
  Reproduced on v0.62.0 with a local-vs-local collision: exit 0, object
  written, symtab carrying both. Now refused, naming the call.

  *Correction from this release's cold review:* an earlier draft cited
  `func_ptrs.wast`'s `four` calling an import as the observed instance. That
  is wrong — compiled on v0.62.0, `four`'s call carries a relocation against
  the **import symbol** on every leg (`R_ARM_THM_CALL print_i32` and
  equivalents), and the modules that would collide contribute nothing to the
  object. The new guard's own text says `func_0` **would** bind to a local
  body; the draft restated that conditional as a measurement. The class is
  real; that instance was not, and the guard refuses it conservatively.

- **synth was non-deterministic (#1171).** Six identical runs produced **five
  distinct `.text` hashes** — function ordering came from `HashMap` iteration.
  The *count* is a seed-luck sample, not a property: the same protocol gave 4
  of 4 on one fixture and 6 of 6 on another, and HEAD gives 1 of 6 everywhere.
  What is stable is the kind, not the number.
  Confined to the `.wast` merge, but that is the path the spec census feeds, so
  every published census figure was measured through it. This one matters more
  here than elsewhere: synth's correctness argument rests on byte-level oracles,
  and *that entire discipline presumes the compiler is a function of its input.*
  A frozen fixture on this path would have flapped, and a flapping byte gate
  reads as a flaky test rather than as the defect it is detecting.

### Fixed — verification machinery

- **The floor equality invariant was written down and never installed
  (#910).** `RQ-62-FLOORTIGHT` tightened the enforced floor last release and
  wrote the rule beside it — *"keep this EQUAL to the declared total; a landing
  oracle bumps both in the same PR"* — and its own text says **"the fix is not
  a number but an INVARIANT."** It shipped only the number. Measured: raise one
  oracle's declared floor by 50, leave `ci.yml` untouched, and
  `oracle_wiring_check`, `claim_check` **and** `status_evidence_check` all
  return **exit 0**, because `--min-` is a lower bound. `--exact-emulation-floor`
  now fails on any inequality in either direction.

  **This is the third instance of one sentence, each a level above the last:**
  `#1113` — a decline half invisible to its own oracle's floor; `RQ-62-FLOORTIGHT`
  — the summed ratchet below the summed declarations; and now the *rule written
  to prevent recurrence*, unenforced. Writing the right principle and installing
  it are different acts, and only one of them a gate can check.

### Measured — the spec suite by feature family (#1095)

`docs/status/SPEC_FAMILY_CENSUS.md`, transcribed from the census's own
per-family output (the census prints the split; the document is not
auto-written, and the cold review corrected an earlier claim that it was). The
aggregate (`at-least-one-export`, 84/74/57) averages families synth **targets**
with families it has **never implemented**. Split apart it says two things:

- **MVP core is 14 of 114 fully-`ok` on arm** — 12%, the scalar foundation
  every other family rests on. The most decision-relevant number in the project,
  and it appeared nowhere before this release. It is why `VCR-SIMD-001` is gated
  on the core rather than on appetite.
- **86 files — 33% of the suite — are families with zero support on any
  backend** (SIMD 59, GC 16, relaxed 4, EH 4, tail-call 3). That is a declared
  **boundary**, not a failure, and stating it as one is more honest than leaving
  it inside an average.

The two documents are **not comparable to each other** and both say so: the
family census is the 257-file conformance suite under one invocation; the ladder
is the 243-module reachable corpus, flag-aware.

### Decided

- **The acknowledgement flags stay opt-in (`RQ-63-ACKDEFAULT`).** Defaulting
  them would have bought a 3.7× acceptance gain on modules that compile
  correctly today — and would make synth *assume* an obligation the caller never
  accepted, so an embedder that does not honour it gets uninitialised memory and
  a wrong answer at exit 0. That is the silent-drop class three releases were
  spent converting into loud declines. **Defaulting would buy back precisely the
  percentage that honesty cost.** The defect was the reporting, not the default.

- **x86_64 deferred with its cost written down (`VCR-X86-001`).** The
  deployment goal is largely a *container* problem: `-b aarch64 --relocatable`
  already emits linkable SysV ELF, so arm64 Linux links a normal library today.
  A fifth backend starts near 0% acceptance, arrives entirely unverified against
  a 630-Qed ARM-specific suite, and — decisively — **Arm publishes
  machine-readable ASL while Intel does not**, so x86 rules would be checked
  against hand-written specs: the exact Crocus failure the North Star cites.

- **SIMD gated on the scalar core (`VCR-SIMD-001`)**, not on appetite. 59 files,
  zero support, largest single gap — on a foundation that is 12% complete.

### Deferred, with reasons rather than silence

Four artifacts stay `proposed` in v0.63. They are **not deferred for one
reason**, and the most interesting is `ARCHMODEL`: it is blocked upstream on
spar#445, where spar accepts undeclared property sets *silently* — so the model
would be **green while asserting nothing**, the same vacuity class this release
spent its scope finding. `MVLOWER` was deferred **deliberately**: relaxing the
`#1096` guard without first making `#1097`'s four silent-wrong vectors correct
re-introduces an uninitialised-register return. `MACHO` and `CFOBLIG` are scope.

### Toolchain

synth now carries a **varve pin** (`varve.toml` + `varve-realms.toml`, layer
`2026.08.2`, digest-pinned). It was not cosmetic: measured drift on the
development machine was **loom 0.1.0 ambient vs 1.2.0 pinned** and **meld 0.9.0
vs 0.42.0**. CI does not consume the pin yet, and saying so is the point.

### The ratchets

All seven subtraction pins are **flat** — `selector_lines_code` 19,227,
`sel_dsl_rules` 80, `mirror_marker_files` 59. This release's code landed in the
backends (`synth-backend-riscv`, `-aarch64`, the ARM encoder), not in
`instruction_selector.rs`, which is what the ratchet measures. Proof suite
unchanged at **630 Qed / 2 Admitted**.

Oracle floors: **324,845 emulations across 162 wired scripts — enforced by
equality**, not by a lower bound. 188 repro scripts, 180 wired. Claim gate
59/59.

## [0.62.0] - 2026-09-06

**Reach is part of correctness.**

A proof about input we refuse is worth nothing — so this release measured what
synth actually accepts, and hardened the seams where an accepted artifact leaves
synth's control. Two of its findings are about *consumers*: an integrator who
conformed to an unwritten ABI correctly **by luck, twice**, and a multi-memory
isolation story that was unreachable by construction. Neither is visible from
inside the compiler, which is why neither had a gate.

**This release subtracted nothing** — 6,871 insertions against 22 deletions
across the feature merges, with the release-assembly commits (these notes, the
cold-review record, the floor fix) adding further on top. And
the selector ratchet moved the wrong way by 14 lines with a written waiver
(below). That is recorded rather than smoothed over: the subtraction metric
exists to make a reach-and-gates release *look* like one.

### Measured — the acceptance denominator (#242, #1017)

`scripts/repro/partial_census_1017.py` now emits four buckets per stratum with
the **denominator printed beside the rate**, plus a ranked blocker histogram
(one primary blocker per non-accepted module, deterministic tie-break).

Over the 243 unique modules (by sha256) reachable on this machine — 131 core +
112 components, every stratum named, zero timeouts:

| backend | core | components | overall |
|---------|------|------------|---------|
| arm     | 21/131 | 6/112 | **27/243 (11%)** |
| riscv   | 35/131 | 5/112 | **40/243 (16%)** |
| aarch64 | 41/131 | 5/112 | **46/243 (19%)** |

Top blockers, ranked: arm — i64 load/store offsets outside imm12 (46), AAPCS
register-pair args (40), active data (30 comp), register exhaustion (27);
riscv — `GlobalGet` unsupported in the RV32 skeleton (86 core + 46 comp),
multi-memory #406 (50); aarch64 — call value-stack discipline (35 + 42),
`MemoryCopy` (41), multi-memory (50).

Two readings this data does **not** support, stated so they are not made:

- **ARM's 81% → 11% is not a capability regression.** The 81% (v0.59, same
  stratum — org repos on this machine — but a *different snapshot*: 307 modules
  then, 243 now) counted 125 partial objects and 77 accepts that were *silently
  dropping active data segments*. Those two subcounts come from the v0.59
  artifact written at the time, not from this release; the per-module records
  were not preserved, so the decomposition is corroborated rather than
  recomputable, and the 125 and 77 may overlap. The v0.59–v0.61 hardening — #1041/#1052 data
  and global initializers, #1102 dangling relocations — converted those into
  loud declines and collapsed the partial bucket to zero. **The rate fell
  because we stopped lying.** An accept today excludes every known
  silent-drop class.
- **No delta is computed against #1017's 66% / 14% / 1.6%.** Different corpus;
  the 805-module denominator is not reproducible on this machine and the
  artifact says so instead of flattering. That re-run remains gale's.

Worth naming: **aarch64 inverted.** At 1.6% on the 805 it was the
least-accepting backend; post-RQ-60-A64IMPORT it is the *highest*-accepting on
this corpus (19% overall, 31% of core). And multi-memory blocks 50 of 112
components on riscv and aarch64 but **zero** on arm — where those same
components then decline for deeper causes, so no single capability unblocks the
component stratum.

`RQ-62-REACH` stays **`proposed`**: its `done-when` names an 805-module census,
this subset does not satisfy it, and the artifact records the gap rather than
the status.

### Fixed — compiler

- **A declined function reachable only through a funcref table still shipped an
  unlinkable object (#1102 residual).** #1102's guard matched *direct-call*
  index labels only. A module whose declined function is named solely by an
  element segment kept the pre-fix behaviour — and this shape is **worse than
  the one #1102 fixed**: the object links clean (`UNDEF: NONE`), because the
  declined function is in no object at all, so the failure is silent to the
  linker *and* to execution. Now refused on every host-linked path.

  *Correction, from this release's cold review:* earlier notes on this fix
  claimed the dynamic index was load-bearing because "a constant index
  devirtualizes and the table never materializes." **That is false.** Compiling
  a constant-index `call_indirect` on ARM `--relocatable` emits `movw r2, #0` →
  bounds check → `ldr.w ip, [fp, ip]` → `blx ip` — a runtime table load and an
  indirect call, identical in shape to the dynamic case. No devirtualization
  exists anywhere in the tree. The dynamic-index fixture is still the right
  test, and the guard is index-insensitive (it refuses the constant-index
  dangling shape too), so nothing about the fix changes — only a plausible-
  sounding rationale that no one had checked.

### Added — the embedder contract, and a gate for it

- **`docs/embedder-abi-relocatable-arm.md` (#1131).** The `--relocatable`
  register contract, every fact cited to the emitting `file:line`, split into
  what is **fixed**, what is **chosen**, and what is **incidental**. The
  integrator (#1131/#1132) confirmed it unblocks their cascade — and reported
  they had conformed **correctly by luck, twice**: a 1-in-2 guess between two
  linear-memory bases, and a C shim that happened to compile to a bare `b.w`,
  so GCC never allocated R11 as a frame pointer. The doc's highest-value entry
  is in the *incidental* column: reading the contract off the self-contained
  reset handler agrees today, but that image also carries the optimized
  selector's functions, whose linear-memory base is `0x2000_0100` — `0x100`
  above that handler's R11.

- **`synth verify-embedder <elf>` (#1132).** The embedder half of the contract,
  mechanically checked: an object writing R9, R10, or R11 is refused.
  `--allow-writer <symbol>` acknowledges boot code, and the scan warns when it
  finds zero writes at all (a scanner that inspects nothing passes everything).
  Precisely on fail-closed, since a looser reading would flatter it: an
  *undecodable* instruction in an executable region always refuses, and a
  zero-instruction scan always refuses, but an unrecognised **mnemonic** refuses
  only when its operand text names a reserved register — an unknown mnemonic
  that mentions none passes by design. Gated red-first by
  `scripts/repro/verify_embedder_gate_1132.py`.

### Documented — the multi-memory isolation envelope (#1145)

gale asked for per-memory MPU isolation. The answer is that it is **unreachable
by construction**: multi-memory and MPU programming live on mutually exclusive
paths. The finding that outranked the headline — **memory 1 has no bounds-check
story on any profile**, because the software guard compares against R10 and the
mask derives `size-1` from R10, and R10 *is* memory 0's size by the register
contract. Memory *k* has no size register, so a guard would check the wrong
memory's bound.

Shipped as option 3: the per-memory region table is emitted **as data** for the
embedder to program, the obligation is written into the ABI doc, and the
`--safety-bounds` decline for memory *k* now **states its root cause at the
decline site** instead of only in an issue. Red-first two-tenant oracle
(`scripts/repro/mem_isolation_red_1145.py`), CI-wired.

### Fixed — verification machinery

- **The federated-graph job stopped validating anything (#1143 — which recorded
  a 17-hour window; that figure is a contemporaneous observation on the issue,
  not re-derivable from the repo).** GitHub rate-limits anonymous clones from
  datacenter IPs. The sync died before
  validation ever ran. Authenticated — for **quota, not for access**; all seven
  siblings are public. *(Two of my own diagnoses of this were wrong and were
  retracted on-issue: I first blamed my own scoping commit, then claimed the
  job was standing-red on dangling traces — that was my local rivet, and the
  job never reached validation at all.)*

- **The VCR roadmap's 39 artifacts were outside `status_evidence_check`'s scope
  (#1133)** — two carried no `status` key whatsoever, so no rule could fire on
  them. New **P0–P2 programme rules**: every artifact in every `artifacts/`
  YAML must carry a legal lifecycle status, with the roadmap file pinned
  visible and a floor so the scope cannot silently shrink again. Red-first on
  the two statusless VCR-WCET items, which now carry the status their content
  earns plus the not-verified reason beside it.

- **Release loop-conformance is now derived, not asserted (#1136).** Release
  authorization became standing and *conditional on the feature loop*, which
  makes "did the loop run?" a load-bearing question that was answered by
  whoever was cutting. `scripts/loop_conformance_check.py vX.Y.Z` derives it
  from traces that already exist (`pretag` / `retro` modes); `CONFORMS`
  requires at least 4 **derived** slots, so an attestation cannot carry the
  verdict alone. Red-first in both directions, 30 unit tests.

- **The emulation floor was 1,892 short of what it enforces — found while
  cutting this release.** The `#910` ratchet exists to catch "an oracle lost
  execution", and it enforced `322754` against a declared total of `324640` at
  v0.61.0. That slack is larger than most single oracles declare, so an oracle
  could stay wired, drop to **zero** executions, and stay green. Demonstrated on
  **this release's own new oracle**: `mem_isolation_red_1145.py` declares 6
  emulations, and zeroing it left the gate at exit 0. (Deleting the script
  *whole* was always caught — but by the dangling-CI-reference check, not by the
  floor; the two mechanisms guard different failures and only one of them is the
  ratchet's job.) The floor is now pinned **equal** to the declared total,
  `324646`, with the same mutation reddening it: `RATCHET BROKEN: 324640 <
  324646`. The slack was inherited, not introduced here — it had simply never
  been tightened when oracles landed.

  **This is v0.61's #1113 one level up.** That finding was *intra*-oracle: a
  single oracle's decline half contributes zero to its own `emulations` floor,
  so that half could be deleted and the oracle stayed green. This one is
  *inter*-oracle: the summed ratchet sat below the summed declarations, so any
  oracle's **executing** half could shrink by up to 1,892 and the aggregate
  stayed green. Same sentence — *the floor cannot see part of what it asserts* —
  at the individual and the aggregate scale, found one release apart. The
  per-oracle fix in #1112 was correct and did not imply the aggregate was tight;
  nobody checked, because the aggregate gate reports on being *present and
  wired*, never on being *tight*.

- **`Claim Check` was the last required context with no system dependency still
  queueing against the GitHub-hosted quota (#1062)** — retargeted to
  self-hosted. And the invariant that made that safe is now **enforced rather
  than remembered**: `scripts/runner_redundancy_check.py` fails if any required
  context targets a label satisfiable by fewer than two *online* runners. A
  required check that cannot run deadlocks every merge; that had already
  happened once.

### The subtraction ratchet, reported against itself

| metric | v0.61.0 | v0.62.0 | direction |
|--------|---------|---------|-----------|
| `selector_lines_code` | 19,213 | **19,227** | must FALL — **+14, waived** |
| `selector_wildcard_arms_code` | 55 | 55 | must FALL — flat |
| `sel_dsl_rules` | 80 | 80 | must RISE — flat |
| `mirror_marker_files` | 59 | 59 | must FALL — flat |

The +14 is the #1145 decline stating its root cause at the decline site. It buys
one waiver, bound to the exact value `19227`, with the reason written in
`claims.yaml`: no lowering arm was added, no code path changed, and **nothing
could be deleted in exchange** — the decline is the only handling this class
has. A second regression needs a second waiver.

Proof suite unchanged at **630 Qed / 2 Admitted**, 80 Rocq-proved selector
rules. Oracle floors: 324,646 emulations across 158 wired scripts — **enforced**,
now that the floor equals the declared total (below).

## [0.61.0] - 2026-09-02

**The capability exists; aim it where it is needed.**

Every finding in this release is a defect in a *checker*, not in the compiler —
the fifth release running where verification machinery is the dominant defect
surface, and the first where that was the scope rather than the surprise. The
recurring shape: the check exists, is wired, and is pinned — and the pin cannot
see part of what the check asserts. That is why they all failed *green*.

### Fixed — compiler

- **A32 `BL` relocations were mislabelled AND mis-addended (#1040).** A
  `--target cortex-r5 --relocatable` object labelled its in-module direct call
  `R_ARM_THM_CALL` (10) on an ARM-state `BL` word. A second defect, unfiled,
  was found by asking `arm-none-eabi-as` rather than reasoning about the ABI:
  the placeholder was `eb000000` (addend 0) where `gas` emits `ebfffffe`
  (addend −8). Since A32 `BL` computes `P + 8 + (imm24 << 2)`, a zero addend
  resolves two instructions past the callee entry — the A32 twin of the Thumb
  #174 bug, masked because the type was wrong too. **A real linker turns the
  pre-fix call into a plain branch to garbage**: `arm-none-eabi-ld` produced
  `eaca0000`, the opcode itself corrupted from `eb` (BL) to `ea` (B), so the
  link register was never set. Fixed by giving A32 its own `RelocKind::ArmCall`
  selected at the site that knows the ISA — joining `AArch64Call26` and
  `RiscvCallPlt` as its ISA's call relocation.

- **A release-invisible immediate-range guard let a NULL table slot pass a type
  check it must trap on (#1072).** `debug_assert!` is compiled out in release,
  so an encoder that range-guards then encodes shifts overflow bits into
  neighbouring instruction fields. Of six remaining sites, four were
  demonstrated safe by finding and testing their real upstream guards, one was
  recorded unreachable — and one was **genuinely unguarded**. A `--release`
  build compiled a legal 4096-signature module, exited 0, and emitted
  `cmp w17, #0, lsl #12` where `cmp w17, #4096` was meant: the id's bit 12
  landed in the `sh` field of SUBS-immediate, zeroing the immediate. Closed
  with a loud selector decline. Four of the six sites claimed "the selector
  enforces X" — the #946 `writes_sp` shape — and one of those claims was
  half-false.

- **An unlinkable object shipped with exit 0 (#1102).** A retained function
  relocating against a *declined internal* function emitted a dangling
  `synth_func_N`. `#952` and the aarch64 `#1013` builder refusal were both
  keyed one level too shallow. Now refused loudly on every backend.

- **Parameter-taking block types (#1093).** The reported panic was the *lucky*
  case; an `else`-less `if (param i32)` compiled cleanly and returned an
  **uninitialized register**. All four backends now decline.

### Fixed — verification machinery

- **An oracle's `ci-checks` floor could not see its decline half (#1113).** A
  refused compile emulates nothing, so a decline probe contributes zero to the
  `emulations` counter its own oracle is floored on: deleting the probe left
  `measured == floor` and the job stayed green. Both members of the class now
  carry a counted `refusals:` floor. The class was first published as four and
  **corrected to two** — two matches were toolchain probes, not decline
  assertions.

- **`rivet coverage` printed instead of asserting (#1091).** It ran inside a
  required job, reported 40.1%, and exited 0. 60/60 release artifacts across
  v0.56–v0.60 carried no linked `sys-verification`. The coverage step now
  asserts against a floor (red-first proven), v0.60 and v0.61 are backfilled
  (coverage 61 → 82), and the 52 pre-v0.60 artifacts are **explicitly exempted
  with a measured reason**: they predate the mandatory `done-when`/`verified-by`
  fields that make transcription possible, so backfilling them is archaeology.

- **`status_evidence` R4 was blind to conventional-commit subjects (#1119).**
  Two artifacts shipped complete and stayed `proposed` while the gate reported
  0 failures. Fixed with scope-position issue resolution plus a window
  attribution floor — deliberately *not* by widening the id match, which would
  have misattributed a commit naming the PR that introduced the defect.

- **The MC/DC gate could not distinguish a deleted branch from layout drift
  (#1100).** Now classified by exit code: `1` = branch-population alarm,
  `2` = reconstruction drift with per-function attribution. Floor movements
  require a ledger entry carrying population evidence. No floor was lowered.

- **The i64 param-clobber window checked "before FIRST read" (#1055).** A write
  *between* two reads was exempt by construction — which is why the harness
  built for this class missed the ops its own audit had named. Strengthened to
  while-live; zero false positives across 1,655,990 fuzz runs. The bonus
  finding was worse than the filed one: the harness's write-set table returned
  "writes nothing" for a dozen i64 ops.

### Added

- **The advertised spec-suite compile rate now exists (#1095).** README and
  FEATURE_MATRIX had claimed a CI-tracked number no job produced, over a
  submodule CI never checked out. Now a real census over all 257 top-level
  `.wast` files, per backend, **with declines counted separately from errors**,
  exact-pinned, and an empty suite is RED rather than a vacuous 0/0.

- **The proof-inventory universe is the shipped `WasmOp` enum (#1057).**
  Previously the 138 Rocq constructors, so the ops the consumer actually meets
  got no row at all. Now 279 rows, 141 carrying `modeled: false` — absence is
  legible instead of missing. Schema v2 keeps `constructor` on every row, so
  the consumer's existing matcher reads it unchanged.

- **A CI-wired oracle for why the #1093 decline is mandatory (#1097).** The
  evidence that the decline prevents a silent miscompile lived in a scratchpad;
  it now replays the pre-fix compiler's own emitted objects on every CI run.

### Removed

- **98 stale extraction snapshot files across four directories (#1080).** Not
  one stale copy but several mutually inconsistent ones — `Compilation.ml` was
  316 lines in `coq/` and 72 in `extracted/` — and nothing ran `dune` anywhere.
  `docs/validation/VALIDATION_STATUS.md` no longer opens with "this does not
  exist" above a body of "Complete and ready for use".

### Infrastructure

- **CI capacity (#1062).** 56 of 65 job definitions (86.2%) targeted
  `ubuntu-latest` while twelve self-hosted runners sat idle. 4 of 9 required
  contexts are now self-hosted. Two of the maintainer's own measurements were
  wrong and are corrected in-tree: a point sample read as pool saturation, and
  a job-specific latency read as a pool property.

### Compliance envelope

Unchanged. In its default embedded configuration synth emits no out-of-bounds
trap; spec-conformant OOB trapping requires `--safety-bounds`, and is
unconditional on AArch64. Proof suite: 630 Qed / 2 Admitted. Verified selector
rules: 80.

## [0.60.0] - 2026-08-27

**Derive what you check against — and reach is part of correctness.**

Two invariants, and the release spent most of its findings on the first one
turning out to apply to its own machinery.

### Added

- **RQ-60-VFPPRESSURE increment 1 (#1069, #869): the i64<->f32 conversion
  family now compiles on single-precision FPU targets (cortex-m4f/m7) under
  `--relocatable`**, routed through the AEABI runtime helpers
  (`__aeabi_l2f`/`__aeabi_ul2f` for the converts, `__aeabi_f2lz`/`__aeabi_f2ulz`
  for the truncations) — base-AAPCS core-register calls, zero VFP pressure.
  Previously a function whose WASM signature contained NO f64 anywhere was
  declined for "needing f64", because the #869 inline lowering runs on
  double-precision machinery; that pinned every conversion-carrying function
  to cortex-m7dp. The route is fenced (the helpers are more-total than WASM):
  trapping truncations carry an exact-f32 two-bound domain guard (UDF on
  NaN/out-of-range) in front of the call, plus an unsigned `(-1,0) -> +0`
  clamp so the C-style helper never sees undefined input; `trunc_sat`
  saturation/NaN results are selected inline (never traps). The `__aeabi_*`
  symbols are a documented link obligation of the embedder's runtime
  (libgcc / compiler-rt / kiln builtins); non-relocatable single-precision
  keeps the loud decline, which now names the closable gap. The six f64-TYPED
  family members still decline by name on single-precision, and the m7dp
  inline path is byte-identical. Gated red-first
  (`tests/aeabi_i64_float_1069.rs`) and by a new CI-wired execution
  differential (`aeabi_i64_float_1069_differential.py`: 24,270 checks vs
  wasmtime under unicorn with spec-exact domain-asserting builtin stubs,
  every trap row executed on both sides).

- **RQ-60-A64IMPORT (#1017, #1071): AArch64 import dispatch — imports become
  `SHN_UNDEF` externals.** The top-ranked real-world blocker (~121 of 805
  modules, 88 of 101 components) was a module whose code calls an imported
  function, or whose funcref table holds one: it loud-declined wholesale.
  This is synth's own ARM `--relocatable` #173/#197 contract ported, not new
  policy — a call to an import lowers through the same `bl` + `R_AARCH64_CALL26`
  path as a local call, a table slot holding an import emits a `b <field>`
  trampoline (`JUMP26`) against the import's wasm field name, and the
  relocatable ELF builder gained a driver-supplied undefined-externals
  ALLOWLIST emitting `STB_GLOBAL STT_FUNC SHN_UNDEF` symbols. A symbol neither
  placed nor listed keeps the #1013 clean refusal, so a declined local callee
  can never silently become a link-time external; an unnamed import still
  declines (never fabricate a symbol). `ld.lld` links the objects against
  assembled definitions and unicorn executes the linked images: `run(37) = 42`
  through the import, table dispatch slot0 (import) 41 -> 42 and slot1 (local)
  21 -> 42. Import-free modules are byte-identical.
  **The acceptance rate is UNMEASURED since this change** — the 805-module
  corpus lives with the downstream consumer, the re-run is requested, and the
  artifact's own rule ("a change that adds a code path without moving the
  census has not delivered") is why this says so rather than implying the
  1.6% figure moved.

- **RQ-60-VFPPRESSURE increment 2 (#1069): frame-homed overflow VFP locals —
  the 13->14 homed-local wall falls.** (Increment 1's entry is already in
  `[Unreleased]` and stays as written: the AEABI-routed i64<->f32 conversions
  on single-precision FPU targets.)
  Increment 2 adds frame-homed overflow f32/f64 locals as a LAST-RESORT retry
  taken only after the #881 rung also failed, so every function that compiled
  before is produced by exactly the same path (falcon `rate.o`/`mixer.o`
  bit-identical main vs branch). Unlocks `attitude#tick`, `ekf#estimate` and
  `position#tick` on cortex-m7dp — **5 of 5 falcon cascade stages**, the
  issue's own definition of done. Verified downstream: the fused image builds
  and EXECUTES on an RT1176 M7.

- **RQ-60-WCETKEY (#1063): name-section names as durable WCET identities.**
  `synth-wcet-v1` named functions from the export section only, so an internal
  function was `func_<index>` — an index silently retargets when an unrelated
  edit adds or removes an earlier function. Names now come from the name
  section with the v0 crate disambiguator stripped, and `--wcet-hints` keys are
  symmetric with them. Measured downstream on a real `gust:os` composite:
  **7 of 13 loop-declined functions were `func_<index>` before; 0 after.**
  An index key for a function that carries a name is REFUSED, and the refusal
  names the key to use instead.
  Increment 2 makes those refusals machine-readable: the sidecar gains a
  top-level `hints` object present exactly when a hints file was passed, so a
  consumer can distinguish (a) no hints, (b) hints consumed, (c) hints supplied
  and ALL refused — three states that were previously two. Every key-resolution
  diagnostic carries the same machine tag stderr names. Merits-level rejections
  stay in per-function `hint_rejections` (the hint reached a verifier); key
  diagnostics are top-level (it never did). `.text` is byte-identical across all
  three states.

- **RQ-60-CFOBLIG (#1057): the WASM model gains `BrIf`, and the proof inventory
  is DERIVED rather than guessed from theorem names.** Increment 1 adds the
  first control-flow constructor to `WasmInstructions.v` with executable
  semantics and a kernel-checked correspondence obligation discharged against
  the same `exec_program_br` executor as the #73 division trap guards.
  Increment 2 answers a measurement dispute properly: a downstream consumer
  derived theorem names from rule kinds by CamelCase->snake_case and reported
  `brif_correct` as the tree's only deviation. Measured, it is the **29th
  member of a class** — every signed/unsigned comparison, div, rem and shift
  uses the fused spelling (`i32_divs_correct`, not `i32_div_s_correct`) — and
  **19 `*_correct` names are declared in two different files with different
  statements**, so a name-keyed matcher is wrong in both directions. So neither
  side renames: `artifacts/proof-inventory.json` (`synth-proof-inventory-v1`)
  is generated from the proof tree, with binding and strength decided
  SEMANTICALLY (does the statement apply the constructor to `exec_wasm_instr` /
  `compile_wasm_to_arm` and run the ARM executor?) and never from names. The
  constructor universe is parsed from `WasmInstructions.v`. Freshness is
  byte-compared in the required claim-check job and the manifest's Qed re-count
  is pinned fields-equal to the ledger's independent derivation, so a hand-edit
  reds both. **Corrected while doing this:** all 138 constructors are Qed-bound;
  the honest frontier is 63 result-correspondence vs 75 existence-only, i.e.
  STRENGTH rather than absence.

### Fixed

- **RQ-60-RACOST (#242): the allocator's cost model prices real encoder bytes,
  and a final-byte arbiter makes no-growth a construction rather than a check.**
  Increment 1 merges tied use/def webs so an rmw colour mismatch is
  UNREPRESENTABLE rather than detected. Increment 2 replaces occurrence counts
  with the real encoder's own byte lengths — and the measurement redirected the
  design: the dominant regression had an essentially IDENTITY colouring and grew
  +96 B because preserving the input assignment defeats a downstream
  canonicalization that lets const-CSE collapse twelve `movw`/`movt` pairs. No
  colour-time cost model at any fidelity can see a downstream-pass interaction,
  so candidates are now sized through the real pipeline and shipped only when
  strictly smaller — the no-growth property becomes a CONSTRUCTION rather than
  a check, and future allocator work (splitting, coalescing) inherits it.
  Measured **66 functions shrink, 0 grow**; that figure comes from the
  comparison script, which declares itself `ci-status: manual (measurement)`
  and deliberately carries no verdict. What IS CI-gated is the allocator's
  CORRECTNESS — `vcr_dec_001_graph_alloc_differential` and
  `vcr_dec_001_join_alloc_execution_differential` — not the size number.

- **#1087: `claims.yaml` carried a duplicate `reason:` key, and the ledger
  recorded a +622-line waiver with a +10-line justification.** YAML keeps the
  last value on a duplicate key, silently, so the surviving justification for
  RQ-60-VFPPRESSURE increment 1's growth of the instruction selector was
  RQ-59-I64SHIFT's reason for a different change in a different release.
  `check_ratchet` asks only whether a waiver exists at this value and whether
  its reason is non-empty — neither question can tell the right reason from
  someone else's. The ledger is now parsed duplicate-key-strict at both load
  sites, with a diagnostic naming the DISCARDED value's line. The same strict
  loader already guarded the release artifacts (#1059); it had simply never
  been pointed at the file every other claim is checked against.
  One number to read carefully afterwards: `selector_lines_code`'s waiver
  count went **9 -> 10 with the value unchanged at 19,199**. That is the
  signature of a destroyed record being RESTORED — the swallowed
  RQ-59-I64SHIFT waiver getting its own `to: 18288` entry back — not of a
  further growth being permitted.

### Infrastructure — the release's own theme, applied to itself

- **RQ-60-FLIPCOUPLE (#1064): a release status must agree with the evidence on
  main.** `scripts/status_evidence_check.py` refuses a claiming status whose
  declared evidence is absent, a non-claiming status whose evidence exists, a
  release file contributing zero artifacts (the #1064 silent-skip shape), and an
  id-named delivery commit nobody acknowledged. Seven-instance replay, 7/7.
- **RQ-60-ARTIFACTSPLIT (#1059): the single-file artifact write surface is
  split, and the splice that motivated it is replayed as a fixture.** From
  v0.61 each requirement gets its own file under `artifacts/release-vX.YY/`
  with a comments-only `_release.yaml`, verified empirically to load on both
  the CI-pinned rivet 0.23.0 and 0.32.0. Structural rules cover the flat files
  that remain forever: every artifact must carry its own `links:` (the splice
  that absorbed a sibling's trace links), ids must be unique across files, and
  a per-requirement file contributing zero artifacts is red on its own.

- **#1085: two artifacts pinned evidence that could not fail on the failure
  they define.** `RQ-60-A64IMPORT`'s description says the acceptance number is
  the deliverable; its `done-when` checked that a code path exists — which the
  description explicitly says is *not* the deliverable. `RQ-60-CANARY`'s
  claim is that every rule-emitted expansion is EXECUTED; its predicate named
  a function in a source file, and would still have held with the gate
  deleted. Both now pin the mechanism: CANARY pins the canary gate's own
  non-vacuity floor (`emulations >= 1200`), proven sensitive — dropping that
  floor to 0 turns the artifact red. Found by auditing all eight v0.60
  artifacts against the bar each description sets; three of eight had it.

### Known and stated, not fixed

- **The subtraction ratchet moved the wrong way this release** — and not on
  one pin. Live, from `claim_check.py claims.yaml --metric` on `main`:

      metric                            now  baseline   delta  direction
      selector_lines_code             19199     17897   +1302  must FALL
      selector_wildcard_arms_code        55        55      +0  must FALL
      sel_dsl_rules                      80        80      +0  must RISE
      mirror_marker_files                60        57      +3  must FALL
      mirror_obligation_files            24        23      +1  must FALL

  Three ceilings rose, the rule floor did not. Every step carries
  a written waiver bound to its exact value, and the two largest are reach work
  on targets that previously had NO lowering at all (VFPPRESSURE increments 1
  and 2, +622 and +289), where nothing could be deleted in exchange because
  every existing path is byte-frozen. That is a defensible reason and it is
  still the pattern the v0.58 correction exists to make visible: the verified
  path did not grow this release and the hand-written one did.
- **The V is NOT closed on the right-hand side, and this release does not
  claim it is (#1091).** `release-execution`'s traceability completeness gate
  requires every `implemented` artifact to carry a `verifies` link to a
  verification artifact. Measured: **60 of 60 release artifacts across
  v0.56-v0.60 have none** — five consecutive releases, 100%. `rivet coverage`
  does run inside the required Rivet Validation job, reports
  `sys2-has-verification` at **61/152 (40.1%)**, and exits 0 regardless: it
  prints, it does not assert. The verification itself EXISTS in every case
  (unicorn differentials, `ld.lld`-linked execution, Rocq proofs, mutation-
  killed gates); what is missing is the typed link that makes it queryable —
  "invisible to the trace graph", not "unverified". Not a v0.60 blocker,
  because the gap predates it by four releases and nothing about it is new;
  stated here because a release that quietly assumed "traceability
  completeness" would be claiming a gate that has never once fired.

- **RQ-60-CANARY's code shipped in v0.59.0**, not here. The artifact sits in
  v0.60's scope and closes its traceability here; the capability — the
  pseudo-op expansion canary gate — was released in v0.59.0 and is credited in
  that section. See #1085 for the gate that would have caught the mis-scope.

## [0.59.0] - 2026-08-26

**The loud direction was covered, the silent one was not.**


Five defects of ONE shape, none of them found by an existing differential, all
of them exit-0. synth accepted the input, discarded part of its semantics, and
reported success — the single behaviour the honest-frontier philosophy exists to
prevent, because a loud decline costs a build failure while a silent drop costs a
wrong answer arbitrarily far from its cause.

| issue | what was silently dropped |
|---|---|
| #1041 | ARM `--relocatable` discarded **active data segments** |
| #1046 | **ALL THREE backends** discarded the `(start)` function — no decoder arm existed |
| #1052 | ARM `--relocatable` discarded **nonzero global initializers** |
| #1048 | i64 shift/bit-count expansions **destroyed their own operands** |
| #1021 | `i32.popcnt` **clobbered R11, the linear-memory base** (memory corruption) |

What made the class visible was **cross-backend divergence in DECLINE
behaviour**: aarch64 already refused loudly on input ARM accepted and mangled.
A backend that refuses where another silently proceeds is a bug detector.

### Fixed

- **#1021 (RQ-59-POPCNT): `i32.popcnt` clobbered R11, the WASM linear-memory
  base.** The expansion borrowed R11 as scratch. R11 is in no pushed set, so the
  corruption LEAKED ACROSS THE CALL BOUNDARY to every later memory access —
  reachable from a single `i32.popcnt` with no unusual shape required. Reworked
  to R12-only on both backends, with an encoder guard refusing a Popcnt whose
  destination is R11, and gated by a new execution differential that reads R11
  back after return (no wired differential on main did that before).
- **#1048 (RQ-59-I64SHIFT): i64 variable shifts and bit-counts destroyed their
  own operands.** `I64Shl`/`I64ShrU`/`I64ShrS` masked the shift amount IN PLACE
  and wrote `amt-32` into the amount's HOME HIGH register; `I64Clz`/`I64Ctz`/
  `I64Popcnt` cleared the OPERAND's high register with a `MOV rnhi, #0` aimed at
  the result. Re-reading the operand after the op returned a mangled value
  (`amt=64` read back `0`, `amt=67` read back `3`). Both selectors, both
  backends, executed.
  **The already-wired `i64_shr_599` differential PASSES on the miscompiling
  binary** — every one of its fixtures consumes the shift result immediately and
  never re-reads the amount, so the destroyed registers are dead in every vector.
  The oracle was structurally blind to the class, which is the argument the
  canary gate below exists to answer.
- **#1041 (RQ-59-DATASEG), #1046 (RQ-59-STARTFN), #1052 (RQ-59-GLOBALINIT): three
  silent drops become loud declines.** Each now refuses with a non-zero exit and
  a reason naming what it declined, matching aarch64's existing house style
  (#851) — and each ships an explicit embedder escape hatch
  (`--embedder-data-init`, `--embedder-global-init`) that changes no emitted
  byte, for embedders that genuinely populate those regions at instantiation.
  Every test asserts the NON-ZERO EXIT and the reason string, never mere byte
  absence, which was already true of the broken behaviour.
- **#1013 (RQ-59-A64PANIC): the AArch64 ELF builder panicked (exit 101)** where
  ARM and RISC-V decline cleanly. It now refuses with exit 1 and a reason naming
  the declined symbol — matching the sibling backends rather than inventing a
  policy.
- **#990 (RQ-59-ZEROINIT): a local written on only ONE arm of a `br_if` was
  never zero-initialised**, so it read a stale register instead of the
  wasm-mandated 0. Domination-precise classification on ARM and RV32.

### Added

- **VCR-TIER-001 increment 1 — the pseudo-op expansion canary gate.** 52 of the
  80 Rocq-proved selector rules emit a PSEUDO-OP whose multi-instruction ENCODER
  EXPANSION the proof never sees: `ArmSemantics` executes e.g. `POPCNT`
  atomically, so a scratch register the expansion borrows is UNREPRESENTABLE in
  the model. **An atomic model of a multi-instruction expansion is a silent claim
  that the expansion is scratch-free** — and that claim shipped false twice this
  release, on two different register tiers (#1021 a reserved global, #1048 a
  caller operand).
  The gate executes every rule-emitted variant on both Thumb-2 and A32 under
  register canaries (R11 = `0xB11B11B1`) and asserts nothing outside
  `{results} ∪ {declared contract} ∪ {R12}` moved, SP is restored, memory stays
  in the expansion's own red-zone, and **no declared contract register goes
  unexercised** — so an over-broad contract cannot hollow it out.
  Its potency is **re-proven on every CI run**, not merely at authoring: two
  committed fixtures hold the REAL pre-fix encoder bytes and must red on exactly
  the pinned registers. The pre-#1039 fixture reds `Popcnt:['r11']` *and* the
  operand tier; the pre-#1054 fixture reds the operand tier *only*, with Popcnt
  absent — so the gate discriminates WHICH fix is present rather than merely
  failing on old bytes.
- **#1012: synth's rivet trace graph resolves for the first time.** Six externals
  were declared against `$HOME_VOLUME/...`, a volume that does not exist; a dead
  local `path:` takes precedence over the `git:` fallback, so cross-repo links
  never resolved. `rivet validate` went **FAIL (50 errors, 0 broken cross-refs)
  -> PASS, exit 0, 1032 cross-repo backlinks**.
  The diagnostic is the reusable part: **`0 broken cross-refs` beside 50 link
  errors never meant the graph was clean — it meant resolution never ran.** Of
  the 12 genuine dangling refs the fix exposed, nine were GitHub issue/PR numbers
  written where an artifact id belongs. The new federated CI job is deliberately
  ADVISORY (a required check that cannot run deadlocks every merge) and carries a
  non-vacuity guard that reds when the backlink count is 0.
- **#965 (RQ-59-MINORHOLD): the 0.x-minor dependency hold is now ENFORCED**, not
  merely documented — disable-and-assert, with a fail-closed tested classifier.
- **#977 (RQ-59-FRESHNESS): stale-artifact freshness coverage 7/58 -> 58/58.**
  The v0.58 survey found exit status checked at all 58 compile-then-parse sites
  but freshness at only 7: the loud direction covered almost everywhere, the
  silent one almost nowhere.

### Changed

- **Six more Rocq-proved selector rules, and every superseded hand-written arm
  DELETED** (RQ-59-SUBTRACT increment 6): `sel_dsl_rules` **74 -> 80**, suite Qed
  **617 -> 623**.
- **The selector GREW this release: `selector_lines_code` 17,961 -> 18,288
  (+327).** Stating it plainly because v0.58's headline was the opposite and the
  subtraction ratchet exists precisely so this cannot be quietly omitted. The
  growth is fix-first soundness work — the #989 WAR guard alone is +173, and the
  four refusal paths add their own — each movement carrying a `waivers:` entry
  with a written reason, per the rule that permission is per-growth and never
  standing. Six rules were still retired into the verified path; the wildcard
  ceiling held flat at 55.
- **#242 (RQ-59-MEASURE): increment-4 verdict is DO NOT FLIP.** The graph
  allocator wins on net (-122 B / -36 cyc / -31 insns) but does not DOMINATE —
  seven fixtures grew, all through one mechanism. A measured negative result,
  recorded rather than retried.
- **#242 (RQ-59-REACH): the census says do NOT widen.** `unmodeled-op` is a long
  tail, not a blocked frontier; the named blocker is a missing RMW tie
  (`Movt`/`SelectMove`). Second deliberate negative result of the release.
- **#936 (RQ-59-WCETI64): the residual four i64 ops are PRICED**, from the real
  encoder's own bytes rather than a hand-mirrored size table.
- **#1017 (RQ-59-PARTIALCENSUS): 89% of blocked modules are skip-only, but the
  median blocked module loses a QUARTER of its functions, not one.** Measurement
  only, by scope — the `--allow-partial` decision now has a number instead of an
  intuition.
- **#1021 (RQ-59-TIERCENSUS): 52 of the 80 proved rules sit above an encoder
  expansion the proof never sees.** Scoped to COUNT and stop — and the count is
  the smaller half of what it produced. Executing every rule-emitted expansion
  under unicorn and diffing register state is how **#1048 fell out of a census
  that was not hunting for it**, one register tier below the reserved-register
  subset the census was measuring. It also found that the census's OWN
  hand-maintained `declared_temps` column DECLARED THE MISCOMPILE LEGAL (`&[R5]`
  for the shifts, `&[R3]` for the bit-counts — exactly the registers #1048
  clobbered): a checker that mirrored the defect it existed to catch. That
  column is deleted; the contract is now derived from a single declaration site
  beside the encoder.
- **#242 (RQ-59-CRSWEEP): the deferred code-review findings were re-verified
  against the current binary rather than closed on age** — 10 stale, and **1
  CONFIRMED STILL REAL** (CR-H7, which is #1021, the R11 clobber above). The one
  that survived is the argument for re-verifying rather than time-expiring a
  backlog.

- **#989 (RQ-59-WARALIAS): ARM `local.set`/`local.tee` clobbered an earlier
  `local.get` of the same local still on the operand stack (WAR aliasing).**
  `local.get` of a register-homed local (param in r0-r3, promoted local in
  r4-r8) pushed the HOME register by reference; a later write to the same
  local destroyed the pushed value — `war_set` returned 200 for every input.
  Fixed on BOTH ARM lowering paths, gated by a new executed unicorn-vs-wasmtime
  differential (`war_aliasing_989_arm_differential.py`, 110 wrong vectors → 0,
  wired in CI) landed RED-FIRST before the fix:
  - direct selector (`select_with_stack`, the `--relocatable`/production
    path): new `snapshot_home_reg_aliases` guard — the ARM analogue of RV32's
    #472 `snapshot_aliases` — copies still-live aliases to a fresh temp before
    the home register is overwritten (i64 pairs snapshotted as consecutive
    pairs, defence in depth);
  - optimized IR path (self-contained straight-line functions): the same WAR
    shape now LOUD-DECLINES to the direct selector (#500/#188-style honest
    degradation), and a `local.set` of a PARAMETER — whose write the IR
    lowering silently DROPPED (`swap_two_params` returned p0−p1 instead of
    p1−p0) — declines likewise instead of miscompiling.
  The four #989 entries left `KNOWN_ARM_MISMATCHES` (the sweep's
  both-direction ratchet records the fix); all 10 frozen anchors are
  byte-identical — no frozen fixture carries the WAR shape.

## [0.58.0] - 2026-08-20

**Delete the thing you replaced.**

A rule is not done when it is proven. It is done when the hand-written arm it
replaces is **deleted**. That correction is the whole release, and it came from
measuring what the previous fifteen releases actually produced rather than what
they claimed.

From v0.42.0 to v0.57.0 the instruction selector grew **24,909 → 29,616 lines**
— 5,515 added against 808 deleted, a ratio of 6.8:1 — while the count of
Rocq-verified selection rules went 40 → 50 and then sat **flat for twelve
releases**. Nothing was wrong with any individual rule. The verified path was
being built *alongside* the unverified one, and the unverified one was winning
on volume, because "replace" was asserted and never measured.

So the metric is now subtraction, and it is pinned in CI so it can go the wrong
way. This is the first release in the epic's history where the selector
**shrank while the verified rule count grew**.

| | v0.57.0 | v0.58.0 |
|---|---|---|
| Rocq-verified selection rules | 50 | **74** |
| …each with a 1:1 correctness theorem | 50 | **74** |
| Rocq `Qed` (whole suite) | 592 | **617** |
| selector, non-test region | 18,480 | **17,961** |
| selector wildcard arms, non-test | 62 | **55** |
| selector, total lines | 29,616 | **28,582** |

### Added

- **The subtraction ratchet (#991).** Seven directed pins in `claims.yaml`:
  selector line count and wildcard count are **ceilings that must fall**, the
  verified-rule count is a **floor that must rise**, and mixed populations are
  tracked without a direction. Each carries a value that must *equal* the live
  derivation — there is no "current + slack" to hide in, so every movement of a
  pinned number is a visible diff in the PR that caused it. Adding a
  hand-written lowering without deleting one now turns the gate red. When a lane
  legitimately needs growth, the ceiling moves via a `waivers:` entry bound to
  the new value with a written reason — permission for one growth, never
  standing.

- **`synth verify` ships in released artifacts (#1000, #1002).** Every published
  binary was built *without* `--features verify`, so the verifier this project
  is named for could not be run by anyone who installed it. It is now in the
  released artifacts, gated by a smoke test that runs `synth verify` on a module
  compiled by the binary **extracted from each release tarball** and asserts a
  non-vacuous result (`verified >= 1 && failed == 0`).

- **24 further Rocq-proved selection rules, 50 → 74 (#242, #1004).** Dynamic
  immediate folds, width conversions and the select family — each one deleting
  the hand-written emission it supersedes, which is the point. The DSL gained a
  dynamic-immediate parameter class to express shapes previously called
  inexpressible, and the ARM model gained `flags_set_reg` so that "IT;MOV
  preserves flags" is machine-checked rather than assumed.

### Fixed

- **A selector wildcard was a live, executed miscompile (#946, #1003).**
  `wasm_stack_effect`'s trailing `_ => (0, 0)` silently claimed that unhandled
  operations neither consume nor produce stack values. This was not a latent
  hole: it mis-modelled reachable i64 width operations, so the virtual stack
  drifted and the wrong register was read.

- **ARM `select` on an i64 comparison returned the then-arm unconditionally
  (#973, #992).** Landed red-first — the unicorn-vs-wasmtime execution
  differential went in *before* the fix, on the record at 264/360. The same lane
  found an ARM leg of the corpus CI that had never compiled at all.

- **A differential read a non-ELF — and the silent direction read a stale one
  (#977, #1006).** Two `#[test]` functions in one binary computed the same
  `/tmp` output path and ran on parallel threads against a `File::create` that
  truncates before writing, so a reader could land mid-write. Reproduced 10/48,
  then 0/48 after. The loud failure was the lesser half: one step away is
  reading a **stale but valid** ELF and passing, re-confirming the previous
  run's digest as this run's evidence. A survey found the class is sharp — of 58
  compile-then-parse sites, exit status is checked at all 58, but freshness at
  only 7. Ten sites were converted, chosen to include every site in
  `frozen_codegen_bytes.rs`, whose SHA-256 anchors every other byte gate leans on.

- **`object` 0.39 → 0.40 (#938, #1008).** A 0.x-minor that broke 16 call sites
  across three unrelated newtype surfaces — relocation types, a
  `RelocationFlags::Elf { r_type }` destructuring pattern that no method-call
  search finds, and symbol bind/type — in the crate the ELF differentials read
  symtabs with.

### Changed

- **The hand-written arms the proved rules replaced are gone (#242, #999).**
  −1,312 lines (345 insertions against 1,657 deletions), **byte-identical**
  across all frozen anchors: the proved rules were already the shipped lowering
  path for their covered operations, so deleting the superseded arms had to
  change nothing, and did not. The arms that are *not* yet deletable — reachable
  on one selector path but not the other — were measured and stated rather than
  deleted and discovered downstream.

- **Generate, don't mirror (#242, #993).** `check_generated_fresh` byte-compares
  the rendered FEATURE_MATRIX against its *template*, which proves the render is
  faithful to the template and never that the template is faithful to the
  **code**. The aarch64 decline list cost the most under that blind spot: it
  went stale twice, and at v0.57 still named a capability that release had
  shipped. It is now derived by probing the real selector for every `WasmOp`
  representative, with the test asserting that none falls through a wildcard.

- **`synth verify` no longer declines the shift rules (#981, #1005).** The
  stated reason — that SMT modelling of the variable-shift register encoding was
  an open gap — became false in v0.57 and the wiring was left behind. All five
  shift/rotate rules are now checked, instantiated from the same generated table
  the Rocq model is emitted from rather than hand-mirrored. Declines on the
  shared fixture fell 7 → 2, and the `immediate-shift-encoding` reason is
  retired outright. Sensitivity was proven rather than assumed: 20 perturbations
  all flip to Invalid, including an extra `UXTB` appended to a correct lowering
  — the exact shape that returned a false *Verified* in v0.57.

- **The selector is split along the seam that already existed (#197, #1009).**
  `select_default` and `select_with_stack` now live in named modules; this lane
  moved 10,298 lines out, taking the root file 28,533 → 18,284. Both moves are pure relocations — every line
  in the new modules that is not in the original is a doc comment or
  `use super::*;`, with one exception: `select_default` gained `pub(super)`
  because its caller left the module. Byte-identical across all ten frozen
  anchors, per unit. The ratchet was made family-aware *first*, so the
  relocation earned no credit for the lines it moved.

  The headers now state what was previously archaeological: `arm_backend.rs`
  calls `select_with_stack` exclusively — it is the production path, the one
  `--relocatable` forces — and `select_default` is the legacy blind path
  reachable in full only through the `pub fn select()` API used by tests and
  benchmarks. A shipped scanner had claimed the opposite direction, and nothing
  in 28,000 interleaved lines contradicted it.


## [0.57.0] - 2026-08-14

**The checkers were the defects.**

Ten artifacts landed. In five of them the bug was not in the compiled code —
it was in the machinery that checks the compiled code. A verifier that
silently modelled nothing for 87 opcodes. A differential that *structurally
cannot* discriminate the miscompile it guards. An exhaustiveness claim resting
on a wildcard absorbing 175 of 222 variants. A "9 unattributed branches"
finding manufactured by another tool's hardcoded text. And a planning method
that would have written 32 false entries with its own disproof sitting beside
it. This is the fifth consecutive release where the defects concentrated in
the checkers, which makes it the pattern rather than a run of coincidences.

The unifying property: **each of those checks could not fail.** A gate that
cannot fail is indistinguishable from a gate that passes, right up until it
matters — so the through-line of this release is making them able to fail, and
proving it by making them fail on purpose.

### Fixed

- **A conditionally-written parameter was silently miscompiled on ARM and
  RISC-V (#970, #974).** `count_params` counted only parameter indices *read
  before written*. A parameter written before it is read — but only under a
  branch — was therefore not counted as a parameter at all, so its incoming
  argument register was never homed. Nor did zero-init rescue it: that is
  gated on the first access being a *read*, and here the first access is
  the write, so the slot is simply never written on the path that skips
  the branch. Exit 0, no decline, wrong code.

  On **RISC-V** the compiled function reads an **uninitialised stack slot**:
  with a poisoned stack it returns `0xDEADBEEF`, i.e. whatever the previous
  frame left there. That is an information-disclosure shape, not merely a
  wrong value. **ARM behaves the same way** — and that was *not* what the
  issue predicted. The prediction was that a merge-point `str r1,[sp]` would
  catch the still-live param; disassembly shows the `beq` jumps *past* it.
  Only executing it settled that, which is why the fix demanded red-first
  evidence per backend rather than letting one backend's result transfer.

  `referenced_locals` now lives in `synth_core::wasm_op` and the aarch64 copy
  added by #851 was deleted, so all three backends share one definition
  instead of three that can drift apart.

- **`ArmSemantics::encode_op` silently no-op'd 87 of 222 `ArmOp` variants
  (#923, #975).** Its `_ => {}` default left the state *unchanged* for any op
  it had no arm for, so the SMT model's opinion of those instructions was
  worth nothing in either direction. The sharpest case is not hypothetical:
  `rule_i32_rotl` is default-on and **Rocq-proved**, and emits `RSB` + `ROR` —
  both in the dropped 87. The Rocq proof was never in question; the SMT
  validator simply executed neither instruction.

  Measured in both directions: `i32.add → ADD ; UXTB` returned **`Verified`**
  (that computes `(x+y) & 0xFF` on silicon), and the shipped `i32.shl`
  lowering returned **`Invalid`** — the real reason the CLI declines shift
  rules, under a comment blaming a different cause. `exec_trap_subset_op`,
  whose doc says it "must never green-wash a trap derivation", defended itself
  with a hand-maintained allowlist that had drifted: three ops were
  allowlisted to delegate to a model that did not implement them.

  The default arm now records into `ArmState::unmodeled` — one source of
  truth, no mirror to rot — and both consumers turn that into a loud decline.
  Register shifts are modelled faithfully as `Rm<7:0>` per ARMv7-M
  A7.7.68/70/12/117, *not* mod-32. Graded honestly as **latent**: the CLI rule
  table uses 8 ops, all modelled. Residual 87 → 73, all now declining.

- **`writes_sp` claimed exhaustiveness over a wildcard absorbing 175 of 222
  variants (#946, #969).** Live, not latent — but the numbers were never
  wrong, and this release does not pretend otherwise. **142** of the 175
  give up with `true`, leaving **33** that answer otherwise; of those, three
  (`I64Popcnt`/`I64Rotl`/`I64Rotr`) emit real `PUSH`/`POP` and were bounded on
  ordinary modules. The bounds were correct because the push is net-zero and
  writes strictly *below* SP — **right for a reason nothing checked**. That
  premise is now a `WalkState` invariant, emitted bounds are identical, and a
  no-wildcard tripwire (structural *and* behavioural) prevents the arm
  regrowing.

- **gpio-thin reaches 494 B (#846, #976)**, from 502 B — not the 498 B the
  issue claimed, which contradicted its own arithmetic (`502 − 3×4 = 490`).
  Phase 2 of `elide_shift_masks` evaluates a masked seed's finite value set
  concretely, which no value-range domain can do here. The surviving mask is
  the load-bearing one, verified by disassembly.

  **The gate guarding it was blind.** Force-eliding the load-bearing mask
  reproduces the pre-#682 miscompile exactly, and the gpio differential
  reported *every check matching* — because for `mode ≤u 6` the amount is
  already < 32 and for `mode >u 6` the driver discards the result.
  Complementary conditions: no input to that driver can discriminate it. The
  actual guard is `i32_shift_mask_682_differential.py`. Recorded in the
  script, the CI step and the ledger. Separately, `gpio_configure` had `mode`
  hardcoded to `0x3` — 75 → 285 executed checks.

- **aarch64 written parameters are homed (#851, #971)**, so `local.set` and
  `local.tee` on a parameter lower instead of declining — 44/44 against
  wasmtime under unicorn and a native arm64 oracle.

### Added

- **MC/DC structural coverage over synth's own decision logic (#912, #978)**,
  closing an N/A that had recurred for six releases. The blocker was a
  mis-stated surface question, and answering it required rejecting two
  plausible surfaces on evidence:

  Native LLVM MC/DC **no longer exists** — `-Zcoverage-options=mcdc` was
  removed in Rust 1.91 (rust-lang/rust#144999), verified on three nightlies.
  Its surviving sibling `condition` is a trap: it *builds*, and emits
  `mcdc_records: 0` with zero MC/DC intrinsics. And witness over the fixtures
  synth compiles measures the *fixtures* — gap rows named five stdlib frames
  and zero synth functions. A surface whose gap rows cannot name a synth
  decision cannot notice a missing condition in one.

  Chosen: witness over a `wasm32-wasip1` build of synth's own crates, driven
  through the real `pub fn`s. It reconstructs decisions from *lowered* `br_if`
  chains, so a Rust `matches!` becomes a genuine multi-condition decision —
  **richer than the rustc capability that was removed**. Scoped to predicate
  classes that have already shipped bugs here (`static_data_addr`,
  `alloc_validator` — #871's fix *was* a condition added to that predicate —
  and the RV32 bounds gate). Exclusions named, including that WCET declines
  are match-dispatch where MC/DC is structurally inapplicable.

- **Documentation — claims corrected against source (#946, #968).** The
  Tier 2/3 half of the honesty sweep: ~26 items re-grounded on what the code
  actually does, each verified against the source rather than against the
  issue text. Corrections included the WCET `CEIL` rationale ("with margin" →
  EXACT), i64 div/rem described as a library call when it is an inline
  64-iteration loop, an aarch64 decline list naming ops that had shipped
  lowerings, 40 → 50 DSL rules, and Qed counts re-derived so `coq/STATUS.md`'s
  table sums exactly. One item was the legitimate "the issue was stale, the
  doc was right" outcome and is recorded as no-change.

- **Verified origins for compiler-introduced object branches (#944, #967).**
  The premise was false: the 9 "branches with no WASM origin" were all real
  source ops witness never instruments. The genuinely unattributed population
  was elsewhere, and now carries origins from a closed verified vocabulary,
  never guessed.

### Changed

- **A declined REQUESTED export now exits non-zero (#952).** Previously a
  module whose export synth could not lower compiled with **exit 0** and the
  symbol simply absent from the object, so a loud decline at the compiler
  became a silent one at the build-system boundary — the link failed later,
  somewhere else, or the missing entry point shipped. This matters more now
  that declining is the *designed* outcome for several shapes. A declined
  non-exported internal helper is unaffected (still a warning-only skip), and
  `--allow-skipped-exports` restores the old behavior for corpus sweeps where
  per-function declines are expected and counted downstream.

  Eight in-tree oracles and three Rust tests took that opt-in, because the
  flag silences the very gate this change adds and is only safe where a
  non-vacuity floor still notices a *new* decline. Five were measured tight:
  `unreachable_665` (8/8), `i64_globals_643` (28/28),
  `float_select_return_782` (702/702), `i64_float_conv_869` (96296/96276) and
  `trunc_sat_782`. The other three — `call_indirect_275_selfcontained`,
  `i64_param_518_riscv_loudskip`, `wast_conformance_928` — carry floors too,
  but `i64_param_518_riscv_loudskip`'s is `compiles >= 1`, which is a floor
  and not a tight one. Named rather than folded into the claim.

## [0.56.2] - 2026-08-13

Security and soundness patch. Three fixes and one verification-coverage
closure, pulled forward from the v0.57 scope because the first of them is a
live vulnerability in a shipped release.

### Fixed

- **ARM `--safety-bounds mask` emitted an IDENTITY mask on a zero-byte memory
  (#959, SECURITY).** The mask path exempted `bytes == 0` from its
  power-of-two gate, so a module declaring `(memory 0)` compiled with exit 0
  and `movw r10, #0x0` in the reset handler. The runtime guard computes
  `R10 - 1`; with `R10 = 0` that is `0 - 1 = 0xFFFFFFFF` — a mask that masks
  nothing. Every access then executed unmasked at `[R11 + addr]`: unbounded
  out-of-bounds read *and* write, in the mode whose entire purpose is to bound
  them. Now refused.

  This is the same disease as #953 one release earlier, on the other backend
  and in the other direction: there `0` meant "unset" and *invented* a
  64 KiB bound; here `0` meant "no bound needed" and *erased* the one that
  existed. Both were a numeric `0` serving as sentinel and legitimate value at
  once — which is why the fix arrived as a **sweep** of that collision class
  (54 sites examined, 4 converted) rather than a single patch. The sweep also
  fixed a regression the #953 patch itself introduced on the rv32
  `--func-index` path, and a #932 attestation defect.

- **thumb-2: a branch target could land mid-instruction (#930, #961).** An
  `End`-in-`if` misattribution let a branch resolve to an address inside a
  32-bit instruction rather than at its start, so execution resumed on the
  second halfword of a wide encoding — arbitrary decode, not a trap. Fixed,
  plus an SC-5 branch-target boundary gate that checks every emitted branch
  target against the instruction-start set, so the class cannot regrow
  silently.
  **Affected versions:** with the fault fixed in 0.43.0 (#740), a conditional
  branch can jump to the wrong place in 0.11.12 to 0.56.1.

- **WCET: `I64Const`/`I64Ldr`/`I64Str` were unpriced in the cycle model
  (#936, #962).** Two opcodes accounted for all nine unmodeled-op declines.
  An unpriced op contributes zero cycles to a bound that is only useful if it
  is an *over*-estimate, so this was an unsound-bound risk, not a coverage
  gap. Priced against the documented Cortex-M3/M4 worst cases.

### Changed

- **`synth verify` now covers `i32.const` and reports the decline denominator
  (#933/#935, #958).** `i32.const` was covered by *neither* verification half
  — the Rocq side had it `Admitted` and the SMT side declined `Const`, so a
  reader of either could reasonably assume the other had it. The Rocq
  obligation is now discharged with a real `Qed` (592 total), and `verify`
  reports how many rules it *declined* rather than only how many it checked:
  a 100 % pass rate over an unstated denominator is not a coverage claim.

Scope note: RQ-57-SENTINEL, RQ-57-BRTARGET, RQ-57-WCET2OPS, RQ-57-I32CONST and
RQ-57-RULEINV were planned for v0.57 and ship here instead. The move is
deliberate and logged in the rivet artifacts — SENTINEL carried a live
security fix, and the other four were already merged on `main`, so a tag that
excluded them was not available.

## [0.56.1] - 2026-08-13

Security patch. One fix.

### Fixed

- **rv32: a module declaring `(memory 0)` got a 65532-byte bounds guard (#953,
  SECURITY).** `--safety-bounds software` is the mode whose entire purpose is to
  make every out-of-bounds access trap. A zero-page module got a bound baked at
  **65532** — byte-for-byte the guard of a 1-page module — so every address in
  `0..=65532` passed the check and the access was performed against a memory with
  no bytes. Reads **and** writes.

  ```
  lui  t1, 0x10          ; 65536
  addi t1, t1, -0x4      ; 65532   <- bound for a ZERO-byte memory
  bltu t1, t0, ...       ; trap only if 65532 < addr
  ```

  Root cause: `0` used as both a value and a sentinel.
  `config.linear_memory_bytes == 0` meant "unset — a hand-built driver with no
  module context, fall back to 1 page" **and** is exactly what `(memory 0)`
  produces. The two were indistinguishable, so the fallback invented a bound for
  a module that declared none.

  This is the same defect as #932 — fixed in v0.56.0 — running the other way:
  there `unwrap_or(0)` turned "no floor establishable" into "the floor is 0
  bytes" and *stripped* guards; here `0` meant "unset" and *invented* one.

  The fallback is deleted. `linear_memory_bytes` is now the size, full stop —
  `0` means zero bytes, and a caller with no module context states the size.
  That was measured rather than assumed: removing it broke exactly one test, and
  the bytes it rejected contained `ebreak` — rv32 already folds to an
  unconditional trap at size 0, which is correct and is what **aarch64** does
  (`brk #0`). ARM was never affected; it derives its bound from a runtime
  register with an underflow check. **rv32 was the anomaly**, which is what makes
  this a fallback to delete rather than a design gap to fill.

  Gated by `rv32_zero_memory_953_differential.py` (CI-wired): 9 vectors across
  load/store/load8, asserting synth traps **iff** wasmtime traps, observed as a
  real `ebreak` intercept rather than a wrong return value. **6/9 failed before
  the fix, 9/9 pass after**; the three `65536` vectors trapped beforehand too and
  are the non-vacuity control.

  Reported by gale 30 minutes after v0.56.0 published.


## [0.56.0] - 2026-08-12

**The factory, not the instances.** Two silent miscompiles closed, and — the
theme — the *checkers* that should have caught them made potent. Most of this
release is gates: several were passing over nothing, one covered half of what
its name claimed, and one told users the opposite of the truth. The recurring
finding of the last four releases is that defects concentrate in checkers
rather than checked code, so this release went at the checkers deliberately.

### Fixed

- **RV32 `br` out of a value-producing `block` discarded its value (#931,
  CRITICAL).** The branch computed its value into one register and the merge
  read a different one — the *fallthrough* register — so the block yielded the
  not-taken path's value. `synth compile` exited 0 with no warning. This is the
  most basic form of structured control flow carrying a value, so the blast
  radius covered `block`, switch-style dispatch and label shadowing alike (8
  `labels.wast` assertions).

  ```wat
  (block $exit (result i32) (br $exit (i32.const 1)) (i32.const 0))
  ```
  wasmtime → `1`. RV32 → `0`.

  Root cause: `lower_br` emitted a bare `jal` and moved nothing — and `br` does
  not pop, so the branch's value stayed on the vstack, the fallthrough
  expression allocated a *different* register to avoid the live one, and the
  merge read that one. The stale vstack entry **was** the miscompile.

  `#343` already built this exact join for `if`/`else` arms; it was simply never
  applied to `br` edges. `br_table`'s own doc comment even recorded that "plain
  `Br`/`BrIf` share the underlying limitation" — `br_table` loud-declines it,
  `br` shipped silent.

  Every exit edge now reconciles onto the frame's canonical result registers,
  with the fallthrough's moves emitted *before* the end label so the taken edge
  jumps over them. Arity comes from the vstack delta above the frame
  checkpoint, so no block-type threading (#509) is needed. Where that delta
  over-counts across frames the selector LOUD-DECLINES rather than pick a
  register — a **reach reduction with intent**, replacing a silent wrong answer
  (measured 0 where wasmtime says 42) with a compile error.

  Gated by `rv32_br_value_931_differential.py`: 17 vectors executed under
  unicorn against wasmtime, **9/17 failing before the fix, 17/17 after**.

- **A 64-bit call argument is now DECLINED instead of miscompiled (#929).**

- **`--proven-safe` could elide bounds guards against a floor it invented
  (#932, SECURITY).** For a module whose memory is IMPORTED, the derived floor
  was `0`, because imported memories live in `imports`, not `memories`. The
  fail-closed contract inverted: the honest document was rejected while the
  vacuous one stripped real guards, and synth reported proving accesses
  in-bounds "against the 0 B floor" — self-refuting, since no access is in
  bounds of a zero-byte memory.

### Changed — gates that now do what their names say

- **The official wast assertions are EXECUTED, not discarded (#928).** The
  suite graded "did an ELF come out". It now compiles each module, runs it
  under unicorn, and compares against the `.wast`'s own expected literal —
  **240 executed assertions over 25 files**. The floor is asserted on the number
  that means something (`checked`), not on emulator entries: 23 of the 263
  entries are assertions that fault and then decline, so an `emulations` floor
  alone would let the executed count fall 240 → 205 and stay green.

- **`Version Pin Sweep` now covers all four release surfaces (#924).** It is one
  of the nine *required* contexts, so green reads as "the release's versions are
  consistent" — and it checked two of four. `Cargo.lock` had no backstop of any
  kind; the only `--locked` in the workflow installs a tool. Caught by hand
  twice (v0.52 cold review, v0.55 assembly) and never by a gate. Each new leg is
  negative-controlled, including the case a naive check misses: a member missing
  from the lock *entirely*, which is a different failure from one at the wrong
  version. A `cargo metadata --locked` step additionally catches the orphaned-
  transitive-entry class, which had left `main` red on an unrelated job since
  the wit-component bump.

- **An artifact cannot claim a test that does not exist (#911).** Shipped
  unfixed in v0.55; the class is now checked, status-aware — a dangling citation
  is a note under `proposed` and a failure under `verified`.

- **`codecov/patch` is explicitly informational, with a threshold someone chose
  (#923).** There was no `codecov.yml` at all, so it ran on defaults nobody
  picked and failed on essentially every PR. The measurement that preceded it
  refuted its own premise: differential-asserted files read *higher* (86.2 %)
  than unit-only ones (83.4 %), and the largest genuine gap turned out to be
  `synth-verify/src/arm_semantics.rs` (2481 lines, 47.4 %) — not the backend the
  hypothesis pointed at. `project` at 80 % blocks; `patch` posts but does not
  pretend to gate.

- **A Bazel step that reported a silent pass now says what it did (#945).** The
  Renode wast matrix selects **zero** tests, and `|| [ $? -eq 4 ]` was reporting
  that as green.

### Documentation — claims corrected against measured behaviour

A two-scanner sweep over ~930 claims found **30 genuine disagreements** (#946),
with both scanners instructed to report the disagreement and never rule on
which side was right. That framing was load-bearing: of the resolved items the
answer differed every time, and one scanner *premise* was itself false.

- **`--volatile-segment` is not free.** It was documented as inert plumbing;
  measured **36 B → 74 B**. With the CSE levers already off the flag changes
  nothing (98 B either way), which pins the delta as exactly the intended
  back-off. Most stale docs understate what ships and cost nothing; this one
  told users a flag that doubles code size was free.
- **The VCVT precondition now names its guarantor.** "The selector guarantees
  `dm` is a dead temp" is true of `select_with_stack` — the one the compiler
  actually uses — and not of `select_default`. The claim "never S0" was removed:
  it is false (`vcvt.s32.f64 s0, d0` on a three-line module) *and* unnecessary,
  since `S(2m)` is always `dm`'s own dead half.

  Both belong to a class worth naming: **a soundness argument that is locally
  true and cites the wrong reason.** Both halves read correct, so neither a
  prose-vs-prose check nor a doc-vs-source diff finds them — only writing a new
  consumer does.

### Deferred to v0.57 — logged, not silent

`RQ-56-GPIO` (#846, changes shipping bytes for a 4-byte win), `RQ-56-A64PARAM`
(#851, aarch64 param homing), and a newly-created `RQ-57-I32CONST` (#933, a Rocq
*contract* change across 9 `.v` files under the "never weaken a theorem to force
a Qed" gate). #933 had no rivet artifact at all, and an untriaged issue is
invisible to the plan.


## [0.55.0] - 2026-08-07

### Added

- **`unmodeled-op` declines now NAME the op and its byte offset (#921).** gale ran
  `--emit-wcet` over a 31-function object and got 9 `unmodeled-op` declines
  carrying `{name, reason, note}` and nothing else — the second-largest decline
  category, with no way forward but hand-bisecting the object. Every other reason
  is actionable on its face; this one was not.

  The record gains optional `op` (the `ArmOp` variant name) and `offset` (byte
  offset within the function), exactly as requested and purely additive — absent
  for every other reason, so existing consumers are unaffected:

  ```json
  {"status":"declined","name":"f","reason":"unmodeled-op",
   "note":"op not classified by the cycle model","op":"I64Ldr","offset":8}
  ```

  `op` is derived from `Debug` rather than a hand-written table, so a new `ArmOp`
  variant is named correctly for free and there is no second source of truth to
  drift (#682/#890). `offset` comes from the REAL encoder — the same source
  `WcetLoopBound::head_offset` uses, so a decline site and a loop head
  cross-reference in one disassembly — and is OMITTED, never estimated, when a
  preceding op is one the encoder refuses: a drifted offset sends the reader to
  the wrong instruction, which is worse than sending them nowhere.

  **The enum's own doc comment was false and is corrected.** It claimed the
  variant was "never emitted in a released build (the classifier is exhaustive
  with no wildcard)". `op_cost` has no wildcard arm — exhaustive in the
  compiler's sense — but many of its arms return `Unmodeled` deliberately (the
  i64 pseudo-ops, the whole MVE/Helium f32 family). Exhaustive over variants is
  not costed for every variant, and gale hit the difference on the first real
  object.

  Measured rather than assumed: locally `i64.load` reproduces the decline
  (`I64Ldr`) while `i64.add`, `i64.ge_s` and `i64.extend_i32_u` all come out
  BOUNDED — the selector expands those before the WCET pass sees them. So "it
  will be the i64 family" was a guess not worth shipping; the new field answers
  it on gale's object instead of by inference from ours.

- **VCR-RA-010: the const-remat seam is DERIVED, not believed.** scry's interval
  domain identifies locals with a singleton interval `[c, c]` — provably
  constant values a register allocator can REMATERIALIZE at the use instead of
  spilling and reloading. Until now that signal was a dev-dependency test
  (`scry_const_remat_signal.rs`); it is now an allocator input, and the whole
  design question is what "input" is allowed to mean.

  A wrong `--proven-safe` verdict (#901) elides a bounds guard — a memory-safety
  hole. A wrong const-remat verdict would re-emit the wrong VALUE — a
  miscompile. So the seam is built like `--wcet-hints`, not like a trusted fact:
  **eligibility is derived from the emitted ARM stream; the hint only GATES
  consumption and can never create an eligible site.** `plan_const_remat` walks
  the final stream and admits a reload only where it can itself see the constant
  definition reaching the spill with no intervening write. `MOVT` over an
  unknown low half stays unknown; a non-constant store retires the slot; a
  branch, call or label closes the window.

  The conservatism is large and REPORTED rather than hidden: any op the walk
  cannot classify clears all state, and `reloads_seen` / `windows_closed` are
  emitted alongside the site count so a small number reads as "narrow window",
  never as "small opportunity". Widening that set op-by-op is the named
  follow-up. Flag-off (`HintGate::closed()`), so bytes are unchanged.

  MUTATION-CHECKED, and the mutation earned its keep: it found the red-first
  test `lying_hint_yields_no_candidates` passing for the WRONG REASON. It
  offered the hint value `999` while a broken stream walk invents `0`, so the
  gate's value comparison did the rejecting and the test stayed green with the
  property it names broken. Fixed to run the gate OPEN, so only the stream check
  can reject; it now goes red under that mutation, as do 2 other tests.

- **Oracle steps assert EXECUTION, not exit status (#910 F10).** Measured first,
  and the premise was understated: not the 63 oracles #890 wired, but **152 of
  the 160** workflow steps that run a `scripts/repro/` oracle asserted nothing
  beyond the process exit code — the pre-#890 hand-wired steps included; exactly
  8 asserted a printed verdict or count. Exit 0 cannot tell *"emulated 240
  vectors, all bit-identical to wasmtime"* from *"the fixture list came back
  empty, printed PASS"* — #890's inert gate one level down.

  `scripts/oracle_run.py` is an in-process driver (`runpy`) that wraps
  `unicorn.Uc.emu_start`, `wasmtime.Func.__call__` and `subprocess` `synth …
  compile …`, so the count comes from the emulator rather than the harness's own
  bookkeeping — a comparison loop that never runs cannot fake it. 159 CI step
  lines now route through it, and **no harness was edited**. Chosen over 152
  bespoke greps (152 patterns to keep in sync with 150 harnesses' output strings
  is the mirror-drift shape this repo keeps paying for).

  Each `wired` oracle declares a `# ci-checks:` floor next to its `# ci-status:`
  line — same locality argument, enforced per run, `>=` never equality so
  adding a fixture cannot redden a step. **Every floor is measured**, obtained
  by executing each CI step *verbatim* out of `ci.yml`. The four oracles that
  self-report a check count agree with the driver **1:1** (`#846 CHECKS=75/75`
  → 75; `35 checks (23 trap, 12 value)` → 35; `17 checks` → 17; the 662
  float-boundary checks → 662) — and the counter is still called `emulations`,
  not "checks", because naming a measurement after something it does not measure
  is the defect this lane exists to remove.

- **The differential population is reported, and ratcheted.** **136 oracles
  assert 295,621 emulator entries per CI run**; 7 assert a printed count, 9
  assert compilations, 1 can bind to nothing. Reported **per mode and never
  summed across modes** — three different units, and one impressive combined
  figure is exactly the instrument defect being fixed.
  `oracle_wiring_check.py --min-emulation-floor 295621` enforces the total in
  the already-required `Claim Check` job (a brand-new job is not a required
  context on `main` and could sit red for weeks — the #890 failure), sharing the
  driver's header parser by import rather than re-implementing the grammar.
  `scripts/oracle_evidence.py` closes each of 37 oracle jobs with what it
  *measured*, asserting every record met its floor and that the expected number
  of oracles reported at all — a step deleted, commented out or skipped by an
  early exit leaves the ledger short and reddens the job instead of quietly
  shrinking the number.

- **The weak floors are itemized, not averaged away**
  (`scripts/repro/ORACLE_WIRING.md`): `aarch64_matrix.sh` (a POSIX shell oracle
  the in-process driver cannot instrument — its step already carries its own
  `>= 32 accepted ops` assertion), `i64_param_518_riscv_loudskip.py` and
  `postlink_359_oracle.py` (`compiles >= 1`; a loud-skip contract and a
  link-layout assertion, neither of which executes by design), the five
  `fact_spec_*` differentials (`compiles >= 2`; each has a `--expect-decline`
  leg that emulates nothing, and a floor that only holds for the good leg is not
  a floor), `call_indirect_275_selfcontained_differential.py` (`compiles >= 4`),
  and the #275 RED non-vacuity step, deliberately not routed because it inverts
  its verdict.

- **`VCR-VER-004` now exists in the roadmap.** It shipped in v0.54 and appeared
  in the CHANGELOG, the feature matrix and CI — but not in the file README calls
  "the single source of truth for roadmap status". The entry records the four
  axes on which it fails *differently* from the two validators that shared a
  blind spot, and all three of its limits, including the one that bounds the
  whole claim: **the op model is still shared.** Def/use extraction for all three
  instruments runs through `liveness::reg_effect`, so a mismodeled op remains a
  common blind spot; `VCR-VER-004` closes the shared-*contract* hole, not the
  shared-*op-model* hole, and until `synth-verify`'s `ArmSemantics::encode_op` is
  pinned against it, "three independent validators" would be an overclaim.

- **aarch64 `br_table` + value-carrying `block`/`loop`/`if` (VCR-A64-CF-001,
  #851).** The two largest entries left in the VCR-SEL-005 third-backend
  complement were structural, not arithmetic — and both made whole functions
  skip on `-b aarch64`. `br_table` now lowers as a compare-and-branch chain
  (`cbz` for entry 0, `cmp`+`b.eq` per further entry, then the default `b`),
  deliberately the same construction #882 chose for RV32 so the two backends
  stay reviewable against each other; the index is compared in the W view, so
  the UNSIGNED index rule holds exactly and every out-of-range index —
  including the "negative" i32s that denote huge unsigned values — reaches the
  DEFAULT. One table may MIX a backward loop header with forward block ends.
  A value-carrying frame reserves a reconciliation register that every incoming
  edge deposits into (`br`/`br_if` at the branch, the then-arm at `else`, the
  fall-through at `end`), so the frame's result sits in ONE register on every
  path — i32/i64 through `mov x`, f32/f64 through `fmov d`. The aarch64
  selector goes **184 → 185 ops**.
- **The soundness-critical asymmetry is by construction, not by test.** A `br`
  to a LOOP label targets the header and carries the loop's PARAMETERS, not its
  results, so a `loop (result T)` back-edge must reconcile NOTHING — the frame
  carries `label_arity` separately from `result_arity` and branch
  reconciliation is driven off the former. The natural wrong implementation
  (reconcile whenever the frame has a result) stamps a garbage value into the
  result register on every iteration.

- **VCR-DEC-001 increment 4 (VCR-REACH-001, #242) — the graph-colouring
  allocator models the i64 register-PAIR ops.** Increments 2 (joins) and 3
  (calls) both returned *do not flip*, and both for the same reason: the
  limiting factor is REACH, not soundness. Every function the colourer emits is
  clean under all three instruments; it simply declines too often. A per-function
  census of WHICH ops force the biggest decline bucket — `unmodeled-op`, 175 of
  the corpus's declines, 47 % of the total — attributes **167 of the 175 to one
  family**, the i64 register-pair pseudo-ops. This increment models the verified
  subset of that family (`I64Const`, `I32WrapI64`, `I64Ldr`, `I64Str`,
  `I64SetCond`/`SetCondZ`, `I64ExtendI32S`, `I64Shl`/`ShrU`/`ShrS`).

  Measured on the 633-function v0.54 ARM repro corpus (ELF symtab bytes,
  `--emit-wcet` sound bounds), so the comparison is apples-to-apples with
  increment 3 despite this lane adding its own fixture:

  | | greedy | inc 3 | inc 4 |
  |---|---|---|---|
  | applied (relocatable) | — | 316 | **411** |
  | applied (self-contained) | — | 113 | **204** |
  | bytes, relocatable | 41438 | −100 | **−110** |
  | bytes, self-contained | 49930 | −120 | **−132** |
  | WCET bound, relocatable | 14009 | −33 | **−33**, 0 regressions |

  `unmodeled-op` **175 → 61**. Reach is up 30 % / 81 %; bytes moved 10 / 12 more.
  That gap IS the finding, and it confirms increment 3's diagnosis: reach
  converts into bytes almost entirely through `shrink_callee_saved_saves`, which
  is LEAF-ONLY. **Still flag-off, and the flip criterion is no closer on bytes.**

- **Latent miscompile FOUND here, fixed in #919 (#916): the i64 zero-fill
  mis-encodes for a high destination.** The Thumb expansions zero a half with
  the 16-bit `MOVS` T1 form, `0x2000 | (rd << 8)`, whose `rd` field is three
  bits — for R8 that is `0x2800`, i.e. `CMP r0, #0`, and the half is never
  zeroed. Same class as #180 / H-CODE-9, and the same one #311 already fixed for
  `I64SetCond`. REACHABLE in shipped code (`rv32_cmp_select_472.wat` on
  cortex-m4 emits `I64ShrU { rd_hi: R8, … }`), unobservable *there* only because
  an `I32WrapI64` discards the high half immediately — which is luck, not a
  guarantee.

  This lane found it and declined to fix it, on the reasoning that the
  hand-emitted halfwords carry fixed internal branch displacements. #919 fixed
  it and the scope was **five sites, not the two named here** — `I64Clz`,
  `I64Ctz` and `I64ExtendI32U` zero a half with the same form under **no
  precondition at all**, where the shift pair at least needed a `≥ 32` count.
  Three validators were blind to all five: the estimator tested only low
  registers, the certifier was fed R0/R1, and nothing executed a shift that kept
  the high half. What surfaced it was the colourer refusing to put its name to
  such a stream (`i64-16bit-form-high-reg`) — a decline that was right about a
  defect none of the checkers could see.

- **`VCR-VER-004` now exists in the roadmap.** It shipped in v0.54 and appeared
  in the CHANGELOG, the feature matrix and CI — but not in the file README calls
  "the single source of truth for roadmap status". The entry records the four
  axes on which it fails *differently* from the two validators that shared a
  blind spot, and all three of its limits, including the one that bounds the
  whole claim: **the op model is still shared.** Def/use extraction for all three
  instruments runs through `liveness::reg_effect`, so a mismodeled op remains a
  common blind spot; `VCR-VER-004` closes the shared-*contract* hole, not the
  shared-*op-model* hole, and until `synth-verify`'s `ArmSemantics::encode_op` is
  pinned against it, "three independent validators" would be an overclaim.
- **`--proven-safe`: bounds-check elision on scry's proof, fail-closed and
  attested (VCR-MEM-004, #901).** `synth compile --proven-safe
  safe-accesses.json` consumes scry's `scry/safe-accesses/v1` verdict list
  (producer: pulseengine/scry#114) and drops the `--safety-bounds software`
  inline guard at exactly the access sites scry's sound abstract
  interpretation proved in-bounds against the memory's **guaranteed minimum**
  size — a floor wasm memory can only grow away from, so the verdict survives
  `memory.grow`. New `synth_memory::ProvenSafeBoundsChecker` (the fifth
  `BoundsChecker` strategy, and the first proof-informed one) and
  `synth_core::proven_safe` (ingestion + attestation).

  **The deliverable is the refusal logic, not the speedup.** Every question the
  ingestion can ask is answered fail-closed, and fail-closed always means the
  same thing — elide NOTHING, warn, exit 0:

  - a `module_sha256` that does not match **the exact bytes handed to the
    decoder** (after `.wat` parsing, after loom, after the #418 arena-bind
    rewrite). Binding the hash there is deliberate: a pre-compile rewrite that
    shifts function/operator indices also breaks the hash, so index skew and
    byte skew are ONE gate. Eliding on a stale analysis is a memory-safety
    hole, not a stale optimization;
  - a `memory_min_bytes` that disagrees with this module's declared floor (a
    matching hash implies they are equal, so a disagreement means the producer
    is broken — and a broken prover is not trusted);
  - a malformed, missing, or wrong-schema file — the `wsc.facts` fail-safe skew
    rule applied to a JSON carrier. No input can turn a good compile into a
    failed one;
  - a `(func, pc)` key that does not validate against the DECODED operator
    (must exist, must be a linear-memory access, must have the declared access
    width). scry#114's `pc` is the 0-based **wasmparser operator index**; if a
    producer ever emitted wasm byte offsets instead, nearly every entry fails
    this check and the build elides nothing **loudly** rather than stripping
    the guard off the wrong access;
  - a function that `SYNTH_FACT_SPEC` specialized, which renumbers the index
    space the verdicts are keyed in — refused per function, never silently
    remapped.

  **Absence from the list means "not proven", never "unsafe":** an unlisted
  site keeps its guard, so a partial verdict list yields a partially-guarded
  binary. "Flag given, file accepted, nothing elided" is diagnosed by name
  rather than reported as success.

  **The flag never silently does nothing.** Guards are stripped on the ARM
  backend under `--safety-bounds software`; under any other backend or bounds
  mode the verdicts are still ingested and verified, but the attestation
  records ZERO elisions and names the reason, so it can never claim an elision
  that did not happen. On the single-function path (`--func-index` /
  `--func-name`), which builds no marks and has no attestation surface, the
  flag is REFUSED loudly rather than ignored (the #865 silent-no-op shape).

  **Attestation (sigil):** every `--proven-safe` compile writes
  `<output>.proven-safe-elisions.json` (`synth-proven-safe-elisions-v1`) with
  the elision set, each site's authority, the scry version, both module hashes
  and both memory floors — **emitted on refusal too**, so sigil can tell
  "nothing to elide" from "file rejected".

  **Measured** on `scripts/repro/proven_safe_bounds_901.wat` (Cortex-M4, 8
  guarded accesses, 5 proven): `probe` **232 → 152 B** (80 B, 58 % of the
  138 B guard tax, 34.5 % of the function) and **70 → 45 executed
  instructions** (36 %). Proving all 8 lands byte-identical to the
  `--safety-bounds`-off floor. The per-site win is the same magnitude #494
  publishes because it is the same guard strip — what is new is the authority
  and the fail-closed binding, not the byte. This also converts
  `SoftwareBoundsChecker`'s long-standing "~25-40 % overhead" doc comment from
  an assertion into a measurement (the real tax on this access-dense kernel is
  +147 % bytes / +133 % instructions), pinned in `claims.yaml`.

  Gated by `crates/synth-cli/tests/proven_safe_bounds_901.rs` (11 byte gates)
  and `scripts/repro/proven_safe_bounds_901_differential.py` (207 checks,
  unicorn vs wasmtime, CI-wired in the new `proven-safe-oracle` job): an
  in-bounds sweep where elided ≡ guarded ≡ wasmtime on return value AND the
  full 64 KiB memory image, out-of-bounds accesses at NOT-PROVEN sites that
  still trap, and a fail-closed leg that applies one module's verdicts to a
  mutated module whose keys all still validate — deleting the hash comparison
  turns it RED with a real `UC_ERR_READ_UNMAPPED`. Opt-in; frozen anchors
  10/10 (the mark vector defaults empty).

### Changed

- **The evidence now says what it measures (#910).** `Code Coverage` was red
  repo-wide until v0.54 fixed a test binary-path bug. Green and quotable, it was
  structurally misleading: it runs `cargo llvm-cov --workspace`, i.e. the Rust
  test suite in process, while this project's strongest evidence — the execution
  differentials — spawns the compiler as a separate, **uninstrumented** process
  from **other CI jobs**, emitting no profile data at all. So
  `synth-backend-aarch64/src/backend.rs` reads 41.6 % and
  `instruction_selector.rs` 42.7 % while both are exercised end-to-end
  constantly. The number understates real testing *and* cannot be read as
  completeness. Renamed to **`Rust-test Line Coverage (unit + integration
  only)`**, with the scope caveat carried in three places that travel with the
  number (the job body, `$GITHUB_STEP_SUMMARY`, the README badge) and pinned in
  `claims.yaml` so it cannot be dropped while the percentage stays quotable.
  #910 option 1 — instrumenting the binary the differentials run — was
  **declined**: it changes the artifact under test (these oracles exist to
  execute the *shipped* bytes) and buys precision on an axis that is still the
  wrong completeness instrument.

- **Three named residuals replace two blanket declines.** `br_table` past 16
  targets (`BR_TABLE_MAX_TARGETS`, the same threshold RV32 uses — the chain is
  O(n) and PC-relative jump-table dispatch is a follow-up), a `br_table` whose
  targets are value-carrying (the flat chain has no per-path edge to deposit a
  result on), and a block type with PARAMETERS or MULTI-VALUE results (the slot
  is one register). Each loud-declines with a machine reason and is pinned BY
  NAME in `br_table_subshape_asymmetry_882`, which fails in both directions —
  partial coverage with named gaps rather than a claim that cannot be backed.
  The `br_table` whole-op entry is deleted from `aarch64_known_divergences()`;
  the parity gate's stale-entry check is what forced the deletion.
- **The #554 float-honesty fixture moves again.** It targeted a value-carrying
  f32-result `block`; that shape now lowers, so the fixture re-points at a
  float construct that genuinely still declines — a NON-LEAF function reading
  an f32 parameter (float params live in `v0..v7`, which a `bl` clobbers, and
  the encoder has no FP store to home them with).

- **VCR-RA-003's join-availability half now covers the i64-pair family — on the
  DEFAULT build.** It built its CFG from `reg_effect` alone, so every
  i64-containing function returned `NotAttempted`: the interesting half of the
  validator never ran. Measured over 640 functions with the allocator flag OFF:
  **Consistent 440 → 560, NotAttempted 200 → 80** — a 60 % cut in the declining
  half, unconditional and not gated behind `SYNTH_GRAPH_ALLOC`. Verified as a
  shipping-path change: 0 hard errors across the corpus on both the relocatable
  and self-contained paths, and all 633 pre-existing relocatable functions plus
  all 1059 self-contained ones byte-identical to v0.54.

### Fixed

- **The traceability graph disagreed with itself in four places, and the gate
  that should have said so could not see two of them (#893, #396).** No code
  behaviour changes here; what changes is whether the project's evidence
  artifacts can be trusted to mean one thing.

  - **`VCR-DEC-003` pointed at an issue NUMBER where an artifact id belongs.**
    `traces-to: synth:396` reads as "artifact 396 in repo synth" and no such
    artifact exists. The link is not deleted: synth#396's own body says
    *"Tracked in rivet as VCR-COV-001"*, and `VCR-COV-001`'s title carries
    "(synth #396)", so the link now targets the artifact and the issue number
    moves to the tags, where it is a reference rather than a resolvable target.
  - **`GI-FPU-002` was declared TWICE, and the stale copy won.** The id existed
    in `gale-integration.yaml` (`proposed`, the original #369 ask) and again in
    `verified-codegen-roadmap.yaml` (`implemented`, PR #705's phase-1 delivery
    record). rivet loaded the second over the first, so the graph reported the
    requirement as NOT STARTED while README and CHANGELOG report #369 closed,
    f32 complete v0.41, f64 complete v0.43, VFP spilling v0.53. Merged — not
    deleted, because each copy carried edges and evidence the other lacked —
    into the id's namespace home, and de-staled to `implemented` with the two
    remaining float declines named rather than implied away.
  - **`VCR-RA-004` was `proposed` for a resolver that shipped in v0.11.38.**
    v0.53's VFP-spilling lane tagged its work with that id and the issue read it
    as one id meaning two things. The evidence says otherwise:
    `synth_synthesis::parallel_move` is verbatim what the artifact specifies,
    the artifact's own tags already said `release-v0.11.38`, and v0.53 *extended*
    it to the VFP file rather than reusing its name. Only the status field had
    never been flipped — minting a second id would have created the collision
    the issue was trying to remove. Now `implemented`, with `SWVER-022` closing
    the right side of the V by a typed `verifies` link instead of a paragraph.
    Deliberately **not** `verified`: the property test the criteria demand does
    exist and does exactly what they specify (6000 sequentializations against a
    reference parallel semantics), but the second pitfall the artifact names —
    split points inside hot loops — is still bounded by assumption, and that
    residual is now written down.
  - **`VCR-SEL-005` said "BOTH the ARM and RISC-V selectors"** for a gate that
    has spanned three backends since v0.53 (#883). Correcting the count exposed
    that every ledger *size* asserted around it had also drifted — and all in the
    flattering direction, describing gaps that have since closed: the roadmap
    said 21 entries for an array of 18, `known_divergences`'s doc comment said
    19, and `aarch64_known_divergences`'s said "the SEVEN below" over an array of
    5. The stale-entry check already forces a closed gap to retire its ledger
    line; nothing forced the prose *about* the ledger to move with it.

- **Two verification artifacts were added to close gaps the status fixes
  revealed** (`SWVER-022` for VCR-RA-004, `GI-FPU-VER-002` for GI-FPU-002).
  Neither gap was created by this work — a `proposed` artifact is not
  lifecycle-checked, so the wrong statuses had been *hiding* them. The evidence
  existed and was already named in both requirements' criteria; it just had no
  typed `verifies` link. Measured on `rivet coverage` (the job's second step):
  sw-req V-closure **31/60 → 33/60**, weighted overall **90.3 % → 90.7 %**.

- **The `Rivet Validation` job had two blind spots — one per defect above.**
  Both errors sat in a green tree, which is not a coincidence: the filter
  anchored on `^  ERROR:` and so never saw rivet's filename-prefixed diagnostics
  (the duplicate-id class), and its cross-repo exemption waved through any target
  containing a colon — including `synth:`, our own prefix. Fixed structurally
  rather than by allowlist, and proven red-first by replaying the exact step
  against both trees: exit 1 naming both errors on the pre-fix artifacts, exit 0
  after.

### Verified

- `scripts/repro/aarch64_brtable_blockvals_851_differential.py` (CI-wired): 88
  checks over 19 exported functions against wasmtime, under unicorn AND
  natively on an arm64 host. Per table it walks the index lattice — every arm,
  the index exactly AT the bound, one OVER it, and `0xFFFFFFFF` (the case a
  SIGNED compare would mis-dispatch) — plus a table at exactly 16 targets, a
  `br_table` arm falling into a trap, and both join edges of every
  value-carrying frame including a value-carrying loop's back-edge. Two cases
  put a `bl` INSIDE a value-carrying frame — the one soundness claim (a call
  cannot clobber a live reconciliation slot) that nothing else executes; the
  harness applies the `R_AARCH64_CALL26` relocations itself, so the emitted
  relocation is part of what is checked rather than a hang.
  NON-VACUITY was demonstrated by MUTATION, not asserted: taking the join
  position before the fall-through's reconciliation move reddens 16 checks, an
  off-by-one in the chain constants reddens 22, and using `result_arity` where
  `label_arity` belongs (the loop back-edge bug) makes two functions fail to
  compile at all.
- Void control flow is **byte-identical**: 13 of the 14 aarch64 repro fixtures
  compile to the same object as v0.54.0, and the one that differs
  (`aarch64_f32_unsupported_554`) differs exactly because its declined function
  now lowers. A void frame reserves no register and emits no reconciliation
  move, so the property holds by construction.

### Documentation

- README's `synth-backend-aarch64` row still said "integer subset". It has not
  been one since v0.54 — the scalar float surface, globals, `call_indirect` and
  bounds-checked memory all ship. `CLAUDE.md` carried a byte-identical copy plus
  a **third** instance worth naming on its own: its Track-C note said aarch64 is
  N/A for VCR-VER-003 *"(no linear-memory ops in the integer subset)"*. The
  **verdict is still correct and the reason is false** — aarch64 has had
  bounds-checked linear-memory load/store since v0.52 (#865); it is N/A because it
  emits no data section and refuses data-carrying modules loudly (v0.53), so there
  is no served-vs-runtime image to compare. A right conclusion resting on a rotted
  premise is the harder version of this defect: the sentence still reads fine, so
  nothing prompts a re-check. That was the **fourth** copy of a list this project
  keeps duplicating (parity oracle, matrix row, CHANGELOG, CLAUDE.md); generating
  the prose from the executable decline list is the standing fix (#911).
- Filed #912: the feature loop's step 5 (witness MC/DC) has been marked N/A four
  releases running, past the skill's own three-feature threshold. synth compiles
  Wasm rather than emitting components, so witness may have no artifact to
  instrument — but `VCR-COV-001` is the standing argument that the DO-178C
  6.4.4.2 source-to-object obligation does not go away just because the
  measurement point does. Recorded for a decision rather than re-skipped.

### Notes

- `SYNTH_GRAPH_ALLOC` remains **off by default**; flag-off output is
  byte-identical and the frozen anchors stay 10/10.
- The i64-pair model is stated ONCE (`liveness::pair_effect`) and consumed by the
  pass, `validate_cfg_rewrite`, the ABI observable contract and VCR-RA-003 — so
  no static instrument can catch an error in the model itself. The new shapes are
  therefore EXECUTED against wasmtime. **Precisely which obligation that gates:**
  the model carries three, and only ONE of them is execution-gated.
  - The EARLY-CLOBBER edges — yes, and strongly. Deleting them lets the colourer
    coalesce `I64Ldr`'s `rdlo` onto a base the second `LDR` re-reads;
    `validate_cfg_rewrite`, VCR-RA-003 and the ABI contract are ALL green on all
    seven functions and only execution fails, with 3 wrong values. A third
    counterexample (after v0.53's and v0.54's) to the idea that per-compilation
    validation is an independent check on codegen.
  - The `rm_lo` RMW clobber — defended by `rewrite_op`'s RMW-agreement check,
    NOT by execution. Dropping it makes the rewrite unrepresentable and every
    shift function declines. Worth having, but that guard was written in this
    same lane alongside the model it constrains, so it is the model catching its
    own inconsistency rather than independent detection.
  - The `rm_hi` scratch clobber — NOT caught, and this is reported because a
    mutation matrix that lists only its successes is not evidence. The coherent
    "model omits `rm_hi`" mutation stays green even against two purpose-built
    register-pressure fixtures (four and eight i32 values live across the shift):
    the churn-minimising colour bias fills R0–R3 first and the shift-amount pair
    sits in callee-saved R4–R8, so no live web is ever placed on the original
    `rm_hi` register. Sound and cheap, but belt-and-braces rather than gated.
- `identity-colouring` nearly doubled, 31 → 58: about 27 newly-admitted functions
  are fully modeled and fully validated and then colour to identity, so they are
  handed straight back to the shipping pass. That is honest behaviour, and it is
  also the cheapest reach left on the table — a candidate for the next increment
  alongside the leaf-only `shrink_callee_saved_saves` lever.
- Found while adding this lane's own verification artifact, and pre-existing:
  `rivet check verification-evidence` was VACUOUS repo-wide. It scans
  `fields.steps[].run` (a sequence) while every artifact here writes `steps:` as
  a mapping, so it reported `named_test_steps_checked: 0` while 31 artifacts
  carry a `cargo test` step — and passed green. SWVER-022 is written in the shape
  the oracle actually reads (verified red-first: a nonexistent test name makes it
  exit 1), which takes it from 0 checked to 1. Converting the other 42 is a
  follow-up, because each conversion has to re-verify that its filter still
  matches a real test — which is the entire point of the oracle. Separately, a
  source with a YAML parse error is silently skipped and the oracle still reports
  `ok: true`.
- Still declined, by name, with the histogram to prove it: `single-block` 73,
  `unmodeled-op` 61 (the i64 div/rem software loops, rotates, `I64Mul`,
  popcnt/clz/ctz, the narrow sign-extends, `MemorySize`/`MemoryGrow`),
  `identity-colouring` 58, `call-indirect-pseudo` 17, `unreachable-block` 11,
  `numeric-branch` 10, `i64-16bit-form-high-reg` 1.

## [0.54.0] - 2026-08-05

**"Close what we measured."** v0.53 built the instruments; this release acts on
what they said. Every lane targeted a gap a v0.53 gate named *mechanically* —
not one someone guessed at — which inverts the usual order and is only possible
because the measurement landed first.

- **aarch64 is no longer a subset with a hand-written excuse list.** The scalar
  float surface is COMPLETE (rounding via `FRINT{P,M,Z,N}`, FP memory, i64↔float
  converts, and domain-guarded trapping i64-target truncations), and the two
  largest structural declines are gone: `call_indirect` with all three WASM
  §4.4.8 trap guards emitted inline, and WASM globals. The selector goes
  **161 → 184 ops**; gale's acceptance matrix goes **45 → 61 ops / 119 → 355
  native checks with an empty declined frontier**. Every op closed was picked
  off the VCR-SEL-005 third-backend oracle's own complement, and each flipped
  its `Err(reason)` ledger entry to `Ok(())` in the same commit that made it
  lower — a gap claim must not outlive the gap.
- **The allocator reaches across calls (#242).** VCR-DEC-001 increment 3 takes
  57 of the 68 `call` declines; measured delta doubles to **−100 B relocatable /
  −120 B self-contained, 0 WCET-bound regressions**. Still flag-off: the honest
  read is that reach improved and the flip criterion is not met.
- **VCR-VER-004 — a validator that fails *differently*.** v0.53 found that a
  wrong-return-register rewrite was accepted by BOTH existing per-compilation
  validators, caught only by execution. Both are backward liveness analyses
  whose obligation set is a variable — and ∅ is a fixpoint, so an emptied seed
  is vacuously green. The new check is FORWARD and value-level: exactly one
  obligation per return site, so there is no seed to shrink. The v0.53 mutation
  is now caught **statically**, with zero false rejections on the corpus.

### The pattern this release kept finding

Nine of the defects fixed here were in **checkers, not in the code they check**:
a differential that printed `MISMATCH <-- BUG` and exited 0; the oracle-wiring
gate's own CI step passing while the gate failed; three `set -o pipefail` steps
without `-e`, where the step's status is its *last* command's; two test files
that located the `synth` binary by walking up from `current_exe()`, which held
`Code Coverage` RED repo-wide while the required `Test` job — same assertions,
different target-dir layout — stayed green; and, at fan-in, an aarch64 decline
oracle whose two sides were stale in OPPOSITE directions, each lane correctly
updating the honesty ledger for its own work and being wrong about the other's.

That last one is worth stating plainly: the error existed in **neither parent**
and was created by the merge. Resolving it meant re-deriving what actually ships
rather than choosing a side — and the oracle then confirmed the result, which is
the only reason to trust it.

**#890 remains the load-bearing open item.** The oracle-wiring gate took the
repo from **70 undeclared scripts to 0** (145 wired / 7 manual with reasons),
and it is enforced inside an already-required check so it cannot sit red
unnoticed. But the count it fixed had *risen* over the preceding releases while
individual instances were being fixed — the reminder that a bug factory is not
addressed by fixing its output.

### Added

- **aarch64 `call_indirect` and WASM globals — the two largest remaining
  structural declines on that backend (#851).** Both were "no substrate" gaps,
  not missing selector arms, so the lane is mostly about *where the data lives*.

  **Precondition status, stated plainly: this lane adds NONE.** synth EMITS both
  regions into the object and reaches them with an `adrp` + `add :lo12:` pair
  the linker resolves. Globals live in a synth-emitted `.data` section
  (`__synth_globals`) carrying each global's decoded constant initializer; the
  funcref table is a synth-emitted `.text`-resident array (`__synth_func_table`).
  Neither needs a base register, a startup, a linker script or an ambient input.
  That is deliberately *unlike* `x28` — the linear-memory base, which remains
  the ONE aarch64 precondition the embedder must supply, exactly as v0.53
  documented it. Using PC-relative addressing rather than a dedicated base
  register also removes the #275/#717 collision class by construction: there is
  no base register to collide with.

  `call_indirect` emits all THREE WASM §4.4.8 trap guards inline, because A64's
  `blr` is total and gives none of them for free (the #709
  "more-total-than-WASM" class): an **out-of-range index** (an UNSIGNED bounds
  compare), a **null slot**, and a **signature mismatch**. Each table slot is an
  8-byte `[u32 structural-class-id][b func_N]` record — null slots are
  `[0][brk #0]` — so one compare serves as both the type check and the null
  check (id 0 matches no real class, which is ≥ 1). The compared id is
  **structural**, so a module carrying duplicate-but-identical types keeps them
  interchangeable; comparing raw type indices would trap where wasmtime calls.

  **Param homing** landed as the prerequisite: a non-leaf function referencing a
  parameter used to loud-decline, and a table index almost always *is* a
  parameter, so `call_indirect` would only have dispatched on constants. Non-leaf
  functions now give every local an 8-byte stack slot and store the incoming
  argument registers there at the prologue. Leaf functions are byte-identical.

  Execution-verified against wasmtime under unicorn, CI-wired in the
  `aarch64-oracle` job: `aarch64_globals_851_differential.py` (17 checks —
  initial values, i32/i64 slots, stores persisting across calls) and
  `aarch64_call_indirect_851_differential.py` (35 checks, 23 of them traps —
  every §4.4.8 trap, plus the duplicate type that must NOT trap). The
  `call_indirect` fixture declares TWO tables on purpose: the first version of
  that oracle PASSED a compiler with the bounds guard removed, because
  past-the-end bytes read as class id 0 and the type check trapped anyway. With
  a second table, index 4 of table 0 lands on a fully valid, type-matching slot,
  so only the bounds guard can trap there.

  Rather than guess, these shapes LOUD-DECLINE with a machine reason: an
  imported global, a global with no decoded constant initializer (float, v128 or
  a non-const init expr), a growable imported table, an element segment that is
  not statically verifiable, a table slot holding an imported function, a
  non-leaf FLOAT parameter, and anything past the 12-bit guard immediates. The
  unverifiable-element-segment decline is the load-bearing one: the existing
  region reconstruction degrades such a table to all-null, which would trap on
  every dispatch — conservative-*looking*, but wrong in the other direction.

  The VCR-SEL-005 third-backend parity gate flips `global.get`, `global.set` and
  `call_indirect` from `Err(reason)` to lowering in the same commit that makes
  them lower, and two new `claims.yaml` pins hold the precondition and trap
  claims to their evidence.
- **#890 — the oracle-wiring gate: fix the factory, not the bugs.**
  `scripts/repro/*.py` are synth's execution oracles, and **69 of 150 were
  referenced by no workflow** — nothing ran them. v0.53 hand-wired three and the
  unwired count still went *up*, because instances were fixed while the mechanism
  that produces them was untouched. The defect was never "69 broken gates": many
  are legitimately manual (a pinned vendor drop, real silicon, a toolchain CI
  does not install). The defect is that **nothing distinguished "manual by
  design" from "forgotten"**, so telling them apart meant reading all 150 — the
  audit that kept rediscovering this one instance at a time.

  Every repro script now carries exactly one `# ci-status:` declaration —
  `wired`, `manual (<category>) — reason`, or `unwired — reason` — and
  `scripts/oracle_wiring_check.py` (a step of the already-**required**
  `claim-check` job) fails the build when a script declares `wired` but no
  workflow **step** runs it, when a `manual`/`unwired` declaration has no real
  reason or an out-of-vocabulary category, or when a script declares nothing at
  all. New oracles are forced to choose. "Runs it" is derived from the *parsed*
  workflow (a step's `run:` body and its `with:`/`env:` values), not a raw grep —
  a mention in a comment does not wire an oracle, and a gate satisfiable by prose
  is the failure shape this one exists to reject. Rationale, the categorized
  manual set, and the six-mutation red-first transcript (plus the real
  `Claim Check` CI red): `scripts/repro/ORACLE_WIRING.md`.

- **#890 — 63 forgotten oracles wired.** Each was verified green locally against
  a freshly built synth before wiring, using the compile line from its own
  documented `Run:` block; they run in four new sweep jobs (selector / memory /
  rv32 / wcet) plus one step in the existing fact-spec job. Among what was *not*
  being gated: the six `mem757_*` red-first reconstructions of gale's
  wrong-segment miscompile (#757); every RV32 oracle for a regression gale found
  on real silicon (#220, #226, #232, #317, #343); all four WCET soundness
  cross-checks — the only thing that *executes* the fixtures and checks
  `bound_cycles >= executed_instructions`, i.e. the evidence behind the
  sound-WCET claim; and the #494 `rem_u` identity differential behind the
  beat-clang headline. Final surface: **145 wired / 7 manual / 0 unwired**,
  ratcheted in `claims.yaml` (`SYNTH-ORACLE-WIRING-890`) — the wired count is a
  floor, manual a ceiling, and *unwired a ceiling of zero*, so new debt is a red
  build rather than a silent backlog entry.

### Fixed

- **#916 — i64 zero-fill mis-encoded for a high destination (R8-R12): `MOVS`
  transmuted into `CMP`, and the half that had to be zeroed was never
  written.** The 16-bit `MOVS Rd, #imm8` (T1) has a **three-bit** Rd field.
  `reg_to_bits(R8)` is 8, so `8 << 8 = 0x0800` overflowed into bit 11 and
  `0x2000 | 0x0800 = 0x2800` — the emitted halfword was `CMP r0, #0`, not a
  move at all. The destination kept whatever it held on entry and the flags
  were clobbered. Same class as #180 / H-CODE-9, and the same defect #311
  already fixed for `I64SetCond`; the fix here follows that shape (32-bit
  `MOV.W`, T2 `F04F 0000 | Rd<<8 | imm8`, for `rd >= R8`) behind one shared
  helper so a sixth site cannot reintroduce it silently.

  **The issue named two sites; a sweep of every 16-bit imm8 T1 emission in the
  Thumb-2 encoder found five**, and the three extra ones are worse than the
  two filed:

  | expansion | register left unwritten | precondition |
  |---|---|---|
  | `I64Shl` | `rd_lo` (large-shift arm) | shift `>= 32` |
  | `I64ShrU` | `rd_hi` (large-shift arm) | shift `>= 32` |
  | `I64Clz` | `rnhi` (high-word clear) | **none** |
  | `I64Ctz` | `rnhi` (high-word clear) | **none** |
  | `I64ExtendI32U` | `rdhi` (high-word clear) | **none** |

  The bottom three have no `>= 32` guard, so *every* `i64.clz` / `i64.ctz` /
  `i64.extend_i32_u` whose high half landed in R8 returned garbage in its
  upper 32 bits. `I64ExtendI32U { rdhi: R8 }` emitted the literal two-halfword
  stream `[4608, 2800]` — half of a two-instruction expansion was the wrong
  instruction.

  **Not a one-liner, because the fix changes instruction size.** `MOV.W` is 4
  bytes where `MOVS` was 2, and whether that moves a branch target was settled
  per site by decoding the emitted `imm` fields rather than by reading the
  comments. In `I64Shl`/`I64ShrU` the internal `B .done` targets the **end** of
  the expansion — past the zero-fill — so its displacement is now *derived*
  from the zero-fill's real width (`0xE002` low / `0xE003` high) instead of
  hard-coded; leaving it would have traded a data miscompile for a
  control-flow one, which is strictly worse. In `I64Clz`/`I64Ctz` the `B .done`
  targets the zero-fill's **own address**, which cannot move, so those need no
  displacement change. Reordering the large-shift arm to dodge the size change
  was rejected, not overlooked: zeroing `rd_lo` before the `LSL.W` destroys
  `rn_lo` in the in-place case `rd_lo == rn_lo`.

  `estimate_arm_byte_size` — the hand-maintained estimator that feeds
  optimized-path branch resolution — is mirrored to match (38/40, 24/26,
  32/34), following the existing register-shape-sensitive pattern for
  `Cmn`/`Sxtb`/`Uxth`/`Mov`. The direct selector needs no change: it resolves
  branches from real `code.len()`.

  **Scope of the byte change is confined to `rd >= R8`** — low-register
  expansions are byte-identical, so no frozen fixture moved. A32 (cortex-r5)
  never shared the defect (`MOV Rd,#0` is `0xE3A00000 | Rd<<12`, a four-bit
  field) and `I64ShrS` never did either (its large arm sign-fills with the
  32-bit `ASR.W`); both are now pinned as such so the sweep is recorded rather
  than asserted in prose.

  **Three validators were blind to this.** `estimator_encoder_agreement` (#498)
  only ever tested these ops at low registers; the i64 expansion certifier fed
  them only at R0/R1 and listed high-register variants for just
  `I64SetCond`/`SetCondZ`/`Mul`/`Popcnt`; and nothing executed a `>= 32` shift
  that *kept* the affected half. All three are closed in the same change, each
  proven non-vacuous against the pre-fix bytes — the new
  `i64_high_reg_zero_fill_916_differential.py` (48 executions vs wasmtime,
  R8 poisoned with `0xDEADBEEF` so a stale-but-zero register cannot produce a
  false green) fails on exactly the shift amounts `>= 32` before the fix and
  passes after.

- **#890 — `sret_decide_differential.py` was a gate that could not fail.** It
  printed `MISMATCH <-- BUG` and still exited 0. The verdict is now the exit
  status (proved by mutation: flipping the `-35` expectation gives `rc=1`).
  `base_cse`, `leaf_dead_frame`, `load_store_big_offset_382` and `uxth_fold`
  hardcoded `./target/{debug,release}/synth`; all four now honour `$SYNTH` with
  the same literal default.

- **#890 — the gate's own CI step was vacuous, and a mutation caught it.**
  `set -o pipefail` without `-e` means the shell's status is its *last*
  command's: the inert-gate mutation greened the step while the gate printed
  `FAIL` and exited 1. The step now sets `-euo pipefail` explicitly (rather than
  leaning on Actions' default `bash -e`) and re-derives its verdict from the JSON
  summary the gate wrote — non-empty script set, non-zero wired count, zero
  `undeclared` / `wired_unreferenced` / `failures` — instead of trusting exit 0.

### Added

- **VCR-DEC-001 increment 3 (#242): the graph-colouring allocator colours ACROSS
  CALLS.** Increment 2's second-largest decline bucket was `call` /
  `call-indirect` — 68 of the measured corpus — because a `bl` had no modeled
  effect and the join CFG builder refused the whole function. The AAPCS call
  boundary is now modeled: `liveness::call_effect` states the contract ONCE
  (`defs = {R0,R1,R2,R3,R12,LR}`, `uses = {R0..R3}` plus a `blx`'s target,
  conservatively all four argument registers since the callee's signature is not
  visible), and BOTH the pass (`graph_alloc::joins` — liveness, interference,
  identity pins) and its acceptance oracle (`validate_cfg_rewrite`'s backward
  transfer) consume that one definition. Modeling it in the pass alone would
  have been the #872 defect verbatim: a validator that treats `bl` as
  effect-free accepts a non-identity equation across it, i.e. it certifies its
  own pass's *"live value parked in call-clobbered scratch"* miscompile — and
  that is exactly what `validate_cfg_rewrite` did before this change. Calls are
  emitted verbatim with both rename maps re-checked as the identity;
  single-block functions containing a call are now taken too (increment 1
  structurally cannot, since a call is not `is_straight_line`). `reg_effect` is
  deliberately NOT widened — its `None`-on-call is load-bearing for the shipping
  pipeline (fail-safe prologue, `shrink_callee_saved_saves`' decline, VCR-RA-003
  invariant 1), so widening it would move shipped bytes.

  **Measured** (`scripts/repro/vcr_dec_001_join_alloc_measure.py`, ARM repro
  corpus, ELF-symtab bytes + `--emit-wcet` sound bounds):

  | path | increment 2 | increment 3 |
  |---|---|---|
  | relocatable | −46 B (−0.11 %) / −25 cyc, 275 applied, 8 shrank / 1 grew | **−100 B (−0.24 %) / −33 cyc, 307 applied, 24 shrank / 5 grew** |
  | self-contained | −70 B (−0.14 %) / −9 cyc, 81 applied, 10 shrank / 1 grew | **−120 B (−0.24 %) / −17 cyc, 108 applied, 27 shrank / 3 grew** |

  Zero WCET-bound regressions on either path (12 functions' bounds shrank, 0
  grew). Decline histogram: `call` 57 → **0** (taken); `call-indirect` 11 → 11
  (renamed `call-indirect-pseudo` — the high-level `Call`/`CallIndirect`
  pseudo-ops are expanded downstream into a bounds guard + table load + result
  move, so the register footprint here is not the one that ships, and they stay
  declined by name). Measured at the release commit, the residual buckets are
  `unmodeled-op` 175, `single-block` 73, `identity-colouring` 31,
  `unreachable-block` 11, `call-indirect-pseudo` 17, `numeric-branch` 10.
  (The corpus is `scripts/repro/*.{wat,wasm}` and therefore GROWS as lanes add
  fixtures — it went 617 → 633 functions during this release's own fan-in, which
  moved two of these buckets after the lane measured them. The durable claims
  are the byte/cycle deltas and `Violated 0`; the absolute bucket counts are a
  snapshot.)

  Still **flag-off by default** (`SYNTH_GRAPH_ALLOC`): this is a measurement
  spike, not a behaviour change. Frozen anchors byte-identical, 10/10.

  **Mutation evidence.** The AAPCS contract is shared by the pass and the
  validator on purpose (two hand-maintained copies would be the VCR-ORACLE
  mirror-pinning failure mode), so neither can catch an error *in* the contract —
  only execution can. Emptying the ARGUMENT half (with the churn bias replaced by
  a churn-maximising one, which otherwise masks it) makes the colourer re-home
  argument staging and yields **5 wrong results** in
  `vcr_dec_001_join_alloc_execution_differential.py` — `call6(1,2,3,4,5,6)`
  returns `0x00651321` instead of `0x00654321` — while `validate_cfg_rewrite`
  AND VCR-RA-003 both accept it; the churn-maximising bias *alone*, with the
  contract intact, produces **0 wrong results**, so the failure is attributable
  to the contract and nothing else. Emptying BOTH halves — the pre-increment-3
  effect-free `bl`, the briefed hazard — is killed by three unit tests. Emptying
  the CLOBBER half alone is NOT caught, and that is documented on `call_effect`
  rather than papered over: with the conservative `uses` intact the two halves
  overlap for the R0-R8 pool, so `defs`' independent duties today are the
  non-pool `{R12, LR}` and keeping the pass from proposing colourings the oracle
  would reject. A future increment that makes the argument set arity-precise
  makes `defs` the sole soundness guard for R0-R3 — narrow one and widen the
  tests for the other in the same change.

### Changed

- `vcr_dec_001_join_alloc_execution_differential.py` gains an increment-3 CALL
  population covering both halves of the contract: the CLOBBER half
  (`local_promote_cross_call::cross_call`, `intra_module_callee_saved::a` — both
  written so a caller-saved home is observably wrong — and the self-recursive
  `stack_canary_687::recurse`) and the ARGUMENT half (`call_5args::caller`,
  `call_6_7args::call6`/`call7`, whose callees pack each argument into its own
  nibble). The harness now passes arguments per AAPCS (0-3 in R0-R3, 4+ on an
  8-byte-aligned stack), verifies each declared call shape really CONTAINS a
  `bl`/`blx` in its emitted bytes, and enforces its own non-vacuity floor (≥4
  divergent call-containing functions) which the CI wiring re-asserts from the
  `CALLSHAPES=` summary field (#890). 56/56 checks, 19 engaged functions of which
  6 are call shapes.
- **aarch64: the scalar float surface is complete (#851).** v0.53's VCR-SEL-005
  cross-backend op-parity oracle was extended to aarch64 as a third backend and
  made universe-complete over the `WasmOp` universe with no wildcard arm; its 31
  `Err(reason)` entries were a mechanically-derived work list. This closes four
  of those classes, each with the gate entry flipped `Err`→`Ok(())` **in the same
  commit** and the now-unused reason constant deleted — a gap claim must not
  outlive the gap:
  - **Rounding** — `f{32,64}.{ceil,floor,trunc,nearest}` lower to one
    `FRINT{P,M,Z,N}` each, with the rounding mode pinned in the OPCODE rather
    than read from `FPCR.RMode`, so the result cannot depend on ambient
    embedder state. `nearest` is `FRINTN` = round-to-nearest-**ties-to-even**
    (WASM §4.3.3), **checked** against a halfway table (0.5→0, 1.5→2, 2.5→2,
    3.5→4 and negatives) that a ties-away `FRINTA` lowering fails.
  - **f32/f64 linear memory** — the SIMD&FP `LDR`/`STR` `s`/`d` forms, routed
    through the SAME address path as the integer accesses, so an FP access is
    **bounds-checked by default** (#865) and traps exactly where wasmtime
    traps. The access width is folded into the compile-time bound, so address
    65532 is in-bounds for `f32.load` and out-of-bounds for `f64.load` on a
    one-page memory.
  - **i64→float converts** — `f{32,64}.convert_i64_{s,u}` via the `x`-form
    `SCVTF`/`UCVTF`, with the round-to-nearest-even behaviour past 2^24 / 2^53
    pinned by execution.
  - **Trapping i64-target truncations** — `i64.trunc_f{32,64}_{s,u}` behind the
    #709 domain guard. This is the soundness-critical one: A64 `FCVTZ{S,U}` are
    **more total than WASM** — NaN yields 0 and out-of-range SATURATES to
    `INT64_MIN`/`MAX` where §4.3.3 requires a TRAP. Verified against a full
    boundary table rather than spot checks: both sides of ±2^63 and 2^64, the
    nearest representable float strictly inside and strictly outside each
    bound, ±0, ±inf and NaN. The signed lower bound is the INCLUSIVE −2^63
    (exactly representable, and truncating to a legal `INT64_MIN`); note this
    differs from the i32/f64 row's strict −(2^31)−1 for a concrete reason — the
    f64 ULP at 2^63 is 2048, so no f64 exists between −2^63−1 and −2^63.
  - Evidence: `scripts/repro/aarch64_float_completion_851_differential.py`,
    662 checks (142 of them trap cases) bit-exact vs wasmtime under unicorn
    **and** natively on arm64 (every native call in a forked child so an
    expected `SIGTRAP` is observed). CI-wired in the same commit with
    `set -o pipefail` and an assertion that the check and trap counts are
    non-zero, so an oracle that stops exercising anything goes red (#890).
    Proven non-vacuous by mutation: dropping the guard (18 failures) and
    making the signed lower bound off-by-one strict (4 failures) both go red.
  - gale's acceptance matrix (`scripts/repro/aarch64_matrix.sh`) grew 16 ops
    (45→61 accepted, 355 native checks) including on-silicon trap agreement for
    the guarded truncations; its **declined frontier is now empty**.

### Changed

- **`f32.{ceil,floor,trunc,nearest}` are decoded** instead of dropped at
  `_ => None`, so a module using them no longer loud-SKIPS the whole function
  before any backend sees it.
- **ARM32 now LOUD-DECLINES the four f32 rounding ops.** Its legacy
  `ArmOp::F32{Ceil,Floor,Trunc,Nearest}` pseudo-op is an FPSCR-RMode +
  `VCVT.S32.F32` + `VCVT.F32.S32` round-trip **through a 32-bit integer**, and
  VCVT saturates: `ceil(1e30)` would return 2147483648.0, `ceil(±inf)` a finite
  bound and `ceil(NaN)` 0.0, where WASM returns 1e30 / ±inf / NaN. That
  #709-class miscompile was unreachable only because the decoder dropped the
  op; declining keeps it latent rather than shipping it. A real `VRINT.F32`
  lowering (the f32 twin of the shipping f64 path) is the follow-up.
- The aarch64 decline-matrix oracle and the #554 float-honesty fixture were
  repointed at constructs that are still genuinely declined: `br_table`, writing
  a PARAM local in a leaf function, `memory.copy`/`fill`, value-carrying blocks
  and loops, v128/SIMD, multi-memory, `>8` args, float-result callees, import
  calls — plus the six "rather than guess" refusals (imported global, global
  with no decoded const initializer, non-leaf float param, growable imported
  table, non-statically-verifiable element segment, table slot holding an
  imported function). The #554 assertion was strengthened to require the
  diagnostic to come from the aarch64 SELECTOR and to name its reason.
  (An earlier draft of this sentence also listed `call_indirect` and globals —
  both of which SHIP in this release, below. That draft was written by the float
  lane before the call_indirect/globals lane landed; it was the third copy of a
  list this release had to reconcile at fan-in, and the one the oracle and the
  matrix row did not cover. Caught by cold review.)
- **VCR-VER-004 — the ABI observable-contract validator: a per-compilation check
  that fails *differently*** (#242).

  v0.53 measured something uncomfortable. Emptying `cfg_exit_observable` — the
  exit contract the join-aware graph allocator and its own CFG validator *share*
  — makes the compiler emit code that leaves the return value **in the wrong
  register**, and **both** per-compilation validators accept it:
  `validate_cfg_rewrite` returns `Ok` and VCR-RA-003 `validate_final_allocation`
  returns `Consistent`. Only execution caught it. Two independent-*looking*
  instruments, one shared blind spot — #872's lesson one level up, and a direct
  counterexample to the claim that per-compilation validation is an independent
  check on the code generator.

  The response is not a third file on the same axis. **Independence is not
  obtained by writing a second checker, only by checking a different WAY**, and
  `abi_contract::validate_abi_contract` differs on four axes that matter:

  - **Its obligation cannot be emptied.** The exit obligation is
    `RETURN_CONTRACT_REGS = [R0, R1]`, a constant of the AAPCS hard-named in the
    module's own source. Deleting `cfg_exit_observable` outright would not change
    one line of it.
  - **It is forward, and a forward value analysis is structurally incapable of
    the fail-open mode that bit v0.53.** `validate_cfg_rewrite` is a backward
    MUST-analysis whose obligation set is a *variable* — and the empty set is a
    fixpoint, so an empty seed means zero obligations means vacuous green. A
    forward evaluation always produces *exactly one* value for `R0` at each
    return. There is no seed to shrink.
  - **Its evidence is a value, not a name-pair.** Per side independently it
    builds a value graph (`Init(r)` / `Def(i,k)` / `Phi(b,n)`) and compares by
    **greatest-fixpoint bisimulation**; on a deterministic term graph that is
    equality of the infinite unfoldings, so loops and back edges are handled
    coinductively rather than by unrolling. `Init(r)` is one node *shared* by
    both sides — the AAPCS **parameter** half of the anchor, so reading an
    argument out of the wrong register is a value change too.
  - **It takes nothing from the pass.** The signature is `(orig, rewritten)`; the
    CFG is re-derived from both streams' label-form branch structure and the two
    must agree. The v0.50 join attempt failed precisely by letting the pass hand
    the checker its own seed.

  **Result, by re-running v0.53's exact mutation** (committed as
  `scripts/repro/mutations/v053_shared_exit_contract.patch`, not reconstructed):
  the two dataflow validators stay green on the same compilation while
  VCR-VER-004 rejects with `Violated { sink: 81, reg: R0 }` on
  `brif_outer_740::poll` — the function that returned `0x1111` instead of its
  parameter — and the miscompile is **not emitted**. CI-wired as
  `instrument-independence-oracle`, which asserts the *baseline* direction first
  (the unmutated compiler must still apply and must not be rejected) so a
  false-rejection regression fails before the mutation is even reached. The
  script is proven red-first: make `abi_gate` treat `Violated` as an accept and
  the mutated compiler goes back to emitting the miscompile.

  **The gate costs nothing.** Over the ARM repro corpus, composed with
  VCR-DEC-001 increment 3 (#896): 617 functions, **307 applied**,
  `40822 → 40722` bytes (−100 B relocatable, −120 B self-contained) — increment
  3's result *to the byte*, with the check conservative enough to demand both
  `R0` and `R1` for every function and to decline whenever it cannot analyze.
  `NotAttempted` is a **decline**, not an accept: if a decline counted as
  acceptance, a change that made the check universally inapplicable would disable
  it silently.

  **Calls are modelled, not exempted.** Increment 3 taught the allocator to
  colour *across calls*, taking 57 of 68 `call` declines — every one of which
  this gate would have declined again. The fix was to model the AAPCS call
  effect, reusing `liveness::call_effect` (the *one* definition the pass and
  `validate_cfg_rewrite` already share, because two divergent call models would
  be a fresh instance of the very blind-spot class this module attacks) rather
  than to weaken `abi_gate`. The forward design needed no special case: each
  clobbered register `{R0-R3, R12, LR}` is rebound to a **fresh** node whose
  operands are the *pre-call* argument values, while `R4-R11`/`SP` flow through.
  So a call result is an opaque value equal across the sides exactly when the
  same callee got the same arguments, and a value the rewrite parked in
  caller-saved scratch *across* a call is rebound to the call's own node — it can
  no longer bisimulate with what the original delivers at the return. Increment
  3's own warning ("a validator treating `bl` as effect-free would accept a
  non-identity equation across it") is discharged here as a **value**
  disagreement, with no liveness reasoning anywhere. The `Call`/`CallIndirect`
  *pseudo*-ops still decline: they expand downstream into a guard + table load +
  `blx`, so this stream's register footprint is not the final code's.

  **And it was measured against the shipping allocator, not just the spike.**
  `SYNTH_ABI_CONTRACT_AUDIT=1` reports the same verdict for
  `reallocate_function_post_exhaust`, the allocator every `synth compile` runs:
  **`Holds` 422 · `NotAttempted` 195 · `Violated` 0** over 617 functions — the
  observable return contract *proven* on ~68 % of the shipping path with zero
  false rejections against a known-good allocator, declines named
  (`unmodeled-op` 174, `indirect-call-pseudo-op` 11, `numeric-offset-branch` 10).
  Modelling calls moved this from `Holds 376 / NotAttempted 241`: the 62
  direct-call declines are **gone**, not reclassified, while `unmodeled-op` rose
  159 → 174 because functions that used to stop at the call now get further and
  reach an FP / i64-pair op instead. The decline *moved*; it did not vanish.
  Held to a CI floor by `vcr_ver_004_shipping_path_audit.py` (zero violations, a
  pinned `Holds` count so lost coverage is visible rather than absorbed), itself
  red-first in both directions including the vacuity case where the hook is not
  wired at all.

  Honest residuals, in the module docs and the FEATURE_MATRIX honest summary
  rather than implied away: **memory is not in the obligation** (a store-only
  misrename is a false negative here — the class `validate_cfg_rewrite` *does*
  cover when its seed is intact; the two instruments are complementary, not
  redundant); **the op model is still shared** via `liveness::reg_effect`, so a
  mismodeled op remains a blind spot common to all three, and until
  `synth-verify`'s independent `ArmSemantics` is pinned against it, "three
  independent validators" would be an overclaim; and on the **default path this
  is an audit, not a gate** — hard-erroring a user's compile on a checker whose
  false-positive rate is measured rather than proven is a flip that wants its own
  evidence.

  There is deliberately **no SMT solver** here, and deliberately no opt-out env
  var. A renames-only rewrite changes no opcode and no immediate, so the two
  sides' terms are ground applications of the *same* uninterpreted operators;
  deciding their equality is congruence closure with no side conditions — exactly
  the structural equality the partition refinement already computes. A solver
  would cost a dependency (and the `synth-verify` → `synth-synthesis` edge runs
  the wrong way) to decide the same thing. An opt-out would be a footgun, not
  evidence.

  Frozen anchors 10/10; the graph allocator is flag-off and the shipping-path
  hook is report-only, so no emitted byte moves.

## [0.53.0] - 2026-07-30

**"The last mile" — seven lanes.** falcon's VFP wall comes down, RISC-V compiles
gale's real drivers, aarch64 becomes *measurable*, and the allocator's blind
spots get named.

The recurring story of this release is that **the defects were found by
instruments, not by looking for them.** Every lane was dispatched at a known
issue; five of them surfaced something nobody had gone looking for:

- The **#872 fix** (range-realloc pass *and* its validator, which had been
  certifying its own pass's miscompile) turned up a second, older defect: the
  pass was **recolouring a `Pop` register list** — `pop {r4..r8,pc}` becoming
  `pop {r6,r5,r4,r3,r2,pc}`, restoring registers from a stack image laid out for
  different ones. A `Pop {…,PC}` *is* a return, so when one sits mid-segment its
  defs look segment-locally dead. Latent since the pass shipped; base and the
  #872 commit both dodged it by colouring luck.
- Root-causing **`undefined label Lend0`** (#882) rather than declining it
  exposed a neighbour: RISC-V `local.get <param>` after a `call` read a clobbered
  register.
- The **#880 prose gate**, one release old, caught a stale capability claim on
  its first cross-lane interaction — and its own audit found four more.
- Wiring the **#881 VFP oracle** (which existed, was committed, and was
  referenced *nowhere* — a green PR board with its central gate inert) exposed a
  host dependency in a single CI cycle that no local run could have surfaced.
- The **VCR-DEC-001 join colourer** proved its new CFG validator non-vacuous by
  mutation and discovered that a wrong-return-register miscompile is accepted by
  `validate_cfg_rewrite` **and** VCR-RA-003 *both*. Only execution catches it.
  Two independent validators, one shared blind spot — #872 recurring a level up.

That last one is the sharpest argument for the North Star yet: **independence is
not something you get by writing a second checker, only by checking a different
way.** Gates that share assumptions fail together and look like corroboration.

Also closed: **aarch64 was absent from the cross-backend op-parity gate** (#883),
so nothing could say what armv8 did not lower — 25 hand-written probes against a
~279-variant universe. VCR-SEL-005 now covers a third backend, universe-complete
with no wildcard arm, and the 13 gaps it *measured* were closed (148 → 161 ops).
And a fourth instance of the #757/#758/#798 silent-zero class: aarch64 accepted
modules with active data segments while emitting no data section, so initialized
regions read zeros. It now refuses loudly.

### Added

- **VCR-DEC-001 increment 2 — the graph-colouring allocator colours ACROSS
  if/else joins (epic #242, still flag-off `SYNTH_GRAPH_ALLOC`).** Increment 1
  could only colour a function that was ONE straight-line segment. The shipping
  `reallocate_function` handles branchy functions by cutting them into maximal
  straight-line segments and pinning each segment's inputs and per-register exit
  holders — and those pins are exactly where the greedy allocator's weakness
  concentrates: an if/else arm's first `movw r4, #400` is a segment-index-0 def,
  so segment-local analysis is FORCED to treat it as a segment input and cannot
  move it, even though whole-function liveness shows the value is born there,
  dies two instructions later, and never crosses the join. Increment 2 builds the
  function's label-form CFG, splits each register's def-use chains into
  cross-block **webs** (reaching-def fixpoint), takes interference from CFG
  liveness, and colours the whole function at once — so two arms' values, never
  simultaneously live, share one register and the callee-saved save/restore
  disappears under `shrink_callee_saved_saves`.
  **MEASURED** (`scripts/repro/vcr_dec_001_join_alloc_measure.py`, 617 corpus
  functions, 275 applied, `.text` sizes from the ELF symtab and SOUND cycle
  bounds from `--emit-wcet`): **−46 bytes (−0.11 %) and −25 worst-case cycles
  (−0.18 %); 8 functions shrank, 1 grew, 0 cycle regressions.** That is the
  v0.54 flip input, and it says *not yet* — the reach is the limit, not the
  soundness. In the measured (label-form) scope 164 functions decline on an
  unmodeled i64/FP op and 68 on a call; on the DEFAULT self-contained path a
  further 43 decline on pre-resolved numeric branches, whose displacements are
  already baked so a rename that changes a Thumb encoding width would overshoot
  (#606). Every decline is now named in a machine-readable histogram instead of
  one opaque bucket, which is what makes the next increment schedulable. Two defects the measurement itself found are fixed here: an
  edge-recheck that rejected two *pinned* webs of one register (16 functions
  declined wholesale), and `chaitin_core`'s lowest-free-colour select repacking
  whole functions into R0/R1 — which on `loop_param_bound_663::sum_const` landed
  the loop's compare result on the register a later `forward_stack_reloads` was
  forwarding through, turning two `mov`s into two `ldr`s inside the loop for
  **+22 cycles**. A whole-function allocator that ignores what the rest of the
  pipeline is about to do is not automatically better than a greedy one, so the
  select now prefers a web's own register when it is already caller-saved, then
  the lowest free caller-saved colour (the actual objective: evacuate R4–R8).
  `chaitin_core` itself is deliberately untouched — it is shared with the
  shipping pass, so a different select order there would move the frozen bytes.
  **The oracles are the point.** The acceptance gate is
  `liveness::validate_cfg_rewrite`, the straight-line Rideau/Leroy trace-equality
  validator lifted to a backward MUST-fixpoint over the CFG (union at joins,
  back edges included); it computes its own exit contract, so the pass cannot
  hand it a weakened seed — the v0.50 join attempt failed exactly there. Because
  that validator SHARES the CFG shape with the pass it validates, and #872 is the
  standing lesson that a validator can share its pass's blind spot, the divergent
  bytes are now EXECUTED: `vcr_dec_001_join_alloc_execution_differential.py`
  (unicorn vs wasmtime, 38 checks over 13 engaged functions, CI-wired) is proven
  non-vacuous by MUTATION — emptying the shared exit contract emits code leaving
  the return value in the wrong register, and `validate_cfg_rewrite` *and*
  VCR-RA-003 both ACCEPT it while only the execution gate catches it. `Push`/`Pop`
  register lists are identity-pinned (the #888 class) and a mid-stream
  `pop {…, pc}` is modelled as a RETURN sink. **Flag-OFF is byte-identical** —
  frozen anchors 10/10, no default flip.
- **RV32 `br_table` lowering (#882)** — the RISC-V selector now lowers
  `br_table` as a compare-and-branch chain (entry 0 against `x0`, `li`+`beq`
  per further entry, `jal` to the default), closing the last op gap on gale's
  `wdg-thin` driver (`wdg_unlock`, `targets: [0, 1, 0], default: 1`). Any index
  `>= targets.len()` — including "negative" i32s under the unsigned
  interpretation — lands on the default label, per WASM core semantics. Tables
  past 16 targets LOUD-DECLINE by name (`BrTableTooLarge`; the jump-table
  upgrade is a named follow-up), and value-carrying `br_table` (the #509
  block-arity-threading class) LOUD-DECLINES (`BrTableValueCarrying`) instead
  of silently miscompiling path-dependent result registers. Execution-verified
  under unicorn RV32 vs wasmtime across every table entry AND out-of-range /
  unsigned-edge indices (`scripts/repro/rv32_br_table_882_differential.py`,
  CI job `rv32-br-table-oracle`, vacuity-guarded against skipped exports).

- **VFP register-file spilling — the GI-FPU-002 exhaustion rung is gone
  (#881, VCR-RA-004, epic #242).** `VCR-RA-001` gave the INTEGER file Belady
  spilling in v0.24; the VFP file never got it, so five falcon v1.128 entry
  points died on `S0..S15 all live` (phase 1) or `caller-saved VFP D-register
  file exhausted` (phase 2) — the wall v0.52's #869 fix moved rather than
  removed. Both files now spill and reload, with a cycle-safe parallel-move
  resolver for the swap/cycle cases, and **`VCR-RA-003` was extended to SEE the
  VFP file** (slot-aliasing + caller-saved-across-call twins) — an unvalidated
  VFP allocation would have been precisely the #872 shape. Gated by a new
  execution differential: 7 spilled-VFP shapes on `-t cortex-m7dp
  --relocatable`, **109 rows bit-identical to wasmtime**, NaN-aware per WASM
  §4.3.3, with the internal `bl` resolved by a real link so an unresolved
  relocation cannot be silently skipped.

- **aarch64 is now MEASURABLE: VCR-SEL-005 covers a third backend (#883), and
  the 13 gaps it measured are closed (#851).** The parity oracle was
  universe-complete for ARM↔RV32 — every one of the ~279 `WasmOp` variants
  classified with **no wildcard arm**, so a new op cannot be added without
  classifying it — but aarch64 was absent from it entirely. Its only breadth
  check was 25 hand-written probes, so "what does aarch64 not lower?" had no
  mechanical answer and gap-picking was guesswork. aarch64 now sits in the same
  no-wildcard enumeration; the 31 `Err(reason)` entries name the missing
  selector arm **and the A64 instruction that would implement it** (`FRINTP`/
  `FRINTM`/`FRINTZ`/`FRINTN` for rounding, `SCVTF`/`UCVTF` x-forms for
  i64→float, LDR/STR SIMD&FP forms for FP memory), making the decline list a
  work plan rather than an absence. The 13 ops closed off that list —
  `select` (branchless `CSEL`/`FCSEL`, all four value types), `drop`/`nop`,
  `i32.wrap_i64`, `i64.extend_i32_{s,u}`, the five `extend8/16/32_s` sign
  extensions, and fixed-memory `memory.size`/`memory.grow` — take the selector
  from **148 to 161** ops, each execution-verified (gale's matrix 35 → 45).

### Fixed

- **range-realloc cross-barrier live-in soundness — the pass AND its validator
  (#872).** Default-on `SYNTH_RANGE_REALLOC` reused a segment live-in's register
  after its last IN-SEGMENT use while an unmodeled (`reg_effect=None`) op past
  the segment still read it — **and `validate_segment_rewrite` shared the blind
  spot**, so the validator CERTIFIED the wrong rewrite. Shipped #782 survived on
  shape luck, not soundness. Both halves are fixed: a validator that still
  shares its pass's blind spot is not a fix. Independence proven by MUTATION —
  reverting only the validator's exit seed reddens two tests, reverting only the
  pass extension reddens a third.

  Fixing it surfaced a **second, older defect on the same default-on path**: the
  pass was recolouring a `Pop` REGISTER LIST — `pop {r4,r5,r6,r7,r8,pc}` became
  `pop {r6,r5,r4,r3,r2,pc}`, restoring r2–r6 from a stack image laid out for
  r4–r8 and leaving the caller's r7/r8 clobbered. A `Pop {…,PC}` *is* a return,
  so when one sits mid-segment its defs look segment-locally dead because a
  trailing unreachable pop re-defines them. Latent since the pass shipped; base
  and the #872 commit both avoided it by colouring luck. Fixed byte-neutrally by
  identity-pinning every range a `Push` uses or a `Pop` defines.

  **This changes shipped bytes on the default path** — `gust_poll` 692 → 696 B
  (the `movw r3,#0; mvns r5,r3` pass-through shape being fixed, visible in the
  output) and the fact-spec derived delta 132 → 140. A soundness cost, paid
  deliberately. Frozen anchors unchanged, 10/10. Honest residual, stated because
  it is otherwise only a code comment: `validate_segment_rewrite` still does NOT
  catch a recoloured mid-segment `Pop {…, PC}`; that class is pinned at the pass
  via `arch_pinned`, with whole-function `validate_final_allocation` as the
  independent backstop.


- **`--target`/backend ISA mismatch is now a hard error (#882).** `synth
  compile --target riscv32` without `-b riscv` silently printed
  `Using backend: arm` and built Thumb code into a RISC-V ELF container,
  failing only deep in the emitter ("non-CALL_PLT relocation ThmCall reached
  the RISC-V ELF emitter") — a plausible-looking wrong-ISA object. A
  recognised `--target` whose ISA family does not match the selected
  single-ISA backend (arm / riscv / aarch64) now exits non-zero naming the
  right `-b`; an explicit mismatched `-b` lists the targets it accepts; and an
  unknown `--target` names the full valid set (now including cortex-m55,
  cortex-r5, cortex-a53 and riscv32). No behavior change for good input —
  every valid target/backend pairing resolves exactly as before (gated by
  `crates/synth-cli/tests/unknown_target_882.rs`).
- **The gpio-thin gate is now a gate (#879).** `gpio_thin_846_differential.py`
  — the check behind the v0.50.1 (534→506 B) and v0.52.0 (506→502 B) headline
  size claims, and the only harness that executes gale's real driver across a
  pin sweep *including pin ≥ 32* (the mod-32 boundary an unsound shift-mask
  elision would corrupt) — was never wired into CI. It now runs in the ARM
  trap-semantics oracle job (capstone added to that job's deps for the mask
  census), the CI step greps the script's machine-readable `#846 CHECKS=75/75`
  summary so a vacuous exit-0 cannot pass, and the script itself hard-fails on
  zero/short check sweeps, zero mmio trace events, or missing import call
  sites. The same audit found and wired the second shelfware oracle:
  `rv32_data_798_boot_differential.py` (the #798 full-boot gate). Both wirings
  are pinned in `claims.yaml` so they cannot be silently un-wired again.
- **Feature-matrix template prose is now claim-gated (#880).** The doc-honesty
  gate verified the matrix against its *render*, never its *content* — wrong
  template prose reproduced faithfully and stayed green (the v0.51 "div/rem
  declined" / v0.52 "OOB-trap is a follow-on" cold-read defects). The
  template's load-bearing capability phrases are now pinned verbatim in
  `claims.yaml`, and all but one are bound to the oracle that executes the
  capability *and* to that oracle's CI wiring (red-first verified: falsifying a
  pinned phrase reddens `claim-check` even after regenerating the render). The
  exception is named rather than glossed: `SYNTH-MATRIX-WCET-COMPOSITION` has
  only `file-exists` evidence — no oracle binding, no `ci.yml` `count-min` —
  so the sound-WCET-bound row, one of the more safety-load-bearing claims in
  the matrix, is pinned more weakly than the rest. (`wcet_bound_gate.rs` does
  run under `cargo test --workspace`, so the capability itself is gated; it is
  the *claim's evidence chain* that does not reach it.) Tracked with the other
  unwired-oracle work in #890. The same audit
  fixed two live defects of exactly this class: the matrix still said "RV32
  warns loudly on dropped initializer bytes" four releases after #798 shipped
  the segments with a hard-error read-back, and still listed WCET "calls" as a
  blanket loud-decline two releases after phase-3 inter-procedural
  composition. Honest limit: verbatim pins catch drift of pinned phrases, not
  brand-new false prose — that residual stays on review.
- **RISC-V: a `return` inside a block/loop/if no longer aborts the lowering
  walk** (#882). The abort skipped the frame-closing `end`s, so a `br`/`br_if`
  past the `return` referenced a label that was never defined — gale's i2c-thin
  driver failed with `undefined label 'Lend0'` on `i2c_step` (loud skip). The
  selector now walks the dead region's control skeleton: every branch-target
  label is defined at its correct lexical position and lowering resumes at each
  reachable join (an else-arm, a `br_if`-targeted block end). i2c-thin now
  compiles 7/7 and `i2c_step` executes bit-identical to wasmtime under unicorn
  (return values + mmio register file), via the new 4-stage
  `rv32_label_882_differential.py` CI oracle with gale's real wasm pinned.
- **RISC-V: params are call-safe** — a `local.get <param>` after a `call` read
  the callee's leftover a-register (a-regs are caller-saved), a **silent
  wrong-execution** reachable on v0.52.0 with a plain `(call $f) (local.get 0)`
  (isolated repro returned `0xdead` instead of the param). Found by executing
  the newly-lowering `i2c_step`. In call-containing bodies every accessed i32
  param is now spilled once at entry to a frame slot and accessed through it;
  call-free bodies are byte-identical.

- **RISC-V emit-time label invariant (#882 hard gate):** every referenced label
  must resolve to exactly one definition inside the current function — a
  duplicate definition (which last-wins insertion would silently rebind to a
  wrong offset) is now a hard `DuplicateLabel` error, alongside the existing
  `UndefinedLabel`. Converts the wrong-offset-branch class from "maybe silent"
  to "always loud".

## [0.52.0] - 2026-07-29

**"Enforce what we promise."** Every backend in this release stopped
over-promising somewhere, and each gap was closed by *executing* the fix rather
than inspecting it:

- **aarch64 memory accesses now bounds-check.** `--safety-bounds` was a **silent
  no-op** on that backend — `none`, `software`, `mask`, `mpu` produced
  byte-identical output, and with `uxtw` zero-extension a guest address reached
  up to 4 GiB past its linear memory: OOB read = disclosure, OOB store =
  arbitrary write, where wasmtime traps (#865). The default now *enforces*;
  unimplemented modes hard-error instead of degrading.
- **ARM lowers the whole 64-bit integer↔float family** (8 ops, incl. the #756
  `i64.trunc_f64` gap) — previously every member loud-skipped its function,
  which blocked three falcon cascade stages at their public entry points (#869).
  ARMv7E-M VFP has no 64-bit `VCVT`, so these are self-contained expansions with
  WASM-faithful trap guards (the builtins don't trap either).
- **RISC-V emits external-call relocations**, so seam-importing drivers lower
  instead of being declined — the cross-architecture claim now holds for real
  modules, not only import-free ones (#871).
- **Native i64 `rem_u`/`rem_s` SMT modeling returns**, behind a per-query
  wall-clock deadline so a future solver cliff degrades to `Unknown` instead of
  hanging CI for hours (#844/#848/#849).
- **The proof-vs-model debt is now a counted number.** All 50 selector rules are
  proved against the *simplified* model, 0 against the Sail-derived one, and the
  connection between them rests on 5 assumed items — pinned so it can only
  shrink, with `B`/`BL`/`BX`/`VMOV` reported as touched by **no proof at all**
  (#867).
- **The allocator's across-join acceptance oracle bites correctly** — proven by
  breaking it, after two earlier attempts silently masked their own red tests
  (#242/#819).

Two defects were found *by the oracles themselves* mid-flight: RV32 non-leaf
functions never saved `ra` (caught by execution after byte, relocation and link
checks were all green — not user-reachable before this release), and #872, where
a default-on allocator pass reuses a register still read by an unmodeled op
**and its validator shares the blind spot** — filed, contained, and left open
because the honest fix belongs to the allocator endgame.

### Added

- **ARM 64-bit integer↔float conversion family lowered (#869, + the #756
  `i64.trunc_f64` pair)** — all eight ops that previously loud-skipped their
  function with `GI-FPU-001` now compile on `cortex-m7dp` (the falcon target),
  unblocking `falcon:cascade/rate#tick`, `position#tick`, and `ekf#estimate`
  at their public entry points. ARMv7E-M VFP has no 64-bit-integer `VCVT`, so
  the lowerings are **self-contained multi-step expansions** (no `__aeabi`
  runtime dependency, unicorn-executable):
  - `f64.convert_i64_{s,u}`: exact two-word build — `VCVT` each 32-bit half,
    scale the high word by 2^32 (exact), one `VADD.F64` = the single correct
    round-to-nearest-even.
  - `f32.convert_i64_{s,u}`: the same build plus a Fast2Sum exact residual and
    a branch-free **round-to-odd** integer fixup before the `VCVT.F32.F64`
    demote — the naive demote double-rounds (e.g. `0x8000_0080_0000_0001`
    must round UP to 2^63+2^40 in f32; the f64 intermediate erases the sticky
    bit). Round-to-odd at 53 bits makes the two-step rounding exactly equal
    the direct 64→24 RNE (Boldo–Melquiond).
  - `i64.trunc_f32_{s,u}` / `i64.trunc_f64_{s,u}` (**TRAPPING**, WASM §4.3.3):
    the #709-class i64 domain guard (`-2^63 <= x < 2^63` signed /
    `-1 < x < 2^64` unsigned, ordered compares + `UDF`; NaN fails the first
    compare) in front of the #782 word-decompose, which for a guarded operand
    provably never saturates. A bare decompose — or a bare `__aeabi_f2lz`
    call — would saturate where WASM requires a trap: the
    #633/#666/#709/#665/#642 silent-miscompile class.

  CI gate: `scripts/repro/i64_float_conv_869_differential.py` — bit-exact vs
  wasmtime under unicorn on every boundary row **with the trap rows executed
  on both sides** (NaN, ±inf, 2^63, −2^63, 2^64, the largest-below-bound
  f32/f64 values), the double-rounding killer patterns, and ≥10k fixed-seed
  random patterns per direction (96k checks). Frozen fixtures 10/10
  byte-identical (byte-changing only for modules using these ops).

- **RISC-V external-call relocations — seam-importing drivers now lower
  (#871).** On `-b riscv`, any exported function calling an IMPORTED function
  was skipped ("external call without relocation table") even under
  `--relocatable` — gale's thin-seam drivers (defined by importing the
  2-function mmio seam) could not dissolve to RISC-V at all, while the
  identical wasm lowered fine on `cortex-m3`. The backend now mirrors the ARM
  `--relocatable` import contract (#197): an external `call` emits the
  canonical un-relaxed 8-byte `auipc ra, 0 ; jalr ra, 0(ra)` placeholder pair
  plus an **`R_RISCV_CALL_PLT`** relocation (type 19, the modern form —
  `R_RISCV_CALL` is deprecated) in a new `.rela.text` section, against the
  import's wasm field name as an UNDEFINED global symbol (`nm -u` shows
  `U mmio_read32`, exactly like the ARM object). Calls to other functions in
  the same object resolve against their defined symbols; a call to an
  uncompiled local function becomes an undefined `synth_func_N` — loud at
  link time, never a silent hole. Reloc-free objects are byte-identical to
  the pre-#871 layout by construction (no `.rela.text`, no undefined
  symbols). Gale's fixture shape goes 2/6 exports emitted → **6/6 + the two
  undefined imports**.
- **RV32 exact-arity call lowering (#871).** The v0.3.1 RV32 `call`
  convention drained the ENTIRE value stack as arguments and always pushed a
  phantom `a0` result — any call with extra values on the stack (two seam
  reads feeding one `i32.add`) either declined or would have miscompiled.
  `lower_call` now consumes the decoder's per-function signature tables
  (`func_arg_counts`/`func_result_counts`, already in `CompileConfig`):
  exactly the callee's arity is drained, values surviving the call are moved
  out of caller-saved registers into pool s-registers first (exhaustion =
  loud skip, never a silent clobber), void callees push nothing, and call
  results are copied out of `a0`/`a1` immediately so a later call's argument
  marshalling cannot clobber them. Modules without signature tables keep the
  legacy behaviour. Byte-safe: call-containing RV32 functions never emitted
  before this change.
- **CI: `rv32-extern-call-reloc-oracle` (#871).** Five-stage differential
  (`scripts/repro/riscv_extern_call_871_differential.py` on the gale-shaped
  `riscv_extern_call_871.wat`): (1) all exports emit + `nm -u` lists exactly
  the imports, (2) pyelftools read-back of every `.rela.text` entry — type
  19, 4-aligned in-`.text` offset, right symbol, exact placeholder bytes at
  the site (a wrong offset/symbol is a silent link-time miscompile), (3)
  ARM-shape parity on the same wasm, (4) a REAL link via `ld.lld` against a
  2-stub mmio implementation with the patched `auipc`/`jalr` targets decoded
  and checked to land on the stubs, (5) execution of the linked image under
  unicorn (RV32) vs wasmtime ground truth — return values AND final mmio
  memory bit-identical, covering the LOCAL-call shape (reloc against a
  DEFINED symbol, no undefined symbol invented) alongside the imports.
  Known limitations stay LOUD declines, named: >8 args, i64 args,
  multi-value results, `call_indirect`; the single-function RISC-V CLI path
  refuses external-call functions rather than dropping their relocs.
- **VCR-RA-003 across-JOIN validation on the optimized (numeric-branch) path
  (#242, the #819 redo).** The whole-function allocation validator's invariant 4
  (join-value availability) previously loud-declined `NotAttempted` on the
  DEFAULT optimized path's pre-resolved `BOffset`/`BCondOffset` streams; a
  numeric join-CFG builder now reconstructs branch targets from the estimator
  byte layout (off-boundary or mixed label+numeric streams still LOUD-decline —
  decline > guess) and runs the MUST-availability fixpoint there too. The #819
  over-rejection is fixed by the PRESERVED entry-availability discriminator:
  callee-saved registers pushed-in-the-prologue AND popped-at-every-exit count
  available at entry on the numeric path (they provably hold the caller's value
  under the save/restore contract — the benign dead result-`mov` of a void
  function, `cf_shapes_500::ifelse`, now compiles instead of hard-erroring),
  while never-established reads (not pushed, not defined on any path — the
  allocator-confusion class) stay Violations, with and without a prologue. The
  label-form path keeps its STRICT semantics unchanged — the existing red-first
  across-join clobber fixtures still fire. 8 new `ra003_numeric_*` red/green/
  decline tests; frozen `.text` byte-identical (the validator emits nothing).
- **ISA-model adequacy (#867): "proved against a simplified model" is now an
  explicit, counted, CI-pinned trusted-base entry.** #682's shape — a green
  Qed while shipped code silently miscompiled, because the SIMPLIFIED
  `ArmSemantics.v` model (not the proof) was unfaithful to ARMv7-M — becomes
  ledger numbers instead of an implicit assumption: all **50/50** selector-DSL
  rule theorems (`VcrSelRules.v`) are stated against the simplified executor
  (0 against the Sail-derived model; +10 expansion-tier re-proofs likewise),
  the simplified→Sail connection carries **5** assumed obligations
  (`ArmRefinement.v`: 2 `Admitted.` + 2 `admit.` + 1 opaque
  `Axiom sail_exec_instr`), and the simplified model itself rests on **72**
  axioms. Pinned as `SYNTH-ISA-MODEL-BASIS` in `claims.yaml`, re-derived every
  commit by `scripts/claim_check.py` (new `sel_rules_simplified_basis`,
  `arm_refinement_assumed_connection`, `arm_semantics_axioms` fields in
  `artifacts/status.json` + the generated feature matrix): adding a rule
  proved only against the simplified model reddens CI and forces a visible
  ledger bump. Classification is STATIC and textual — a heuristic, labelled as
  one in the ledger. The honest framing (Armstrong et al., POPL 2019 §7) is
  kept verbatim in `coq/STATUS.md`: *"is my semantics model faithful?" has no
  formal solution* — provenance + differential validation + model coverage is
  the state of the art, not a proof; "covered" ≠ "faithful". Docs/ledger-only
  change: byte-invisible to codegen.
- **ISA-model coverage + the uncovered complement (#867 items 1+2, first
  cut).** `scripts/model_coverage_audit.py` emits
  `artifacts/model-coverage.json`: every modelled ISA behaviour (all 98
  `arm_instr` constructors) classified bridge-validated (26) /
  simplified-only (68) / **uncovered (4)**, plus the 23 `sail_*`
  ASL-transcribed definitions (all currently proof-exercised). The LOUD
  artifact is the complement — modelled behaviours NO proof exercises, the
  candidate list for the next #682-class silent miscompile (Kind 2
  `--print_ivc_complement` framing): today **`B`, `BL`, `BX`, `VMOV`** —
  the control-flow-transfer/call-linkage instructions and the VFP↔VFP move
  are modelled but exercised by no proof at all. CI freshness-gates the
  committed artifact (`--check` in the claim-check job) and the tier counts
  flow into `status.json`/the feature matrix. Static textual heuristic,
  labelled as one in `_meta.honesty`; token false-positives can only SHRINK
  the reported complement (it is an under-approximation), and constructor-
  granularity coverage does not rule out form-level gaps inside covered
  families — #682 itself was a form-level gap. No test executes the Rocq
  model (differential suites exercise compiler OUTPUT); the artifact records
  that explicitly instead of implying test coverage.

### Changed

- **#846 — cross-block reaching-def shift-mask elision (`Lt32Facts`); gpio-thin
  506 → 502 B, and the 0.11.50 "490 B" baseline shown to be PRE-#682
  UNSOUND.** v0.50.1's default-on
  `SYNTH_SHIFT_MASK_ELIDE` recovered gale's real 656 B `gpio_thin_846.loom.wasm`
  from 534 → 506 B but left **4 residual `and r12,rN,#31` re-masks** whose
  bounding `and rN,#c` (`c < 32`) sits in a DIFFERENT basic block — invisible
  to the intra-block Pattern-B window, which (correctly) aborts at every
  label. `elide_shift_masks` now consults a forward MUST-dataflow of
  "provably `< 32` unsigned" register facts over the exact label-form CFG:
  intersection meet at joins, worklist fixpoint, so a mask is elided **only
  when every path from function entry reaches the shift with a bounding
  last-def** of the amount register — one unmasked path, an intervening call
  (kills all facts), a loop back-edge carrying an unbounded redef, or ANY
  unmodeled control flow (`BOffset`/`BrTable`/computed `Bx` → whole-function
  decline) keeps the mask, the #682 invariant in dataflow form. gpio-thin:
  **506 → 502 B, 4 → 3 redundant masks** (`gpio_toggle`'s cross-block
  copy-carried `pin & 0xf` site now elides; the 75-trace mmio execution
  differential incl. pin ≥ 32 — the mod-32 boundary — stays bit-identical vs
  wasmtime on the new bytes; frozen anchors byte-identical, no re-freeze).
  The last 3 sites (all in `gpio_configure`, read off the shipped object) are
  HONESTLY kept, not missed:
  - `and ip,r8,#31` at `0xdc` is **LOAD-BEARING, permanently**: its amount is
    `lsl.w r8, r6, #2` on `r6 = ldr [sp,#0x24]`, a frame-reloaded RAW param
    with no source mask. `mode << 2 >= 32` for `mode >= 8`, where WASM
    §4.3.2 requires shift-by-`(k mod 32)` but bare ARM `LSL` by ≥ 32 yields
    0 — eliding it IS the #682 miscompile. (The only bound on `r6`,
    `cmp r6,#6`, sits four instructions AFTER the shift and feeds a select,
    so it neither dominates nor constrains.)
  - `and ip,r4,#31` at `0xac` and `and ip,r0,#31` at `0x100` are the STM32
    CRL/CRH idiom `sel ? p*4 : p*4−32` (the second is a frame-slot reload of
    the first, via `str [sp,#0x1c]` / `ldr [sp,#0x1c]`). `< 32` holds only
    through the branch correlation `sel ⟺ p*4 < 32` — relational,
    IT-block + frame-slot reasoning outside ANY value-range dataflow.
    Recovering these is a named follow-up (correlated/predicate-aware ranges).

  **gale's 490 B target is not soundly reachable, and the arithmetic proves
  why**: each residual mask is a 4-byte `and.w`, and `502 − 3×4 = 490`
  EXACTLY. The 0.11.50 baseline therefore had NO mod-32 mask at these three
  sites — it predates #682 and emitted the bare register shift, i.e. the 490 B
  figure is the size of the *unsound* lowering. 502 B is the sound floor for
  this driver until relational ranges land, and the +12 B over 0.11.50 is
  precisely the price of the #682 fix at 3 sites (1 of which can never be
  paid back).

### Fixed

- **Single-precision targets (m4f/m7) now loud-decline the whole #869 family
  by name at the selector preamble** (listed in the f64 capability scope):
  every member's lowering runs on double-precision machinery, and the
  pre-existing `i64.trunc_sat_f32_{s,u}` promote-to-f64 path previously slid
  past the capability gate to be caught only later at ISA validation. Same
  honest-skip outcome, one gate earlier and named.
- **RV32 non-leaf functions now save/restore `ra` (#871).** A body containing
  a `call` clobbers `ra`, so without a prologue save the function's `ret`
  jumps back into its own call site (infinite loop / wild jump).
  `preserve_callee_saved` now spills `ra` for any call-containing body, and
  VCR-RA-003 (RV32) REQUIRES it — an unsaved-`ra` non-leaf stream is a
  `CalleeSavedNotSaved { RA }` violation that hard-errors the compile, pinned
  red-first across import, `func_N`, and `synth_func_N` call labels.
  **Not user-reachable before this release**: verified against a
  main/v0.51.0-built binary, EVERY RV32 call shape — imported, local,
  self-recursive, with and without `--relocatable`, and via the
  single-function `--func-name` path — declined with
  `unsupported in skeleton: external call without relocation table`
  (`Backend::compile_module` has no caller, so every RV32 function was
  assembled alone and no `Call` label ever resolved). So no shipped RV32
  object ever contained a call site; the defect was introduced and fixed
  inside this change, caught by the execution stage of its own oracle after
  the byte/reloc/link stages were all green.

- **aarch64: linear-memory accesses now BOUNDS-CHECK — `--safety-bounds` was a
  silent no-op (#865).** The v0.51.0 `-b aarch64` lowering (#851) emitted NO
  bounds check and every `--safety-bounds` mode (`none`/`software`/`mask`/`mpu`)
  produced byte-identical unchecked output: a guest address is zero-extended
  (`uxtw`), so `i32.load`/`i32.store` at `0xFFFFFFFF` reached `x28 + 4 GiB − 1`
  — an OOB read (disclosure) / write (arbitrary-write) primitive where WASM
  requires a trap (gale's executed table: 65536, 100000, −1 all returned host
  memory; wasmtime traps). Now:
  - **`software` emits a per-access check**: `mov w_k, #K; cmp w_addr, w_k;
    b.ls +2; brk #0` with `K = limit − memarg.offset − access_size` folded at
    compile time — one compare proves `uxtw(addr) + offset + size ≤ limit`
    BEFORE the dereference (width + memarg-offset accounting included: a 4-byte
    access at `limit−3`, or an `offset=65532` access at addr 4, traps). When
    `offset + size` already exceed the limit the access unconditionally traps.
    The static limit (declared min pages × 64 KiB) is sound because
    `memory.grow` is not lowered on this backend.
  - **The DEFAULT on `-b aarch64` is now `software`** — the flag-absent path
    was the silent-unsafe path; unchecked output now requires the explicit
    `--safety-bounds none` opt-out (which stays byte-identical to v0.51.0
    output).
  - **`mask`/`mpu` HARD-ERROR on `-b aarch64`** (CLI and backend, defense in
    depth) instead of being silently accepted and ignored — the "flag exists
    but doesn't enforce" class (cf. #651) is refused, never re-emitted.
  - The single-function path (`-n`) now threads the module's real declared
    memory limit (previously 0) into the config and the safety manifest.
  - Gated red-first by `scripts/repro/aarch64_bounds_865_differential.py`
    (CI `aarch64-oracle`): gale's exact table under unicorn with poisoned
    OOB memory — in-bounds values match wasmtime, every OOB row must `brk`
    exactly where wasmtime traps (strict classification: only `brk` counts,
    an unmapped fault fails), `md5(none) ≠ md5(software)`, default ≡
    software, and the mask/mpu rejections. RED on the pre-fix binary
    (15 failures), GREEN after; all pre-existing aarch64 differentials and
    gale's native matrix (35 ops / 91 checks) unchanged-green.
- **Per-query wall-clock deadline on every SMT solve (#848/#849).** `synth-verify`
  now bounds every ordeal query with `Solver::check_with_deadline` (ordeal
  ≥0.15) — default **300 000 ms**, override with `SYNTH_ORDEAL_DEADLINE_MS`
  (`0` disables it and falls back to the pre-existing
  `SYNTH_ORDEAL_MAX_CONFLICTS` conflict cap; ordeal's `Bound` is one-of, so a
  query carries a deadline *or* a conflict cap, never both). The bound covers
  **both** solve seams: `solver::OrdealSolver::check` *and* `trap::prove_trap_*`,
  which previously called `ordeal::trap::prove_trap_*` → the **unbounded**
  `Solver::prove_valid` — i.e. the hardest VC class in the validator (the
  64-bit `bvsrem`/`bvurem` div/rem value VCs) had no wall-clock floor at all.
  synth now builds the same goal term (`trap_equivalence_vc` /
  `trap_condition_equivalence`) and discharges it under the deadline itself.
  The Z3 differential oracle gets the identical budget via z3's `timeout`
  param — note the trap VCs are ordeal-only by construction (they never route
  through `new_solver`), so the `Z3 Verification` job hung on the *same ordeal*
  queries, not on Z3; the z3 budget is defence in depth for the value-VC path
  that does use the oracle. Expiry degrades to `ValidationResult::Unknown` /
  `TrapVerdict::Unknown` — an undecided query is **never** reported
  `Verified`/`Preserved`; the certificate re-check and model self-check are
  untouched, so the bound costs completeness only, never soundness. Gated
  red-first by `solver::tests::deadline_degrades_to_unknown_never_to_proven`
  (a 1 ms budget on a hard query yields `Unknown` and names the deadline; the
  same construction, narrow, decides `Unsat`, so the gate is not vacuous).
  **Documented limitation:**
  `check_with_deadline` bounds the SAT *search*, not bit-blasting — it is a
  strong bound on the dominant cost, not a universal wall-clock guard.
  Complemented by an outer `timeout-minutes` on the CI `Test` (60) and
  `Z3 Verification` (45) jobs, neither of which had one — which is why #849
  cost days rather than minutes.
- **Native i64 `rem_u`/`rem_s` value model re-landed (#844, closes #848).**
  `ArmSemantics` no longer HAVOCs the i64 remainder: `I64RemU`/`I64RemS`
  compose the 64-bit operands from their register halves (`concat`), apply the
  native `bvurem`/`bvsrem`, and split the result back to the `rd` pair, with
  the ÷0 trap reconstructed from the pseudo-op's `elide_zero_guard` field.
  `verify_i64_rem_value_preservation` asserts the **full** obligation (trap
  clause *and* guarded value clause) against the ABI return pair `R0:R1`, so a
  lowering that computes the wrong remainder — or writes it to the wrong
  register pair — is now `Invalid` where the HAVOC model accepted it. #844 was
  reverted in v0.50 (`db0f1f2`) because ordeal 0.12 hung on these queries
  (#849); **ordeal 0.16.1** fixes both blast regressions (signed ordeal#97,
  unsigned ordeal#101) and the new deadline is the standing insurance.
  Measured: the four correctness/destination i64-rem tests (8 × 64-bit
  `bvurem`/`bvsrem` value+trap VCs) decide in **2.4 s**. Non-vacuity is gated,
  not narrated, at two strengths — `i64_rem_wrong_destination_register_is_rejected`
  and `i64_rem_value_model_closes_a_trap_only_gap` (the old trap-only VC
  *accepts* the same wrong-destination lowering the new value VC *rejects*) pin
  the accepted-under-havoc → rejected-now discriminator on the register file,
  and `i64_rem_wrong_signedness_is_rejected` pins it on the **arithmetic**: a
  `rem_u` lowered to the signed pseudo-op (or vice versa) writes the *right*
  registers and preserves the ÷0 trap, so only a real value model can reject
  it — it does, with the expected counterexamples (negative dividend / negative
  divisor). That SAT search is the corpus's slowest rem query at ~23 s locally
  (vs the 300 s budget) and is free in suite wall-clock, running behind the
  pre-existing 40 s popcnt-HAKMEM proof. Verify-only: byte-invisible, frozen
  codegen anchors untouched. Supersedes #854.


## [0.51.0] - 2026-07-23

**"aarch64 runs real WASM modules."** The `-b aarch64` host-native backend crosses
from a compute/ALU/float core into running actual programs: the **gating four**
now lower and execute — **memory** (i32/i64/sub-word load/store), **non-param
locals** (zero-init stack slots, copy-semantics get/set/tee), **direct calls**
(AAPCS64 + `R_AARCH64_CALL26`), and **full control flow** (`if`/`else`, `loop`
back-edges, early `return`) — plus **div/rem** (with the ÷0 and INT_MIN/−1 WASM
trap guards A64's total divide omits), **popcnt**, and **f64↔i64 reinterpret**.
Every op is execution-verified natively on arm64 (MAP_JIT) bit-identical vs
wasmtime, gated by gale's standing acceptance matrix (`aarch64_matrix.sh`) whose
declined frontier is now **empty**. Five parallel lanes (#851), each oracle-gated
red-first; honest declines kept for the frontier beyond (`call_indirect`, imports,
value-blocks, `br_table`, >8 args, float-result callees). Also: 9 differential
oracles hardened to read the ELF symtab instead of host-dependent disasm text
(#850). Deferred by design: the graph-colouring allocator widen (v0.52) and the
ordeal 0.16 un-pin (blocked on the upstream unsigned-`bvurem` regression,
ordeal#101 — synth stays safely pinned `ordeal =0.9.1`).

### Added

- **aarch64 div/rem + popcnt + f64↔i64 reinterpret (#851).** Three op groups
  that previously loud-declined on `-b aarch64` now lower, shrinking gale's
  acceptance frontier (`scripts/repro/aarch64_matrix.sh`) from
  `popcnt div_s rem_s` to **empty** (32 → 35 accepted ops, 86 → 91 native
  checks, all bit-identical vs wasmtime):
  - **Integer div/rem (i32+i64):** `div_{s,u}` → A64 `SDIV`/`UDIV`; `rem_{s,u}`
    → `SDIV`/`UDIV` + `MSUB` (`rem = a − (a/b)·b`). A64 divide is TOTAL where
    WASM is PARTIAL, so — the #633/#666/#709 totality class — the lowering emits
    explicit WASM trap guards: divisor `== 0` → `brk` (all four forms;
    full-width `cbnz` for i64) and, for SIGNED DIV only, the `INT_MIN / −1`
    overflow → `brk`. `rem_s(INT_MIN, −1) == 0` (no trap) falls out of `MSUB`
    naturally. The ÷0 and INT_MIN/−1 traps are execution-verified vs wasmtime
    (`scripts/repro/aarch64_divrem_851_differential.py`: 179 cases / 34 trap
    cases, native SIGTRAP + unicorn `brk`).
  - **popcnt (i32+i64):** A64 has no scalar popcount, so `fmov` gpr→SIMD,
    `CNT vN.8b`, `ADDV bN, vN.8b`, `fmov` back (i32 uses `fmov s` to zero-fill
    the upper lanes; i64 uses `fmov d`).
  - **f64↔i64 reinterpret (GI-FPU-001):** `i64.reinterpret_f64` /
    `f64.reinterpret_i64` → bit-preserving `fmov x,d` / `fmov d,x`. These
    `WasmOp` variants existed but were never decoded (`convert_operator`), so
    they globally declined; un-dropping them at decode also un-blocks the ARM
    backend's existing VFP lowering. Verified every backend still emits or
    LOUD-declines (never silent-drops): aarch64 + cortex-m7dp ARM emit;
    no-FPU ARM / single-precision Cortex-M / RV32 loud-decline.
  - New encoders (llvm-mc ground-truth byte tests): `sdiv`/`udiv`/`msub`
    (+64-bit), `cnt_8b`, `addv_8b`, `cbnz64`.
- **aarch64 direct `call` (#851).** The `-b aarch64` backend now lowers WASM
  direct `call` (previously a loud-decline). Args are marshalled into `x0..x7`
  per AAPCS64, a `bl func_N` targets the callee (linkable via a new
  `R_AARCH64_CALL26` `.rela.text` relocation — ELF64 `r_info` sym in the high
  word, type 283), and the `x0` result is pushed. A function that emits a call
  becomes NON-LEAF: it saves/restores FP+LR (`stp x29,x30,[sp,#-16]!` /
  `ldp x29,x30,[sp],#16`) around the body — leaf functions stay byte-identical.
  The multi-function object now places EVERY reachable local function with a
  `func_N` symbol (plus its export alias) so a call to a non-exported helper
  resolves. New encoders `bl`/`stp_fp_lr_pre16`/`ldp_fp_lr_post16`; new
  `RelocKind::AArch64Call26` and `DecodedModule::func_result_counts` (the
  0-vs-1 result distinction the call push decision needs). Honest frontier
  (loud-declined, never wrong code): calling an IMPORT, `> 8` integer args,
  multi-result or FLOAT-result callees (returned in v0/d0, not x0), a CALLER
  that reads its OWN incoming params across a call (param-homing is a later
  increment; a callee freely reads its params), any live value beneath the
  args at the call site, and `call_indirect`. Verified: 10 new unit tests (8
  selector + 1 elf `.rela.text` + 1 encoder) + a native-arm64 MAP_JIT
  execution differential
  (`scripts/repro/aarch64_calls_851.py`) proving 5 call modules (const/computed
  args, void, i64, result-consumed) bit-identical vs wasmtime; the standing
  `aarch64_matrix.sh` op-set gate is unchanged (32 ops / 86 checks PASS).
- **aarch64 non-param locals (#856).** The `-b aarch64` backend now supports
  `local` declarations beyond params: each non-param local gets a zero-init
  8-byte stack slot (`[sp, #(idx − num_params)*8]`, frame rounded to a 16-byte
  SP-aligned multiple), with copy-semantics `local.get`/`local.set`/`local.tee`
  (stack slots give alias-safety by construction). Adds `str_x_imm`/`ldr_x_imm`/
  `sub_imm64`/`add_imm64` encoders. (Landed via PR #856 ahead of the #851 memory
  lane; entry added here on fan-in.)
- **aarch64 linear-memory load/store (#851, the biggest host-native gap).** The
  `-b aarch64` backend now lowers `i32`/`i64` `load`/`store` and every sub-word
  form (`i32.load8_{s,u}/16_{s,u}`, `i32.store8/16`, `i64.load8_{s,u}/16_{s,u}/
  32_{s,u}`, `i64.store8/16/32`) — clang-ground-truth-verified LDR/STR/LDRB/
  STRB/LDRH/STRH/LDRSB/LDRSH/LDRSW encoders against a dedicated linear-memory
  base register (`x28`, mirroring ARM R11 / RV32 s11). Effective address =
  `x28 + uxtw(i32 addr) + memarg.offset`; offsets fold into the size-scaled
  imm12 or materialize-and-add. `MultiMemory` and everything uncovered still
  loud-decline. The aarch64 selector op count rises 111 → 130. Gale's execution
  matrix (`scripts/repro/aarch64_matrix.sh`) is vendored as the CI acceptance
  gate (macos-latest, arm64; reproduces the 32-op/86-check baseline + a
  non-vacuity guard); a memory execution-differential proves **38/38 store/load
  round-trips bit-identical vs wasmtime** under unicorn (i32/i64, all sub-word
  sign/zero forms, big-offset path, cross-function shared-base). Honest
  frontier (documented, not silent): in-bounds only — OOB-trap, data-segment
  init, `memory.{size,grow}`, and emitting startup that establishes `x28` are
  follow-ons.
- **aarch64 full control flow — `if`/`else`, `loop`, `return` (#851).** The
  `-b aarch64` backend extends the void-block-only #538 control flow
  (`block`/`br`/`br_if`) with the remaining structured constructs: `if`/`else`
  (`cbz` cond → else/end, unconditional `b` over the else arm, join at end),
  `loop` (a **backward** branch target — a `br`/`br_if` to a loop frame resolves
  a negative offset eagerly at the loop header), and `return` (early epilogue:
  funnel top → `x0`/`d0`, restore SP, `ret`). Branch resolution dispatches on
  the **target frame's kind** (Block/If = forward, patched at `End`; Loop =
  backward, resolved on emission), so loop back-edges and forward block exits
  coexist; a single `patch_branch` helper centralizes the `b`/`cbnz`/`cbz`
  re-encode. A reachability flag applies WASM's stack-polymorphism rule after
  `br`/`return`/`unreachable`. Honest frontier (loud-decline, never silent):
  **value-producing `if`/`loop`** (arity ≠ (0,0) — both arms would need the
  result in one register / the value stack live across the back-edge) and
  `br_table`. A dedicated execution differential
  (`scripts/repro/aarch64_ctrlflow_851_differential.py`, 28 cases) proves
  if/else (both arms), counting + countdown + **do-while** loops (multiple trip
  counts; the do-while drives the backward *conditional* `cbnz`-to-header path),
  early-return, and return-inside-loop **bit-identical vs wasmtime** on a native
  arm64 host (MAP_JIT fork) + unicorn, with both branch edges and a trap edge
  exercised (non-vacuity-guarded). Branch displacements exceeding the A64 field
  width (imm26 ±128 MB, imm19 ±1 MB) LOUD-DECLINE rather than wrap silently
  (`check_imm26`/`check_imm19` at every eager and patched resolution site).
  *Coordinator note:* wire the new differential
  into `ci.yml` alongside `aarch64_cf_538` / `aarch64_mem_851` at assembly (this
  lane does not edit repo config).

## [0.50.1] - 2026-07-23

### Changed

- **gpio-thin size regression (#846): `SYNTH_SHIFT_MASK_ELIDE` now default-on.**
  The #686 shift-mask elision (dropping a redundant `and rN, #31` mask-of-shift-
  amount when the amount is provably <32, incl. the `and X,#0x1f`-masked-operand
  Pattern B) shipped flag-off in v0.49. gale's real 656 B `gpio.loom.wasm` emitted
  10 such redundant `and.w ip, rN, #31` sites → the +9% (490 → 534 B) regression.
  Flipping the elision on by default recovers **534 → 506 B** (−28 B; 6 of the 10
  masks proven redundant). Execution proven bit-identical vs wasmtime on gale's
  driver (75/75 mmio traces incl. pin ≥ 32) and the corpus sweep. Opt-out
  `SYNTH_SHIFT_MASK_ELIDE=0`. The 4 residual masks (the ones the elision can't
  prove <32, ~16 B to gale's 490 B target) are a tracked follow-up.

### Fixed

- **[0.50.0 doc correction] The v0.50.0 notes described "the SMT validator models
  i64 remainder natively instead of havoc" — that lane (#844) was reverted before
  the v0.50.0 tag** (the ordeal 0.12 solver-perf regression it depended on hung CI;
  ordeal pinned to =0.9.1, #849). i64 remainder is modeled as havoc in 0.50.0 and
  0.50.1; the native model re-lands behind a per-query solver timeout (#848). The
  0.50.0 intro prose below is left as-shipped for the historical record; this note
  is the correction.

## [0.50.0] - 2026-07-23

**"Cross-backend verified core, and the allocator endgame begins."** The
whole-function register-allocation validator is now cross-backend (ARM incl.
optimized joins + RV32) and — the headline — **a from-construction graph-colouring
register allocator lands (flag-off), with every function it emits validated by that
same verified oracle.** That is the North Star's first foothold: the verified
checker gating its own replacement. Seven parallel lanes; every one oracle-gated
red-first; frozen anchors byte-identical throughout. *(Correction: an earlier draft
of these notes claimed native i64-remainder SMT modeling; that lane was reverted
pre-tag — see the [0.50.1] Fixed note.)*

### Added

- **VCR-DEC-001 — a from-construction graph-colouring register allocator (spike,
  flag-off `SYNTH_GRAPH_ALLOC`).** The North Star made concrete: a second allocator
  that builds an interference graph from the whole-function liveness VCR-RA-003
  already computes, Chaitin/Briggs-colours it over R0–R8 (reserved R9–R12 held
  identity), and spills by farthest-next-use — declining to the shipping greedy
  allocator on any control-flow / spill / unmodeled-op it can't yet handle (never
  hard-fails). **The point is the gate:** with the flag on, every function it emits
  is checked by the unconditional VCR-RA-003 validator, which returns *Consistent*
  on every applied function (6/10 corpus fixtures) — the verified acceptance oracle
  gating its own replacement. Non-vacuity proven (a `signed_div_const` that greedy
  reallocation shrinks 40 B→34 B is reproduced by the colouring path, not an
  identity transform); the real gate is `validate_segment_rewrite` trace-equality
  (rejects a value-flow-breaking merge-rename). **Flag-OFF is byte-identical** —
  frozen 10/10, the shipping path untouched; NO default flip (that is the
  widen-and-measure step). Whole-function webs across CF joins are the named next
  increment. New module `crates/synth-synthesis/src/graph_alloc.rs`.
- **RV32: `memory.size` / `memory.grow` lower (cross-backend parity, #223/#232).**
  The universe-complete op-parity gate's ledger shrinks 21→19: `memory.size`
  materializes the fixed-memory page count as a compile-time constant, and
  `memory.grow` returns `-1` for fixed memory — with the `memory.grow(0)` →
  `memory.size` fold moved to `synth_core` so ARM and RV32 share ONE implementation
  (the soundness point: `grow(0)` returns the current size, never miscompiles to
  `-1`). Executed vs **wasmtime** under unicorn on a real `(memory 3)` module.
  `global.get`/`global.set` root-caused as a #798-class *substrate* decline (RV32
  needs the linker-reserved region + startup init before a sound landing), kept an
  honest ledgered decline rather than a vacuous fix.
- **AArch64: void-block control flow — `block` / `br` / `br_if` (#538).** The
  `-b aarch64` backend gains basic control flow (was straight-line-only): A64
  B/B.cond branches + label resolution. Execution-verified vs wasmtime (arm64 host
  + unicorn, both branch edges); value-blocks / loop / memory still loud-decline by
  name.
- **Pinned the SMT solver at `ordeal =0.9.1` (#849).** The dependabot
  `ordeal 0.9.1 → 0.12.0` bump (#825) shipped a `bvsrem`/`bvsdiv`
  solver-performance regression that HANGS div/rem trap-preservation VCs (4–6h
  CI timeouts on both the ordeal-default Test job and the Z3 differential job).
  Pinned back to the exact last-green version; the full `synth-verify` suite
  runs in ~41s again (was a >6h timeout on 0.12). The native i64 `rem_u`/`rem_s`
  value model that leaned on 0.12's remainder terms (attempted in #844) is
  reverted and deferred to a later release behind a per-query solver timeout
  (#848). Verify-only: `.text` byte-identical.
- **WCET phase 5 (#778) — data-dependent masked-ceiling loop certificates.** The
  `--wcet-hints` scry seam now bounds a DATA-DEPENDENT loop whose exit bound is a
  masked value `i REL (x & K)`. Because `x & K ∈ [0, K]` for ANY runtime `x`
  (`Sym::Masked`, mask sign-bit clear), synth DERIVES the worst-case trip as the
  MAX over both endpoints of `[0, K]` — a single endpoint would undercount a
  count-DOWN loop (the fatal class). Hint-gated + derive-not-trust like the
  equality-exit and recursion-depth seams (new source `mask-ceiling`). The decline
  MOVED, not deleted: an unhinted masked loop still declines `loop`; a too-low hint
  rejects `hint-below-derived-trip`; an UNMASKED `i < param` still declines
  `hint-unverifiable-induction` (the mask is the sole discriminator). Frozen-safe
  (WCET reads the final stream; `.text` byte-identical). New unicorn cross-check
  `wcet_phase5_778_masked_loop_soundness.py` (count-down `cd(0)`: 180 insns ≤ 339
  cyc); the both-endpoints max is pinned in `claims.yaml`.
### Fixed

- **#837 — frame-backing i64/f64 VALUE param across a call is now LOWERED** (the
  last uncovered #518 i64-param sub-case). A function whose signature carries a
  64-bit value param AND whose body makes a call (gale's `gust:os/timer`
  `sleep(handle: u32, ticks: u64)` shape) previously loud-declined ("an i64/f64
  param in a frame-backing function … is not yet lowered") rather than lowering.
  Root cause: the frame-backing `param_slots` path sized an i64 param's slot from
  `i64_set` (inferred i64 *locals*, which never contains params), giving a wide
  param a 4-byte slot and dropping the high half. Fix: size the slot from the
  declared AAPCS width (`params_i64`), so the even-aligned pair (R0:R1 or R2:R3)
  is homed into an 8-byte frame slot in the prologue (`I64Str`) and reloaded
  after the call (`I64Ldr`) — the store/reload machinery was already
  width-aware. The u64 value param survives the call, verified bit-identically
  vs **wasmtime** under unicorn (`framebacking_i64param_837_differential.py`,
  gale's mmio-import + in-module-call shape; `sleep` + `sleep_hi` exercising both
  halves). Execution-verified for one i64 pair (R2:R3), two i64 pairs (R0:R1 +
  R2:R3, correct carry), and a soft-float f64 value param (R0:R1) — all survive
  the call. gale's report was the `--relocatable` direct path; the default
  optimized path (separate codegen) already compiled the shape and still does.
  Frozen fixtures byte-identical (all-i32 signatures are untouched at the
  slot-sizing site). The one residual that still LOUD-DECLINES
  by name is the register-pair-exhaustion retry (`param_backing_on_exhaustion`),
  which has no execution oracle yet. Refs #518, #242.
  **Affected versions:** 0.11.13 to 0.17.0 lose half of such an argument without
  an error; from 0.18.0 until this fix it is refused.

## [0.49.0] - 2026-07-17

**"Phase-2 frontier + falcon to zero" — the verified allocation validator went
straight-line → whole-function, the source-semantics proof base grew to 585 Qed,
and a real self-contained silent-alias soundness bug was reproduced-first and
fixed.** Seven lanes: four closed the real-module/soundness frontier (Wave 1),
three deepened the verified core (Wave 2). Every lane oracle-gated red-first;
frozen anchors byte-identical throughout.

### Added

- **VCR-RA-003 phase 2 (#242): the register-allocation validator is now
  WHOLE-FUNCTION.** v0.48 bounded it to straight-line segments; this adds two
  invariants over the whole control-flow graph, both keyed on real in-stream
  contracts (not vacuous liveness): **across-CALL** — an AAPCS caller-saved reg
  (R2/R3/R12) held live across a `bl`/`blx` is a `CallerSavedLiveAcrossCall`
  violation; **across-JOIN** — a reg live-in to a control-flow join (≥2 preds)
  must be available on every path (a forward MUST-availability fixpoint over a
  join CFG), else `JoinValueNotAvailable`. Unconditional (default build,
  hard-errors on a real violation); unverifiable shapes loud-flag
  `NotAttempted` rather than false-pass. Red-first: a synthetic across-call and
  across-join clobber are each caught naming the specific violation; 0 false
  positives across a 130-fixture sweep (found + fixed one real would-be false
  positive — the R11 linmem base live at a join, by seeding the reserved
  registers). Residual: optimized-path pre-resolved numeric-branch joins and the
  RV32/AArch64 arms loud-flag `NotAttempted` (named follow-ups).
- **VCR-WASM-001 i64 transcription batch (#242): Rocq 536 → 585 Qed.** The i64
  integer family (add/sub/mul/and/or/xor/shl/shr_s/shr_u/rotl/rotr/eqz + the ten
  i64 comparisons — 22 ops) transcribed from the pinned coq9.0-wasm-2.2.0
  WasmCert-Coq sources with line-level provenance and proven refined by
  `exec_wasm_instr` (bazel-verified green). Still a hand transcription (the real
  dep stays blocked on unfree CompCert until nixpkgs ships wasmcert ≥ 2.2.1); 6
  i64 arithmetic/bitwise ops are op-level-only where `exec_wasm_instr` returns
  `None` (named residual, no `admit`/axiom — the rotate `n=0` boundary was
  discharged with a real bit-level proof).
- **Cross-backend op-parity gate (VCR-SEL-005, #223/#232): 16 hidden silent
  ARM/RV32 op-divergences surfaced and ledgered.** A universe-complete gate now
  asserts every WASM op is either lowered by BOTH the ARM and RV32 backends or an
  explicitly-ledgered decline on the one that lacks it — a previously-invisible
  one-sided gap (ARM lowers X, RV32 silently declines X) now fails CI. Enumeration
  surfaced 16 gaps beyond the known 5 Zbb declines (`global.get/set`,
  `memory.size/grow/copy/fill`, `br_table`, the nine sub-word i64 loads/stores),
  now in a 21-entry rationale'd allowlist; floats/SIMD are structurally excluded
  (target-parameterized). Red-first: dropping a real ledger entry makes the gate
  report the divergence. (RV32 allocation-validator reach filed as follow-up #815.)
- **WCET phase 4 (#778): bounded self-recursion via a verified depth-hint.** The
  `recursion` decline is converted for the boundable case — an untrusted
  recursion-depth hint (extending the `--wcet-hints` scry seam) is admissible only
  if synth verifies the recursion cannot exceed it (straight-line single-entry
  const-decrement), bounding `depth × per-frame`; otherwise the hint is REJECTED
  (`hint-below-derived-depth` / `hint-unverifiable-recursion`) and the function
  still declines. Unbounded/mutual/indirect recursion still LOUD-DECLINE.
  Byte-invisible sidecar; frozen 10/10.
- **Sound ARM32 i64 `trunc_sat` (#782): falcon skip 4 → 0.** The four ARM32
  `i64.trunc_sat_f32/f64_{s,u}` forms (previously loud-declined) now lower as a
  branch-free FP word-decompose — unsigned via a saturating 2^±32 split, signed
  via an XOR-signmask conditional two's-complement negate + saturation blend
  (no register pairs). NaN→0, out-of-range saturates to i64 MIN/MAX, never traps.
  192,000-random-pattern fuzz bit-identical to wasmtime across ARM32 m7dp, aarch64,
  and native arm64. (m4f i64 forms still assert-decline. The falcon fused-core's
  own skip delta is unmeasured — the asset is unfetchable; the skip-class proxy is
  reported instead of a fabricated number.)
- **Platform space-consistency invariant (#77) + P3 async intrinsic gate (#80).**
  #77: `PlatformSpaces::validate()` rejects an execution/memory-space mismatch (a
  bare-metal core requesting an OS-mapped space; an FP-requiring space on an
  FPU-less core), red-first. #80: `error-context.drop` lowered (scalar handle);
  `error-context.new`/`.debug-message`/`stream`/`future`/`waitable-set`/`task`
  loud-decline by name (the advisor narrowed the lowering to `.drop` — the others
  take linmem message pointers and would have silently miscompiled).

### Fixed

- **#761 (SOUNDNESS): self-contained `--cortex-m` R9 globals base overlapped the
  linear-memory page.** The startup placed the R9 globals table at
  `R11_base + memory_size` while functions addressed linmem at `R11 + 0x100`, so
  for `(memory 1)` a store to wasm offset `0xFF00` landed exactly on global slot 0
  — a live global↔linmem alias (a unicorn boot oracle showed `0xDEADBEEF` where
  wasmtime returns `0xABCD`), in BOTH stack layouts (disproving the issue's
  `--stack-layout=low` guess). Reproduced-first on the real reset path, then fixed
  by re-basing R9 above the function-visible page ceiling; guarded by a
  non-vacuous read-back geometry validator (`validate_linmem_globals_disjoint`,
  unconditional) whose checked base is read back from the emitted startup bytes —
  reverting only the R9 formula makes the compile hard-error. Frozen byte-identical
  (the R9 base lives in the self-contained startup blob, not the `.text` anchors).

### Changed

- **CI**: quoted the `space::` test filter in `ci.yml` — the unquoted `::`
  tripped strict YAML parsers (PyYAML failed to load the workflow); GitHub Actions'
  lenient parser accepted it, but any actionlint/PyYAML-based tooling choked.

## [0.48.0] - 2026-07-17

**"Real modules, verified allocator" — the real falcon fused core drove the
breadth (its skip classes became implemented ops or honest declines), and the
register allocator (the North Star's last major unverified component) finally got
a per-compilation validator.** Wave 1 closed the real-module frontier (trunc_sat,
the float select/return class, RV32 data segments) and hardened the claim surface
into machine-derived badges; Wave 2 deepened the verified core (an unconditional
allocation validator, inter-procedural WCET, the WasmCert dep hook). Every lane
oracle-gated red-first; frozen anchors byte-identical throughout.

### Added

- **#782a: the WASM `trunc_sat` family — nontrapping saturating float→int.**
  Un-dropped the decoder family (`i32/i64.trunc_sat_f32/f64_s/u`); i32 forms
  lowered on ARM32 (bare round-toward-zero VCVT), all 8 forms on aarch64
  (FCVTZS/FCVTZU — native saturation is the CORRECT semantics here, the guard-free
  dual of the #709 trapping forms); ARM32 i64 forms loud-decline by name. Full
  boundary table (NaN→0, ±inf→min/max, exact INT_MIN..MAX bounds, ±0.5) verified
  bit-identical to wasmtime on m7dp+m4f+aarch64 — no traps anywhere. This gate
  caught an optimized-path silent-NOP drop at land time.
- **#782b: float `select` + explicit float `return` — the dominant falcon
  fused-core skip class.** The "an integer operation popped an f32" reports were
  NOT register pressure (that hypothesis was disproven by getting the real falcon
  bytes) but two missing lowerings: `select` over two f32/f64 values (the clamp
  idiom) and `return` of a float result. Getting the real bytes also surfaced two
  soundness bugs fixed red-first: a **wide (i64) `select` hi-half SILENT
  miscompile on every target** (cond==0 returned val2's lo paired with val1's hi;
  soft-float f64 select rode the same path), and a **hard-float signature-only ABI
  hole** (a float-signature function with no float op stayed on the float-naive
  optimized path — callers marshalled S0/S1, the body read R0/R1). 702-case
  differential vs wasmtime.
- **VCR-RA-003 (#242): unconditional register-allocation validator** — the North
  Star's last major unverified component gets a per-compilation checker
  (`synth_synthesis::liveness::validate_final_allocation`, wired in `arm_backend`,
  runs on every ARM compile in the default build, hard-errors on a violation).
  Bounded first increment: straight-line segments + spill/reload discipline, with
  two non-vacuous in-stream invariants — **callee-saved preservation (#490)** and
  **spill-slot non-aliasing**. Red-first: a reverted #490 prologue / dropped
  epilogue / aliased slot / unmodeled-op-no-prologue are CAUGHT; correct codegen
  is silent (frozen 10/10 byte-identical is the silent-on-real-codegen proof).
  CF-joins + calls are the named phase 2.
- **WCET phase 3 (#778): inter-procedural composition over the direct call graph.**
  A caller with a direct `BL func_N` to a LOCAL bounded callee is now BOUNDED (was
  a blanket `call` decline): `total = own_cycles + Σ_site multiplier × callee_total`,
  the per-site multiplier being the call site's proven execution count so a callee
  inside a proven loop is counted `trip×`. New sound-critical constant
  `BL_BLX_CALL_OVERHEAD_CYCLES = 4` (MAX{M3,M4}, pinned in `claims.yaml`).
  Decline-honesty preserved (moved, never deleted): recursion / any call-graph
  cycle → `recursion`, indirect → `indirect-call`, external import → `call`, a
  declined callee → `callee-unbounded` (propagates up). Unicorn-verified bound ≥
  actual; `.text` byte-identical (sidecar-only).
- **VCR-WASM-001 phase 3 (#242): the `extra_coq_package` bzlmod hook** — a generic
  mechanism to pull any `coqPackages.<attr>` into the hermetic toolchain without
  forking rules_rocq_rust (closes named blocker 1). The real WasmCert-Coq dep
  stays PENDING: the pinned nixpkgs ships wasmcert 2.2.0, which propagates unfree
  CompCert 3.16; wasmcert ≥ 2.2.1 (which drops CompCert) is not yet in the pin, and
  no unfree dep may enter CI. The 20-op transcription is unchanged (536 Qed held);
  the hook is ready to flip to the real dep the moment the pin bumps.
- **#798: RV32 active data segments SHIP — linker-script placement + startup
  copy (the RV32 analogue of #758).** The single-base scheme
  (`s11 = __linear_memory_base`, zeroed RAM) used to emit a `.text`-only
  object: every nonzero active-segment byte read 0x00 at runtime (found by the
  VCR-VER-003 phase-2 probe; v0.47 shipped a loud warning). Now `-b riscv`
  packs the segments into sparse per-segment records
  (`[u32 off][u32 len][bytes][pad4]`, declaration order —
  `synth_core::static_data_addr::pack_segment_records`) emitted as a
  `.wasm_data` PROGBITS section; the generated `linker.ld` places it in flash
  (`__wasm_data_records_start/end`, before `_data_load`) and the generated
  `startup.c` byte-copies each record to `__linear_memory_base + off` at
  reset — record order preserves WASM's later-wins overlap semantics
  (the #757 lesson). The warning became the VCR-VER-003 hard gate: the
  emitted blob is READ BACK (`served_image_from_records`) and the compile
  hard-errors on any served/runtime disagreement; a segment past the declared
  linear memory is refused (`instantiation would trap`, #758 parity).
  Regenerate `startup.c`/`linker.ld` via `synth riscv-runtime` — an old
  script fails the link loudly (undefined `__wasm_data_records_*`) instead of
  silently dropping data. Gated red-first: the control_step RV32 differential
  was DE-VACUATED (linear memory now initialized from the SHIPPED records,
  not wasmtime's instantiated memory — the pre-fix object fails loud,
  `0x00000000` vs `0x00210a55`), and a new full-boot oracle
  (`scripts/repro/rv32_data_798_boot_differential.py`: clang riscv32 +
  ld.lld + unicorn booting `fw.elf` from `_reset`) proves the REAL startup
  copy loop serves the later-wins image for overlapping segments. Data-free
  modules ship no section and stay whole-object byte-identical; frozen RV32
  fixtures' `.text` is unchanged (differentials re-run green, no re-pin
  needed). The library `Backend::compile_module` path ships + validates the
  records too.

### Changed

- **Claim-verification surface extension — one machine-derived numbers
  artifact, closed linked-doc surface, pinned repo metadata.**
  `scripts/claim_check.py --emit-status` now derives `artifacts/status.json`
  (proof counts, DSL rule counts, backend list, per-backend op coverage,
  version) from source and renders `docs/status/FEATURE_MATRIX.md` from a
  template; both are STALENESS-GATED in CI (committed copy must equal
  re-derivation). The README carries no hand-typed counts — shields.io
  dynamic-JSON badges surface `status.json` fields (badge queries are
  claim-pinned to declared fields). Stale claims fixed from the tree: the
  README/feature matrix said f32/f64 were rejected (VFP shipped v0.41/v0.43,
  #369 closed — #782 residuals disclosed), the feature matrix carried
  March-era "291 Qed / 9 Admitted" / "~93 ops" / no aarch64/WCET.
  New `scripts/repo_metadata_check.py` pins the GitHub description/topics
  verbatim in `claims.yaml` (API failure = loud SKIP, mismatch = red).
  A README link tripwire closes the linked-doc surface: every relative `.md`
  link must be claim-covered, generated, or allowlisted with a rationale;
  dangling links fail. ARCHITECTURE.md was validity-checked per section
  against the tree (register-pool description corrected — the doc said
  "allocate R0–R12 for temporaries" while R12 is encoder scratch and
  R9/R10/R11 are reserved bases; four backends; verification architecture
  added; April-era benchmark relics removed).

### Removed

- **ROADMAP.md, docs/architecture/ARCHITECTURE_VISION.md, docs/archive/**
  (git history preserves them). The roadmap's single source of truth is
  `artifacts/verified-codegen-roadmap.yaml` + the README North-Star section;
  the vision doc was the same stale Feb-era plan/status class. No surviving
  links into deleted paths.

## [0.47.0] - 2026-07-17

**"Close the loops" — every v0.46 loud-decline converted to a proven capability
(or an honestly sharper decline), driven by real-module needs.** WCET bounds
statically-proven loops and sound-checks untrusted hints (the scry seam); aarch64
gains SOUND trapping float→int + IEEE-754-2019 min/max (35→46 ops, all 32 trap
cases execution-verified); the #275 finale ships self-contained `call_indirect`
(falcon unblocked, #275 CLOSED); the addressing validator extends to spans, the
self-contained ROM image, and RV32; the WasmCert anchor grows 489→536 Qed; and
`cabi-arena-realloc` binds natively on self-contained dissolves (**#418 remains
open** for the real dissolved fixture). The #791 soundness fix shipped same-day
as v0.46.1.

### Added

- **Self-contained `--cortex-m` `call_indirect` — the #275 finale (falcon's
  blocker).** The v0.42 #717 loud-decline is converted into a real lowering:
  the funcref table ships in FLASH (appended after the function code, the
  #758 ROM-image pattern — pointer words with the Thumb bit set, null slots
  as zero words, then the #676 type-id sidecar) and the dispatch reaches it
  **PC-relative** through an `LdrSym` literal-pool pointer
  (`__synth_func_table`, `Abs32` reloc patched post-layout by
  `build_multi_func_cortex_m_elf`) — never via R11 (the linear-memory base
  the #717 collision corrupted), R9/R10, or R12. Same WASM Core §4.4.8 trap
  semantics as the relocatable R11 expansion: OOB index, #676 type mismatch,
  and #664 null slot all `UDF`-trap. Gated by a red-first EXECUTION
  differential (`call_indirect_275_selfcontained_execution_differential.py`):
  the default image under unicorn vs wasmtime, 14/14 incl. a
  linear-memory-reading dispatch target (non-collision proof) and every trap
  class. Residual declines stay loud and gated: A32/Cortex-R5 self-contained
  (no flash-table builder), imports present (ET_REL output), and the
  `select_default` demo path. `--relocatable` output is byte-identical;
  self-contained modules without `call_indirect` are byte-identical.

- **WCET phase 2 — statically-proven loop bounds + the `--wcet-hints` seam
  (#778).** `--emit-wcet` now BOUNDS canonical const-bound counted loops
  instead of declining them: a conservative symbolic walk over the final
  Thumb-2 stream (`synth-backend/src/wcet_loops.rs`) proves the counted-loop
  induction — SP-slot counter written exactly once per iteration with a const
  step, const init on the straight-line entry path, and an exit comparison
  against a const bound that provably fires (exact i128 trip arithmetic with
  static no-wrap checks) — and multiplies each region instruction's documented
  worst-case cycles by the proven execution count (head-test `K+1`,
  bottom-test `K`, nested regions multiplicative iff every level proves).
  Byte layout comes from the REAL encoder (the same probe
  `resolve_label_branches` uses), not `estimate_arm_byte_size` — the estimator
  under-sizes a high-register `SetCond` (6 vs 10 bytes), which would shear
  reconstructed branch targets (estimator gap left as a follow-up finding).
  New `--wcet-hints <file>` (`synth-wcet-hints-v1`) accepts UNTRUSTED
  per-function loop-bound hints (the scry oracle seam): each hint is verified
  against synth's own derived trip count and otherwise REJECTED with a machine
  reason in the sidecar (`hint-below-derived-trip`,
  `hint-unverifiable-induction`, `hint-unknown-loop`) — never trusted into a
  bound; equality-exit loops (the termination-brittle shape) bound only under
  a verified hint, and the emitted trip count is always synth's derived value.
  Data-dependent loops, non-canonical shapes, calls and i64-software-div keep
  their loud declines. Sidecar additions are purely additive (`loops` +
  `hint_rejections` per function); `.text` stays byte-identical with or
  without `--emit-wcet`/`--wcet-hints`. Gated end-to-end in
  `wcet_bound_gate.rs`: exact pinned literals + a trip-aware soundness floor
  (`cycles ≥ trip × region_instr_count`), red-first wrong-hint rejection, and
  the moved (never deleted) decline matrix; every bounded fixture was
  additionally executed under unicorn at authoring time (result correct,
  executed machine instructions ≤ bound).

- **aarch64 milestone 4 — sound trapping float→int + IEEE-754-2019 min/max +
  copysign (#538, 35 → 46 ops).** `i32.trunc_f32/f64_s/u` lower behind a
  two-sided WASM §4.3.3 domain guard (exact boundary constants, ordered
  `fcmp`+`b.cond` skipping a `brk #0` only on the proven-in-range path — NaN
  fails every ordered condition → trap) with `FCVTZS/FCVTZU` only where
  saturate ≡ trunc; `f32/f64.min/max` use single `FMIN/FMAX` (IEEE 754-2019
  minimum/maximum = exactly WASM NaN-propagation + −0<+0, verified vs wasmtime
  — `FMINNM/FMAXNM` would be the wrong minNum semantics); `copysign` via GP-file
  bit surgery; `f32.sqrt` un-dropped at decode (now reachable on aarch64 AND
  ARM32). Gate: 167-case boundary differential, **all 32 trap cases
  execution-verified** (unicorn brk-exception + native SIGTRAP). Two latent
  bugs found and fixed: an m3 `mov_imm64` halfword-shift bug (constants with
  all-zero low halfwords materialized wrong) and the ARM32 `F32Min/F32Max`
  pseudo-op (NaN/±0-wrong, previously dead code) now loud-declines until the
  VMINNM twin lands. **Still declines (loud, gate-pinned):** f32/f64 rounding
  ops (ceil/floor/trunc/nearest), i64↔float conversions, div/rem, popcnt —
  the m2 decline oracle and #554 loudskip test were moved to these.

- **VCR-VER-003 phase 2 — addressing validation for spans, the self-contained
  ROM image, and RV32 (#777).** The per-compilation static-data addressing
  validator now checks the FULL access span (a reloc whose access crosses a
  segment's runtime-owned range no longer validates on byte 0 alone), the
  self-contained `--cortex-m` packed ROM image (the #758 layout), and the RV32
  static-data path. Unconditional as in phase 1 (`
  validate_reloc_resolutions_spanned`, hard compile error on mismatch);
  red-first gated per class (e2e gate grew 1 → 6 tests). The RV32 probe found
  **#798** (active data segments silently dropped on RV32 — interim warning
  landed; the ship-or-hard-decline fix is tracked there).

- **WasmCert-Coq anchor phase 2 — 489 → 536 Qed (+47) and a concrete real-dep
  path (VCR-WASM-001, epic #242).** 19 i32 ops (arithmetic, bitwise, shifts,
  eqz, full compare family) transcribed with line-level provenance pinned to
  the nix-built coq9.0-wasm-2.2.0 sources; 49 real Qed / 0 Admitted in the
  bridge (genuine discharges — mod-arithmetic, bit-level testbit facts,
  shift-count normalization collapse, the gt/le/ge orientation gap).
  Feasibility verdict sharpened from "no-go": `coqPackages.wasmcert` exists in
  the exact pinned nixpkgs and **nix-builds green**; three named bazel blockers
  documented in the roadmap, including a **license policy point — CompCert 3.16
  is unfree** (deliberately NOT taken into CI); upstream wasmcert ≥ 2.2.1 drops
  the CompCert dep, so the real dep lands with the ruleset hook + the next
  nixpkgs bump.

- **`cabi-arena-realloc` binds natively on self-contained dissolves (#418 —
  remains open for the real fixture).** When the wit-bindgen
  `cabi-realloc-extern` arena import is the module's ONLY import, synth removes
  it and prepends a defined wasm allocator (an index-preserving wasm→wasm
  rewrite compiled through the ordinary pipeline — no hand-written machine
  code, every existing validator applies), so the dissolve produces a real
  self-contained image instead of degrading to a link-me ET_REL object.
  Red-first execution differential: the image's own startup + each export vs
  wasmtime with a host arena at a deliberately different base
  (pointer-independent observables; exhaustion traps on both sides).
  **Decline matrix (test-asserted):** `--relocatable` keeps the #420
  undefined-symbol seam; modules with OTHER imports keep the host seam entirely
  (never a half-bound hybrid); `--native-pointer-abi` declines (SP-promotion
  hazard with the cursor global); wrong signature / no memory / non-const data
  offsets / zero arena room refuse loudly; pinned opt-out
  `--no-bind-cabi-arena`. #418 stays open on the maintainer ask for the real
  dissolved `.wasm` as a pinned fixture.

### Found (tracked separately)

- **#791: the optimized path miscompiled const-only-body functions** (result
  materialized in r4, never moved to R0) — surfaced by the first execution
  gate that runs dispatch targets in a default self-contained image. Fixed
  same-day; shipped as the **v0.46.1** backport (see below).
- **#798: RV32 active data segments silently dropped** — found by the
  VCR-VER-003 phase-2 RV32 probe; interim warning landed, ship-or-decline fix
  tracked on #798.

## [0.46.1] - 2026-07-17

**Soundness backport — #791.** The optimized (default) path miscompiled functions
whose body is a bare constant: `Opcode::Const` was the one value-producing arm
that never recorded its dest as `last_result_vreg`, so the epilogue never moved
the result to R0 and the export returned caller residue. Found by the #275
finale's execution differential (the first gate to run dispatch targets in a
default self-contained image). Tagged from v0.46.0 + the cherry-picked fix
(pure patch); also on main. Red-first `const_body_791_differential.py`; frozen
anchors unchanged; `base_cse_flip_468` goldens re-pinned (+2 B harmless
`mov r0,rX` on void stored-const tails) after a full differential sweep.

## [0.46.0] - 2026-07-16

**Qualification depth + capability breadth.** The sequel to the #757 arc: synth's
output now carries machine-checkable evidence an assessor needs — a per-compilation
addressing validator (the #757 class unrepresentable by construction) and sound
static WCET bounds — alongside real capability growth (AArch64 scalar floats, the
self-contained call-graph execution-gated, and a tighter proof base).

### Added (verification depth)

- **VCR-VER-003 — per-compilation static-data addressing validation (#777).** The
  construction-based answer to #757 (which survived four releases because value
  differentials are coverage-limited): `synth_core::static_data_addr` proves, for
  EVERY static-data relocation, that the byte the packed `.data` serves equals the
  byte the runtime-applied linear memory (segments in declaration order,
  later-wins) holds at that address — hard-erroring the compile on a wrong-segment
  binding. Concrete byte-equality, **unconditional** (runs in the default shipping
  build — a `verify`-gated check would have stayed dormant in exactly the build
  that shipped #757). Red-first gated: the same validator returns `Mismatch` on
  the `.position()` (first-match) resolution and `Consistent` on `.rposition()`;
  the e2e gate compiles gale's real `loom.wasm`.
- **Sound static per-function WCET bounds (#778).** `--emit-wcet` writes a
  `synth-wcet-v1` JSON sidecar (`.text` byte-identical) with a per-function
  worst-case cycle bound — gale/spar's T3/T4 `C_i` input, a *bound* rather than a
  DWT observation. Loop-free/call-free functions get an exact conservative sum of
  documented per-op worst-case cycles (MAX over Cortex-M3/M4; exhaustive
  no-wildcard cycle table = new-op tripwire; i64-expansion sizes pinned to the
  encoder-agreement oracle). Everything a sound bound can't cover **loud-declines
  with a machine reason** — loops (needs a trip count), calls, the i64 software
  div/rem internal loop, non-M3/M4 cores. Sound-critical constants pinned in
  `claims.yaml`. Loop-bound inference (scry, untrusted-hint + sound-check) and
  inter-procedural composition are named follow-ups.
- **Verify-what-ships proof residuals closed (#166).** **485 → 489 Qed, 5 → 3
  Admitted**: two Compilation.v admits discharged (`vm_compute` on the
  constant-size guard) + two new Qed proving the shipped MOVW/MOVT split-immediate
  reconstruction. The remaining three are pinned as honest T3 with in-file
  rationale (a raw-vs-normalized representation gap with a concrete
  counterexample — closing it needs a contract change, not a proof; and two
  Sail-axiom placeholders superseded by `SailArmBridge.v`). The arc's named
  control-flow/division residuals were confirmed already closed by #73.

### Added (capability breadth)

- **AArch64 milestone 3 — scalar floating point, 0 → 35 ops (#538).** f32/f64
  arithmetic (add/sub/mul/div), abs/neg, f64 sqrt, const, the full NaN-correct
  compare family, promote/demote, int→float converts, and bit-cast reinterprets —
  on a new file-tagged (GP/FP) selector value stack with AAPCS64 float argument
  passing. Every encoding clang-cross-verified; native+unicorn differential
  **513/513** vs wasmtime (incl. NaN/±0/±inf). **Trapping float→int truncations
  stay loud-declined** (A64 `FCVTZS`/`FCVTZU` saturate where WASM traps — the
  #709 soundness class); min/max (NaN-propagation differs) and i64↔float likewise.
  The m2 decline-matrix oracle + the #554 loudskip test were updated to assert the
  *still-declined* floats (the CI decline-honesty gate correctly went red when m3
  implemented ops the matrix still asserted declined).
- **Self-contained reachable call-graph, execution-gated (#275 — refs, not
  closes).** Finding: direct reachable-call-graph compilation already shipped
  (#235); the genuine gap was the missing *execution* gate. Added a differential
  that runs the self-contained image (real Reset_Handler on zeroed RAM) vs
  wasmtime across a transitive call chain, plus a feature-gated non-vacuity probe
  (RED when reverted to exports-only; the hatch is compiled OUT of release
  binaries). The `call_indirect` table-dispatch residual remains open on #275.

## [0.45.2] - 2026-07-16

**Soundness patch — #776 closed (aarch64 rotl clobber).**

### Fixed (soundness)

- **aarch64 `i32.rotl`/`i64.rotl` clobbered a computed rotate operand (#776).**
  Rotate-left lowers to `neg + rorv` (A64 has no native rotate-left). The pre-fix
  code reused `dst = alloc_temp()` as the `neg` scratch (`neg(dst,k);
  rorv(dst,n,dst)`); when the rotated operand `n` is a **computed** value,
  `alloc_temp` can return n's freed register, so `neg(dst,k)` destroyed `n` before
  `rorv` read it — a silent wrong result. Param-only rotates escaped it (n sits in
  a distinct argument register), which is why it slipped through #769's
  param-operand differential. Fix: compute `-k` in `k`'s own now-dead register
  (`neg(k,k); rorv(dst,n,k)`) — reads-before-write safe for any `dst` aliasing.
  Red-first `i32_rotl_computed`/`i64_rotl_computed` cases added to the aarch64 m2
  differential (n = an add temp): RED on the pre-fix binary (7 cases, e.g.
  `A64=-49` vs `wasmtime=1183502082`), GREEN after (182/182). Introduced by #769
  (aarch64 milestone 2, v0.45.0).

## [0.45.1] - 2026-07-16

**Soundness patch — #757 closed (root-caused + fixed on gale's exact module).**
After surviving four releases as "unreproducible," gale delivered the exact fused
`gust:os` node (`loom.wasm`) and it cracked immediately.

### Fixed (soundness)

- **Overlapping active data segments bound a static reloc to the wrong segment
  (#757).** `loom.wasm` declares three active data segments **all at wasm linear
  memory `0x100000`**. WASM applies active segments in declaration order, so a
  later segment overwrites an earlier one — the last (`seg_2`, 24 B) owns those
  bytes at runtime and holds `"gust:os up\n"` at linmem `0x100008`. The `#354`
  mixed-split relocation retargeting resolved each `__synth_wasm_data + C` static
  access to its owning `__synth_wasm_seg_K` via `.position()` (**first** match),
  so the string source at `0x100008` bound to `__synth_wasm_seg_0 + 8` (seg_0's
  stale const `0x02`) instead of `__synth_wasm_seg_2 + 8` (the string). Runtime:
  `got=[2,0,0,0,1,0,0,32,…]` instead of `"gust:os up\n"` — a silent miscompile,
  byte-identical across 0.43.0/0.43.1/0.44.0/0.45.0, and **not reproducible by
  synthetic reconstructions** (v0.45.0 PR #772: 7 faithful shapes all green, because
  a non-overlapping module has one segment per range where first==last match).
  Fix: `.position()` → `.rposition()` — resolve overlapping addresses to the
  last-declared owning segment, matching WASM overwrite semantics. **Byte-identical
  for non-overlapping segments** (frozen anchors 10/10; `#739`/`#746`/`#758`/`#406`
  static-data differentials all green). gale's `loom.wasm` is pinned as a permanent,
  non-vacuous CI regression fixture (`mem757_gale_differential.py`, RED on the
  pre-fix binary).

### Note (North Star follow-up)

- Filed **VCR-VER-003 (#777)** — per-compilation translation validation of
  static-data addressing, to make the `#739`/`#746`/`#757`/`#758` patch-accretion
  class unrepresentable by construction (the addressing analogue of VCR-VER-002's
  trap validator). #757 slipped four releases because value-differential oracles
  are coverage-limited; construction-based validation closes the gap.

## [0.45.0] - 2026-07-16

**The Mega-Hub epic — all three North-Star tracks advanced at once.** Five
oracle-gated feature lanes plus an honest negative result on a shipped miscompile.
Semantics (a WasmCert-Coq source anchor + 9 more verified-selector ops → 485 Qed),
capability (AArch64 7→50 ops), performance (a proof-carrying 12× beat over clang),
and assurance (MC/DC source-to-object provenance). Coordinator re-verified each
lane's oracle before merge; cold-reviewed SAFE-TO-TAG.

### Added (semantics — Track B)

- **WASM source semantics anchored on WasmCert-Coq (VCR-WASM-001, #771).** New
  `coq/Synth/WASM/WasmCertBridge.v` proves synth's `exec_wasm_instr I32Add`
  refines the WasmCert-Coq operational rule — the WASM-side analogue of
  `SailArmBridge.v`. Non-vacuous (the reference normalizes operands first; synth
  adds raw representatives — the proof discharges the raw-vs-normalized gap via
  `Zplus_mod`, not reflexivity). **Bounded first increment**: 1 op, establishes
  the refinement pattern. The reference is a hand transcription with line-level
  provenance to WasmCert-Coq/CompCert (importing the real dep drags mathcomp +
  CompCert into the hermetic toolchain — the named follow-up).
- **Verified-selector model extended 41 → 50 ops (VCR-ISA-001, #773).** Nine i64
  pseudo-ops (`clz`, `ctz`, `popcnt`, `mul`, `shl`, `shr_u`, `shr_s`, `rotl`,
  `rotr`) join the generate-not-mirror Rocq model. **476 → 485 Qed.** Byte-invisible
  (bit-identical under `SYNTH_NO_SEL_DSL=1`); drift-guard holds (flipping a
  generated rule breaks its Qed).

### Added (capability — Track A)

- **AArch64 backend milestone 2 — 7 → 50 covered ops (#769).** Full i32+i64 integer
  ALU (24 i32 + 26 i64): arithmetic, bitwise, variable shifts/rotates, `clz`/`ctz`,
  the compare family + `eqz`. Every new encoding clang-cross-verified; native
  differential 175/175 vs wasmtime. **div/rem loud-declined** (A64 `SDIV`/`UDIV`
  don't trap on `/0` or `INT_MIN÷-1` — the more-total-than-WASM soundness class,
  deferred until explicit trap guards); popcnt/floats also declined (decline
  matrix 10/10).

### Added (performance — Track C)

- **Proof-carrying specialization that beats LLVM (#770).** A const-divisor
  `rem_u` identity elision: `x rem_u 1000` with the ingested fact `x ∈ [0,999]`
  compiles to **2 B** (`bx lr`) vs **clang -Os 24 B** — a measured **12×** on
  `gust_scale` (public cover target). Licensed by ordeal `UNSAT(P ∧
  (x bvurem 1000) ≠ x)` with an LRAT certificate (proof-carrying, not heuristic);
  absent/too-wide fact → loud decline. Flag-gated (`SYNTH_FACT_SPEC`); flag-off
  byte-identical.

### Added (assurance — Track C)

- **MC/DC source-to-object provenance (#396 / VCR-DEC-003, #774).** The
  `synth-provenance-v1` branch-transformation map (`--emit-provenance` JSON
  sidecar; ELF byte-identical with/without the flag) records how each source WASM
  branch/condition maps to object branches — `preserved`, `folded-predication`
  (cmp→select), `split-into-object-branches` (br_table), `eliminated-constant`.
  Closes the source-to-object gap that synth's branch folding/splitting opened for
  witness MC/DC (witness#130). Reconciliation gate verified non-vacuous (RED under
  an adversarial mislabel); uncovered object branches surfaced `resolved:false`,
  never hidden. Bounded v1 — common transformations covered; i64-expansion /
  trap-guard branches surfaced-unresolved as named follow-up.

### Known issues (still open)

- **#757 — accepted residual (second disproof).** The wide-static *copy* path
  carries a miscompile confirmed on gale's silicon, re-characterized on 0.43.1 as
  a multi-chunk memmove reading `data_base + small` instead of `data_base + 0x20`
  in the RawVec-grow + memmove shape. **Seven faithful reconstructions of that
  exact shape all compile byte-correct vs wasmtime** (#772) — the miscompile is
  not reproducible from the description; it needs the reporter's exact
  `loom.wasm`/`os-tl-cm3.o` (re-requested). #757 stays OPEN; this release lands the
  7 shapes as regression guards but does NOT fix it.
- **i64.trunc_f64 live trap-VC** — still not wireable (the selector loud-declines
  the op ⇒ no shipped lowering to validate); blocked on selector support, not VC
  work (carried from v0.44).
- **#761 — latent self-contained linmem/globals overlap** (impact unverified).

## [0.44.0] - 2026-07-15

**Five-lane hub: two more live trap classes, an extended verified-selector model,
multi-memory coverage + honest isolation decline, a size win, and de-circularized
DWARF.** Every lane oracle-gated; coordinator re-verified each soundness oracle
before merge. Builds on the v0.43.1 clean base.

### Added (verification)

- **i64 div/rem + i32.trunc_f64 wired into the LIVE trap validator (#756).** The
  VCR-VER-002 derived-ARM-trap-term validator goes from 5 → **7 live trap
  classes**. i64 div/rem carries its zero/overflow guards as pseudo-op fields
  (ARM32 has no 64-bit divide) — the trap term is reconstructed from those fields,
  so a guard elided without a discharged fact is rejected. i32.trunc_f64_s/u gets
  real `VCMP.F64` domain-guard semantics. Red-first gate proven non-vacuous
  (dropped guard → Sat/caught; preserved → Unsat/accepted) across all classes.
  **Residual:** `i64.trunc_f64_s/u` is NOT wired live — the selector loud-declines
  it (no i64 register pairs on 32-bit ARM ⇒ no shipped lowering to validate); its
  classifier stays unit-gated (documented in the roadmap).
- **Verified-selector model extended 40 → 41 ops (VCR-ISA-001, #667 lineage).**
  `i32.eqz` joins the generate-not-mirror Rocq model (new `rule_i32_eqz` in the
  shipped `sel_dsl::RULES`, regenerated `Gen` module, `rule_i32_eqz_correct` Qed
  stated directly about the generated model). **473 → 474 Qed / 5 Admitted.**
  Byte-invisible (bit-identical under `SYNTH_NO_SEL_DSL=1`); the drift-guard holds
  (flipping `MOVEQ→MOVNE` in the generated rule breaks the eqz Qed).

### Added (capability)

- **Multi-memory phase 2 — coverage hardening + honest isolation decline (#406).**
  A new multi-segment static-data differential exercises multi-chunk/multi-segment
  data across BOTH the self-contained and relocatable paths (varied offsets,
  page-straddling, overlap-later-wins, near-globals) — 26/26 green, anti-vacuity
  proven (neutering the reset copy goes RED). Per-memory MPU isolation is
  **loud-declined**, not silently no-op'd: an architectural interlock (MPU
  programming needs synth's own startup = self-contained path, but multi-memory
  compiles only on `--relocatable` = host owns startup) means no path both emits
  the startup and lowers >1 memory. `--safety-bounds mpu` on a multi-memory module
  now refuses loudly naming the interlock; single-memory `mpu` unchanged.

### Changed (size / optimization)

- **Redundant-store elimination in `forward_stack_reloads` (#390).** A full-word
  `str rd,[sp,#N]` whose slot the holder lattice PROVES already holds `rd` is a
  no-op and is deleted. **gust_poll 724 → 716 B.** Reuses the same conservative
  lattice that powers shipped reload-forwarding; `holders` left unchanged on
  deletion; #606 frozen-span guard preserved; OVERWRITE-ONLY / sub-word-hole
  invariants untouched. Only gust_poll's bytes change; all differentials green on
  the new bytes.

### Changed (test infrastructure)

- **DWARF verification de-circularized (#394).** The `.debug_line`/`.debug_info`
  emission (already shipped) was only checked with `gimli::read` — the same library
  `gimli::write` emitted the bytes with, so a self-consistent emitter bug could
  pass every oracle. Added an INDEPENDENT-parser gate (`llvm-dwarfdump --verify`
  must report "No errors" + decode the CU/subprogram DIEs + line rows); fails hard
  (never skips) when the tool is absent; CI installs `llvm`.

### Known issues (still open)

- **#757 — accepted residual for this release.** The wide-static *copy* path
  carries a miscompile confirmed on gale's silicon but NOT reproducible from the
  issue text (seven faithful reconstructions all byte-identical vs wasmtime; the
  symptom decodes to `base + 12` with the correct relocation base = wrong runtime
  offset, not wrong relocation). This release WIDENS static-data coverage (#406's
  26/26 differential found no miscompile) but does not close #757 — it stays open,
  blocked on the reporter's reduced module. Narrow, external-blocked, common shapes
  green: documented acceptance, not a fix.
- **#761 — latent self-contained linmem/globals top-of-SRAM overlap** (impact
  unverified), filed for investigation.

## [0.43.1] - 2026-07-15

**Soundness patch — the default `--cortex-m` path now ships its initialized data.**
One pre-existing soundness fix, plus differential-harness hardening. This is a
patch on v0.43.0, not a feature release.

### Fixed (soundness)

- **Default self-contained `--cortex-m` DROPPED active `(data)` segments (#758).**
  The self-contained ELF builder emitted `.linear_memory` as NoBits (BSS) and the
  generated `Reset_Handler` had no data-copy loop, so active `(data)` bytes never
  reached RAM — every load from an initialized region read **zero**, silently. This
  is a **pre-existing** bug (the self-contained builder never had a ROM→RAM copy),
  NOT a v0.43.0 regression. Fixed by packing the data segments into a dense blob
  appended to `.text` and emitting a byte-granular `ldrb`/`strb` crt0 copy loop in
  the startup (src patched to the ROM flash address post-layout; dst =
  `optimized_linmem_base()` so copy-dst == codegen-base by construction, tracking
  `--stack-layout=low`); u64 bounds loud-decline; empty-data modules stay
  byte-identical to the old NoBits path. Oracle `self_contained_data_758_differential.py`
  (RED on base, 5 divergences → GREEN 6/6), CI-wired. `--relocatable` and
  `--native-pointer-abi` paths byte-identical; frozen anchors 10/10.

### Changed (test infrastructure)

- **Wide-static-copy differential hardened against vacuous gates (#760).** Added a
  multi-chunk static-copy control fixture and a differential harness that resolves
  `R_ARM_THM_CALL` relocations and **hard-fails on any unhandled relocation type**
  (an oracle that silently skips the call relocation is a vacuous gate). Wired into
  the trap-semantics-oracle CI job.

### Known issues (still open)

- **#757 — wide-static *copy* path carries a confirmed-on-silicon miscompile that
  is NOT reproducible from the issue text.** gale captured wrong bytes on gust:os
  v0.4.0, but seven faithful reconstructions of the copy shape (including the
  value-live-across-a-call and big-literal-pool variants) all compile
  byte-identical to wasmtime — the reported symptom decodes to `base + 12` with the
  *correct* relocation base, i.e. a wrong runtime offset, not a wrong relocation.
  **#757 remains OPEN**, blocked on the reporter's reduced module. v0.43.1 does NOT
  fix it; the control fixtures above are regression guards in the meantime.
- **#761 — latent self-contained linmem/globals top-of-SRAM overlap** (impact
  unverified), filed for investigation.

## [0.43.0] - 2026-07-15

**Isolation + verification closure — and the biggest soundness yield of any hub
yet.** First multi-memory support, the last i32 division admit discharged (#73
closed after five weeks open), the trap-preservation VC goes LIVE (a dropped trap
now fails translation validation, not just a unit gate), the falcon float story
completes, proof-carrying bounds elision hits the theoretical floor — and the
derived trap gate + new execution coverage caught **six latent soundness bugs**,
each now oracle-pinned.

### Fixed (soundness)

- **Wide conditional branches over 254 bytes were silently halved (#740).** The
  Thumb-2 `B<cond>.W` (T3) encoder packed `halfword_offset >> 1` into the imm
  field, which IS the halfword offset — so every conditional branch spanning
  > 254 B landed at half its displacement (gust_poll's loop-head `br_if` landed
  mid-shape). Fixed to pack directly (LLVM-cross-checked bytes) + loud-decline
  out-of-range; the anti-vacuous xfail promoted to strict.
  **Affected versions:** 0.11.12 to 0.42.0. A second cause of misplaced branches
  remained up to 0.56.1 and is fixed in 0.56.2.
- **Software bounds guard wrapped at the address-space top (#752).** The end
  address was computed with a wrapping 32-bit `ADD`, so a multi-byte access near
  `0xFFFFFFFF` wrapped small and escaped the OOB trap. Replaced with a
  SUB-from-bound guard (borrow-check discharges the degenerate case; can't wrap)
  on both ARM paths + the RV32 twin. Surfaced by the new live trap-VC.
- **Three latent VFP bugs, caught before f64 shipped (#369):** f32.copysign
  clobbered a live R0 (#615 class); the f64 `VCVT` signed/unsigned bases were
  swapped; in-place trunc `VCVT` corrupted a param home. All pinned.
- **i64/wide static-region accesses were baked, not relocated (#746).** The
  #739 sub-word fix's wide-arm residual — i64 loads/stores above sp_init under
  `--shadow-stack-size` now relocate; gale's dissolving buffer nodes unblock.

### Added

- **Multi-memory phase 1 (#406, VCR-MEM-002).** N wasm memories lower to N
  distinct native base regions (`__synth_wasm_data_K`) on the relocatable path;
  per-memory size/grow and reservation sections. Model A (distinct,
  MPU/PMP-protectable), the #404 decision made real. Single-memory modules are
  byte-identical; every unsupported combination (self-contained, native-pointer,
  cross-memory copy, riscv/aarch64) is a typed loud-decline.
- **The trap-preservation VC is LIVE (#166).** `translation_validator` now
  DERIVES the ARM trap condition from a branch-taking guarded executor and
  routes partial ops through it MANDATORILY — a guard-stripped, inverted, or
  wrong-register lowering fails validation. Live for i32 div/rem, unreachable,
  i32 load/store, i32 trunc_f32, and call_indirect (i64 div/rem and trunc_f64
  held unit-gated, disclosed). The derived gate immediately caught the #752
  wraparound and ordeal#72 (their RemS builder over-traps).
- **The last i32 division admit is discharged — #73 closed at i32.** `div_s`
  INT_MIN/-1 is now Qed against `exec_program_br` (a genuine model fix: the old
  overflow guard tested the raw representative and the theorem was false as
  stated). **473 Qed / 5 Admitted, 0 division admits.**
- **The falcon float story completes (#369).** Call-boundary marshalling (float
  args into S/D pools, results out), f64 hard-float params, and the f64 op tail
  (VRINT rounding, VMINNM/VMAXNM, copysign, demote, i32↔f64 converts). Hard-float
  is the shipped path end-to-end; every remaining gap is a loud decline.

### Changed

- **Proof-carrying bounds-check elision (#494 × #390).** Under a loom-proven
  ValueRange premise on the index, the software bounds guard is proven dead and
  elided (ordeal-certified) — gust_poll's guarded path 184 → 104 B (−80 B, eight
  guards), bit-identical to the unguarded floor. Opt-in, flag-off byte-identical.

## [0.42.0] - 2026-07-15

**The trap-preservation + float-completion + parity hub: dropping a WASM trap
becomes a provable defect, the falcon float story completes (f32-across-call +
scalar f64), the Rocq selector model is generated — not mirrored, and the
"wasm is slower" claim gets a reproducible, falsifiable answer. Plus a silent
shadow-stack miscompile fixed with its vacuous oracle de-blinded.**

### Fixed

- **Static above sp_init no longer silently miscompiles under
  `--shadow-stack-size` (#739, soundness).** The sub-word i32 load/store arms
  never received the #359 native-pointer static classification, so a
  meld-fused static at an offset above sp_init was BAKED as an un-relocated
  MOVW/MOVT immediate — invisible to the #678 rebase AND to the post-link
  in-range oracle (which only walked relocations: a vacuous gate, the
  #712-class lesson). Sub-word arms now emit the `__synth_wasm_data + C`
  relocation like word accesses; the shrink additionally SCANS the encoded
  text for surviving baked static constants and refuses loudly; a no-reloc
  shrink now refuses instead of silently no-op'ing. i64 static-region accesses
  decline loudly (previously silently miscompiled). Execution differential
  CI-wired; #383/#678/#707 regressions green.
- **f64 comparisons would have returned stale-flag garbage (#369
  prerequisite).** `encode_thumb_f64_compare` had the exact #712 flag-clobber
  (`MOVS` after `VMRS`) — caught and fixed BEFORE f64 shipped, execution-
  validated non-vacuously.
- **Mixed-pool parameter backing stored the wrong register (#719
  prerequisite).** The #204 param-backing prologue used `index_to_reg(i)`,
  wrong under mixed int/float pools (`(f32,i32)` homes i32 in R0, not R1);
  the callee read garbage. Caught by a new execution row.

### Added

- **Trap-preservation is now a provable obligation (VCR-VER-002 Phases A+B,
  #166, ordeal#59).** `synth-verify` consumes ordeal 0.9.1's `trap` module:
  QF_BV trap conditions for div/rem (÷0 + INT_MIN/-1), memory OOB (symbolic
  `mem_bound`), `call_indirect` (bounds ∨ null-slot ∨ type, with the
  closed-world compile-time-discharge mode), `unreachable`, and all six
  float→int trunc variants (validated against the 31-row #709 boundary table
  through both `ordeal::eval` and the certified pipeline). The red-first gate
  proves every trap-DROPPING lowering is caught (`Sat` + counterexample) and
  every preserving one accepted (`Unsat`, LRAT re-checked) — the systematic
  end of the #633/#666/#665/#642/#709 whack-a-mole. Live-validator wiring for
  the remaining classes is the documented follow-on.
- **The falcon float story completes (#719, #369 phase 2).** f32 live across
  a call spills/rehomes (16-slot VFP call-spill area, the VFP #188); scalar
  f64 on cortex-m7dp: const, promote_f32, add/sub/mul/div, abs/neg/sqrt, all
  six compares, load/store, f64-across-call. Float-signature call boundaries
  and f64 params decline loudly (marshalling = named next increment). 187/187
  f32 + 126/126 f64 bit-exact vs wasmtime, CI-gated. m4f/m3 honest-reject.
- **The Rocq selector model is generated, not mirrored (VCR-ISA-001 #667
  increment 2).** `VcrSelRules.v` now DEFINES `rule_X := Gen.rule_X` — the
  shipped `sel_dsl::RULES` table emits the single model source, the 40
  correctness Qed are stated directly about it, and a selector change breaks
  the matching proof. The interim reflexivity gate was retired as vacuous
  (proof count 472, honestly recounted from 512).
- **Reproducible wasm-AOT vs native-C parity benchmark (#735).**
  `scripts/repro/parity_benchmark/` + `artifacts/parity-benchmark.md`:
  measured bytes on pinned toolchains with one falsification command per row.
  Headline: gust_mix clamp under a loom-proven premise = **14 B vs 26 B
  measured `arm-none-eabi-gcc -Os` (0.54× of native)** — AOT-wasm SMALLER
  than native because it carries a machine-checked value-range proof the C
  compiler doesn't have. Honest gaps shown (gust_poll 3.48×, flat_flight
  2.54×, falcon f32 1.64×); cycles marked OPEN (gale silicon).
- **One more certified elision class: redundant-mask (#494).**
  `SYNTH_FACT_SPEC` elides masks proven redundant by value-range premises —
  gust_kernel 34 → 20 B, ordeal-certified per elision, sound decline without
  the premise.

### Changed

- **gust_poll shrinks 740 → 724 B (#390, VCR-RA).** `forward_stack_reloads`
  upgraded to a conditional-branch-transparent holder-lattice walk — reloads
  across `br_if` ladders become moves or vanish. Corpus: 26 fixtures shrink,
  0 grow; full differential sweep on the new bytes BEFORE re-pinning (the
  refreeze ritual); `SYNTH_NO_STACK_FWD=1` opt-out pinned to old bytes.
  Filed pre-existing #740 (gust_poll br_if mid-shape) with an anti-vacuous
  xfail.

## [0.41.0] - 2026-07-11

**f32 op-completeness for falcon + a soundness-gate hardening.**

### Added

- **f32 op-completeness (#719, #369, GI-FPU-002).** After v0.40.0 landed f32
  load/reinterpret, falcon's float functions skipped on the next unsupported op.
  Now lowered: `f32.store` (`VMOV Rn,Sn` + the proven i32.store address path),
  `f32.abs`/`f32.neg`/`f32.copysign` (sign-bit ops, verified against ±0.0, ±inf,
  NaN-sign), `f32.local.set`/`tee` (VFP home write-back), and **mixed f32/int
  parameter lists** (AAPCS-VFP independent register pools — `(param i32 f32)` →
  i32 in R0, f32 in S0). 156/156 bit-exact vs wasmtime on cortex-m4f. This clears
  ~18 of falcon's remaining f32 skips. `f32` live across a call (S0–S15
  caller-saved spill/rehome) is declined LOUDLY — the honest-skip, a documented
  follow-on; f64 is phase 2.

### Changed

- **The f32 soundness oracles are now CI-gated (#712).** #712 reported all six
  f32 comparisons returning value-independent wrong results — the `MOVS`-after-
  `VMRS` flag clobber, already fixed in v0.40.0 (#716) but only *gated* on `flt`/
  `fgt`, leaving `eq`/`ne`/`le`/`ge` fixed-but-ungated (the vacuous-harness
  pattern that let the bug ship). Now: the compare oracle covers all six
  (84/84), and the f32 soundness differentials (compares + trunc-trap +
  load/reinterpret + the #719 op set) run in CI on every PR — the f32 path can no
  longer silently regress. Also made the differential NaN-aware: WASM leaves a
  NaN result's sign/payload non-deterministic (§4.3.3), so `f32.div(-0.0,0.0)` is
  compared as NaN==NaN, not bit-exact (which diverged by wasmtime version), while
  signed-zero and ±inf stay bit-exact.

## [0.40.0] - 2026-07-11

**A five-lane North-Star feature hub: the f32 hard-float path completes and
becomes sound, the verified selector now generates its own Rocq model, the
beat-LLVM lane collapses branchless clamps, the gust size gap is quantified and
pinned, and a self-contained `call_indirect` silent miscompile becomes an honest
decline.**

### Fixed

- **Self-contained `--cortex-m` `call_indirect` no longer silently miscompiles
  (#275, soundness).** On the self-contained path the dispatch read the
  function-pointer table from `[R11, idx*4]`, but R11 is the *linear-memory*
  base and nothing populates a funcref table there (only the `--relocatable`
  runtime does) — so it dispatched through linear-memory *data*. It now declines
  LOUDLY with a precise message pointing at `--relocatable`, per the AFD-008
  "unlowerable op must Err, never silently continue" contract. The relocatable
  path (where the runtime places the table) is byte-untouched — #642/#650/#664/
  #676 differentials all still pass. The dedicated func-table fix (a non-R11
  table base) is a silicon-gated follow-up.
- **f32 `i32.trunc_f32_s/u` now TRAP on NaN/±∞/out-of-range instead of silently
  saturating (#709, soundness).** The v0.39.0 hard-float path lowered trunc to a
  bare saturating `VCVT` (NaN→0, overflow→saturated) where WASM Core §4.3.3
  requires a trap. Now a domain guard (reusing the div-by-zero `Cmp;BNE;UDF`
  idiom) precedes the — now provably in-range — `VCVT`: signed valid iff
  `-2³¹ ≤ x < 2³¹`, unsigned iff `-1.0 < x < 2³²`; every compare against NaN is
  false, so NaN traps for free. 48/48 vs wasmtime incl. the full trap table.
- **f32 comparisons no longer silently return 0 (#709 prerequisite, soundness).**
  A flag-setting `MOVS Rd,#0` emitted *after* `VMRS` clobbered the transferred
  FPSCR flags, so every v0.39.0 f32 compare returned 0 on hardware — it shipped
  because the #619 harness skipped compare *execution* on a false premise
  (unicorn does model `VMRS`→APSR). Fixed by ordering the `#0` before the `VCMP`
  (byte sizes unchanged); the harness now execution-tests compares (60/60).

### Added

- **f32.load + i32.reinterpret_f32 / f32.reinterpret_i32 lowering (#708, #369).**
  `f32.load` lowers via the proven i32.load address path into a core reg then a
  bit-exact `VMOV Sd,Rd`; the reinterprets are pure `VMOV` bit-casts. This
  unblocks the falcon float path — its float functions START with an f32 load or
  reinterpret, so all 24 were declining; 20 now compile (f64 = phase 2).
  FPU-gated, honest-reject on M0/M3; f32.store declined loudly (not needed).
- **The verified selector now generates its own Rocq model (#667, VCR-ISA-001).**
  The shipped DSL rule table emits `VcrSelRulesGenerated.v` + a per-rule
  `reflexivity` Qed proving `Gen.rule_X = rule_X`, wired into `//coq:verify_proofs`
  — Coq's kernel is now the model↔selector divergence gate, directly closing the
  #682 vacuous-proof class. +40 generated-vs-model gate lemmas (proof count
  472→512, framed as gate lemmas, not new correctness proofs).
- **gust hot-path size-gap attribution + tracked size oracle (#390, VCR-PERF-001).**
  A harness attributes synth's `.text` size into causal buckets (spill/reload,
  addressing-mode, const, prologue, guard) and a CI test pins it. Measured:
  gust_poll 740 B vs LLVM's 208 B = 3.56×, overhead led by spill/reload (~31%).

### Changed

- **fact-spec collapses branchless `select` clamps (#494 ph3, VCR-PERF-002).**
  The proof-carrying specialization pass now handles the branchless `select`
  form a real optimizing front-end (and LLVM) lowers `clamp()` to — under a
  ValueRange premise it discharges an ordeal QF_BV obligation per select and
  deletes the dead arm+condition+mux. gust_mix 50 B → 14 B (−72%) on a shape
  LLVM structurally can't beat. Opt-in (verify feature + SYNTH_FACT_SPEC),
  frozen-safe; the 0.45× *cycle* floor remains gale's silicon measurement.

## [0.39.1] - 2026-07-11

**A single-fix release that unblocks the gust:os multi-provider OS node — the
last synth gate before gust:os v0.4.0. Also sweeps the npm wrapper version
(stale at 0.38.0 from the #703 post-hub merge) up to the release tag.**

### Fixed

- **`--shadow-stack-size` co-rebases N aliased `__stack_pointer` globals
  (#707, VCR-MEM-001).** After #701 cleared the buffer-carrying blocker, a
  multi-provider `meld fuse --memory shared` node (gust:os `app` +
  `time-provider` + `log-provider`) compiled but the shadow-stack shrink then
  refused: the fused module carries one `__stack_pointer` global per component,
  all with `init == sp_init`, and the re-base insisted on a *unique* match.
  These globals alias the one shared reservation, so #707 re-bases the whole
  **mutable**-global `init == sp_init` equivalence class to the shrunk budget
  (an immutable constant that merely coincides with sp_init is never touched —
  same predicate `identify_stack_pointer_global` selects on). A single-SP module
  has exactly one match ⇒ byte-identical (the #383/#678 paths are unchanged);
  only "no mutable global carries sp_init" stays an honest refuse. Gated by
  `multi_sp_rebase_707.rs` (compile red→green, three mutable slots re-based while
  the immutable constant stays put, no-flag frozen) + the execution differential
  `multi_sp_707_differential.py`. Unblocks the gust:os v0.4.0 OS node (the last
  synth gate before that cut).

## [0.39.0] - 2026-07-10

**A seven-lane feature hub — scalar f32 hard-float becomes reachable on
Cortex-M4F, the verified selector DSL ships as the DEFAULT selection path,
two more #73 division admits fall, wit-bindgen buffers unblock, an npm
distribution lands, and the flaky Z3 release-blocker is killed. Gated by the
claim-check gate (17/17) plus an independent cold-agent review.**

### Added

- **f32 hard-float reachable on thumb-2 (#619/#369, GI-FPU-002 phase 1).**
  The existing VFP encoder was unreachable — the direct selector had no float
  arms and `select_default`'s VFP allocator was a blind round-robin over
  garbage. Now a real VFP value stack (`StackVal::Float` + an S0–S15
  allocator), AAPCS-VFP param homing, `.ARM.attributes` FP tags, and CPACR
  enable in startup — FPU-gated (cortex-m4f/m7/m7dp), honest-reject on M0/M3.
  Covered: f32 add/sub/mul/div, the six compares, i32.trunc_f32_s/u,
  f32.convert_i32_s/u, f32 const/param. **48/48 bit-exact vs wasmtime**;
  surfaced and fixed two latent VCVT/CPACR-mask bugs. f64 held for phase 2.
- **npm CLI wrapper (#426):** dependency-free `@pulseengine/synth` — postinstall
  fetches the release tarball for the host triple and verifies it against the
  cosign-signed SHA256SUMS before extract; publish workflow chains after the
  release. Closes the last release-standard gap.

### Changed

- **`SYNTH_SEL_DSL` default-ON (#242) — the verified selector DSL is now the
  SHIPPED selection path for its 40 Rocq-proved ops** (i32/i64 arithmetic,
  bitwise, shifts, comparisons, clz/ctz/popcnt). Byte-invisible by
  construction: frozen anchors 10/10 unchanged, 88/88 fixtures bit-identical
  default-vs-`SYNTH_NO_SEL_DSL`. A North-Star milestone — the DSL stops being
  a shadow path and becomes what synth emits.
- **Z3 differential CI job links system libz3 (#553):** kills the flaky
  `build.rs` prebuilt download (HTTP 403/502) that blocked releases twice.
  Job now runs in ~1m41s vs ~16 min; the default build stays z3-free (ordeal).

### Fixed

- **Two more #73 i32 division admits discharged (#242):** i32.rem_s and
  i32.rem_u proven against the fuel-bounded `exec_program_br` executor (the
  #697 vehicle); i32.div_s held honestly (needs the INT_MIN/-1 overflow
  restatement). Proofs now **472 Qed / 6 Admitted** (was 470/8).
- **--native-pointer-abi statics down-shift (#678, VCR-MEM-001 layer-2):**
  zero-init BSS statics (wit-bindgen realloc/scratch) now rebase into the
  shrunk reservation instead of a blanket refusal; three sound-decline
  sub-cases kept precise. Unblocks wit-bindgen buffer nodes.
- **Estimator gap allowlist verified empty (#498):** the remaining gaps were
  closed by #555/#641; added the acceptance-criterion regression test (a
  br_if displacement across a popcnt body, with proven teeth).

### Verification

**Falsification (kill-criterion):** wrong if any shipped .text diverges from
wasmtime on exercised inputs, if a frozen anchor drifts without a refreeze,
if `claim_check.py` derives counts differing from the docs, or if the f32
differential diverges on the covered FPU targets. All CI-gated.

## [0.38.0] - 2026-07-10

**The largest release: a ten-lane feature hub — five miscompile classes
closed (several with class-audit spillover), falcon's call_indirect story
finished end-to-end, a stack-overflow-safety layout, the flat-executor
verification upgrade discharging a real proof admit, and a
claim-verification gate that makes doc honesty a build property. Gated by
the new claim-check gate PLUS an independent cold-agent claim review.**

### Added

- **Claim-verification gate (#688):** README/CLAUDE/STATUS proof-count,
  admit-breakdown, coverage, and roadmap-status claims are marked → bound to
  re-derivable evidence → CI-gated (`scripts/claim_check.py` + `claims.yaml`).
  Drift fails the build. Stood up per the pulseengine-claude
  claim-verification skill; it immediately caught six stale proof counts.
- **Heterogeneous funcref tables (#676):** runtime type-id sidecar +
  per-slot class check — the terminal layer of falcon's dispatch
  (#642→#650→#664→#676 complete). Homogeneous tables byte-identical.
- **`--stack-layout=low` (#687, VCR-MEM-003):** stack at the SRAM bottom so
  overflow BusFaults instead of silently corrupting linmem/globals — proven
  by an oracle (stack-high clobbered 4/8 canaries pre-fault; stack-low
  faults with 8/8 intact). No MPU needed. Flag-off byte-identical.
- **Flat-executor verification upgrade (#697, #242):** SBCS, conditional
  flags-writers, and a fuel-bounded branch-taking `exec_program_br` — closing
  the executor gap VCR-SEL-001 named. All ten binary i64 comparisons proven
  at expansion tier (no axiom); the first #73 division trap-guard admit
  DISCHARGED. Proofs now 470 Qed / 8 Admitted; SailArmBridge → 92 Qed.

### Fixed

- **Loop bound in a live param register clobbered by the induction
  increment (#663):** param liveness now extends across loop back-edges;
  loops ran once, now run fully.
- **T3 ADD.W raw-immediate packing → wrong address + software-bounds bypass
  (#681):** ADDW (T4) for offsets 0x100..0xFFF; class audit gated three more
  raw-packing sites (a store had escaped 2 GiB past base).
- **memory.copy/fill clobbered reused local operands + mask was a silent
  no-op while the safety manifest attested it (#677/#679):** operands copied
  to scratch; mask discipline applied so attestation is backed by emission.
  (Surfaced a second instance of the #663 liveness class in the allocator's
  coloring — fixed.)
  **Affected versions:** 0.11.36 to 0.37.1. A function can lose its first
  argument and then write to a wrong address.
- **v128 SIMD ops silently dropped to no-ops on non-SIMD targets (#680):**
  category-level loud-skip (macro-generated from wasmparser's SIMD markers);
  the ops were decoded but their selector arms sat behind a test-only flag.
- **ELF tooling (#637/#656):** `.ARM.attributes` emitted + `synth disasm`
  auto-detects Thumb; internal `func_N` symbols are STB_LOCAL (co-linkable).

### Changed

- **Shift-mask elision (#686, flag-off `SYNTH_SHIFT_MASK_ELIDE`):** elides the
  #682 mod-32 mask when the amount is provably < 32 (gust_mix −10 B, the 12%
  proxy); also recovers the const-shift imm-fold #682 had blocked. Default-on
  flip deferred (moves anchors — its own refreeze PR).

## [0.37.1] - 2026-07-10

**i32 register shifts finally obey WASM's mod-32 semantics (#682) — a latent
hand-written bug the DSL had faithfully mirrored, whose Rocq proof was
vacuous against real hardware: exactly the model-divergence class the
Sail/ASL bridge documented as gaps 6–7 and judged unreachable.**

### Fixed

- **i32.shl/shr_s/shr_u with amounts >= 32 silently compiled to 0/sign on
  both direct selectors (#682, PR #683).** ARMv7-M register shifts consume
  Rm[7:0]; WASM requires amount mod 32. Both direct selectors now emit
  `AND R12, rm, #31` before the shift (the optimized bridge's own pattern —
  that path was never affected); the DSL rules gain the mask + an rs != rn
  scratch side condition with re-proved theorems; Compilation.v aligned.
  ROR is exempt (cyclic) and pinned. Red→green: 8 mismatches on v0.37.0's
  relocatable path → 0 across gale's repro table + variable amounts;
  CI-gated as a new oracle. Deliberate byte change (+4 B per
  register-controlled shift; constant amounts imm-fold — unaffected):
  refreeze ritual honored, 23 differentials green before 13 re-pins, RV32
  untouched. The gate gains a documented SYNTH_REFREEZE_PRINT repin aid.
  The honest model-semantics fix (Rm[7:0] in ArmSemantics) rides the
  flat-executor follow-up.
- **rust-1.97 clippy drift (PR #684):** three unneeded-wildcard patterns +
  a question-mark/counter-loop pair on pre-existing code — unreds CI after
  the toolchain bump.

## [0.37.0] - 2026-07-09

**The certifying validator reaches the shipped bytes: expansion-level
certification for 20 i64 pseudo-ops — the validator checks the encoder's own
emitted instruction sequences, so encoder↔validator drift is unrepresentable
(#667 move 2).**

### Added

- **Expansion-level certifying validation (PR #674, #667/#242).** New
  `synth-verify/src/expansion_validator.rs`: a Thumb-2 subset decoder (loud
  Err on unmodeled encodings), a guarded symbolic executor (forward-branch
  path conditions, IT predication, NZCV, concrete-offset scratch stack), and
  per-op `UNSAT(wasm ≠ sequence)` via the ordeal BvSolver with LRAT
  certificates — wired into `synth verify`. Certified on the shipped
  encoder: I64Mul, the ten I64SetCond + SetCondZ/Eqz, Clz/Ctz/Popcnt,
  the three shifts, both rotates (through their #610 fixed-ABI wrappers).
  Red-on-bug-shape proven: the literal #632 popcnt-clobber shape is
  rejected with a counterexample. Held out loudly: div/rem 64-round loops
  (backward branches are a decode error — no green-washing); loop support
  is the named next increment.

## [0.36.0] - 2026-07-08

**`unreachable` finally traps (it was decode-dropped as an "intentional no-op"
on every backend — WASM §4.4.5); RV32 rem_s stops over-trapping; sparse
funcref tables dispatch with null-slot traps (falcon complete); the verified
selector DSL reaches 40 rules and the Sail/ASL bridge reaches 81 Qed —
catching two latent bugs in our own hand-written model.**

### Changed

- **Post-exhaustion code quality (PR #672, #242 — the VCR-VER-001-named
  capability):** spill-cleanup now reaches allocation-time Belady slots
  (exit-dead scratch renaming, const rematerialization, bounded cleanup
  fixpoint, const-divisor guard elision under spill) — all scoped to
  `SYNTH_SPILL_ON_EXHAUST` firings; flag-off bit-identical. Cycle-proxy vs
  PR #659: spill_rung +32.4% → +8.8%, exhaust +30.4% → +17.4%,
  high_pressure_i32 and signed_div_const now BEAT the decline path (−24%,
  −33%). Residual named: the bridge's fixed 5-register destination pool —
  i.e. the Track-A allocator replacement itself. Flip stays held (#580).

### Fixed

- **WASM `unreachable` compiled to a no-op on thumb-2 AND rv32 (#665, PR
  #668).** One decode drop: `Unreachable` was whitelisted as intentionally
  ignorable next to `Nop`, so every backend's existing trap arm was dead
  code. Now decoded; UDF/ebreak/brk fire per backend; optimized path
  loud-declines to direct. Differential: 5 red → green with non-vacuity.
- **RV32 i32.rem_s(INT_MIN,-1) spuriously trapped (#666, PR #668)** — rem_s
  had inherited div_s's overflow guard; M-ext REM already returns 0 per
  spec. The ARM #633 twin-pins now exist on RV32 (rem_s carries only the
  zero guard).

### Added

- **Null-funcref-slot call_indirect (#664, PR #669):** sparse tables no
  longer decline — initialized slots type-verified closed-world, null slots
  trap at runtime (check emitted only when the table has nulls; fully-
  initialized tables whole-ELF byte-identical, 24/24). Contract: null slots
  link as zero words (BSS satisfies). falcon's dispatch story is complete.
- **VCR-SEL-001 increment 4 (PR #670, #242/#667):** 40 rules / 40 Qed —
  clz, ctz (scratch=dest, no side condition), popcnt (pseudo-op tier), and
  the ten binary i64 comparisons (the #615 cond-mapping class, register-
  polymorphic). New DSL-coverage metric in coq/STATUS.md: 26% DSL-served /
  62% model-only / 12% unverified — the #73 divergence now retires by
  measurable subtraction. Named executor gap (SBCS flags-chain) converges
  with the ISA spike's PC-executor gap.
- **VCR-ISA-001 round 2 (PR #671, #242):** SailArmBridge.v 23 → **81 Qed**
  (28 whole-instruction bridges: AddWithCarry family incl. live-carry
  ADC/SBC, flag-free ALU, all four shifts in both forms, MOV/MOVW/MOVT).
  **Found two latent hand-model divergences from ARM's ASL** (LSR/ASR #32,
  register shift amounts ≥ 32 — unreachable via WASM masking, documented).
  Amortization beat the spike estimate: six-plus classes in ~half a day.
  VCR-ISA-001 → approved.

## [0.35.0] - 2026-07-08

**The North-Star acceleration wave: the verified selector DSL enters the i64
pair family (27 rules / 27 Qed — ~40% of integer-compute ops DSL-served),
Track B unblocks with Sail/ASL bridge lemmas proving our flag semantics
equal to ARM's own spec, and the VCR-VER-001 falsification gate is
demonstrated — a formerly load-bearing greedy fix is reversed.**

### Added

- **VCR-SEL-001 increment 3 (#661, epic #242):** rules for i64
  add/sub/and/or/xor + eqz — pair-result T1 theorems (both words proven),
  with the #632 clobber class encoded as explicit pair-aliasing hypotheses
  in the theorems AND runtime Err in the generated lowerings. 27/27 Qed,
  no model extension needed; anchors green even with SYNTH_SEL_DSL=1
  (migration byte-invisible). Held out honestly: mul/div/shifts/rotates
  and binary i64 comparisons (increment 4).
- **VCR-ISA-001 spike (#660):** GO on transcribe-and-bridge —
  coq/Synth/ARM/SailArmBridge.v (23 Qed) proves our ADD/ADDS/CMP semantics
  AND all four NZCV flag computations equal to hand-transcribed sail-arm
  (ASL-derived) definitions with file:line provenance. Importing the
  generated 42 MB Coq model is NO-GO (stdpp-unstable pins, historic ~40 GB
  RAM); measured cost ~0.5–1 day per remaining op class. Full report in
  docs/design/vcr-isa-001-spike.md.
- **VCR-VER-001 demonstrated (#659):** the #209 reciprocal-mult cost-gate
  reversal (deleted in PR #322 once spill-retry subsumed it) is now
  recorded as the gate's passing instance; the #496 decline-on-exhaustion
  reversal is correctness-complete behind its flag but cycle-regressive on
  i32 shapes — the named missing capability (post-exhaustion code quality:
  allocation-time spill slots unreached by frame-slot-DCE/stack-fwd) is the
  next allocator lever. Evidence: scripts/repro/vcr_ver_001_gate.md.

### Fixed

- **RV32 bounds/mask soundness (#655, PR #658):** offset folded before the
  mask (the #651 twin), final-byte clamp, and — audit finding — i64
  loads/stores had NO guard at all in either bounds mode; both now guard
  the full 8-byte access. Differential: 10 red → all green.

## [0.34.0] - 2026-07-08

**Multi-table call_indirect ships (falcon's fused-component blocker); float
and i64 global initializers actually reach the image; the mask bounds mode
becomes sound. Six gale filings closed same-day across two waves.**

### Added

- **Multi-table call_indirect (#650, PR #653).** Tables form one contiguous
  region at R11 (table N at a compile-time constant offset — sound because
  tables are provably fixed-size per #646); the dispatch folds the offset
  via R12; the #642 bounds guard checks the dispatched table's own size and
  the closed-world type verification runs per (table, expected-type).
  Single-table modules are byte-identical BY CONSTRUCTION (offset-0 emits
  the literal pre-#650 sequence — verified by whole-ELF cmp across three
  targets). New CI oracle: two-table aliasing canary + per-table OOB traps,
  26/26 (both ISAs).

### Fixed

- **Global initializers never reached the self-contained image (#649,
  PR #652; float side GI-FPU-001, PR #648).** The decoder only captured
  i32.const inits, and the default Cortex-M image never materialized the
  globals table at all — R9 was uninitialized and reads returned
  vector-table garbage. Now the startup stub sets R9 and stores every init
  word (width-aware #645 layout, i64 = two words); float-typed globals
  loud-skip (GI-FPU-001). New oracle executes the image's real reset path
  in unicorn: 4 divergences → 0. Sibling filed: #655 (RV32 mask-order twin).
- **--safety-bounds mask applied the mask before the static offset (#651,
  PR #654)** — the offset escaped the bound; AND the old mask used the
  memory SIZE (not size-1), remapping in-bounds accesses to 0. All 8 mask
  sites now share one helper: min((operand + offset) & (size-1),
  size - access_size), with the u33-soundness argument documented and
  large offsets materialized (no decline). Mini-interpreter oracle: 8/8
  FAIL → 8/8 ok. Non-power-of-two memories decline loudly under mask.

## [0.33.1] - 2026-07-08

**Two more gale-filed silent miscompiles fixed same-day: call_indirect gets
its WASM-mandated bounds + type guards (#642 — the CFI hole), and i64
globals stop truncating to 32 bits (#643).**

### Fixed

- **call_indirect emitted no bounds-check and no type-check (#642, PR #646,
  both ISAs).** An OOB or wrong-typed index performed an uncontrolled
  indirect branch (the differential's decoy function actually got called on
  ≤v0.33.0). Now: runtime bounds guard (`CMP idx, #table_size; BLO; UDF` —
  the immediate is sound because table.grow/set loud-skip, so the table is
  provably fixed-size) + compile-time closed-world type verification per
  expected type (structural signature equality over every table slot;
  null/heterogeneous/passive/computed → loud decline — the unchecked branch
  is unrepresentable). New CI oracle job; 6/6 OOB decoy-calls → 12/12
  correct-or-trap.
- **i64 global.set/get truncated to 32 bits (#643, PR #645).** Width-naive
  `idx*4` slot layout dropped the high word. Now type-aware slot layout
  (offset = sum of earlier widths — i32-only modules bit-identical by
  construction), pair lowering on the direct path, honest decline routing
  on the optimized path, loud refusal under --native-pointer-abi, and an
  i32-after-i64 layout-shift canary in the differential (7 divergences → 0).
  RV32 was already sound (globals loud-skip).

## [0.33.0] - 2026-07-08

**The correctness wave: four MORE live optimized-path miscompiles closed
(#500 class), safety-bounds actually enforced on both paths (#377 — the
direct path's existing check was a fallthrough no-op), zero-init locals
(#457), the estimator gap allowlist reaches zero (#498), the verified
selector DSL grows to 21 Rocq-proven rules, and certified divisor-nonzero
guard elision lands.**

### Fixed

- **Four optimized-path miscompiles (#500 class, PR #641):** real if/else
  (both arms executed), real if without else (then ran unconditionally),
  function-level br (post-block code ran), non-tail return (dropped). Each
  now honestly declines to the direct selector, whose function-level br /
  br_if / Return arms were fixed to emit full return epilogues. 14-case CF
  differential red (4 FAIL on v0.32.1) → 14/14. Defense: ir_to_arm declines
  loudly on any unresolvable branch target (the literal #483 silent-skip).
- **--safety-bounds software was a silent no-op on the optimized path AND a
  fallthrough no-op on the direct path (#377, PR #640):** the direct path's
  `Bhs Trap_Handler` resolved to offset-0 in self-contained images — the
  compare ran, the trap never fired. Both paths now emit inline
  `CMP/BLO+UDF` guards; 13/13 OOB vectors trap (was 6/13 on both paths).
  `mask` loud-declines to direct; `mpu` proven path-independent by pinned
  test. Base-CSE disabled under software mode (folded addressing would
  bypass the guard).
- **Read-before-write non-param locals read caller garbage (#457, PR #638,
  all three backends):** count_params inferred params from access patterns,
  homing wasm-zero-initialized locals in param registers. Fixed with the
  declared param count from the type section (min(inferred, declared)),
  prologue zero-init on ARM-direct + RV32, optimized-path decline routing,
  and a loud skip on aarch64.
- **Estimator gap allowlist 2 → 0 (#498, PR #641):** far branch
  displacements (bridge now declines what outgrows the short form — a
  latent layout-shift miscompile) and negative/wide Mov immediates (the
  encoder emitted wrong-value `MOVS #(imm&0xFF)` for negative imm — fixed
  with unsigned imm8/imm16/MOVW+MOVT). KNOWN_GAP machinery deleted.

### Added

- **VCR-SEL-001 increment 2 (#639, epic #242):** +14 rules → **21 total /
  21 Qed / 0 Admitted** in the verified selector DSL — the ten i32
  comparisons, register shifts (shl/shr_s/shr_u), and rotr. Coverage check
  unweakened; OFF ≡ baseline byte-identical even with delegation on.
- **Divisor-nonzero fact elision (#636, #494 phase 2b, VCR-PERF-002):**
  kind-3 wsc.facts premises elide div/rem zero-trap guards under a per-site
  ordeal UNSAT certificate; the #634 INT64_MIN/-1 overflow guard falls only
  to its own separate obligation (pinned at four levels). Marked functions
  route to the direct selector; fixture .text 446→406 B.

## [0.32.1] - 2026-07-08

**Two gale-filed silent i64 miscompiles fixed same-day (#632/#633), plus two
latent bugs the class audit surfaced in the same encoder arm.**

### Fixed

- **i64.popcnt result clobbered by the expansion's own scratch restore
  (#632, BOTH ISAs).** The expansion computed the total into an
  allocator-assigned register that could sit in its own `POP {R3,R4,R5}`
  restore set — silent garbage whenever pressure landed rd there. Fix is
  structural: the total crosses the restore in R12 (encoder scratch, never
  allocatable, never restored) and lands in rd after the pop — no collision
  possible by construction. Class audit: every push/pop-scratch expansion on
  both ISAs swept; I64Popcnt was the only affected op (Thumb-2 AND A32 fixed).
  Also found in the same arm: an entry-marshal clobber for pairs at (R3,R4)
  and 3-bit ADDS-T1/MOVS-T1 fields silently corrupting R8 — both fixed with
  total MOV/MOV.W forms. Differential: 6/11 mismatch → 11/11.
- **i64.div_s(INT64_MIN, -1) returned INT64_MIN instead of trapping (#633).**
  The i64 signed-div path had only the zero-divisor guard (the i32 path has
  both). New overflow guard on the fixed-ABI wrapper (both ISAs): divisor
  == -1 && dividend == INT64_MIN → UDF. The rem_s twin is pinned:
  `i64.rem_s(INT64_MIN,-1)` still returns 0 without trapping (unit tests
  assert exactly one UDF in I64RemS). Differential: 2 mismatch → 16/16.

Frozen anchors untouched (no fixture exercises these shapes); estimator
re-aligned (I64Popcnt 172→180 B, I64DivS 172→194 B).

## [0.32.0] - 2026-07-08

**Proof-carrying specialization fires for the first time (#494 phase 2,
VCR-PERF-002): a loom-proven value range makes clamp branches provably dead,
and synth deletes them — every elision admitted only on an ordeal
LRAT-certificate UNSAT, discharged before emission.**

### Added

- **`SYNTH_FACT_SPEC` value-range clamp elision (#629, default OFF).**
  Backend-agnostic WasmOp-stream pass: symbolic QF_BV walk attaches wsc.facts
  value-range premises, and every no-else `if…end` whose condition is UNSAT
  under the premises (BvSolver/ordeal, certificate-checked) is deleted along
  with its proven-pure condition slice. Sat (with counterexample model),
  Unknown, budget-exceeded, impure slice, or untracked op → loud decline to
  the general lowering; declined regions havoc their locals. Evidence:
  gust_mix under the proven bound `ch ∈ [524,1524]` collapses **84 B/28 insns
  → 14 B/6 insns**; 1001/1001 in-bounds differential (specialized ≡ wasmtime ≡
  unspecialized); wrong-bound red demonstrated (forced admit → 3000/4001
  mismatches; unforced → Sat counterexample + byte-identical decline). New
  CI job `fact-spec-oracle` gates the differential. Facts-absent and flag-off
  compiles are byte-identical by construction; frozen anchors 10/10.
  Phase 3 = gale silicon re-measure vs the 0.45× floor (#494 kill-criterion).

## [0.31.0] - 2026-07-08

**The first Rocq-verified selector rules land (VCR-SEL-001 increment 1); the
proof-carrying-specialization pipeline opens (wsc.facts ingestion); RV32 local
promotion ships default-on with a measured never-grow model (the #601 hold
lifts); and the default build drops its last C++ dependency.**

### Added

- **VCR-SEL-001 increment 1 (#623, epic #242):** a verified selector rule DSL —
  declarative rule table for i32 add/sub/mul/and/or/xor + rotl (explicit
  scratch non-aliasing side condition), generated Rust lowerings committed to
  the tree, one universally-quantified T1 theorem per rule
  (`coq/Synth/Synth/VcrSelRules.v`) with a coverage check that fails the
  `//coq` build if any rule lacks its Qed. `select_default` arms delegate
  behind `SYNTH_SEL_DSL` (default OFF — OFF ≡ baseline byte-identical).
- **wsc.facts ingestion, #494 phase 1 (#624, VCR-PERF-002):** schema-v1 parser
  for loom's forthcoming facts section (keyed by function index + value id,
  fail-safe: unknown kinds and malformed/missing sections ignored) threaded
  into `CompileConfig`. Zero codegen change — compilation is byte-identical
  with or without the section; the consumer is phase 2.

### Changed (byte-changing on RV32, deliberate)

- **`SYNTH_RV_LOCAL_PROMO` default-ON (#626/#627; closes the #601 hold).**
  The heuristic profitability model is replaced by measurement: candidate
  locals are lowered in every subset and a promoted lowering is kept only when
  its emitted byte size does not exceed the unpromoted baseline — per-return
  epilogue restores (the #601 blocker) are priced by construction.
  `emitted_byte_size` is mirror-pinned to `assemble_function` sizing.
  Red→green: the old model grew `control_step_decide` 484→488 B; the corpus
  gate now shows 10 shrink / 0 grow (flight_algo −32 B, accum −68 B). All 11
  RV32 execution differentials pass on the new default bytes; both pinned RV32
  goldens are promo-neutral by hash; `=0` opt-out escape hatch CI-gated.
- **static-link-z3 out of the default build/CI path (#621, #553 steps 3/4):**
  `cargo test --workspace` now builds with no C++ toolchain (ordeal is the
  engine, 139/139); Z3 remains as the feature-gated differential oracle
  (`z3-solver` + `SYNTH_SOLVER_DIFF=1`), same CI job, now a true differential.

### Documentation

- README North-Star + CLAUDE.md refreshed to post-v0.30 reality (#625): the
  315-cycle flat_flight table is historical motivation; shipped levers,
  in-flight rivets, and proof counts (298 Qed) now stated with provenance.

## [0.30.2] - 2026-07-07

**Every A32 (cortex-r5) i64 op computed real results — the entire family was
silently encoding to NOP (#615). The silent-NOP class (#594 → #610 → #615)
ends here: a 221-variant no-wildcard tripwire guarantees no arm can regrow.**

### Fixed

- **A32 i64 mul/shifts/rotates/all-10-comparisons/eqz/clz/ctz/popcnt/div/rem/
  const/load/store/extends — plus i32 `SetCond`/`SelectMove`/`Popcnt` — encoded
  as the literal NOP word on `--target cortex-r5` (#615).** Verification-era
  "NOP for now" arms became user-reachable when cortex-r5 landed; operations
  vanished and functions returned register garbage with no diagnostic. All now
  expand via `encode_arm_expanded` mirroring each Thumb-2 twin's register
  contract (A32 conditional execution replaces IT blocks; div/rem get A32
  fixed-ABI wrappers with the zero-divisor `UDF` trap). Ops no A32 target can
  legally reach (verification-only pseudo-ops, Thumb-only MVE) are typed `Err`
  — loud, never NOP. Evidence: 24/24 clang bit-exact encoding cross-checks,
  branch-offset audit, 352-case ARM-mode unicorn-vs-wasmtime differential
  (pre-fix: 254 mismatches; post-fix: 0), frozen anchors 9/9 byte-identical
  (Thumb path untouched).

### Added

- **Structural tripwire `a32_no_silent_nop_615.rs`:** exhaustive no-wildcard
  match over all 221 `ArmOp` variants — a new variant fails compilation until
  classified; the A32 encoding may never be the bare NOP word outside the
  documented genuine-no-op allowlist.

### Changed

- deps: rivet 0.24.0, ordeal 0.4.2, scry-sai-core 3.0.0 (dependabot).

## [0.30.1] - 2026-07-03

**i64 rotl/rotr/div_u/rem_u (+div_s/rem_s) computed real results — were
silently returning 0 (#610/#613).**

### Fixed

- **Six i64 ops silently returned 0 on the ARM path (#610).** The rot cores
  used hardcoded scratch colliding with selector registers and POP-restored
  over the result; the div/rem expansions ignored their register fields
  entirely (fixed R0:R1 while the selector read R4:R5). All six rewritten
  behind a fixed-ABI wrapper (stack-marshaled operands, permutation-safe,
  R12-scratch); i64 div-by-zero now traps like i32 (BNE+0; UDF). 55/55
  differential vs wasmtime (was 40/55 wrong); estimator re-aligned; frozen
  anchors bit-identical.

## [0.30.0] - 2026-07-03

**Three more levers ship default-on (RV32 shift-fold, dead-frame-elim,
uxth-fold — all evidence-gated, exactly additive); the below-native lever and
the verified-selector DSL get their designs.**

### Changed (byte-changing, deliberate — affected anchors refrozen)

- **`SYNTH_RV_SHIFT_FOLD` default-ON (#611).** Was opt-in all along (the
  "v0.11.x default-on" belief conflated it with ARM's flag — gale's #242 datum
  was right): control_step −8 B (gale's exact esp32c3 number), corpus 0 grow /
  20 shrink.
- **`SYNTH_DEAD_FRAME_ELIM` default-ON (#611):** 0 grow / 58 shrink across both
  ARM paths.
- **`SYNTH_UXTH_FOLD` default-ON (#611):** 0 grow / 13 shrink; the combined ARM
  sweep is exactly additive (71 = 58 + 13). Per-flag `=0` escape hatches
  CI-gated to the prior bytes; 55/56 differentials on the new defaults before
  pinning.

### Added

- **North-Star designs traced (#609):** `VCR-PERF-002` — proof-carrying
  specialization (#494): loom's `wsc.facts` invariants become premises for
  per-elision obligations discharged certificate-checked by the ordeal-backed
  validator; phased toward gale's 0.45×→0.7× floor. `VCR-SEL-001` first
  increment scoped: the 6-op auto-discharge i32 ALU class + `rotl`, delegation
  behind `SYNTH_SEL_DSL`, mirror-pinned byte-equality migration.

## [0.29.0] - 2026-07-03

**const-CSE ships default-on (hazard retired, branch-geometry sound); i64
direct-path completeness (#503 closed); five passes hardened against the
resolved-offset branch class (#606).**

### Changed (byte-changing, deliberate — affected anchors refrozen)

- **`SYNTH_CONST_CSE` default-ON (#604/#242).** The inline aliasing (and its
  alias-eviction hazard) is *deleted* — the flag gates only the post-hoc
  passes. Corpus: 0 grow / 38 shrink / −488 B (48 B of unsound branched "wins"
  honestly given back by the soundness fix). Opt-out `=0` CI-gated. The flip's
  own gate caught a real CF miscompile pre-merge (`nested(1,)` stored 55 over
  99): segments spanned **resolved-offset** branch joins, and deleting bytes
  inside a branch→target span made the pre-resolved offset overshoot. Fixed
  with `resolved_branch_geometry` (targets = barriers + span byte-freeze).

### Added

- **i64 stack params + pair spill-slot growth on the direct path
  (#605 — closes #503, advances #587).** Full NCRN/NSAA AAPCS layout walk;
  wide stack params lower (with calls); the i64 spill pool grows instead of
  skipping (falcon func_60/func_73 class). Bonus fix: AAPCS C.5 no-back-fill —
  `p3` of `(i64 i32 i32 i32)` was silently read from R3 on both paths.

### Fixed

- **Five passes now honor resolved branch geometry (#607 — closes #606).**
  The audit's adversarial fixtures proved current defaults SAFE — but by five
  accidents, only one designed. Stages 1–2 of spill-realloc, dead-frame-store
  elimination, stack-reload forwarding, and range-realloc (a fifth exposure
  found during the audit) all adopt barriers + span byte-freeze; zero give-back
  (229/231 corpus combos byte-identical, 2 neutral validator-proven recolours).

## [0.28.0] - 2026-07-03

**RV32 cmp→select ships default-on; three encoder miscompiles fixed (Thumb
call_indirect dispatch, i64 pair right-shift, A32 symbol metadata).**

### Changed (byte-changing, deliberate — RV32 anchor refrozen)

- **`SYNTH_RV_CMP_SELECT` default-ON (#472/#601).** control_step_decide −12 B;
  corpus 14 shrink / 0 grow (now a cargo gate); opt-out `=0` CI-gated to the
  old bytes. `SYNTH_RV_LOCAL_PROMO` **held honestly**: its per-function no-grow
  gate fails (the profitability model doesn't price per-return epilogue
  restores) — follow-up named at the flag site.

### Fixed

- **Thumb-2 `call_indirect` dispatched table entry 0 for every index
  (#597/#602).** The `LSL #2` landed in the type field (`ASR #32`) — a one-bit
  field error (`<<4` vs `<<6`). Multi-entry differential added; buggy byte pin
  replaced after execution validation.
- **i64 pair right-shifts miscompiled on the `-n` path (#599/#602).** The
  single-function CLI never plumbed `params_i64` (the #518 mechanism), so the
  shift-amount constant clobbered the param's live hi register. 7/9 wrong →
  9/9 vs wasmtime.
- **A32 objects no longer carry the Thumb bit on `STT_FUNC` symbols
  (#598/#602);** Thumb outputs bit-identical.

## [0.27.0] - 2026-07-03

**base-CSE ships default-on; two shipped miscompiles fixed; synth-verify goes
pure-Rust (ordeal replaces the Z3 engine).**

### Changed (byte-changing, deliberate — anchors refrozen where affected)

- **`SYNTH_BASE_CSE` is default-ON (#468/#592).** The linmem base-CSE +
  const-address-fold runs by default on the optimized path (−180 B corpus, −34 %
  on its fixture, no function grows; composes with the #543 volatile-segment
  exclusion). Opt-out `SYNTH_BASE_CSE=0`, CI-gated. const-CSE stays off: its
  recorded flip prerequisite (retiring the bridge inline aliasing) is genuinely
  unmet — verified, not assumed.
- **synth-verify runs on `ordeal` (pure-Rust QF_BV) by default (#553/#595).**
  A thin `BvSolver` trait; ordeal 0.4 as engine (139/139 validator tests, ~2 s);
  Z3 demoted to the feature-gated differential oracle (141/141, zero
  disagreements) — **synth-verify builds and tests without a C++ toolchain for
  the first time**.

### Fixed

- **Spill frame deallocated on every return path (#499/#593).** The appended
  return's `add sp` was gated on a flag the flag-off Const-evictor spill never
  sets — `pop {…,pc}` read PC from a spill slot. Straight-line and the original
  control-flow shapes covered; defensive sp-balance assert added.
- **A32 `call_indirect` emits a real indirect call (#594/#596).** The A32
  encoder carried a "NOP for now" placeholder — a silent wrong result on
  `--target cortex-r5`. Now `LSL/LDR/BLX` (mirror of the Thumb sequence);
  follow-ups filed: #597 (Thumb-2 dispatch always hits entry 0 — shift encoded
  into the type field) and #598 (Thumb bit on A32 symbols).

## Known issues

- #597 (Thumb-2 call_indirect entry-0 dispatch), #599 (i64 pair right-shift
  miscompile) — both under fix for v0.27.1.

## [0.26.0] - 2026-07-03

**i64 pair-aware Belady eviction on exhaustion (#587 partial, flag-off).**

### Internal (VCR #242 — behind `SYNTH_SPILL_ON_EXHAUST`, default off)

- **i64 register-pair exhaustion spills instead of declining (#589).** The #580
  exhaustion pre-step extends to i64 pairs: unified pair-aware Belady eviction
  over the four pair candidates (coherent live pair, or two singles freeing a
  legal even pair; winner by farthest next use among displaced values),
  8-byte-aligned slot couples (the #325 convention), coherent reload into any
  legal even pair; the single-evictor now refuses to split a live pair (#518
  class). No sound eviction ⇒ the existing honest decline. Flag-off
  byte-identical; 8/8 + full-matrix differentials vs wasmtime. **#587 stays
  open**: the direct-path i64 spill-slot pool and several op-class declines
  (i64 shifts/div/bit-ops, non-param i64 locals, R9/R10 convention collisions)
  remain, all named on the issue.

## [0.25.0] - 2026-07-03

**`--volatile-segment` becomes real: marked DMA windows suppress linear-memory
access optimization (#543 Phase 2).**

### Added

- **Volatile-segment consumption (#543 Phase 2, #588).** The optimizer now
  honors `--volatile-segment <base>:<len>`: base-CSE / const-address-fold
  (#468) exclude any access whose (sub-word over-approximated) window
  intersects a marked range — those accesses keep verbatim
  materialize-and-access codegen — and const-CSE declines wholesale when a
  range is marked (constants can't be classified address-vs-data at the ArmOp
  level; a per-constant precision step is a follow-up). Dynamic-address
  rewrites are conservatively declined when any range is marked. Empty config
  ⇒ byte-identical by construction (frozen anchors prove it). rivet
  `VCR-DMA-001` → `implemented`. Pairs with gale's `own<buffer>` DMA handoff
  (gale#124 / `DD-DMA-REGION-001`).

### Fixed

- `control_step_differential.py` resolves symbols from the ELF symtab and is
  CI-gated (`control-step-584-oracle`) — closes #584, completing the #489-class
  harness-drift cleanup (both frozen-fixture differentials now symtab-based
  and gated).

## [0.24.0] - 2026-07-02

**The allocator release — VCR-RA-001 verified: Belady spilling ships default-on.**

### Changed (byte-changing, deliberate — anchors refrozen)

- **`SYNTH_SPILL_REALLOC` is default-ON (#583).** The three-stage liveness
  spilling pass (reload forwarding #569, Belady farthest-next-use re-choice #576,
  whole-function slot liveness #579) now runs by default on the ARM optimized
  path: flat_flight reaches its Belady optimum (412→388 B, frame traffic
  3 ld + 3 st → 0), 40+ corpus functions shrink, none grow. Every fixture's new
  bytes were execution-proven vs wasmtime BEFORE the anchors were re-pinned.
  Opt-out: `SYNTH_SPILL_REALLOC=0` (CI-gated to reproduce the old bytes).

### Added

- **Whole-function frame-slot liveness (#579)** — dead frame stores drop (the
  reach-end conservatism replaced by a may-reach analysis over full control
  flow; sub-word/unknown-index/escape shapes decline soundly).
- **Spill on register exhaustion (#580, `SYNTH_SPILL_ON_EXHAUST`, default off).**
  The optimized path's exhaustion hard-fail (decline to the direct selector) can
  now Belady-spill at allocation time instead — high-pressure functions stay on
  the optimized path. Off by default pending silicon numbers.

### Fixed

- **Direct-selector spill rung: never reload a never-stored slot (#581/#582).**
  Three immediate-fold sites deleted spill stores sharing the const's
  `source_line` tag, so a reload could read garbage under high pressure (silent
  wrong value on the shipped path). All three sites now preserve spill stores; a
  defensive end-of-selection validator enforces the store-before-reload
  invariant.

VCR-RA-001 (SSA allocator with spilling — remove the hard-fail) is **verified**
in the rivet trace; `rivet release status v0.24.0`: cuttable.

## [0.23.0] - 2026-07-02

**Value-carrying branch correctness on the shipped path (#509) + the Belady
spill lever.**

### Fixed

- **Value-carrying `br`/`br_if`/`br_table` land the result correctly (#509).**
  The direct (`--relocatable`/shipped) selector dropped the carried value on the
  taken edge of a branch to a value-returning block (e.g. `br_table` dispatch
  returned 2 instead of 12; `br_if` returned 0 instead of 10) — the same class as
  the RV32 #343 bug, on all forward-branch shapes. Fixed by threading block
  result-arity from the decoder (ordinal-keyed side-table, no `WasmOp` change)
  and giving each value block a designated result register every edge moves into
  (the #343 reconcile generalized to N edges); the fall-through `End` reconciles
  and publishes the same register. Lazy allocation keeps never-branched-to blocks
  bit-identical (frozen anchors 3/3 structural). The optimized path detects
  value-carrying branches and routes to the direct selector (#507 pattern).
  32/32 differential cases match wasmtime on both paths. Loop-param carries,
  multi-value blocks, result-typed `if/else` joins and i64 carries decline
  loudly (never silent).
- `flight_seam_differential.py` resolves symbols from the ELF symtab (#570) and
  is now CI-gated (`flight-seam relocatable-path execution oracle`).

### Internal (VCR #242 — flag-off)

- **Belady spill-plan re-choice (VCR-RA-001 stage 2, `SYNTH_SPILL_REALLOC`).**
  Rewrites a segment's spill placement to the farthest-next-use plan under an
  executable value-trace equivalence guard: flat_flight 412→396 B with frame
  traffic 3 ld + 3 st → 0 ld + 2 st (the remaining stores await whole-function
  slot liveness); corpus-wide 40 functions shrink, 0 grow.

## [0.22.1] - 2026-07-02

**DWARF containment regression fix (#564).**

### Fixed

- **CU `DW_AT_high_pc` covers child subprogram code extents (#564).** Since the
  #557 subprogram DIEs (v0.19.0), the compile unit's `high_pc` was the
  `.debug_line` extent, which can be smaller than the code extent — so the last
  function's DIE fell outside its parent's range, `llvm-dwarfdump --verify`
  failed post-link, and PC-range CU walks could miss that function. The CU
  `high_pc` is now the max subprogram end (line-table extent as fallback).
  Verified with real `llvm-dwarfdump --verify` ("No errors") on the issue's
  linked repro, and CI-gated by a new gimli containment oracle (CU range ⊇
  every subprogram range). `.debug_line` and `.text` bytes unchanged.

## [0.22.0] - 2026-07-02

**Two flag-off VCR levers (RV32 cmp→select; liveness-based spill re-choice) +
gimli 0.34.**

### Internal (VCR #242 — flag-off, no default behavior change)

- **RV32 cmp→select fusion (#472, `SYNTH_RV_CMP_SELECT`).** A comparison feeding
  a `select` branches directly on the compare instead of materializing the
  boolean and re-testing it — the last of the three ARM levers ported to RV32.
  Flag-off byte-identical; flag-on −6.8 % `.text` on the fixture, 182/182
  differential vs wasmtime in both modes.
- **Liveness-based spill re-choice spike (#242 / VCR-RA-001,
  `SYNTH_SPILL_REALLOC` + `SYNTH_SPILL_REPORT`).** First real step of the SSA
  allocator: a per-segment Belady/farthest-next-use spill report plus a
  slot-value forwarding rewrite (reload → 1-cycle `mov` or deletion; per-segment
  no-grow + pressure guards). flight_algo 306→300 B, reloads 6→3.
  **flat_flight's hot segment is now a CI-locked target**: the report proves its
  frame traffic (`peak=11`, 3 ld + 3 st) is fully recoverable at k=9 by the
  actual re-choice step — the next VCR-RA increment, quantified.

### Changed

- gimli 0.33 → 0.34 (DWARF read/write; oracles A–G re-verified).

## [0.21.0] - 2026-07-02

## [0.21.0] - 2026-07-02

**DWARF backtraces get real internal function names; release tooling on rivet
0.23.**

### Added

- **Internal functions carry their real names in DWARF (#394).** The decoder now
  parses the wasm `name` custom section (function-names subsection) and the
  `DW_TAG_subprogram` emit prefers name-section name > export name > `func_N` —
  so a gdb/lldb backtrace through a synth-compiled image shows
  `core::panicking::panic_fmt::…` / `gale::msgq::put_decide::…` instead of
  `func_7`. Best-effort: malformed debug metadata never fails a compile. DWARF
  is additive — `.text` byte-identical.

### Changed

- **Release planning/tracking pinned to rivet v0.23.0** (configurable
  release-status readiness, `check verification-evidence`, `trace-results`);
  CI + compliance pins bumped, drift-validated (0 non-xref errors on unchanged
  artifacts). `VCR-RA-001` (SSA allocator) tracked for v0.22.0.

## [0.20.0] - 2026-07-02

**i64 large-offset completeness fix, the `--volatile-segment` DMA surface, and two
flag-off VCR-RA levers.**

### Added

- **`--volatile-segment <base>:<len>` CLI flag (#543, Phase 1).** Marks an address
  range of the linear memory as externally-mutable (a DMA transfer window). Phase 1
  is the flag + config plumbing + traceability (rivet `VCR-DMA-001`); the codegen
  consumption — the const-CSE / base-CSE (#468) load-caching passes backing off
  inside a marked range — is the gated Phase 2. Inert today (no emitted-byte
  change), so downstream (meld/gale) can begin wiring the surface.

### Fixed

- **ARM direct selector materializes large i64 load/store offsets (#382).** A
  `--relocatable` function with an `i64.load`/`i64.store` at an immediate offset
  `> 0xFFF` was **skipped** (Thumb-2 `LDR/STR` encodes only a 12-bit offset). The
  i64 encoder path now materializes the offset against the read-only index register
  (`ADD ip, index, #off; ADD.W ip, ip, base; LDR/STR [ip,#0/#4]`), so the function
  lowers instead of being dropped. (The optimized-path and i32 cases were already
  handled by #384/#372.) Differential vs wasmtime; frozen anchors byte-identical.

### Internal (VCR-RA / #242 — flag-off, no default behavior change)

- **RV32 i32 local-promotion lever ported (#472), behind `SYNTH_RV_LOCAL_PROMO`.**
  Promotes non-param i32 locals in leaf functions to callee-saved `s8`/`s9`/`s10`,
  matching the ARM lever (#390). Flag-off ⇒ RV32 codegen byte-identical; flag-on
  measured −12 % `.text` on the port fixture, differential-clean vs wasmtime.
- **const-CSE PR2 win-recovery (#242), behind `SYNTH_CONST_CSE`.** Reconstructs
  32-bit `movw+movt` constants and adds a pressure-guarded same-register extending
  hoist (commits only if post-transform peak pressure ≤ the R0–R8 pool). Flag-off
  byte-identical; flag-on shrinks e.g. `spill12` 236→148 B with no function
  growing. Notably, `flat_flight` does **not** shrink — its hot segment already
  runs at pressure 11 > pool 9, so the guard correctly declines every hoist:
  recovering that win needs the separate **liveness-based spilling** lever (the
  VCR-RA SSA allocator), not more CSE.

## [0.19.0] - 2026-07-01

**AArch64 host-native backend + source-level DWARF, plus a sweep of codegen
correctness fixes across three backends.**

### Added

- **AArch64 (A64) host-native backend (#538).** New `synth-backend-aarch64`
  crate reachable via `-b aarch64`: a `clang`-verified A64 integer encoder, a
  minimal straight-line selector (params `w0..w7`, i32 add/sub/mul/and/or/xor +
  const, result `w0`, `ret`), an `EM_AARCH64` ELF64 relocatable-object emitter,
  and the `Backend` trait wiring. synth output now runs and debugs natively on
  arm64 dev hosts (Apple Silicon, arm64 Linux/CI) instead of only under
  QEMU/Renode, and a third backend becomes a third differential oracle against
  the Thumb-2 and RV32 lowerings. Milestone-1 is the integer subset; ops outside
  it fail honestly (see #554 below).
- **Source-level DWARF debug info on the ARM `--relocatable` path (#394).** The
  emitted `.debug_line` now carries the **real** source file names from the input
  wasm's DWARF (not a fabricated `synth.wasm`), and per-function
  `DW_TAG_subprogram` DIEs are emitted so gdb/lldb backtraces show **function
  names**, not bare addresses. DWARF is additive/non-loadable — `.text` stays
  byte-identical. (Variable locations remain Tier-2, gated on the VCR-RA
  allocator.)

### Fixed

- **AArch64 rejects f32 ops honestly instead of silent miscompile (#554).**
  Scalar `f32.*` is dropped by the decoder (`_ => None`) and recorded in
  `FunctionOps::unsupported`, but the single-function CLI path discarded that
  marker and lowered the remaining stream into wrong code (`f32.add` → `mov
  w0,w1`). Now the decode-boundary honors the loud-skip marker — the
  single-function analogue of the `--all-exports` loud-skip (#369) — closing the
  same latent silent-drop on the ARM/RISC-V single-function paths too.
- **RV32 `if`/`else`-with-result register reconciliation (#343).** A
  value-returning `if/else` left the two arms' results in different registers; the
  epilogue read whichever the else-arm left, so the then-path returned a stale
  value. The join now reconciles both arms onto one result register (i32 and the
  i64 lo/hi pair), byte-identical when the arms already coincide.
- **RV32 `i64.div_s`/`i64.rem_s` sign clobber (#317).** The sign-mask temporaries
  landed in the udiv core's fixed `t4`/`t5` (`DIV_D_LO/HI`) registers and were
  overwritten before `result_sign` was computed (wrong signs). Moved to
  callee-saved `s4..s6`, outside the core's fixed register file.
- **Value-stack pre-flight soundness on stack-polymorphic terminators (#329).**
  Code after `unreachable`/`return`/`br`/`br_table` is unreachable and
  type-checks against an infinite polymorphic stack (wasm spec); the finite depth
  counter reported false underflows on such dead code. The check now bails
  soundly there. (The falcon false-underflow this issue reported was already
  resolved by #369's float loud-skip.)
- **ARM byte-size estimator ↔ encoder alignment (#498).** Closed 10 pure-estimator
  size gaps (`Cmn`/`Adds`/`Subs` high-reg forms, `Popcnt`/`I64Popcnt`,
  `I64Extend32S`, i64 `div`/`rem`) so `estimate_arm_byte_size` matches the real
  encoder length, tightening the agreement oracle. Estimator-only — no emitted
  `.text` change. (A latent neg-imm `MOVS` *encoder* bug is documented for a
  separate, byte-changing PR.)

### Changed

- **Publish verification uses `cargo package` (#146).** The release pre-flight
  verifies each publishable crate with `cargo package` rather than `cargo publish
  --dry-run`; restored `synth-backend-aarch64` to the publishable set.

## [0.18.1] - 2026-07-01

**`memory.grow(0)` correctness — closes #539.**

### Fixed

- **`memory.grow(0)` returns the current page count, not `-1` (#539).** Growing
  by zero pages can never fail (WASM Core §4.4.7), so `memory.grow(0)` must return
  the current size; every ARM lowering path emitted a delta-agnostic `-1`, so a
  guest doing `if (memory.grow(0) < 0) trap;` (a legal "read/validate current
  size" idiom) wrongly faulted. Fixed by folding the `i32.const 0; memory.grow`
  idiom to `memory.size` before lowering — semantically identical, and it fixes
  the optimized and direct selectors at once. A non-zero delta keeps `-1` (fixed
  memory genuinely cannot grow). The fold also surfaced and fixed a latent
  optimized-path bug where `memory.size` returned the size in **bytes**
  (`MOV rd, R10`) instead of **pages** (`LSR R10, #16`). Verified on both paths
  under unicorn vs wasmtime; frozen anchors byte-identical; RISC-V continues to
  loud-skip `memory.size`/`grow` (sound honest-fail).

## [0.18.0] - 2026-06-30

**i64-parameter codegen correctness — closes the #518 silent miscompile.**

### Fixed

- **i64 params homed per AAPCS register-pairs (#518, #242).** An i64 binary op
  reading an i64 **parameter** silently miscompiled on **both** ARM selectors: an
  i64 param occupies an AAPCS register *pair* (param0 = R0:R1), but both selectors
  treated a param as a single i32-width register. Direct selector
  (`--relocatable`/shipped): `infer_i64_locals` learned i64-ness only from
  `local.set`/`tee`, so a read-only i64 param stayed `is_i64=false` → its hi
  register was unreserved and a following `i64.const` was allocated *into* it
  (`movw r1,#K` clobbered R1 = the param's high half). Fixed by (a) seeding
  `i64_locals` from the declared param widths, (b) reserving the i64 param's hi
  half in the live-param reservation, and (c) mapping params to registers via a
  new AAPCS even-aligned assignment (`(i32,i64)` → R0,R2:R3, not the sequential
  R1:R2 the old mapping used). The optimized path — which lacks per-param types —
  declines i64-param functions to the direct selector (the honest-degradation
  pattern). All-i32 signatures map identically, so **non-i64-param functions are
  byte-identical** (frozen anchors unchanged). Two sub-cases are declined *loudly*
  (Ok-or-Err, never silent wrong-code), tracked under #503: an i64 param passed
  past R3 (on the stack), and an i64 param in a frame-backing function (with a
  call). So no silent wrong-code remains: every i64-param function is either
  correctly compiled or loud-skipped. Gated by
  `scripts/repro/i64_param_518_differential.py` (11 leaf cases match wasmtime on
  both paths across the full AAPCS matrix) + a decline-contract fixture;
  independently clean-room verified.
  **Affected versions:** 0.11.13 to 0.17.0. A function that calls another
  function can lose half of a 64-bit argument. 0.18.0 refuses that case, 0.50.0
  compiles it correctly.

### Changed

- **CI pins rivet v0.22.0** (adds the `rivet release` planning command, #516),
  validated regression-free on this repo's artifacts before pinning. The release
  readiness gate (`rivet release status`) is documented in the release process.
- **VCR-ORACLE-001 (#242):** in-tree characterization oracles landed for the
  #518 i64-param defect (incl. the RISC-V cross-backend loud-skip contrast) and
  the still-open #509 value-returning-branch drop; scry consumed-surface
  re-validated against scry-sai-core 2.5.0 (FEAT-039 open-world reachability
  soundness pinned).

### Fixed (flag-off, no shipped behavior change)

- **const-CSE size-regression guard (#242).** gale's v0.17.0 burndown found
  `SYNTH_CONST_CSE=1` GREW a tiny `--relocatable` function (`gust_mix` 90→92 B): the
  post-hoc `apply_const_cse` retargeted a use, kept a constant resident longer, and
  defeated a downstream immediate-fold that would otherwise have absorbed it. Two
  fixes: (1) `apply_const_cse` now runs **last** in the pass pipeline, after every
  immediate-fold (so foldable consts are already gone before CSE looks), which
  structurally eliminates that mechanism; (2) a per-segment **size guard** commits a
  segment's removals/retargets only when they do not grow its *estimated* bytes (the
  #511 encoder mirror) — e.g. a retarget that flips a 16-bit `ldr` to its 32-bit form
  is declined. The guard's decline path is unit-tested non-vacuously;
  `const_cse_differential.py` gains per-function no-regression gates on both the
  optimized and `--relocatable` paths. Verified on the test corpus; gale's exact
  `gust_mix` case is not yet reproduced in-tree (fixture requested to pin it).
  const-CSE remains flag-off (`SYNTH_CONST_CSE`); flag-off output is byte-identical
  (frozen gate green).

## [0.17.0] - 2026-06-26

**Stack-reload forwarding + frame-slot dead-store elimination now default-on
(#242).** Two paired frame-traffic passes that shipped flag-off (#514/#515) are
flipped to default-on, the next step toward native parity (VCR-RA / epic #242).
synth lowers every wasm local to a frame slot, so `local.set; local.get` emits
`str rX,[sp,#N]; … ; ldr rY,[sp,#N]`. `forward_stack_reloads` rewrites the reload
to `mov rY,rX` when `rX` still holds the value; `eliminate_dead_frame_stores` then
removes the `str` once its slot is overwritten-before-read (a dead store the
register-def-based DCE cannot see).

The win lands on the **shipped `--relocatable` path** (the post-passes run on the
direct selector's output): flight_seam `774→738 B`, flight_seam_flat `910→878 B`;
control_step and all RISC-V output **unchanged** (ARM-only, m4 and m7 identically).
RESULTS are bit-identical — control_step `0x00210A55` (13/13), flat and inlined
flight_algo `0x07FDF307` — re-verified against wasmtime in both the default and the
`SYNTH_NO_STACK_FWD=1` opt-out path.

Gated like the cmp→select (v0.13.0) and local-promotion (v0.14.0) flips: frozen
goldens re-frozen, an escape-hatch gate asserts `SYNTH_NO_STACK_FWD=1` restores the
pre-flip bytes byte-for-byte, the execution differential runs both configs, and
`cargo test --workspace` is green under the new default. Soundness is overwrite-only
(a store is dead only when a later store to the same immediate slot overwrites it
with no intervening read), with sub-word `[sp]` accesses treated as blockers.

This is an instruction/memory-op reduction (flight_algo sp-traffic `20→7`,
`139→135` instructions); the measured cycle number is confirmed on G474RE silicon
post-ship. `SYNTH_NO_STACK_FWD=1` restores the prior lowering. const-CSE
(`SYNTH_CONST_CSE`) remains flag-off.

## [0.16.0] - 2026-06-26

**AAPCS stack-argument path: functions with >8 scalar i32 params/args now lower
(#503).** The arm direct selector (`select_with_stack`, the shipped `--relocatable`
path) used to **skip** — emit no code for — any function whose signature needs the
AAPCS stack-argument path beyond a conservative cap: more than 8 scalar params, or
a call passing more than 8 args. On the falcon flight component this dropped 3
reachable helpers (a 10-param, a 25-param, and a 64-bit case) from the ELF, a
completeness gap on the road to self-contained firmware.

The incoming-param homing (`compute_local_layout` → `incoming_params`, offset
`frame_size+24+(k-4)*4`) and the outgoing store (`emit_stack_args`, offset
`(k-4)*4`) were already **generic in the index** — the `> 8` refusals were
conservative, not load-bearing. This release lifts them and leans on the existing
12-bit `[sp,#imm]` guards as the real Ok-or-Err backstop (a genuinely
frame-too-large function still skips cleanly, never a silent miscompile). Functions
with ≤8 i32 params/args never reach the lifted path, so existing output is
**bit-identical** (frozen byte gate unchanged: control_step `0x00210A55`,
flight_algo `0x07FDF307`).

Scope: the **>8-scalar-i32** case only. The 64-bit stack-param case (AAPCS
pair-alignment + back-fill) stays refused and is tracked as the #503 follow-up;
its diagnostic now cites #503, not the closed #359. Validated by a new
execution differential (`stack-args-503-oracle`): sum10, sum25 (reading param 24),
a 10-arg outgoing call, and a combined incoming+outgoing function all run
bit-identically to wasmtime under unicorn.

## [0.15.1] - 2026-06-24

**Bug-fix: local promotion must never CAUSE a compile failure (#474).** v0.14.0
made i32 local promotion default-on; it pins eligible locals into callee-saved
r4-r8, which halves the operand-stack temp pool. On a dense function that tips
register allocation past what it can recover, turning a working compile into a hard
`register exhaustion` skip — a regression from v0.12.0.

The exhaustion-recovery ladder in `arm_backend.rs` is now parameterized on
promotion: it runs **with promotion first** — so every function that compiles today
is **bit-identical** (the frozen byte gate is unchanged: control_step `0x00210A55`,
flat+inlined flight_algo `0x07FDF307`, the div seam all preserved) — and, only if it
still ends in register exhaustion, falls back to the **promotion-off ladder**
automatically (the v0.12.0 frame-slot lowering, exactly what `SYNTH_NO_LOCAL_PROMOTE=1`
does by hand). Promotion is an optimization; it must never be the *reason* a
function fails to compile. The fallback keys on `register exhaustion` generally, so
it covers both the single-register and i64-spill-pool exhaustion classes promotion
can trigger.

Verified: a generic repro (`scripts/repro/promotion_exhaustion_fallback.wat`) fails
to compile without the fix and compiles with it, `.text` byte-identical to the
promotion-off build; new CI regression test `promotion_never_causes_compile_failure_474`.
Also adds an analysis-only map of the full register-exhaustion recovery ladder
(`scripts/repro/register_exhaustion_recovery_ladder.md`) — the patch surface the
VCR-RA verified allocator (#242) must subsume — and the optimized-path ABI-model note
(#470, by-design non-AAPCS self-contained path).

## [0.15.0] - 2026-06-24

**Immediate-shift folding is now DEFAULT-ON (VCR-RA, #390, epic #242).** The stack
selector lowers `i32.shl/shr_s/shr_u` to register-shift forms, materializing a
constant shift amount into a scratch register (`movw rM,#C; lsl rD,rN,rM`); the
peephole now folds that to the immediate form (`lsl rD,rN,#C`) and removes the dead
`movw` — −1 instruction and −1 live register per folded shift. This is a
**byte-changing** release on top of v0.14.0: `.text` shrinks on shift-heavy
functions — control_step 316→304 B, flight_seam 866→774, flight_seam_flat 1006→910
(−200 B across the frozen fixtures); signed_div_const (no register-shift folds)
unchanged.

Execution results are unchanged: control_step `0x00210A55` (differential 13/13) and
flat+inlined flight_algo `0x07FDF307` are preserved. Validated bit-identical and a
net cycle win on the dissolved hot path (−2 cyc/call, `.text` 100→90 B on gust_mix).
Cumulative dissolved hot-path improvement across the codegen levers:
64.0 → 58.0 (cmp→select) → 50.0 (local promotion) → 48.0 cyc/call.

Soundness: only folds shift amounts in [1,31] (where register- and immediate-shift
forms provably agree), the shift-amount register must be dead after the shift, and
the rewrite is removal-only (offset-neutral before branch resolution). Escape hatch:
`SYNTH_NO_IMM_SHIFT_FOLD=1` restores the register-shift form.

## [0.14.0] - 2026-06-24

**i32 local promotion is now DEFAULT-ON (VCR-RA-001, #390, epic #242).** The ARM
backend no longer lowers every wasm local to a frame slot (`ldr/str [sp,#off]`);
eligible non-param i32 locals now live in callee-saved registers (r4–r8) instead,
reusing the #193 param-reservation machinery. This is a **byte-changing** release
on top of v0.13.0 cmp→select: stack spill/reload traffic is eliminated on
local-heavy leaf functions — `.text` shrinks (control_step 324→316 B, flight_seam
902→866, flight_seam_flat 1122→1006; −154 B across the frozen fixtures).

Execution results are unchanged: control_step `0x00210A55` (differential 13/13)
and flat+inlined flight_algo `0x07FDF307` are preserved; the
`local_promote_i32` execution oracle (7 concurrent-live locals, r4–r8 + frame
pre-dirtied with sentinels) is clean==dirty==wasmtime.

gale's G474RE silicon (DWT CYCCNT, `gust_mix` leaf fixture) cleared the flip as a
net win: dissolved **58.0 → 50.0 cyc/call (−14%)**, all 5 stack spill/reloads
eliminated, correctness bit-identical over [0,2047], **2.00× → 1.72× vs LLVM**.
Cumulative on real M4: 64.0 → 58.0 (cmp→select) → 50.0 cyc/call.

Scope: i32 locals only (i64 → frame), leaf functions only (call-containing
functions decline; the lift is de-risked but a separate follow-on), ARM only
(RV32 untouched). Escape hatch: `SYNTH_NO_LOCAL_PROMOTE=1` restores the
frame-slot path.

## [0.13.0] - 2026-06-24

**cmp→select fusion is now DEFAULT-ON (VCR-SEL-004, #428, epic #242).** The ARM
backend's compare→select lowering no longer materializes a boolean and re-tests
it (`cmp; SetCond; cmp #0; movne; moveq`); it predicates the moves directly on
the compare's own flags (`cmp; mov{c}; mov{invert(c)}`), −2 instructions per
select. This is a **byte-changing** release: `.text` shrinks on every function
with a select (control_step 354→324 B, flight_seam 1016→902, flight_seam_flat
1240→1122; −262 B across the frozen fixtures), and gale's `gust_mix` measured
2.375×→2.125× vs LLVM with a 132→116 B function.

Execution **results are preserved** — validated three ways before shipping: (1)
the named-anchor differentials re-run with fusion on (control_step still
`0x00210A55`, flat+inlined flight_algo still `0x07FDF307`); (2) a unicorn
execution oracle that runs the two-move `mov{invert(c)}` arm (`cmp-select-oracle`
CI job, 11/11 result-identical); (3) gale's `gale_decider_diff` sweep across all
8 verified primitives (10,596 cases, native ≡ unfused ≡ fused). The byte gates
were re-frozen to the fused `.text` on this commit.

**Escape hatch:** `SYNTH_NO_CMP_SELECT_FUSE=1` reverts to the pre-fusion lowering.
**Pending follow-up:** the on-silicon G474RE DWT cycle no-regression check is
tracked post-ship (gale); the qemu `-icount` proxy showed a monotonic win.

## [0.12.0] - 2026-06-23

**DWARF SOURCE-LINE DEBUGGING — `--debug-line` (VCR-DBG-001, #394, epic #242).**
The first release of the north-star verified-codegen campaign. `synth compile
--debug-line` now emits debugger-readable DWARF (`.debug_info` / `.debug_abbrev`
/ `.debug_str` / `.debug_line`) mapping ARM `.text` addresses back to the input
wasm's source lines, so a synth-compiled relocatable object can be debugged at
source level in gdb/lldb (and on-silicon via Renode) after linking. Built in
three behavior-frozen steps — the feature is **purely additive**: with the flag
off (the default) `.text`/`.data`/`.bss` and every frozen differential fixture
stay **bit-identical**.

- **PR A (#427)** — capture a per-instruction `machine_offset → wasm_op_index`
  source map (`CompiledFunction.line_map`) during ARM encoding. Additive: the map
  is never serialized, so `.text` is byte-identical.
- **PR B (#429)** — emit a full DWARF unit behind `--debug-line` (the CU's
  `DW_AT_stmt_list` reaches the line table the normal `dwarf.units()` way).
  Promotes `gimli` to a production dependency.
- **PR C (#430)** — emit `.rel.debug_*` relocations against a `__synth_text_base`
  symbol so a host linker fixes up the embedded `.text` addresses to the final
  load address. Verified end-to-end with a real `arm-none-eabi-ld` link:
  `readelf --debug-dump=decodedline` resolves the relocated addresses to the
  correct source lines. Generalizes the ELF builder to per-section REL tables
  (frozen-safe: `.rel.text` stays byte-identical).
  - *Experimental caveat:* `__synth_text_base` is a global symbol, so linking
    more than one `--debug-line` object into a single image collides (fails loud
    with `multiple definition`); a local-section-symbol follow-up is tracked.
  - On a self-contained (`ET_EXEC`) or RISC-V build, `--debug-line` is a no-op
    and warns (DWARF is emitted only on the ARM relocatable-object path).

**VCR-MEM-001 layer-2 (frozen-safe scaffolding, #383/#242).** Added the
scry-proven shadow-stack budget decision logic (`budget_from_bound` over a
synth-owned `StackDepthBound`) plus its end-to-end and honest-fail oracles. Pure
analysis/test code — no production wiring, no output change. The byte-changing
`--shadow-stack-size auto` step remains separately gated.

### Internal

- Adapted the DWARF emitter to gimli 0.33's 6-argument `LineProgram::new`
  (dependabot #436; fix #439). Bumped `wast` to 252 (#438).

## [0.11.51] - 2026-06-22

**NATIVE-POINTER SHADOW-STACK SHRINK — #383 (VCR-MEM-001 layer-1): the
`--shadow-stack-size B` flag is now ACTIVE.** Under `--native-pointer-abi` synth
reserved the wasm linear memory up to the declared page top (the `__stack_pointer`
global's init), so a module that declares a large memory but lives in a few KB
(gale's `gust` kernel: `(memory 17)` ≈ 1 MiB) could not be placed on a small-RAM
MCU. `--shadow-stack-size B` re-bases the shadow-stack top to `B` and shrinks the
NOBITS `.bss` reservation accordingly, unblocking the 8 KiB STM32F100 gust boot.

- **#383 — `--shadow-stack-size B` shrink** (was: honest-Err scaffold, #388).
  Re-bases the `__stack_pointer` global slot `sp_init → B` and resizes the
  reservation to `B + static-tail`. Measured on `gust_kernel.wasm`:
  `--shadow-stack-size 4096` → `.bss` 1048720 → 4240 B, SP slot 1048576 → 4096,
  `.text`/`.data` + all relocations unchanged.
  - Correct-by-construction for the verified stack-first geometry (statics
    at/above `sp_init` retargeted into the packed `.data` per #354, the only
    `.bss` static relocs being addend-0 region-base pointers, stable under the
    shrink). **Refuses honestly** (typed Err) for any geometry it cannot prove
    safe: one-PROGBITS fallback, `B > sp_init`, a non-zero inline static addend,
    a non-Abs32 reservation reloc, or an ambiguous SP global.
  - **Opt-in**: default unset reserves the full page ⇒ frozen fixtures
    bit-identical. The footprint is ASSERTED (the budget is trusted), not proven;
    the budget must cover everything live in linear memory above address 0.
  - Verification: flag-off byte-identical on `msgq_put_359` (the native-pointer
    path); the native-pointer differential passes; flag-on runtime exercised on
    `native_pointer_shadow_stack` (the store through the re-based SP lands
    in-region). **qemu + 8 KB-constrained-link confirmed** by gale (cortex-m3
    `lm3s6965evb`): the gust kernel dissolves to `.bss` 4240, links into 8 KB
    (~4.8 KB used, was un-linkable), boots and runs 5000 poll rounds with correct
    values (`gust_mix(1024)=1500`, `pwm=1522`). Physical STM32F100 reflash is
    pending hardware — NOT literal-silicon-confirmed (gale #383).
  - Tests `shadow_stack_shrink_383.rs`; tracked `VCR-MEM-001`.

- **Cross-backend op-parity oracle** (#387, `VCR-SEL-005`): the ARM-vs-RISC-V
  op-lowering parity ledger surfaces "selector missed an op" gaps (the #223/#232
  class) as a gate rather than on silicon.
- **Register-polymorphic i32 lowering pilot** (#386, `VCR-SEL-001`): first
  discharge-under-generalization measurement toward the verified selector DSL.
- **scry-for-regalloc + shadow-stack-depth substrate** (#392, #397, `VCR-RA-010`
  / `VCR-MEM-001` layer-2): scry's const-remat signal and longest-path
  shadow-stack bound (`scry-sai-core` v1.12) verified in-tree as DEV-dependency
  substrate (no production dep).
- **DWARF Tier-1 read→compose→emit logic** (#399, #403, #413, #414, #415,
  `VCR-DBG-001`, toward v0.12.0): the decoder records per-op wasm byte offsets;
  the input `.debug_line` parses to (offset → file:line); the op-index → source
  composer normalizes and joins; and the emit round-trips faithfully — all
  frozen-safe (no production gimli dep, no output-ELF change). The gated ELF
  wiring is the v0.12.0 release step.
- **Traceability + roadmap**: requirement→test `verifies` bindings for the
  implemented VCR features (#410, #411), the VCR-MEM-002 multi-memory structural
  isolation decision (#407, meld#300), and the VCR-PERF-001 silicon size-gap
  attribution (#391, gale #390). Cross-repo scry traceability (#400).

## [0.11.50] - 2026-06-19

**LARGE LOAD/STORE OFFSET — #382: a static memory `offset > 0xFFF` (4095) no
longer skips the function.** Surfaced by the `gust` wasm kernel init (a large
static struct field store). Bundles the previously-unreleased honesty fixes
(#378, #381) and promotes the bulk-memory traceability (`GI-MEM-002`) to
`verified` now that jess's hermetic Renode RT1176 OOB-trap oracle (TEST-PIX-013)
has confirmed #374 on silicon.

- **#382 — large static load/store offset materialized** (was: function
  skipped). The optimized (non-relocatable) path lowers a memory access to
  `MOVW/MOVT R12,#0x20000100; ADD R12,R12,Raddr; LDR/STR [R12,#offset]`. For
  `offset > 0xFFF` the encoder's `check_ldst_imm12` (#259) correctly **refuses**
  the imm12 form (it never silently masks to `offset & 0xFFF`), so the whole
  function was dropped. The `reg_imm` bounds-checked path and the #95 const-fold
  path were already range-safe; only the optimizer const-base sites bailed.
  - Fix (`optimizer_bridge::fold_mem_offset`): since both the base and the
    `offset` are compile-time constants, fold the large offset into the
    materialized base — `(base+offset)+addr ≡ base+addr+offset` (mod 2³²) — so
    the access immediate becomes `#0` with **zero added instructions**, and it
    never emits an `ADD R12,R12,#imm` (which would hit the `rd==rn==R12`
    no-scratch corner, #350). Applied at all four optimizer memory sites
    (`MemLoad`, `MemStore`, `MemLoadSubword`, `MemStoreSubword`).
  - Gated to `offset > 0xFFF`, so small-offset output stays byte-identical
    (the frozen differential fixtures do not move).
  - Oracle: `scripts/repro/load_store_big_offset_382_differential.py` 5/5 vs
    wasmtime — cross-addressed so a *dropped* offset is observable (store via
    `offset=5000`, read back via an absolute load at `addr+5000` reads 0 if the
    offset is lost), plus an `i32.store16`/`load16_u` sub-word case. Unit tests
    `fold_mem_offset_gates_on_imm12_382` + `memstore_large_offset_folds_into_base_382`.
  - The literal `gust_boot` 10/10-functions integration confirmation is pending
    `gust.loom.wasm` (not yet available); the differential is the hermetic
    correctness gate — pure address arithmetic, no trap/timing path it leaves
    uncovered.
- **#378 / #381 — honesty hardening** (bundled, both bit-identical, no behavior
  change): `select_with_stack` no longer guesses a frame offset for an
  out-of-layout local (returns a loud `Err`), and `encode_operand2` returns
  `Err` on an un-encodable ARM32 immediate instead of masking to `uval & 0xFF`.
- **Traceability:** `GI-MEM-002` + `GI-MEM-002-VER-001` promoted
  `implemented → verified` (jess Renode RT1176 TEST-PIX-013); `GI-MEM-003`
  (#382) added as `implemented`.

Frozen fixtures byte-identical across all of the above: control_step
`0x00210A55`, flight_seam `0x07FDF307`, div_const `338/338`.

## [0.11.49] - 2026-06-19

**BULK-MEMORY — #374: `memory.copy` / `memory.fill` now lower to bounds-checked
byte loops, closing the largest remaining falcon on-target gap (19 sites: 11
fill + 8 copy).** Self-contained, value-level differential vs wasmtime (16/16);
falcon-v1.56 silicon confirmation gates closing #374.

- **#374 — `memory.copy` / `memory.fill` lowered** (was unsupported): like the
  scalar floats (#369) and the former `i64.load/store` (#372), bulk-memory fell
  through the decoder `_ => None` and (since v0.11.46 / GI-FPU-001) **loud-skipped
  the whole function**. Unlike #372 the lowering did not exist at all — no
  `WasmOp` variant, no decoder arm, no selector handler. Added:
  - `WasmOp::MemoryCopy` / `MemoryFill` + decoder arms for **memory 0** (a
    non-zero memory index still loud-skips — the GI-FPU-001 honesty contract);
  - stack effect `pop 3, push 0`;
  - optimizer **decline → direct-selector fallback** (the `#120/#188/#372`
    pattern; the optimized path has no bulk-mem IR opcode);
  - a bounds-checked byte-loop lowering in `select_with_stack`:
    `memory.fill(dst,val,len)` → `STRB` loop writing the **low byte** of `val`;
    `memory.copy(dst,src,len)` → a **memmove** byte loop whose direction follows
    `dst`/`src` order (`dst > src` copies **backward**, so overlapping copies
    don't corrupt the source). Under `--safety-bounds software` an **inline
    `UDF`**, guarded by a local skip branch, traps **end-exclusive** (`off+len >
    size`, or a `u32` overflow; `off+len == size` is in-bounds) to match
    wasmtime. (A body branch to the external `Trap_Handler` is only relocated in
    `--relocatable` mode, not in the self-contained image, so the trap is a
    self-contained `UDF`; on silicon UsageFault/HardFault routes to
    `Trap_Handler` via the vector table.) The three dead popped operands are
    reused as walking pointers — only `R12` extra, no temp allocation.
  - **Falsification:** `scripts/repro/bulk_memory_374_differential.py` runs 16
    discriminating vectors against wasmtime (forward, overlap `dst>src`
    backward, overlap `dst<src` forward, self-copy, `len==0`, `dst+len==size` &
    `src+len==size` boundaries that must **not** trap, OOB `dst`/`src` that
    **must** trap, fill with high bits set → only low byte written), comparing
    the full 64 KiB image **and** the trap outcome — **16/16**. Were the
    direction logic, the pop order, or the end-exclusive bound wrong, a vector
    flips. The RISC-V backend continues to loud-skip bulk-mem (symbol absent,
    warning names the op) — the silent-drop class is not reintroduced.
  - **Frozen-safe:** `control_step` `0x00210A55` (13/13), `flight_seam`
    `0x07FDF307`, `div_const` 338/338 stay byte-identical (no fixture uses
    bulk-mem; the change is purely additive). rivet `GI-MEM-002` (+`VER-001`).

## [0.11.48] - 2026-06-18

**ON-TARGET — #359 closed on silicon (G474RE `rc=0`): the dissolved msgq
primitive is functionally correct. Native-pointer `.bss` is now sized for the
Abs32 static accesses it was silently undersizing.**

- **#359 — `.bss` under-sizing for native-pointer Abs32 static accesses** (the
  `#354 × #368` interaction): gale's dissolved `k_msgq_put` returned `rc=-35`
  (`-ENOMSG`, queue-full on an empty queue). Root cause: `build_relocatable_elf`'s
  `used_extent`/`static_top` computation filtered `RelocKind::MovwAbs`, but the
  native-pointer path relocates static-data accesses as **`Abs32` literal-pool**
  words (`S + A`). So `static_top` saw nothing, `used_extent` fell back to the
  init-segment end, and the decide's action→ret lookup — a **zero word at offset
  65552** (the table tail, just past the 16-byte init segment) — landed at
  `__bss_end` and read **garbage** instead of zero, taking the queue-full branch.
  New `static_top_abs32` reads the addend from each `__synth_wasm_data` `Abs32`
  literal (the in-place `.text` word, pre-retarget) so the `.bss` reservation
  spans every offset the code touches (msgq: 65552 → `.bss` 65560). General
  native-pointer bug, not msgq-specific: `native_pointer_bss` (`i32.store
  (i32.const 256) …`) had `.bss=4` while writing at 256 — fix grows it 4→264
  (`.bss` is NOBITS, so zero binary bloat; `.bss` `sh_size` is the only delta,
  code byte-identical).

  Verified: a new **post-link oracle** (`scripts/repro/postlink_359_oracle.py` —
  links the real image and asserts no `__synth_wasm_data` literal resolves past
  `__bss_end`, the structural fix to the `.o`-only oracle that let #368 pass
  locally and fail on silicon) went **FAIL → PASS**; the three frozen fixtures
  (control_step `0x00210A55`, flight_seam `0x07FDF307`, div_const 338/338) stay
  byte-identical; native-pointer numeric differential PASS; 32 cli tests green.
  **Silicon-confirmed by gale on NUCLEO-G474RE: `rc=0`, `val=0xABCD`, correct
  round-trip on an empty queue** (was `rc=-35`/`val=0x0`). This clears msgq's
  last on-target blocker (#372 was the other, v0.11.47).

  **Falsification:** a native-pointer module whose highest static access lands at
  offset `O` now reserves `.bss ≥ O + 8`; a `__synth_wasm_data + O` access reads
  within the reservation (correct zero / data) instead of past `__bss_end`.

## [0.11.47] - 2026-06-18

**CORRECTNESS — #372: `i64.load`/`i64.store` now lower correctly (they were
dropped, then mis-addressed). Unblocks 39 falcon i64-memory sites.**

- **#372 — full-width i64 load/store** (#373): three independent defects, the
  deepest a real miscompile:
  - **decoder** — `convert_operator` decoded the narrow forms
    (`I64Load8..32`, `I64Store8..32`) and `I32Load/Store` but had **no arm for
    full-width `I64Load`/`I64Store`**, so they fell through `_ => None`, were
    dropped, and (since v0.11.46) loud-skipped. Added the two arms.
  - **optimizer** — the optimized path has no IR opcode for them and dropped
    them to a stub (`ld64` → `bx lr`). `optimize_full` now **declines**
    `i64.load`/`i64.store` and falls back to the direct selector (the #120/#188
    pattern), which lowers them as a lo/hi register pair.
  - **encoder (the real bug)** — `I64Ldr`/`I64Str` used `addr.base + offset`
    and **ignored `addr.offset_reg`**, emitting `[R11 + offset]` and **dropping
    the address operand**: `ld64(16)` read `mem[0]`, not `mem[16]` (same class
    as #206). The new `i64_effective_base` materializes `ADD.W ip, base, index`
    then loads/stores via `[ip, #off]`/`[ip, #off+4]`. Non-indexed (frame) i64
    access keeps the plain `[base, #off]` form → byte-identical.

  **Falsification:** `ld64(addr)`/`st64(addr)` now read/write `mem[addr]` on
  both the optimized and direct paths (`i64_load_store_372_differential.py`);
  i64-*frame* access and the three frozen oracles stay bit-identical
  (control_step `0x00210A55` 13/13, flight_seam `0x07FDF307`, div_const 338/338;
  `u64_unpack` byte-identical). No fixture uses `i64.load`/`i64.store`.

## [0.11.46] - 2026-06-17

**CORRECTNESS — #369: an op the backend cannot lower now LOUD-SKIPS its
function instead of being silently dropped into a wrong-value miscompile.**

- **#369 / GI-FPU-001 — unsupported decoder ops no longer silently drop**
  (#371): `convert_operator` returns `None` for any operator it can't lower, and
  the caller previously **dropped it silently** — leaving the operand stack wrong
  and the function a silent miscompile (`f32.add(a,b)` lowered to `mov r0,r1`,
  returning an operand instead of the sum; the same `_ => None` line drops
  `memory.copy`). Per the #180/#185 contract, an unsupported op must surface
  loudly. `FunctionOps` now carries `unsupported: Option<String>`;
  `decode_function_body` records the first value-affecting op that decodes to
  `None` (everything except the intentional `Nop`/`Unreachable`); and the
  compile loop **loud-skips** a flagged function (warning naming the op + symbol
  absent → a caller gets a link error), reusing the #168 `skipped_funcs` path. An
  all-skipped module errors loudly rather than emitting an empty object. Covers
  scalar f32/f64 (#369, jess AFD-024/AFD-008), bulk-memory (`memory.copy`/
  `fill`), and any other decoder-dropped value-affecting op — the honest interim
  until real VFP (GI-FPU-002) and bulk-memory lowering land.

  **Falsification:** a module whose only function uses a scalar `f32`/`f64` op
  (or `memory.copy`) no longer produces an object containing that function — it
  is reported skipped and absent. A pure-integer module is byte-identical to
  before: the three frozen oracles stay bit-identical (control_step `0x00210A55`
  13/13, flight_seam `0x07FDF307`, div_const 338/338); no fixture uses floats.

## [0.11.45] - 2026-06-14

**ON-TARGET SHIPPABILITY — gale #354: a high-offset init segment no longer
defeats the `.bss` split. Native-pointer mixed-memory modules (`stack`/`msgq`
decides) ship a bounded `.data` instead of a 64 KiB PROGBITS blob.**

- **#354 — per-region `.bss`/`.data` split for high-offset init segments**
  (#356): the #345 zero-init split was binary
  (`split_linmem_bss = native_layout.is_some() && data_segments.is_empty()`), so
  ANY initialized `(data)` segment fell to the one-PROGBITS arm. A small
  `.rodata` const at a HIGH linmem offset (gale's `stack_push`: a 12-byte
  `0xfffffff4` = -12/-ENOMEM at offset 65536, above the 64 KiB shadow stack)
  dragged the whole zero gap into a **65552-byte PROGBITS `.data`**
  (MCU-unshippable; `msgq` was 65556). `build_relocatable_elf` now splits the
  mixed case PER REGION using per-region **symbols**: the zero reservation is a
  NOBITS `.bss` (`__synth_wasm_data`); each init segment is packed into a small
  PROGBITS `.data` under its own `__synth_wasm_seg_K`; and every
  `__synth_wasm_data + C` static reloc whose addend `C` lands in segment K is
  retargeted to `__synth_wasm_seg_K + (C - seg_off_K)` — both the symbol AND the
  in-place REL addend word in `.text` (`R_ARM_ABS32` is `S + A`). Per-region
  *symbols* (not just sections) let the linker place the sections
  independently — a single base symbol + selector-baked addends can't span the
  link gap (the fragility the #345 code comment deferred). The selector is
  untouched. **Safe-by-construction gate:** the split fires only when every init
  segment sits at offset `>= wasm_data_base` (the SP-global init — the exact
  static-vs-frame boundary the selector already uses) AND every
  `__synth_wasm_data` reloc is the retargetable `Abs32` form; otherwise it falls
  back to the one-PROGBITS arm (fat but always correct, never mis-addressed).
  Measured on the `high_offset_init_segment_354` repro: `.data` **65552 → 16
  bytes**, `.bss` 65548 NOBITS; the reloc retargets to `__synth_wasm_seg_0` with
  the in-place addend rewritten 65544 → 8. This is the mixed-case deferred in the
  #345 comment coming due — NOT a v0.11.44 regression; #350 just made
  `stack_push` compile far enough to expose it.

  **Falsification:** wrong if a native-pointer module with a `(data)` segment at
  offset `>= wasm_data_base` still emits a 64 KiB PROGBITS `.data`; or if the
  retargeted symbol/addend mis-resolves the const (the `native_pointer_shadow_stack`
  differential would drop below ORACLE PASS). The non-mixed paths stay
  byte-identical: `control_step` (non-native, `0x00210A55`) and
  `native_pointer_bss` (the #345 all-zero NOBITS `.bss` shape) compile to the
  same SHA with/without the change; the four frozen differentials (control_step
  `0x00210A55`, flight_seam `0x07FDF307`, div_const 338/338, mutex_pressure)
  stay green. **Closing gate is gale's on-target run** — `stack`/`msgq` `.data`
  bounded + `stack_pop` shim+silicon end-to-end, to run when this tags; synth-side
  is not marked verified alone.

## [0.11.44] - 2026-06-14

**ENCODER ROBUSTNESS — gale #350: out-of-range `ADD #imm` now lowers instead of
failing the whole function (and the lowering is panic-free under fuzz).**

- **#350 — lower out-of-range `ADD #imm` to `MOVW(/MOVT)+ADD-reg`** (#351):
  `encode_thumb32_add_imm` returned `Err("ADD immediate too large for single
  instruction")` for any `imm > 0xFFF`, so a function using the indexed-address
  path `ADD ip, base, #off` with `off > 0xFFF` (e.g. `i32.store offset=70000`,
  as in gale's struct-return `gale_k_stack_push_decide`) failed to compile —
  emitting an empty object. The encoder now materializes the immediate into a
  scratch register (`MOVW ip,#lo16; MOVT ip,#hi16; ADD.W rd, rn, ip`, MOVT
  skipped when `imm ≤ 0xFFFF`), picking the scratch so it never aliases `Rn`
  (`rd` when `rd != rn`, else `R12`). Size-probe-consistent: the byte length
  depends only on `imm` and `rd==rn`, so the twice-encoded function agrees. The
  `#180`/`#185` "encoder produces a legal sequence, never asserts" class.
- **#350 follow-up — `rd==rn==R12` returns `Err`, not a panic** (#352): the
  lowering's in-place scratch is `R12`, which the `encoder_no_panic` fuzz harness
  can alias by feeding `Add{rd=R12, rn=R12, imm>0xFFF}` (arbitrary registers).
  An interim `debug_assert!` documenting "scratch ≠ Rn" therefore *panicked* under
  the fuzz's debug-assertions profile, breaking the Ok-or-Err contract. Replaced
  with a real `return Err` — the only register configuration the lowering cannot
  serve (no free scratch). Real codegen never emits `rd==rn==R12` (R12 is
  non-allocatable), so this is a **no-op for emitted code**: the #350 repro
  compiles to the same SHA256 with and without the guard. Fuzz: 2.46M execs,
  no panic.

  **Falsification:** wrong if `synth compile` of a wasm function with a
  `≥0x1000`-byte static offset (`scripts/repro/add_imm_large.wat`) emits an empty
  object or an address-truncated store (`add_imm_large_differential.py` would
  drop below 8/8 vs wasmtime); or if `cargo +nightly fuzz run encoder_no_panic`
  panics on any input. The four frozen behavior differentials (control_step
  0x00210A55, flight_seam 0x07FDF307, div_const 338/338, mutex_pressure) stay
  **byte-identical** — the change only adds a previously-erroring lowering path
  and an adversarial-only `Err` guard.

## [0.11.43] - 2026-06-14

**ON-TARGET SHIPPABILITY — gale #345: dissolved `--relocatable` objects are now
MCU-shippable and link-survivable (both fix steps bundled).**

- **#345 step 1 — zero-init wasm linmem → `.bss`** (#347): a dissolved
  `--relocatable --native-pointer-abi` object emitted the entire wasm
  linear-memory reservation as a SHT_PROGBITS `.data` section — ~64 KB of
  mostly-zero bytes, a non-starter on a 128 KB-RAM MCU. Now the zero-init
  reservation rides a SHT_NOBITS `.bss` (zero file bytes; the host loader zeroes
  it, preserving wasm zero-init semantics), with only the materialized
  `__synth_globals` slots in a tiny PROGBITS `.data`. Initialized `(data)`
  segments stay PROGBITS. Measured on the dissolved `k_mutex_unlock`: `.data`
  **65548 → 4 bytes**.
- **#345 step 2 — link-survivable linmem addressing** (#348): the
  `__synth_wasm_data`/`__synth_globals` addresses were loaded with inline-immediate
  `MOVW`/`MOVT-ABS` (`R_ARM_MOVW_ABS_NC`/`MOVT_ABS`), whose instruction-immediate
  form gets mangled into an undefined instruction when linked into a large Zephyr
  image (G474RE USAGE FAULT). Replaced with a **literal-pool load** — `LDR rX,
  [pc, #off]` from a `.text` word carrying `R_ARM_ABS32` (which `ld`/bfd patches
  in a data word and survives a large multi-object link). Mutex object: **22
  inline `MOVW/MOVT-ABS` → 0; 11 link-survivable `R_ARM_ABS32`**. (A new
  `LdrSym` literal-pool op, wired through the encoder + reg_effect; a defensive
  `func_base % 4 == 0` assert makes the imm12 alignment coupling explicit.)
  Together these unblock the 51 struct-return decide drop-ins + jess PR #60.
  The four frozen differentials (control_step 0x00210A55, flight_seam
  0x07FDF307, div_const 338/338, mutex_pressure) stay **byte-identical** (the
  whole change is gated on `--native-pointer-abi`).

  **Falsification:** wrong if a dissolved `--native-pointer-abi --relocatable`
  object still carries a 64 KB PROGBITS `.data` or any inline
  `R_ARM_MOVW_ABS_NC`/`MOVT_ABS` against `__synth_wasm_data`; or if gale's
  G474RE `mutex_api` (`CONFIG_GALE_WASM_LTO_MUTEX=y`) still links to a USAGE
  FAULT. (Reloc-shape + value-differential verified in-tree; gale's silicon
  link-test is the final gate.)

## [0.11.42] - 2026-06-14

**IF/ELSE-WITH-RESULT RECONCILIATION BUG-FIX — gale #313: asymmetric arms
silently miscompiled (then-path returned garbage); now fixed.**

- **if/else-with-result register reconciliation** (#313): `select_with_stack`'s
  `If`/`Else`/`End` lowering tracked the operand stack textually through both
  arms with no checkpoint at `If`, no restore at `Else`, and no reconciliation at
  `End`. For an `if (result …)` with asymmetric arms the two arms' results piled
  onto the vstack and `End` read the top (the else-arm's register)
  **unconditionally**, so the then-path — which branches over the else-arm —
  returned a register it never wrote (silent wrong-code, the #311/#331 class).
  Fix: checkpoint the vstack depth at `If`; at `Else` capture the then-arm's
  result registers and reserve them across the else-arm (reproducing the buggy
  code's incidental on-vstack protection, which is what keeps register-symmetric
  if/else byte-identical); at `End` reconcile the else-arm's result into the
  then-arm's register with a `MOV R_then, R_else` on the else path, emitting
  **nothing** when the arms already agree. No decoder/enum change — the result
  arity is observable from the vstack depth. A spilled or width-mismatched arm
  returns the ladder-recoverable exhaustion `Err` (retried/skipped, never
  miscompiled). Regression fixture `scripts/repro/u64_unpack_if.wat` +
  differential (`check_call(3,4) = 8`, was 0); the four frozen differentials
  (control_step 0x00210A55, flight_seam 0x07FDF307, div_const 338/338,
  mutex_pressure) stay **byte-identical** (none contains an `if`-with-result).

  **Falsification:** this fix is wrong if a re-decode of any `if (result …)` with
  asymmetric arms still shows `End`/return reading the else-arm's register on the
  then path, or if `check_call(3,4)` on `u64_unpack_if.wat` returns anything but
  8 on silicon. (The RISC-V selector has the same gap — tracked as #343, not
  fixed here.)

- **CI: `std::hint::black_box`** (#344): criterion (bumped to 0.8.2 in #339)
  deprecated `criterion::black_box`; stable-clippy's `-D warnings` then failed
  the synth-opt bench on every PR. Imported `black_box` from `std::hint`.

## [0.11.41] - 2026-06-13

**SPILL-SLOT COLLISION BUG-FIX — gale #331: dissolved `k_mutex_unlock`
silently miscompiled into a silicon deadlock; now fixed.**

- **Spill-slot / param-home collision** (#331): on a function with no i64
  (`has_i64 == false`), `compute_local_layout` set `i64_spill_base` to the same
  offset where the `#204 param_slots` are appended, so the i64 spill pool
  **aliased** the param home slots. `restore_caller_saved`'s call-result park
  called `spill.alloc()` without the `area_reserved` guard the arg-move-cycle
  resolver already used, parking `z_unpend_first_thread`'s result onto the live
  mutex-ptr arg's home slot — the no-waiter `lock_count = 0` store then reloaded
  the clobbered slot and wrote `linmem[0+12]` instead of `mutex+12`, deadlocking
  the G474RE (`owner=0, lock_count=1`). Fix: mirror the resolver's
  `area_reserved` guard at the result-park, so the first pass returns the
  ladder-recoverable exhaustion `Err` and the backend retry reserves the i64
  pool — relocating the param home slots above it so the park is non-aliasing
  and the function compiles **correctly** (not skipped). Verified on gale's exact
  committed module (`scripts/repro/synth-331/`): kill-criterion satisfied
  (no-waiter `lock_count` base = mutex pointer), all frozen differentials
  bit-identical. Regression test `synth_331_call_result_not_parked_on_live_param_home_slot`.
- **Multi-value-call × select regression lock** (#329/#330): the minimal
  reproducer + 3 discriminating controls committed as
  `tests/fixtures/multivalue_call_select/`; the multi-value-return ABI itself is
  tracked as VCR-SEL-003 (the selector still cleanly *skips* that shape).
- **VCR-RA-003 validator completeness gate broadened** (#332): the real-codegen
  zero-validator-rejects gate now spans the full ARM frozen suite (32 functions
  / 57 segments across 10 fixtures, was 3); the ≤5% decline kill-criterion is
  now asserted explicitly. Records the v-next "validate slot non-aliasing"
  extension (the layer #331 lived in).

## [0.11.40] - 2026-06-11

**THE ALLOCATOR ACCEPTANCE RELEASE — VCR-RA-001's five criteria are all met,
and gale's k_mutex_unlock lane unblocks (#242, #326).**

- **i64 pair-spill via param frame-backing** (#325): the last acceptance
  criterion closes. The true pair-exhaustion blocker was pinned param home
  registers (no stack spill can free them); a third retry-ladder rung forces
  the proven #204 param frame-backing onto call-free functions, after which
  a consecutive pair always exists (pigeonhole over the freed pool). Ladder:
  default -> spill-only (#320) -> spill+param-backing, each rung triggered
  only by its predecessor's exact error — bit-identity stays structural.
  NEW high-pressure-i64 lane: hard Err on v0.11.39 -> 6/6 vs wasmtime.
- **Arg-move cycles via the parallel-move resolver** (#327, gale #326): the
  call-marshal cycle-breaker no longer demands a callee-saved register —
  VCR-RA-004's resolver (v0.11.38) breaks cycles via a stack-scratch cell
  when registers are saturated. This unblocks the dissolved k_mutex_unlock
  (gale's exact error reproduced on main by the committed mutex_pressure
  lane; 7/7 vs wasmtime on the fix) AND killed a latent wrong-code bug: the
  old cycle-breaker miscompiled genuine 2-swaps (duplicated a value).
- **VCR-RA-001 status: implemented.** All five criteria verified: no
  hard-fail on high-pressure i32 AND i64 modules; fixtures bit-identical
  through six releases; cycles equal-or-better on the G474RE (gale); the
  v0.11.20 cost-gate revert EXECUTED (#322); the backward-dataflow validator
  guarding every re-allocated segment (#323). Honest bounds: the 8-slot
  spill pool, stack-passed params, the R8-pair/i64-param class (tracked).

Falsification: wrong if gale's mutex lane fails on silicon (native ref 124),
any previously-compiling module's bytes change, or any pressure lane
disagrees with wasmtime.

## [0.11.39] - 2026-06-11

**The assurance carrier: a backward-dataflow translation validator now guards
every re-allocated segment (#242, VCR-RA-003 v1) — and the v0.11.20 cost-gate
is deleted (VCR-VER-001 executed).**

- **Allocation validator** (`validate_segment_rewrite`, Rideau/Leroy CC'10
  style): every segment rewrite by the default-ON re-allocation pass must
  PROVE dataflow preservation — backward lockstep walk, equation sets
  (defs discharge, uses impose, entry must be identity vs the pass's input
  pinning) — or the segment falls back to original bytes. On first contact
  with production output it caught a real latent hazard (live-out pinning
  pins the last RANGE, not the register's exit VALUE) — benign at function
  returns (principled AAPCS scratch exemption), mechanically rejected with
  safe fallback mid-function until cross-segment liveness lands. Evidence:
  98.0% seeded-mutant kill (196/200; survivors are the documented dead-def
  equivalence class), 0 validator rejects on real fixtures, fixtures
  cmp-bit-identical.
- **The v0.11.20 reciprocal-mult cost-gate is DELETED** (#322): reverting
  proved byte-identical on every frozen fixture (the pressure vanished under
  accumulated improvements) and the guarded case is covered by v0.11.38's
  spill-on-exhaustion retry. The first greedy patch removed under the VCR
  program's exit criterion — allocation failures at the reciprocal-multiply
  now propagate to the retry instead of degrading to UDIV.

Falsification: wrong if the validator accepts a rewrite that changes observable
behavior (watched by the differential lanes + 98% mutant kill), or if any
previously-compiling module's bytes change (all fixtures sha-verified).

## [0.11.38] - 2026-06-11

**The first register-exhaustion hard-fail becomes recoverable
(#242, VCR-RA-001 steps 3b-lite + 4 substrate).**

- **Spill-on-exhaustion retry**: when `alloc_temp_safe` would hard-fail
  ("register exhaustion: all allocatable registers are live on the stack"),
  the function is re-selected with spilling enabled — the deepest
  stack-resident value moves to a frame slot (existing #171 `Spilled`
  reload-on-pop machinery) and selection continues. Bit-identity for every
  currently-compiling function is STRUCTURAL: the unmodified first pass runs
  for everyone; only the exact exhaustion error triggers the fresh-selector
  retry (which also forces the spill-area reservation that i32-only frames
  lacked). Honest bound: 8 spill slots cap simultaneous spills; the i64
  consecutive-pair and call-result hard-fail sites remain (next increments).
- **Cycle-safe parallel-move resolver** (`synth_synthesis::parallel_move`,
  VCR-RA-004): chains leaf-first, cycles broken via move-set-filtered scratch
  or a self-bracketing stack-scratch pair; property-tested across 6000
  deterministic sequentializations + directed swap/cycle cases with a
  structural size bound. Pure substrate for upcoming spill/reload insertion.
- NEW committed oracle: `scripts/repro/high_pressure_i32.wat` +
  unicorn-vs-wasmtime differential — hard `Err` on v0.11.37, compiles and
  passes 6/6 on this release.

All fixtures sha256-identical to v0.11.37; differentials PASS (13/13,
338/338, 0x07FDF307). gale's v0.11.36/37 scorecard verified everything
shipped (filter −8 cyc, #311 closed on silicon, #237 sizing confirmed).

Falsification: wrong if any previously-compiling module's bytes change, or
the high-pressure lane disagrees with wasmtime. The reciprocal-mult
cost-gate revert experiment (VCR-VER-001 evidence) is now runnable.

## [0.11.37] - 2026-06-11

**RV32 i64 locals + the per-op register-aliasing fix the behavioral oracle
caught (#312) — the packed-u64 verified-decide pattern is now correct on BOTH
lanes.**

- **RV32 i64 locals**: 8-byte (8-aligned) frame slots; `local.get/set/tee`
  emit two `lw`/`sw` (lo at off, hi at off+4) using the existing pair
  convention; call results from i64-returning callees are tagged as the
  `a0:a1` pair via the shared decoder result tables (#311); width inference
  reused from `synth_synthesis::infer_i64_locals` (now `pub`). i64 params
  stay fail-loud `Unsupported` (the psABI pair-register convention is its own
  increment).
- **Per-op alloc pin scope** (the real find): under the lowest-free allocator
  (#231), back-to-back `alloc_temp` calls within ONE wasm op's expansion
  returned the SAME register — every i64 pair collapsed to a single reg
  (`sw t0,0(sp); sw t0,4(sp)`), and popped operands lost clobber protection
  (the #232 class, generalized). `pop_any` now pins its operands and
  `alloc_temp` pins its grants for the duration of the op; targeted unpins
  keep worst-case pressure ≤ 11 of 13 pool registers.
- NEW committed oracle: `scripts/repro/u64_unpack_riscv_differential.py`
  (unicorn vs wasmtime) — 4/4 FAIL before the pin-scope fix, 4/4 PASS after;
  compile-only gating would have shipped the wrong code.

All four existing RV32 differentials PASS (controller_step, filter_axis,
signed-div-const, control_step); ARM fixtures cmp-bit-identical to v0.11.36;
175/175 backend-riscv tests.

Falsification: wrong if gale's RV32 funccheck lane disagrees with wasmtime on
the u64 family or any RV32 baseline regresses. Known + filed separately:
pre-existing `i64.div_s/rem_s` sign clobber (#317, probe staged).

## [0.11.36] - 2026-06-11

**Four silicon blockers in one tag: the allocator goes default-ON, the mutex
shadow-stack works, and the entire packed-u64 verified-decide pattern is
correct (#209/#237/#311, VCR-RA-001 step 3a).**

- **Range re-allocation DEFAULT-ON** (#309): the value-range re-colouring pass
  (wiring step 3a) is on for every compile after gale's on-target gate cleared
  it (byte-identical on flat_flight/controller/control_step, cycle-neutral +
  smaller where it fires). Opt out with `SYNTH_RANGE_REALLOC=0`; stats via
  `SYNTH_REALLOC_STATS=1`.
- **Dead callee-saved-save elimination** (#309): prologue/epilogue save lists
  shrink to the callee-saved registers the re-allocated body still touches
  (leaf-only, SP-untouched, even-count-padded) — `push {r4-r8,lr}` overhead
  (~12 cyc on a 37-cyc leaf) removed where the body packs into low registers.
- **Native-pointer ABI: materialized global slots + used-extent sizing**
  (#310, gale #237): every defined global lives at `__synth_globals + idx*4`
  in `.data`, initialized from the wasm global section — `global.set` is a
  real store (the old promotion DROPPED stores to the shadow-stack pointer),
  and the SP global starts at the wasm-ld stack top instead of 0 (the
  0xFFFFFFF4 bus fault). The region is sized to the USED extent (data end /
  stack top / layout globals / static addends) instead of declared 64 KiB
  pages: 131072 B -> ~4 KiB for gale's 830-byte module.
- **i64 pair correctness, all three legs** (#310, gale #311): (1) call results
  are pair-tagged (decoder result-type tables -> liveness sees r1, constants
  can no longer materialize into the live u64 pair; i64-local inference models
  call widths so both halves spill); (2) the encoder's I64SetCond/I64SetCondZ
  high-rd MOVS->CMP transmutation is fixed with 32-bit MOV.W/CMP.W — closing
  STPA hazard H-CODE-9; (3) the return epilogue moves BOTH halves of an i64
  result into r0:r1 (lo-first, safe for every consecutive pair).

Falsification: this release is wrong if gale's staged lanes disagree — the sem
unicorn check (count 0->1) and gmutex oracle on the G474RE are the decisive
gates, plus cycle-neutrality on the rebaselined suite (241/150/151/37). New
committed oracles: u64_unpack(+inlined).wat differentials,
native_pointer_shadow_stack differential, test_311_* + shrink_saves_* tests.

## [0.11.35] - 2026-06-09

**In-place select + spill-cost ranking — the first VCR codegen-quality release
(#209/#242, VCR-SEL-002).**

- **In-place select (#283):** the stack selector's `Select` lowering reuses
  `val2`'s register as the destination when `val2` is a consumed temp (not a
  live param, distinct from cond/val1), eliding the `EQ` "keep val2"
  conditional move — one `IT;MOV` per qualifying select instead of two, which
  is what native emits for a clamp `(x>k)?k:x`. Falls back to the fresh-dst
  two-move form when the guards don't hold (#193 param-clobber class).
  Measured `.text`: control_step 378→354 B (−6.3 %), flight_seam inlined
  1058→1020 B (−3.6 %), flat 1294→1244 B (−3.9 %). All four differential
  fixtures RESULT-identical (control_step 13/13 `0x00210A55`, flight_seam
  inlined+flat `0x07FDF307`, div_const 338/338).
- **Spill-cost ranking (#285, VCR-RA-001 wiring step 2):** the Chaitin/Briggs
  colourer picks optimistic spill candidates by cost/degree (cost = def+use
  occurrence count) instead of degree-only; the uncosted API reproduces the
  historic choice exactly. Pure and unwired — fixture ELFs bit-identical.
- **Allocator substrate (#279–#281, unwired/flag-gated):** SelectMove/Select
  modeled in `reg_effect`; allocator driver + `SYNTH_SHADOW_ALLOC` shadow
  pass; const-CSE rematerialization-avoidance behind `SYNTH_CONST_CSE`.
- **VCR traceability (#282, #284):** VCR-SEL-002/VCR-RA-002 filed;
  tool-qualification top-of-V (VCR-TQ-001/002: DO-178C/ISO 26262/IEC 61508/
  EN 50128 classification + evidence pillars); release-plan tags
  (`release-vX.Y`, queryable via `rivet list --filter`).

Falsification: this release is wrong if any module produces a different
*result* than wasmtime where `val2`'s register was still needed after a select
— watched by the four differentials and gale's on-target baselines
(filter_axis 37 / control_step 158 / flat_flight 255 / controller_step 162).

## [0.11.34] - 2026-06-05

**Un-wire the default-on `mul`+`add`→`mla` fusion — it regresses on-target until
the allocator lands (#277).**

The fusion (v0.11.32, #257) correctly fires on the real `flat_flight`, but gale
measured a **+2 cyc on-target regression** on the G474RE (255 → 257 cyc), stable
across re-measures, even though it removes 2 instructions and the seam stays
`0x07FDF307`. Root cause: over the greedy single-pass selector, folding
`mul rM,..; add rD,rM,rX` → `mla` **extends the live ranges of the mul inputs**
to the mla point, and the added register pressure costs more than the
single-cycle `MLA` saves. The transform is **register-allocation-coupled** —
net-positive only once a spill-aware allocator chooses registers (VCR-RA-001,
#272).

- **Fix:** remove the default-on wiring in `arm_backend`. `fuse_mul_add` stays as
  fully-tested infrastructure in `synth_synthesis::liveness`, to be re-wired
  *with* the allocator (where it pays off), per the wiring design note.
- **Restores** `flat_flight` to the pre-fusion v0.11.31 codegen (mul 4 / mla 0 /
  170 instr / 255 cyc). All three differential fixtures result-identical
  (`control_step` 0x00210A55, `flight_seam` 0x07FDF307, `div_const` 338/338).

**Lesson (gale's, recorded):** a register-pressure-affecting transform needs an
**on-target / allocator-aware** gate, not a byte-count gate — `1891→1819 B` read
as a win while silicon cycles regressed.

**Falsification:** wrong if `flat_flight` is not byte-identical to v0.11.31, or
any fixture differential diverges.

## [0.11.33] - 2026-06-05

**Whole-reachable-graph closure now follows `call_indirect` into table functions
(#275, foundation — see the honest scope note).**

`--all-exports` compiled the closure of the exports over **direct** `call`
(#235), but a function reached only through `call_indirect` (a table entry) was
invisible to that closure and left out of the ELF — so a module that dispatches
through a function table is not self-contained.

- **Decoder:** parse the Element section (`elem_func_indices` on `DecodedModule`)
  — the function indices that populate the table, i.e. the possible
  `call_indirect` targets. Empty for modules with no element section, so their
  output is byte-identical.
- **Closure:** `reachable_from_exports` now unions in every table function once a
  reachable function performs a `call_indirect` (a sound over-approximation —
  any table entry could be the dynamic callee), then keeps following their direct
  calls transitively. Verified on a minimal indirect-call module: the
  call-only-via-table target is now compiled into the object (was absent).
- **Behavior-frozen:** the three differential fixtures stay result-identical
  (`control_step` 0x00210A55, `flight_seam` 0x07FDF307, `div_const` 338/338) —
  they use no element section, so the closure is unchanged.

**Scope / known remaining (not in this release).** This lands the *reachability*
half. `call_indirect` **dispatch** in the `select_with_stack` (`--all-exports`)
path is still incomplete: the indirect call is currently dropped during
selection, and the encoder's table-base expansion uses R11 — which collides with
synth's R11 = linear-memory-base ABI. So a module using indirect dispatch now has
its table functions *present* in the ELF but the indirect call itself is not yet
wired end-to-end. Modules using only **direct** calls are fully self-contained.
Tracked for a follow-up.

**Falsification:** wrong if a module using only direct `call` still omits a
reachable internal callee, or if any fixture differential diverges.

## [0.11.32] - 2026-06-05

**`mul`+`add` → `mla` fusion now fires on the real `flat_flight` (#257 follow-up).**

The fusion shipped in v0.11.31 but fired **zero times** on gale's deployed
`flat_flight` object (`mul=4, mla=0`, byte-identical to pre-fusion). Root cause:
the soundness check `used_elsewhere` scanned the **whole function** for any read
of the mul-result register — but the single-pass allocator *reuses* that register
(`r8`) for unrelated later values, and the reads of those reincarnations falsely
blocked every fusion.

- **Fix:** replace the whole-function scan with a **precise live-range check** —
  the mul result must be dead after the add until the register is next redefined.
  Reads of a later, unrelated value in the same physical register no longer block
  the fusion. (Commutativity was already handled; gale's guess was a red herring —
  the bug was liveness precision.)
- **Measured on the real object** (`flat_flight.loom.wasm`, `cortex-m4
  --relocatable`): `mul 4 → 2`, `mla 0 → 2`, `170 → 168` instructions. The two
  filter products (`gyro*980`, `accel*20`) now fuse as intended.
- **Behavior-frozen:** all three differential fixtures result-identical
  (`control_step` 0x00210A55, inlined+flat `flight_algo` **0x07FDF307 with the
  fusion firing**, `div_const` 338/338).
- Removes the now-dead `op_may_use` helper; adds a regression test pinning the
  register-reuse pattern (`mul r8; add r2,r5,r8; movw r8,#980; mul r2,r7,r8`).

**Falsification:** this release is wrong if gale's G474RE reflash shows
`flat_flight` cycles *not* decreasing, or any fixture differential diverging from
the hashes above.

## [0.11.31] - 2026-06-05

**gale codegen pass: a load/store correctness fix + two `flat_flight` instruction-selection wins (#257/#258/#259).**

Three gale-reported items from the wasm-cross-LTO silicon work, all behavior-frozen
against the differential fixtures (`control_step` 0x00210A55, inlined+flat
`flight_algo` 0x07FDF307, `div_const` 338/338 — all result-identical).

- **Load/store `imm12` offset bounds check (#259, correctness).** The eight
  thumb32 load/store immediate-offset encoders masked `offset & 0xFFF` and emitted
  unconditionally — for `offset >= 4096` the access silently targeted the wrong
  address. They now error (forcing register-offset addressing), closing the
  load/store sibling of the #253/#255 silent-miscompile class. Defensive: the
  selector already materializes large offsets, so no live breakage.
- **`cmp`/`cmn` immediate folding (#258, lever #3).** A compare against a constant
  bound now folds into `cmp a, #C` (positive) or `cmn a, #|C|` (negative) instead
  of materializing the bound into a register — the int8 clamps cost 18 IT-blocks
  vs native's 6.
- **`mul` + `add` → `mla` fusion (#257, lever #2).** The flight filter's
  `gyro*980 + accel*20` lowered as separate `mul` then `add`; it now fuses to a
  single `mla`. New `ArmOp::Mla` + a liveness-driven, control-flow-sound fusion
  pass (`fuse_mul_add`: fires only when the mul result is read solely by the add).
  Measured: `flat_flight` text 1891 → 1819 bytes (~18 muls fused), `flight_seam`
  still 0x07FDF307 with the fusion firing.

**Falsification:** this release is wrong if a load/store with `offset >= 4096`
emits a truncated (wrong) address instead of erroring, or if any `mul;add`
fusion / `cmp`/`cmn` fold changes a frozen differential's result. Verified: all
three fixtures result-identical; the fusion's measured byte delta lands only on
the filter sites; new encoder/fusion unit tests cover the bounds + soundness
declines.

## [0.11.30] - 2026-06-05

**Self-contained native-pointer ABI: register-promote the stack-pointer global so a dissolved leaf seam runs with no host runtime (#237).**

v0.11.29 made wasm *statics* base-independent under `--native-pointer-abi`, but a
real loom-dissolved seam (gale's `mutex_m.loom.wasm`) also reads its **stack
pointer** from a wasm global — `(global $__stack_pointer (mut i32) 65536)` — and
synth lowered `global.get`/`global.set` as `[R9, idx*4]`, a load from a globals
table that a runtime is expected to populate. A drop-in object has no such
runtime, so `R9` is garbage and the stack mis-addresses.

**Fix (opt-in `--native-pointer-abi`):**
- The decoder now captures each global's `i32.const` initializer + mutability
  (previously discarded).
- The CLI identifies the stack-pointer global (mutable `i32` whose init is a
  plausible stack top) and threads it through `CompileConfig`.
- The selector register-promotes it: `global.get $sp` materializes
  `__synth_wasm_data + init` (MOVW/MOVT) — the real stack top — and frame
  arithmetic carries that base, so SP-relative loads become true memory
  accesses. `global.set $sp` is dead in a leaf, balanced function and is
  dropped. The SP init doubles as the static-data base that separates pointer
  consts (`>= base`, e.g. a `&static_spinlock` call arg → relocated) from
  frame-size scalars (`< base`, e.g. `i32.const 16` → plain immediate).

**Falsification:** this release is wrong if, for a leaf host-pointer seam compiled
with `--native-pointer-abi`, the emitted object retains any `R9`-relative globals
access, or a frame-size constant is emitted as a `__synth_wasm_data` relocation.
Verified on `mutex_m.loom.wasm`: 12 `__synth_wasm_data` MOVW/MOVT relocations
(SP read + every spinlock pointer arg), **0 R9 references**, all imports +
internal callees proper `THM_CALL` relocs. Frozen `control_step` fixture stays
bit-identical (13/13, ORACLE PASS) — every new path is gated behind the flag.

---

**Verified-codegen infrastructure (VCR-*) — constant-immediate folding + a class of latent encoder miscompiles fixed (epic #242).**

The verified-codegen roadmap (`artifacts/verified-codegen-roadmap.yaml`) began
landing incrementally. This release adds the constant-immediate-folding family
and — found via the roadmap's *verify-before-transform* discipline — fixes a
class of latent silent miscompiles in the Thumb-2 data-processing immediate
encoders.

- **Constant-immediate folding:** `i32.and`/`or`/`xor` fold a constant operand
  `0..=0xFF`, and `i32.add`/`sub` a constant `0..=0xFFF`, directly into the
  instruction immediate, dropping the `movw` materialization (#250/#252/#254).
  Fires on real code (`control_step`'s frame `sub #16`), differentials
  result-identical.
- **Analysis foundation:** register def/use + liveness + dead-store /
  redundant-const detection (`crates/synth-synthesis/src/liveness.rs`, #243/#245)
  — pure analysis, the basis for the upcoming spill-capable allocator.

**Encoder correctness (latent silent-miscompile class, Ok-or-Err):**
- `ORR`/`EOR` immediate emitted a silent `0xBF00` NOP instead of the operation
  (#251).
- `ADD`/`SUB` immediate `>= 0x100` (incl. `add sp, #frame`) silently
  mis-encoded — `#256` became `#0`, **corrupting the stack of any function with a
  ≥256-byte frame**. Now uses ADDW/SUBW (T4) for `0x100..=0xFFF`, errors beyond
  (#253).
- `CMP`/`ADDS`/`SUBS` immediate packed raw bits without ThumbExpandImm — a
  comparison/arithmetic against the wrong constant. Now share a correct
  `try_thumb_expand_imm` reverse-encoder and error on un-encodable values,
  forcing register materialization (#255).

**Falsification:** this release is wrong if any Thumb-2 data-processing immediate
encoder (`AND`/`ORR`/`EOR`/`ADD`/`SUB`/`CMP`/`ADDS`/`SUBS`) emits bytes that
decode to a value other than the requested immediate, or emits a NOP/silently
wrong instruction instead of erroring on an un-encodable immediate. Verified:
`try_thumb_expand_imm` round-trips the modified-immediate patterns; `add sp,#256`
→ `0d f2 00 1d` (ADDW), not `#0`; the three frozen differentials
(`control_step` 0x00210A55, inlined+flat `flight_algo` 0x07FDF307, `div_const`
338/338) stay result-identical across every change.

## [0.11.29] - 2026-06-04

**`--native-pointer-abi`: wasm statics as base-independent `.data`, so host-pointer drop-ins work on silicon (#237).**

A loom-dissolved host-pointer primitive (e.g. `z_impl_k_mutex_unlock`) mixes two
memory-access classes that need different base treatment, but synth lowered both
as `[linmem_base + addr]`:
- a **host `*ptr` arg** (a real kernel pointer) needs `base = 0` for a native
  deref (`[0 + ptr] == [ptr]`), set by the caller's trampoline; and
- a **function-static** (a wasm-resident `static`, e.g. a `k_spinlock`) at a
  compile-time-const address needs `base = &(placed wasm data)`.

`base` can't be both, so with the `base=0` trampoline the static resolved to the
raw wasm offset as an absolute address and MPU-faulted on the nucleo_g474re
before producing output.

**Fix (opt-in `--native-pointer-abi`):** under the flag, a const memory address
**anywhere in the wasm linear memory** is a static and is addressed
**base-independently** — the whole linear-memory minimum is emitted as one
RAM-resident region (a writable `.data` when there is initialized data, else a
`.bss`/NOBITS — no flash cost), with a `__synth_wasm_data` section-base symbol,
and the access materializes `__synth_wasm_data + addr` via `R_ARM_MOVW_ABS_NC` /
`R_ARM_MOVT_ABS` relocations (new `ArmOp::MovwSym`/`MovtSym`; `CodeRelocation`
gains a `RelocKind`). This covers **both** initialized `(data)` statics **and
zero-init/BSS** ones — a `static k_spinlock lock;` is zero-init (no `(data)`
segment), the common kernel case. Runtime (host-pointer) addresses — beyond the
linear memory — keep the `[R11=0 + addr]` native deref. The two coexist in one
function (the mutex: host `k_mutex*` **and** its `static lock`).

- **Opt-in → frozen by default.** Without the flag the base-relative
  `[R11+const]` path is unchanged, so the value-in/value-out leaves
  (`control_step`/`flat_flight`) — whose silicon numbers depend on it — stay
  **bit-identical** (all six differential fixtures verified).
- **Object-level proof** (`native_pointer_static.wat`; `arm-none-eabi-readelf`):
  with the flag, `.data` is present (`WA`), `__synth_wasm_data` is a defined
  OBJECT symbol, and the static store carries MOVW_ABS/MOVT_ABS relocations
  against it; the host-pointer load stays base-relative. Without the flag,
  neither appears. Unit test
  `test_237_static_store_is_symbol_relative_under_native_pointer_abi`.

## [0.11.28] - 2026-06-04

**`--all-exports --relocatable` now emits reachable internal callees, not just the exports (#235).**

A loom-dissolved export can retain a non-inlinable internal callee — e.g. a
`core::panicking::panic_fmt` reached from an overflow-checked arithmetic path
that loom correctly declines to inline. Previously `--all-exports --relocatable`
compiled *only* the exported functions, leaving such a callee as an undefined
symbol (`func_N`, `U`) in the ET_REL object, so the host link failed. The only
way to compile a non-export (`--func-index N`) produced an ET_EXEC image with
startup stubs that `ld` rejects — there was no path to a linkable object set.

**Fix:** `--all-exports` now also compiles every internal (non-imported) function
**reachable** from the exports via `call`, transitively (new
`reachable_from_exports`). Each non-exported callee is emitted under its
`func_{index}` symbol — exactly the name an internal `call` relocation already
references — so it resolves within the same object. Imports stay external (the
linker resolves them).

- **Behavior frozen:** a module whose exports call no internal function (every
  current leaf fixture) yields exactly the exports, so output is bit-identical —
  verified across all six differential fixtures (ARM `div_const`/`control_step`/
  `flight_seam`; RV32 `control_step`/`controller_step`/`signed_div_const`).
- **Proof:** for an export calling a non-exported helper, the helper's symbol
  goes from `UND` → `FUNC GLOBAL DEFAULT` in the ET_REL object (`reachable_helper.wat`
  repro; `arm-none-eabi-readelf -s`). Unit tests `reachable_from_exports_*_235`.

## [0.11.27] - 2026-06-03

**RV32 fix: signed-division overflow guard no longer clobbers the dividend (#232).**

A v0.11.26 regression (introduced by the #231 lowest-free allocator). The
`i32.div_s` `INT_MIN / -1` overflow guard pops its dividend/divisor off the
vstack and then allocates scratch registers for the `INT_MIN` and `-1`
comparison constants. Because the popped operands are no longer on the vstack,
`live_regs` did not protect them, and the lowest-free allocator reused the
dividend's register for the `INT_MIN` constant — clobbering it before the guard's
`bne` read it. `filter_axis_decide(1000,100,500)` returned 0 instead of 1088 on
qemu_riscv32 (round-robin in v0.11.25 had marched to a different register and
masked the latent bug).

**Fix:** new `alloc_temp_avoiding(&[Reg])` — the guard materializes its constants
into a register that avoids the (popped-but-live) dividend and divisor. Applied
to both the i32 guard and the i64 `INT64_MIN / -1` guard (the i64 path is not yet
reachable — i64 params/locals are unimplemented — but carries the same latent
defect). Same liveness-across-a-branch-region class as #226.

- **Regression proof:** new `scripts/repro/signed_div_const.{wat,wasm}` +
  `signed_div_const_riscv_differential.py` — 5/5 vectors (incl. the 1088 repro,
  the `INT_MIN` overflow edge, and negatives) match wasmtime. Unit test
  `signed_div_guard_does_not_clobber_operands_232`.
- All five prior fixtures stay bit-identical (ARM `div_const`/`control_step`/
  `flight_seam`; RV32 `control_step`/`controller_step`). The rest of the #231
  caller-saved win is preserved (leaf functions still spill 0 callee-saved regs).

## [0.11.26] - 2026-06-03

**Cleanup: RV32 allocator prefers caller-saved registers (lowest-free, not round-robin).**

Audit-cycle cleanup of the RISC-V temp allocator. `alloc_temp` recycled the pool
`[t0..t6, s1..s6]` with a monotonic `next_temp` round-robin counter — "fine for
straight-line code" but, even after #226 made it skip live registers, it kept
marching *forward* into the callee-saved s-registers instead of reusing a
just-freed low register. So short-lived expressions needlessly used s-registers
and paid the #220 save/restore prologue tax.

Now that the vstack liveness is tracked (#226), `alloc_temp` simply returns the
**lowest-indexed free temp**. The pool lists caller-saved t-registers first, so a
function stays in them whenever ≤7 values are simultaneously live — the
callee-saved s-registers become a genuine overflow reserve rather than something
the round-robin consumed by accident.

- **Behavior frozen, oracle-confirmed bit-identical:** all five differential
  fixtures — ARM `div_const` 338/338, `control_step` 13/13 (`0x00210a55`),
  `flight_seam` `0x07FDF307`; RV32 `control_step` (`0x00210a55`),
  `controller_step` (`0x05ff0000`).
- **Measured delta:** `controller_step` RV32 `.text` 440 → 368 bytes (−72 B,
  −18 instructions); callee-saved spills 6 → 0; frame 48 → 16 bytes. Results
  unchanged (register renaming).
- The broader local register allocation / constant-CSE work (the Opt-3 perf lever
  gale flagged in #209) remains separate; this is just the round-robin → lowest-free
  cleanup.

## [0.11.25] - 2026-06-03

**RISC-V: fix register allocator clobbering a live value across `select` (#226).**

The RV32 temp allocator recycled its 13-register pool round-robin with no
awareness of the operand stack. A value left live on the `vstack` (e.g. an
`updates << 24` byte computed early and packed in at the end) had its register
re-handed-out as scratch once the round-robin wrapped past the pool length —
silently clobbering it. `controller_step_decide`, which keeps `updates << 24`
live across three `select`-based clamps, lost the updates byte on qemu_riscv32
(got `0x000000ff`, wasmtime `0x05ff0000` in the bundled repro).

**Fix:** `alloc_temp` now skips any register currently pinned by a live `vstack`
entry (`live_regs`), so an in-flight value is never reused as scratch. If every
temp is pinned, it flags `alloc_exhausted` and the function is skipped (honest
skip-and-continue under `--all-exports`) rather than miscompiled — the same
discipline as the ARM regalloc-exhaustion path. This is the RISC-V analogue of
the ARM #193 live-value reservation.

- Differential proof (`controller_step_riscv_differential.py`): 5/5 vectors —
  including gale's `(6400,0,-12800,0,3200,0,5)` — now match wasmtime, with
  callee-saved registers preserved (#220 still holds). Before the fix, all 5
  mismatched.
- Regression tests: `alloc_temp_skips_live_vstack_regs_226`,
  `alloc_temp_flags_exhaustion_when_all_pinned_226`.

## [0.11.24] - 2026-06-03

**Cleanup: drop the dead divisor constant on the reciprocal-multiply path (#221).**

Audit-cycle cleanup of the Opt 1b reciprocal-multiply codegen (introduced in
v0.11.19). When a non-power-of-two constant `div_u` is lowered via the
Granlund-Montgomery UMULL high-word multiply, the divisor itself is never read —
the multiply consumes the precomputed magic constant, not the divisor. The
divisor's eager `i32.const` materialization was therefore dead on this path but
still emitted. This drops it (the cost-gate UDIV fallback still materializes its
own divisor, so behavior is unchanged).

- **Behavior frozen, oracle-confirmed:** all three differential fixtures stay
  bit-identical — `div_const` 338/338, `control_step` 13/13 (`0x00210a55`),
  `flight_seam` `0x07FDF307`.
- **Measured delta:** −20 bytes `.text` on `div_const.wat` (5 reciprocal-multiply
  const-div sites × one dead 4-byte `MOVW` each), and −1 executed instruction per
  const-div call site at runtime.
- Regression test asserts the dead `MOVW #500` is no longer emitted on the UMULL
  path (`test_209_const_divisor_uses_reciprocal_multiply`).

## [0.11.23] - 2026-06-03

**RISC-V backend: implement `Select`, non-parameter locals, and i32 sign-extend (#223).**
The RV32 selector rejected ops the ARM backend handles, blocking every realistic
function (the straight-line `filter_axis` slipped through; `control_step` /
`controller_step` / `flat_flight` did not). Added:
- **`select`** (ternary) — lowers to a short branch + two moves (RV32 has no
  conditional-move), for both i32 and i64 operands. Pervasive: every saturating
  clamp / min/max lowers to it.
- **Non-parameter locals** (`local.get/set/tee` for `idx >= num_params`) — now
  frame-backed: each i32 local gets a 4-byte stack slot (`sw`/`lw`). The slots
  sit at the bottom of the frame; the #220 callee-saved spills go above, in one
  unified prologue -- so locals + saved registers share a single `addi sp,-N`.
- **`i32.extend8_s` / `i32.extend16_s`** — `slli`+`srai` (RV32 has no sign-extend).

With these + #220, gale's dissolved `control_step` compiles to RV32 and runs
correctly: a unicorn RV32 differential matches wasmtime -- and the ARM backend --
on `(3000,50,40,0) = 0x00210a55` across vectors, reading its `.rodata` table via
`s11` and preserving the caller's callee-saved registers. Fixtures:
`scripts/repro/control_step_riscv_differential.py`; unit tests
`select_lowers_to_branch_223`, `sign_extend_uses_slli_srai_223`,
`non_param_local_uses_frame_223`; 163 riscv tests green.

Note: i32 locals only (i64 locals would need two slots) -- not yet hit by the
dissolved modules; leaf functions per #220.

Falsification: wrong if any RV32 function with `select`/non-param-locals/sign-
extend returns a value differing from wasmtime, or if the unified frame
misaligns a local or saved-register slot.

## [0.11.22] - 2026-06-03

**RISC-V backend: preserve callee-saved registers per the RV psABI (#220).**
The RV32 register allocator hands out callee-saved s-registers (`s1`..`s6`) as
temporaries once the caller-saved `t`-registers are exhausted, but the backend
emitted no prologue/epilogue — so a function that used them **corrupted the
caller's s-registers** (including `s11` = `__linear_memory_base`), hanging
qemu_riscv32 timing loops. gale's first on-target RISC-V finding, now reachable
via #218.

A post-build pass (`preserve_callee_saved`) scans the function body for the
callee-saved registers it writes and wraps it in a balanced prologue
(`addi sp,sp,-N; sw s_i,..`) + epilogue (`lw s_i,..; addi sp,sp,N`) before every
`ret` -- spilling+restoring exactly those registers (the ARM backend's
`push {r4-r8,lr}` equivalent). It is a no-op for functions that use only
caller-saved (`t`/`a`) registers, so simple functions pay nothing. `s0` (fp) and
`s11` (linmem base) are excluded -- the allocator never targets them.

Validated on `filter_axis_decide` via a unicorn RV32 differential: the result
matches wasmtime on signed/unsigned vectors AND the caller's sentinel-seeded
s-registers are restored. Fixtures: `scripts/repro/filter_axis.{wasm,wat}` +
`filter_axis_riscv_differential.py`. Unit tests
`callee_saved_registers_preserved_220` + `no_frame_when_only_caller_saved_220`;
160 riscv backend tests green.

Note: leaf functions only for now (these wasm functions make no calls); non-leaf
`ra`/caller-saved preservation across calls is a follow-up.

Falsification: wrong if any RV32 function writes a callee-saved register without
spilling it, or if the wrapped body changes its returned value.

## [0.11.21] - 2026-06-03

**Expose RV32 target profiles so `-b riscv` is reachable from `compile` (#218).**
The RISC-V backend existed and worked, but there was no way to target it: `-t`
only accepted Cortex-M triples, so `-b riscv` always inherited the default
`ArmCortexM` profile and bailed (`RISC-V backend cannot compile for ArmCortexM`),
and the short ISA names the toolchains use (`rv32imac`, …) were "unknown target
triple". This was purely a CLI/target-profile wiring gap.

- `TargetSpec::from_triple` now accepts the short RV32 names — `rv32imac`,
  `rv32imc`, `rv32im`, `rv32i`, `rv32gc`, the generic `riscv32`/`rv32`, and the
  `esp32c3` board alias (RV32IMC) — alongside the existing long LLVM triples,
  via a new parameterized `TargetSpec::riscv32(extensions)`.
- `synth compile -b riscv` with no `--target` now defaults to `rv32imac` instead
  of inheriting the ARM profile, so the backend is reachable out of the box.
- The "unknown target triple" error now lists the RV32 options, and `-t`'s help
  text documents them.

`synth compile fn.wasm -b riscv -t rv32imac --relocatable` (and `-t rv32imc`,
`-t esp32c3`, or bare `-b riscv`) now emit a RISC-V (`EM_RISCV`, ELFCLASS32)
relocatable object. This unblocks the wasm→loom→`synth -b riscv`→RV32 path for
ESP32-C3 / qemu_riscv32. Tests: `test_rv32_short_target_names_218` (parsing) +
`test_resolve_target_spec_riscv_default_218` (the `-b riscv` default).

Not in scope (follow-ups): `target-info` still only knows the ARM board profiles
(it uses board `HardwareCapabilities`, not target triples); RISC-V codegen
quality/correctness is validated separately on-target.

Falsification: this release is wrong if `synth compile -b riscv -t rv32imac`
fails to produce a valid RISC-V object, or if an RV32 target name resolves to a
non-RISC-V spec.

## [0.11.20] - 2026-06-02

**Cost-gate the reciprocal-multiply — fixes the Opt 1b register-pressure
regression (#209).** v0.11.19's `UMULL` reciprocal-multiply needs more live
scratch than `UDIV` (the magic constant + UMULL's two output registers), and
gale's `control_step_decide` — four constant `div_u` (`/500 /5 /80 /1000`) on the
9-register R0–R8 pool (after the #212 R12 reserve) with a deep operand stack —
exhausted the allocator, which **hard-failed** (`register exhaustion … function
too complex`) instead of spilling. It had compiled correctly on v0.11.18, so Opt
1b regressed it from "compiles + correct" to "won't compile."

Two changes:
- **Cost-gate:** if the reciprocal-multiply's scratch registers can't be
  allocated, fall back to the guard-elided `UDIV` (which needs no new temps and
  is always correct). The function always compiles; only the tightest divides
  lose the multiply.
- **Two-temp `a == false` path:** the common (no add-indicator) case now reuses
  `dst` as UMULL's throwaway low word, so it needs only the magic + high-word
  registers. This dropped `control_step`'s peak pressure enough that **all four
  divides keep `UMULL`** — it compiles *and* keeps the full Opt 1b win.

Validated: `control_step_decide` now compiles and matches wasmtime **13/13**
across a vector spread, including gale's reference `(3000,50,40,0) →
0x00210A55`. Committed as a permanent fixture
(`scripts/repro/control_step.wasm` + `control_step_differential.py`, which loads
the `.rodata` table into linear memory). The `div_const` oracle still passes
338/338 (the two-temp path is exercised by `/500`, `/641`, …). Unit test
`test_209_multi_const_div_does_not_exhaust` asserts four constant `div_u` under
pressure compile (UMULL or UDIV fallback), never hard-fail.

Falsification: this release is wrong if any function with constant `div_u`
fails to compile under register pressure, or if a cost-gated `UDIV` fallback
produces a result differing from the WebAssembly spec (wasmtime).

## [0.11.19] - 2026-06-02

**Reciprocal-multiply for constant unsigned division (#209 Opt 1b).** A
non-power-of-two constant divisor in `i32.div_u` no longer emits `UDIV` (≈12
cycles on Cortex-M4) — it lowers to the Granlund–Montgomery magic-number
sequence: `UMULL` (the new ARM op) to take the high word of `dividend × magic`,
then an `a`-selected shift (≈3–5 cycles). This is the dominant `control_step`
win gale's silicon stats pointed to (#210): the binning divides `/500 /5 /80
/1000` now multiply instead of divide.

For `x / 500`:
```
movw r3,#0x4dd3; movt r3,#0x1062    ; magic = 0x10624DD3
umull r4,r5,r0,r3                   ; r5 = umulhi(magic, x)
lsrs r2,r5,#5                       ; q = r5 >> 5
```
versus the previous `movw r1,#500; udiv r2,r0,r1`.

New `ArmOp::Umull { rdlo, rdhi, rn, rm }` with Thumb-2 (`0xFBA0`) and A32
(`0xE0800090`) encodings, an SMT-bitvector semantics model in synth-verify, and
the test ARM interpreter taught `UMULL` + the immediate `LSL/LSR/ASR` forms. The
magic numbers are computed by `magicu()` (Hacker's Delight §10-9), covering both
the `a` (add-indicator) and `s == 0` cases.

Power-of-two divisors still use `LSR`, `/1` a `MOV`, signed division and `rem_u`
keep their Opt 1a guard-elided forms (signed reciprocal-multiply and the `rem`
variant are deferred). Validated against the wasmtime differential oracle:
**338/338** across 13 lowered forms × 26 edge-case inputs — now including `/7`
(`a = true`), `/641` (`s = 0`), and `/0x7FFFFFFF` (`a = true, s = 31`) to
exercise every codegen branch. `magicu` is separately checked against brute-force
`n / d` for a spread of divisors × dividends; the `UMULL` encoding is byte-checked
on both ISAs; encoder fuzz stayed total (262k execs, no panic).

Falsification: this release is wrong if any `i32.div_u` by a constant produces a
result differing from the WebAssembly spec (wasmtime) — in particular if a magic
number or the `a`/`s` selection is off for any dividend.

Also adds the fully-dissolved (flat, no internal call) `flight_algo` from #215 as
a second differential fixture (`scripts/repro/flight_seam_flat.{wasm,wat}`); the
harness auto-detects the internal `bl` so it guards both the inlined (#212) and
flat (#215) lowering shapes. #215 was the same R12/IP scratch-clobber as #212 —
Opt 1a's guard elision (v0.11.17) shifted register allocation in the larger
function onto R12, exposing the latent bug; the #212 reserve (v0.11.18) already
fixes it (verified on the v0.11.18 tag: `0x07FDF307`).

## [0.11.18] - 2026-06-02

**Reserve R12/IP as encoder scratch — fixes the inlined-callee-after-opaque-call
miscompile (#212).** The encoder uses R12 (IP) as its scratch register: it lowers
an indexed linear-memory access `[R11 + addr + #off]` to
`ADD ip, addr, #off; LDR/STR rd, [R11, ip]`, and several constant/VFP helpers also
clobber IP. But R12 was *also* in `ALLOCATABLE_REGS`, so under register pressure
the operand allocator could place a live value in R12 — which the next memory
access's `ADD ip, …` then overwrote.

gale's loom-inlined `flight_algo` hit this: it calls the opaque `filter_step`
(which stores the divided fields `st[0]`/`st[4]` via `i32.div_s /1000`), then runs
the inlined `controller_step` body that reads them back as `0 - (mdeg>>6 +
rate>>7)`. The constant `0` (the negation base) was allocated to R12; the very
next `i32.load` emitted `ADD ip, addr, #4`, turning `0 - sum` into
`(addr + 4) - sum` — a huge value that saturated aileron/elevator to 127. The
non-divided fields (yaw, updates) read correctly because their negation base
landed in a normal temp, not R12. The flat (un-inlined) version was correct
because it never reached the pressure that hands out R12.

Fix: R12 is now reserved alongside R9/R10/R11 (`ALLOCATABLE_REGS` is R0–R8;
`RESERVED_REGS` includes R12) — a live operand can never reside in the encoder's
scratch. This matches the standard ABI treatment of IP as a reserved scratch.
i64 register pairs are unaffected (R12's pair-hi was always reserved, so R12 was
never a valid i64 lo).

Validated against the wasmtime differential oracle: synth's ARM now matches
ground truth `0x07FDF307` (was `0x07FD7F7F`) on gale's exact vector. Regression
fixtures: `scripts/repro/flight_seam.{wasm,wat}` +
`scripts/repro/flight_seam_differential.py` (runs the full `flight_algo`,
including the internal `bl filter_step`, under unicorn), plus
`test_212_selector_never_allocates_r12` and the updated allocator-invariant unit
tests. The #209 constant-division oracle still passes 260/260 (the two changes
compose).

Falsification: this release is wrong if any compiled function reads a stale
register for a memory value across an indexed load/store — i.e. if the
`flight_seam` differential (or any inlined-reader-after-opaque-call) diverges
from wasmtime.

## [0.11.17] - 2026-06-02

**Constant-divisor strength reduction + dead trap-guard elision (#209 Opt 1).**
When the divisor of `i32.div_u/div_s/rem_u/rem_s` is a known constant (the
immediately-preceding op is `i32.const C` — sound because `i32.const` is a
(0,1) stack op, so it *is* the value the division pops as its divisor),
`select_with_stack` now lowers it without the dead runtime traps:

- A nonzero constant divisor makes the div-by-zero `CMP/BNE/UDF` guard dead —
  it is elided. For `div_s`, a non-`-1` constant also makes the INT_MIN/-1
  overflow guard (`MOVW/MOVT` INT_MIN + `CMP` + `CMN #1` + `BNE` + `UDF #1`)
  dead — also elided. gale's `control_step` (binning `/500 /5 /80 /1000`) loses
  3 instructions per unsigned divide and ~9 per signed divide.
- `div_u` by a power of two `2^k` lowers to `LSR rd, rn, #k` — no `UDIV`, no
  guard (`0x8000_0000` counts as `2^31` since the divisor is unsigned).
- Division by 1 becomes an identity `MOV`; `rem` by 1 becomes `MOV #0`.

A constant *zero* divisor keeps the guard (it must still trap at runtime). The
signed `div_s` by `-1` keeps the overflow guard (INT_MIN/-1 traps). Only the
unsigned path strength-reduces beyond guard elision; signed power-of-two (which
needs a rounding-bias sequence) and the non-power-of-two reciprocal-multiply
(needs a new `UMULL` op) are deferred to a follow-up.

Validated against the wasmtime differential oracle: 260/260 across all 10
lowered forms × 26 edge-case inputs (INT_MIN, `0x8000_0000`, `0xFFFF_FFFF`,
power-of-two boundaries, signed negatives) on the actual `--relocatable`
`select_with_stack` path. Regression fixtures:
`scripts/repro/div_const.wat` + `scripts/repro/div_const_differential.py`, and
seven `test_209_*` selector unit tests asserting the lowered instruction
sequences (and that zero/`-1` divisors keep their guards).

Falsification: this release is wrong if any `i32.div_*`/`i32.rem_*` by a
constant produces a result differing from the WebAssembly spec semantics
(wasmtime) — including the trap behaviour for a constant-zero divisor.

## [0.11.16] - 2026-06-02

**Param-register reservation — fixes the call-free param clobber (#193), gale's
dropped-operand bug (#210).** In `select_with_stack`, a register-backed param
lives in r0–r3 but is not on the operand stack, so the temp/pair/reload
allocators (`alloc_temp_safe`, `alloc_consecutive_pair`, and the spilled-operand
reloads in `pop_operand`/`peek_operand`) — which avoided only the operand-stack-
live registers — could hand a still-live param's register out for a constant,
i64 result, or reload under pressure, clobbering it before a later read. gale's
**call-free** `control_step_decide`: `coolant_c` is param 2 → r2, and the
constant `80` was materialized into r2 → `subs r3,r2,r2` (= 80−80 = 0), forcing
`enrich` to 0. (Call-*containing* functions were already safe — #204 frame-backs
their params; this is the call-free gap.)

Every temp/pair/reload allocation now reserves the param registers that are
still live at that point (tracked by each param's last read, like the #204
frame-backing's liveness). The `i64_lowering_doesnt_clobber_params` fuzz, which
exercised this class, is now green (1M+ executions, 0 clobbers).

Regression test: `test_193_const_does_not_clobber_live_param` (a constant after
enough pressure to exhaust the temp bank must not land on a live param's r0).

_Falsification:_ this release is wrong if any instruction in a call-free
function writes a parameter's home register (r0–r3) before that parameter's last
`local.get`.

## [0.11.15] - 2026-06-01

**ARM32 (A32) encoder dropped the register index on indexed loads/stores
(#206).** On the default `--target arm`, `Ldr`/`Str`/`Ldrb`/`Strb`/`Ldrh`/`Strh`/
`Ldrsb`/`Ldrsh` fed their address through `encode_mem_addr`, which returns only
the 12-bit immediate — so a register offset (`[rn, rm, #off]`, e.g. a WASM
`iN.load`/`store` with a runtime address) silently collapsed to `[rn, #off]`,
sending the access to the wrong address. A register offset now materializes
`ip = rn + rm` (clobbering the scratch IP/R12) and loads from `[ip, #off]`,
uniform across word/byte/halfword/signed forms. This only affected the default
ARM/A32 target; Cortex-M (Thumb-2) was already correct (its encoder handles the
register-offset addressing mode), which is why gale's `--target cortex-m4` build
was unaffected. Found while diagnosing #204.

Regression test: `test_encode_arm32_indexed_load_keeps_index_206` (verify-bytes —
`ldr r0,[r11,r1,#8]` must encode as `ADD ip,r11,r1` + `LDR r0,[ip,#8]`, never a
bare `LDR r0,[r11,#8]`).

_Falsification:_ this release is wrong if any ARM32 `Ldr*`/`Str*` whose `MemAddr`
carries an `offset_reg` encodes to a single instruction (the register index would
again be dropped).

## [0.11.14] - 2026-05-31

**Three control-flow miscompiles in the direct selector — fixes the binary
semaphore's WAKE path (#204 follow-up).** After v0.11.13 fixed the no-waiter
*increment* path on hardware (gale confirmed `sem->count` now oscillates
0→1→0), the *waiter* (WAKE) path still couldn't be exercised on silicon — the
debugger perturbs the give/take race (a true heisenbug). A wasmtime-oracle vs
unicorn differential harness (`scripts/repro/wake_path_differential.py`) drove
`z_impl_k_sem_give` with a non-empty wait_q and pinned three independent bugs,
all in the `--relocatable` direct-selector path, that combined to make the give
always increment and never wake:

1. **The decoder silently dropped `br_table`.** `convert_operator` had no arm
   for it, so the multi-way dispatch vanished and control fell straight into
   table arm 0 — `has_waiter` never selected the WAKE branch. Now decoded with
   its target list + default preserved.
2. **`select` clobbered its own condition flags.** The lowering emitted
   `CMP cond,#0; MOV dst,val1; cond-move` — the middle `MOV` is a 16-bit Thumb
   `MOVS` (flag-setting) for low registers, destroying the `CMP` result before
   the conditional move read it (so the select returned the wrong arm under
   register pressure). Reordered to `CMP` immediately followed by two
   flag-preserving `IT;MOV` conditional moves; correct under any register
   aliasing.
3. **`SetCond` corrupted a high-register result.** It materialized 0/1 with the
   16-bit `MOVS Rd,#imm` (T1), whose Rd field is 3 bits (R0–R7); for a high Rd
   (R8–R12) the register bits overflowed the opcode, turning `MOVS` into `CMP`,
   so the comparison result was never written. `has_waiter` (allocated to R12)
   stayed stale. High Rd now uses the 32-bit `MOV.W` (T2).

End-to-end: synth's `z_impl_k_sem_give` now matches the WASM semantics on **both**
paths (no-waiter → `count=1`, no wake; waiter → `count=0`, `z_ready_thread`
called with the unpended thread) under unicorn emulation of gale's gist on the
cortex-m4 (Thumb-2) build. Regression tests: `test_decode_br_table` (synth-core),
`test_encode_setcond_high_reg_uses_mov_w_204` (synth-backend, verify-bytes).

_Falsification:_ this release is wrong if, for a Cortex-M (Thumb-2) target, a
`br_table` fails to dispatch on its index, or a `select`/comparison whose result
lands in R8–R12 reads back a value other than the materialized 0/1.

## [0.11.13] - 2026-05-31

**i64 width-conversion decode + i32/i64-aware spilling + param frame-backing —
fixes the binary-semaphore give (#204).** gale's loom-inlined
`z_impl_k_sem_give` ran on real Cortex-M4 hardware (NUCLEO-G474RE) without
faulting (after #202) but `sem->count` stayed 0 on a no-waiter give — a hardware
watchpoint on `&sem->count` showed the give's store **never fired it**. Three
compounding root causes, all now fixed:

1. **The decoder silently dropped `i64.extend_i32_u`, `i64.extend_i32_s` and
   `i32.wrap_i64`** — `convert_operator` had no arm for them, so they vanished
   from the op stream. gale's `(new_count << 32)` pack is
   `local.get N; i64.extend_i32_u; i64.const 32; i64.shl`; with the extend gone,
   an i32 value was left as a 64-bit operand with a garbage high half. Now
   mapped to `WasmOp::I64ExtendI32U/S` and `I32WrapI64`.
2. **`select_with_stack` spilled every register-resident stack value as an
   8-byte i64 pair (latent #171).** `StackVal::Reg` carried no width, so
   `spill_deepest_reg`/`stack_live_regs` called `i64_pair_hi` on i32 temps —
   failing for an i32 in R12 (no consecutive hi), exhausting the allocator on
   gale's pack ("no high register available for R12"). `StackVal` now tracks
   i32-vs-i64 width and spills 4 vs 8 bytes accordingly.
3. **A param used as a store address and live across a call was clobbered
   (#193 class).** `local.get 0` (the semaphore pointer) lives in R0; the
   intervening `k_spin_lock(1024)` reclaims R0 for its AAPCS argument before the
   store reads it. Call-containing functions now **frame-back every in-register
   param** (spill at entry, reload through a stack slot), so the store's address
   index survives the call. The give now lowers to
   `str.w r_val, [r11, r_semptr]` (Thumb-2), writing `new_count` to the real
   `&sem->count`. Call-free functions keep params register-backed (no behaviour
   change; call-free temp clobbers remain the separate, non-blocking #193 fuzz
   class).

End-to-end verified by unicorn emulation of gale's gist on the **cortex-m4
(Thumb-2)** build — the no-waiter give now sets `sem->count = 1` — plus decoder
and selector regression tests.

_Falsification:_ this release is wrong if, for a Cortex-M (Thumb-2) target, a
WASM `iN.store*` whose address operand is a parameter held live across a call
emits a base-only `[r11, #off]` store (dropping the register index) instead of
the indexed `[r11, r_addr, #off]` — i.e. if the store can no longer reach a
runtime-computed linear-memory address after an intervening call.

## [0.11.12] - 2026-05-31

**Byte-accurate local branch resolution — fixes mid-instruction branch targets
(#202).** gale's `z_impl` faulted on real Cortex-M4 hardware (NUCLEO-G474RE): a
`bne.n` conditional branch landed in the *middle* of the following 32-bit
Thumb-2 instruction, so taking the branch executed from mid-instruction →
UsageFault (stacked fault PC == the bad target). Root cause: `select_with_stack`
emits `if`/`else`/`block`/`loop` branches as label placeholders (`Bcc`/`B`/`Bhs`/
`Blo` + `Label`) but nothing ever resolved them — the encoder emitted `bne.n #0`
placeholders. The only resolver (`control_flow::resolve_branches`) was dead *and*
counted instruction indices rather than bytes. Before #197 this path only ran for
`--no-optimize`/declined functions, so the bug stayed latent; routing relocatable
code through `select_with_stack` surfaced branches that skip a 32-bit instruction
(an `ldr.w` spill-reload, a `movw`/`movt` constant, …). New `resolve_label_branches`
pass in the backend encodes each instruction to learn its real byte length (16-
vs 32-bit and multi-instruction expansions are exact), maps each `Label` to its
byte position, and rewrites every local label branch to the displacement the
encoder consumes — `(target − branch − 4) / 2` halfwords — with a bounded
fixed-point for the case where an offset grows a branch 16→32-bit. External
labels (`Trap_Handler`, resolved by relocation) and the optimized path's inline
`BCondOffset` are left untouched. An `if` over a 32-bit `movw`/`movt` now emits
`beq 0x12` (else boundary) instead of `beq 0x0a` (mid-`movw`).

_Falsification:_ this release is wrong if any conditional or unconditional Thumb
branch in synth `.text` targets an address that is not an instruction boundary —
i.e. if hand-decoding the halfword stream shows a `B<cond>`/`B.N` whose
`(addr + 4 + 2·imm)` lands on the second halfword of a 32-bit instruction.

## [0.11.11] - 2026-05-30

**Relocatable host-link correctness — fp-relative memory + caller-saved
preservation across imports (#197).** gale's `z_impl_k_sem_give` miscompiled on
the optimized path: a pointer param live across an import call (`k_spin_lock`)
was read from a fixed absolute base (`0x20000100 + clobbered-r0`) instead of
`[fp, sem]`. Two root causes, both specific to the optimized path and both only
wrong for relocatable output: (1) the optimized `Call` lowering does not
preserve caller-saved registers across a `BL`, and (2) `MemLoad`/`MemStore`
materialize an absolute SRAM base (`0x20000100`) — valid for a bare-metal
`ET_EXEC` at a known address, but wrong for a host-linked `ET_REL` where the host
supplies the linear-memory base in `fp` (R11) at runtime. Fix: `--relocatable`
now routes to the direct selector (`select_with_stack`), which preserves
caller-saved registers (#188), marshals AAPCS args (#195), spills i64 pairs under
pressure (#171), and addresses memory fp-relative. Imports in relocatable mode
emit a direct `BL func_N` (rewritten to the wasm field name, e.g. `k_spin_lock`,
by `build_relocatable_elf`) instead of `__meld_dispatch_import`. The optimized
path and its Meld-dispatch import ABI are unchanged for non-relocatable output.
gale's shape now lowers to `str.w r0,[sp]; bl k_spin_lock; ldr.w r0,[sp]; ldr.w
r0,[fp,r0]` with an `R_ARM_THM_CALL k_spin_lock` relocation. Follow-up tracked
separately: an fp-aware optimized path so relocatable builds can be optimized too.

_Falsification:_ this release is wrong if a `--relocatable` object with a pointer
param live across an import call still reads that param from an absolute base or a
call-clobbered register — i.e. if `arm-*-objdump -dr` on the `.text` shows a
`MOVT ip,#0x2000` feeding the dereference, or the param's home register is neither
spilled across the `BL` nor callee-saved.

## [0.11.10] - 2026-05-30

**i64 register-pair spill (#171).** i64-heavy functions that kept more i64 values
live than the five consecutive register pairs hold hit "no consecutive pair"
exhaustion and were dropped by the #168 skip-and-continue net — and #188's
caller-saved preservation added pressure that regressed `z_impl_k_sem_give` from
compiling (v0.11.6) to skipped (v0.11.8). The selector now spills: the operand
stack carries `Reg | Spilled` entries, `alloc_consecutive_pair` spills the
deepest register-resident value to a reserved frame slot when no pair is free
(reloading it on pop), the call-result park spills when no callee-saved register
is free, and the arg-move cycle scratch is acquired lazily. i64-heavy functions
and the i64+calls `z_impl` shape now compile instead of being skipped.

**Falsification statement.** v0.11.10 is wrong if a function with six or more
simultaneously-live i64 values fails to compile with a register-exhaustion error
instead of spilling.

## [0.11.9] - 2026-05-30

**Call argument marshalling (#195).** `select_with_stack`'s `Call` lowering
emitted `BL` + `push(R0)` but never moved the call's stack arguments into r0–r3,
so a call with arguments ran the callee with garbage (gale: "lock addr in r5,
not passed in r0" — the last blocker for `z_impl_k_sem_give`). Callee argument
counts are now plumbed frontend→backend→selector (from the Type/Function
sections); `Call`/`CallIndirect` pop the top-N operand-stack values as arguments
*before* the #188 caller-saved preservation (so they're excluded from the spill
set) and emit a cycle-safe parallel move into r0..r(N-1) as the last writes
before the `BL`. Verified end-to-end with #188: `(call $use (i32.const 42))` now
emits `mov r0, #42` before the `bl`, with the live param preserved across the
call. Together with v0.11.8 (#188) this makes a value-live-across-a-call-with-args
pattern — gale's `z_impl_k_sem_give` shape — compile correctly.

Scoped out: i64/f64 arguments counted as one slot (gale uses i32/pointer args),
`>4` arguments (5th+ stack-passed) not yet emitted, and import-call marshalling
(the Meld dispatch ABI uses r0 for the import index — separate). The broader
no-call param-register clobber class remains #193.

**Falsification statement.** v0.11.9 is wrong if a call with i32 arguments
(≤4) invokes the callee without those arguments in r0–r3, or if marshalling
clobbers a caller-saved value the #188 preservation was meant to save.

## [0.11.8] - 2026-05-30

**Caller-saved register preservation across calls (#188).** gale-confirmed
miscompile: a value (param or temp) live across a `call` was corrupted. The
selector maps params to r0–r3 and allocates r0–r3/r12 (AAPCS caller-saved) as
temps, but the `Call` lowering modeled nothing about the `BL` clobbering them —
so `g`: `drop(call $clob); i32.load(local.get 0)` read param0 from r0 *after*
`clob` overwrote it (blocking gale's `z_impl_k_sem_give`, whose `sem` pointer is
live across `k_spin_lock`). Now the direct selector spills live caller-saved
registers to a reserved frame scratch area before each `BL` and reloads them
after; the optimized path declines functions containing a local call so the
backend re-lowers them with the corrected direct selector (import calls stay on
the optimized path to preserve the #173 field-name relocations). Verified: `g`
now emits `str r0,[sp]; bl; ldr r0,[sp]; ldr r0,[fp,r0]` — the load derives from
the original param0.

Scoped out (tracked in #193): the broader no-call subset of the param-register
clobber class (i64 results / constants / return values landing in r0–r3 before a
live param read), and general argument marshalling for calls with register args.

**Falsification statement.** v0.11.8 is wrong if a value live across a `call`
(e.g. a pointer param dereferenced after a call) is read from a caller-saved
register the call clobbered rather than from its preserved home.

## [0.11.7] - 2026-05-30

**Standalone `--cortex-m` internal call resolution (#170).** A standalone
(non-`--relocatable`) `--cortex-m` build of a module with an internal `call` was
silently routed to the relocatable-object builder (every internal BL records a
relocation since #167), producing an `ET_REL` object with an unresolved
`R_ARM_THM_CALL` and a `bl #0` placeholder — which, with no linker, stayed
garbage. Now internal-only modules build a standalone `ET_EXEC` and each internal
`BL func_N` is patched in place to the callee entry after layout. The Thumb BL
encoding (`target − (P+4)`, J1/J2 from the sign bit) is verified byte-for-byte
against `arm-none-eabi-as`. The `$t`/`$a`/`$d` mapping-symbol half of #170 is
deferred (needs an ElfBuilder symtab-ordering rework).

**Falsification statement.** v0.11.7 is wrong if a standalone `--cortex-m`
internal `BL func_N` resolves to anything other than the callee's entry address
(e.g. callee+4, or an unpatched `f7ff fffe` placeholder).

## [0.11.6] - 2026-05-30

**Patch: encoder is now total under fuzzing (#186).** The `encoder_no_panic`
fuzz target (which runs with an empty corpus) intermittently found pre-existing
panics, making the Fuzz Smoke gate flaky. The remaining root — after the
PC/R15-operand fix in v0.11.4 (#185) — was arithmetic overflow in the ARM32
branch encoders: `*offset - 2` overflow-panics at `i32::MIN` under
`-Cdebug-assertions`. Now uses `wrapping_sub` (total; identical for any real
branch offset). A 180s sweep then ran **8.8M executions with zero panics**.
Also adds a committed `fuzz/seed_corpus/encoder_no_panic/` (61 inputs) so CI's
60s run starts with coverage rather than exploring cold. The separate
`i64_lowering` fuzz finding (real clobber vs harness false-positive) is tracked
in #188.

**Falsification statement.** v0.11.6 is wrong if `encoder_no_panic` panics on
any input (the encoder must return Ok or Err, never abort).

## [0.11.5] - 2026-05-30

**Patch: high-register Thumb CMN (#184).** Closes the last sibling of the #180
16-bit-truncation class. The 16-bit `CMN` (T1) reg-form encodes only R0–R7;
high-register operands overflowed the 3-bit fields. CMN has no high-register
16-bit form, so high registers now use 32-bit `CMN.W` (`EB10 Rn | 0F00 Rm`),
byte-verified against `gas`. Latent (the optimized divide-guard uses the CMN
*immediate* form; the reg-form is only emitted by the non-optimized selector
with low registers) — closed as defense-in-depth.

**Falsification statement.** v0.11.5 is wrong if `encode(Cmn { rn, op2: Reg(rm) })`
emits a 16-bit instruction when `rn` or `rm` is ≥ R8 (truncating the operand).

## [0.11.4] - 2026-05-30

**Patch: root-cause + re-enable the optimized memory path (#180).** The
optimizer memory miscompilation mitigated in v0.11.3 (by declining linear-memory
ops to `select_with_stack`) is now fixed at its true source — the Thumb
*encoder*, not the optimizer. `ArmOp::Add`/`Adds`/`Subs` register-forms
unconditionally emitted the 16-bit encoding, whose 3-bit register fields
overflow for high registers; since `MemLoad`/`MemStore` use R12 as the base
scratch, `add ip, ip, r0` was emitted as the corrupt `adds r4, r5, r1`
(`0x186C`), dropping the address operand. (i64 low-word `Adds`/`Subs` hit the
same class via R8–R11 pairs.) High registers now use the 32-bit
`ADD.W`/`ADDS.W`/`SUBS.W` forms. The v0.11.3 decline is removed; the optimized
linear-memory path is re-enabled and the four `issue_104` memory CSE tests are
un-ignored. Byte-verified against `--no-optimize` (clean-room confirmed).

**Falsification statement.** v0.11.4 is wrong if any optimized Thumb output
contains a 16-bit `add`/`adds`/`subs` register encoding with an operand ≥ R8
(which truncates the operand), or if an optimized pointer-param
`i32.load`/`i32.store` produces an effective address that does not depend on the
pointer operand register.

## [0.11.3] - 2026-05-30

**Patch: optimizer memory-address miscompilation.** Fixes a correctness bug
where the optimized (default) path dereferenced the wrong memory location.

**Falsification statement.** v0.11.3 is wrong if the optimized path still
emits a fixed-address load/store for a pointer-param (or constant) memory
access, or if optimized and `--no-optimize` output differ for a
pointer-deref function.

### Fixed
- **Optimized path no longer miscompiles linear-memory addresses** (#178,
  PR #179). The optimized `wasm_to_ir → ir_to_arm` lowering dropped the
  `i32.load`/`i32.store` address operand (the `ADD base, base, Raddr` came out
  with garbage registers), so the access hit a fixed address
  (`linmem_base + 0x100`) regardless of the operand — for both a dynamic
  pointer-param address and a constant one. `optimize_full` now declines
  modules using linear-memory load/store and falls back to the correct
  `select_with_stack` path (`ldr [fp, Raddr]`). Verified: optimized
  pointer-deref output now byte-matches `--no-optimize`. Guarded by
  `pointer_deref_optimized_matches_no_optimize_178`.

  Trade-off: memory-using modules compile correctly but unoptimized until the
  optimized memory path is repaired (#180). The host-ABI / `__linear_memory_base`
  contract raised alongside this is tracked in #181.

## [0.11.2] - 2026-05-30

**Patch: gale-wasm ARM linkability, round 2.** Completes the cross-language-LTO
route (gale-ffi → wasm → synth → ARM `ET_REL` → linked against a real host).
Backend bugfix + regression tests; no proof-suite changes.

**Falsification statement.** v0.11.2 is wrong if an imported wasm call still
produces a generic `func_N` undefined symbol instead of the import's field
name, if a linked call lands at `symbol+4` instead of `symbol`, or if any of
the new regression tests pass against the pre-fix code.

### Fixed
- **Calls land on the callee entry, not `symbol+4`** (#174, PR #177). After
  the #167 fix the Thumb BL placeholder was `0xF800` (addend 0), which under
  `R_ARM_THM_CALL` nets to `S+4` — every call branched one instruction-pair
  *past* the callee entry (links cleanly, runs wrong). The correct relocatable
  placeholder is what `gas` emits for `bl <extern>`: `f7ff fffe`
  (`hw1=0xF7FF, hw2=0xFFFE`), carrying a `-4` addend that nets to exactly `S`.
  Verified: `mini.o` links and `caller`'s `bl` lands on `callee` (0x8000), not
  0x8004. Guarded by `test_encode_thumb_bl_placeholder_addend_167_174` and an
  end-to-end `.text` placeholder check.
- **Import-call relocations now use the wasm field name** (#173, PR #175).
  The selector emits `BL func_{wasm_index}` for imported calls too (an import's
  wasm index < num_imports), so `build_relocatable_elf` named the undefined
  symbol `func_0`/`func_1`/… A real host (e.g. the Zephyr kernel) defines
  `k_spin_lock`, not `func_0`, so the object could not resolve — the final
  blocker for the cross-language-LTO route. `build_relocatable_elf` now maps
  `func_{import_index}` relocation labels to the import's field name (from the
  imports table it already receives). Internal defined calls keep their
  `func_N`/export-name symbol; `__meld_*` dispatch stubs unchanged. Verified:
  a module importing `env::host_fn` now emits `R_ARM_THM_CALL host_fn` and
  `U host_fn` (was `U func_0`).

### Added
- **Regression tests for the #167/#168/#173 gale linkability fixes.** The
  v0.3.0→v0.11.0 non-linkable-ELF regression slipped through because nothing
  tested internal-call linkability. Now guarded:
  - `test_encode_thumb_bl_zero_offset_167` — the Thumb BL placeholder must
    encode `0xF800` (true zero offset), never `0xD000` (the ~`+0x600000`
    garbage addend).
  - `test_compile_internal_call_produces_relocation_167` — an internal call
    records a relocation against `func_{index}`.
  - `compile_internal_call_is_linkable_167` (integration) — a relocatable
    object carries `R_ARM_THM_CALL` against a defined `func_0`, end-to-end.
  - `compile_import_call_uses_field_name_173` (integration) — an import call
    produces `U host_fn`, not `U func_0`.

  Adds the `object` crate as a synth-cli dev-dependency for ELF inspection.

## [0.11.1] - 2026-05-30

**Patch: gale-wasm ARM linkability.** Unblocks the cross-language-LTO route
(gale-ffi → wasm → synth → ARM `ET_REL` → linked into a Zephyr build). No
proof-suite changes; the v0.12 control-flow-model verification work is
separate and unaffected.

**Falsification statement.** v0.11.1 is wrong if a WASM module containing an
internal function call still compiles to an ARM object that fails to link
(no `R_ARM_THM_CALL` for the call, or a non-zero built-in BL addend), or if
`--all-exports` still aborts the whole module on a single un-compilable
function.

### Fixed
- **Internal calls are now linkable** (#167, PR #169). Every synth ARM object
  containing a function call was non-linkable (a regression from v0.3.0).
  Three chained defects:
  1. `arm_backend.rs` recorded a relocation only for `BL __meld_*` (import
     dispatch); internal `BL func_N` got none, so they were emitted as bare
     `bl #0` with nothing to patch. Now records a relocation for every `BL`.
  2. `build_relocatable_elf` defined only export-name symbols and used
     `R_ARM_CALL` (ARM mode). Now defines a `func_{index}` symbol per function
     and emits `R_ARM_THM_CALL` (Thumb).
  3. The Thumb BL placeholder encoded second halfword `0xD000`, which
     (`J1=J2=0, S=0` ⟹ `I1=I2=1`) bakes in a bogus ~`+0x600000` addend — the
     source of the garbage `bl c0000c` target *and* the linker
     "relocation truncated to fit". A true zero-offset Thumb BL is `0xF800`.

     Verified on a minimal 2-internal-call module: the `.o` now carries
     `R_ARM_THM_CALL → func_0`, links with `arm-none-eabi-ld` with zero
     errors, and the call resolves to the callee.
- **`--all-exports` no longer aborts on one un-compilable function** (#168,
  PR #169). A function the backend cannot compile (e.g.
  `compiler_builtins::float::div`, which exhausts the i64 register-pair
  allocator) is now skipped with a diagnostic and an end-of-run report; a
  caller that references it gets a clean `undefined symbol func_N` link error.
  Erroring only if every function fails.

### Known follow-ups (not blocking the gale `--relocatable` route)
- Standalone `--cortex-m` (no linker) internal-call direct resolution + `$t`
  mapping symbols (#170).
- i64 consecutive-pair allocator spill / coalescing — the root of #168 (#171).

## [0.11.0] - 2026-05-29

**Theme: true i64 T1 result-correspondence parity.**

v0.11.0 closes the final three i64 bitwise admits (`i64_and_correct`,
`i64_or_correct`, `i64_xor_correct`), completing i64 T1 parity with i32:
**40 i64 T1 Qed, 0 i64 admits.** Tree-wide admits drop 12 → 9. All proofs
authored and verified against the local Nix/Bazel Rocq checker before
push (`bazel build //coq:verify_proofs` green); clean-room verified
(5/5 claims: genuinely Qed, no statement weakening, zero new axioms,
Qed-backed helpers, admit accounting matches).

**Falsification statement.** v0.11.0 is wrong if (a) any of
`i64_and/or/xor_correct` is not `Qed` (Admitted/Abort/admit), (b) any of
the three theorem statements was weakened from its v0.10.0 `Admitted`
form (each must still assert `exec_program … = Some astate'` plus BOTH
`get_reg astate' R0 = lo_of_i64 (…)` and `get_reg astate' R1 = hi_of_i64 (…)`),
(c) a new `Axiom` was introduced anywhere under `coq/` (grep: zero), or
(d) `bazel test //coq:verify_proofs` goes red on a clean v0.11.0 checkout.

### Added
- **i64 bitwise T1 result-correspondence** (PR #164, closes #163).
  `i64_and_correct` / `i64_or_correct` / `i64_xor_correct` discharged.
  AND/ORR/EOR compile to two flag-free register ops
  (`[_ R0 R0 R2; _ R1 R1 R3]`); the proof is the `i64_add_correct`
  template minus flag-peeling — step `exec_program` over the pair, route
  R0/R1 via `get_set_reg_{eq,neq}`, apply the combine lemmas.
- **Bitwise combine + slice helpers** (PR #164, all Qed, no axioms):
  `div32_mod64` (`(a mod 2^64)/2^32 = (a/2^32) mod 2^32`, bit
  extensionality via `Z.div_pow2_bits` + `Z.mod_pow2_bits_{low,high}`),
  `and_hi_combine`, and the `or_lo/or_hi/xor_lo/xor_hi_combine`
  analogues. Complete the infrastructure begun in v0.10.0
  (`{land,lor,lxor}_{low,high}32`, `combine_lo32/hi32`, `and_lo_combine`).

## [0.10.0] - 2026-05-29

**Theme: i64 add/sub T1 + Rocq 9 Z.mod_mod wrap closed + bitwise lift infrastructure.**

v0.10.0 closes the two carry/borrow i64 admits and the long-standing
`Z.mod_mod` blocker, and lands the infrastructure for the remaining
bitwise T1 lifts. All proofs verified against the local Nix/Bazel Rocq
toolchain (`bazel build //coq:verify_proofs` green) before each push —
this session established that synth's Rocq proofs can be checked locally,
ending the blind-CI-round-trip pattern.

**Falsification statement.** v0.10.0 is wrong if (a) any newly-Qed lemma
is actually `Admitted`/`Abort` (grep confirms the claimed Qeds compile),
(b) `bazel test //coq:verify_proofs` goes red on a clean v0.10.0 checkout,
(c) a new `Axiom` was introduced (grep confirms zero), or (d) the stated
admit count (12) does not match the tree.

### Added
- **i64 add/sub T1 result-correspondence** (PR #160). `i64_add_correct`
  and `i64_sub_correct` (Admitted in v0.9.0) are now Qed, via new
  ADDS/ADC carry-propagation and SUBS/SBC borrow-propagation lemmas in
  `coq/Synth/ARM/ArmFlagLemmas.v` (`i64_add_via_adds_adc`,
  `i64_sub_via_subs_sbc`, `carry_split_add`, `borrow_split_sub`). The
  discharge steps `exec_program` over the real `[ADDS; ADC]` / `[SUBS; SBC]`
  pairs, reading the C flag set by the low-half instruction. No new axioms.
- **Bitwise halves-distribute infrastructure** (PR #161). Six pure-Z
  distribution lemmas (`{land,lor,lxor}_low32` via `Z.land_ones` + bit
  extensionality; `{land,lor,lxor}_high32` via `Z.shiftr_{land,lor,lxor}`),
  plus `combine_i32_raw`, `mod64_mod32`, `combine_lo32`, `combine_hi32`,
  and `and_lo_combine` — all in `coq/Synth/Synth/CorrectnessI64.v`, all
  Qed, no axioms.

### Fixed
- **`i64_to_i32_to_i64_wrap` closed** (PR #161). The long-standing Rocq 9
  `Z.mod_mod` Admit in `coq/Synth/Common/Integers.v` is now Qed via a
  canonical symbolic-atom modular proof (keeps moduli as atoms so `lia`
  avoids 2^64-scale literal certificates; `rewrite !Z.mod_small` clears the
  double `mod 2^64` introduced by `I64.repr` + `I64.unsigned`).

### Deferred to v0.11.0
- `i64_and_correct` / `i64_or_correct` / `i64_xor_correct` remain Admitted
  (3 of the 12 total admits). The remaining work is the high-half combine
  helper (`(Z.land X Y mod 2^64) / 2^32 mod 2^32`, via `ZDivEucl.mod_mul_r`),
  the or/xor analogues of `and_lo_combine`, and the three theorem
  exec-proofs (template: `i64_add_correct` minus flag handling). The
  infrastructure to close them shipped in this release.

## [0.9.0] - 2026-05-27

**Theme: i64 T1 result-correspondence lifts against the aligned model.**

v0.9.0 picks up what v0.8.0 set up. v0.8.0 (the "honest foundation") aligned
`Compilation.v` with the real Rust codegen and shipped 26 type-only pseudo-op
axioms + tactics + flag-correspondence lemmas. v0.9.0 layers the value-correspondence
on top: 26 new `_spec` axioms equate every i64 pseudo-op's result to the WASM-spec
function, then 30 existence-only (T2) i64 proofs are lifted to result-correspondence
(T1), and the 5 strategically-`Admitted` theorems #150 carried over are discharged.

**Net delta:** previously had 36 i64 theorems Qed at T2 plus 5 admits.
Now has **30 new T1 Qeds + 5 discharged T1 Qeds = 35 i64 T1 Qeds**, with 5 honest
admit carry-overs (Add/Sub/And/Or/Xor) whose proofs depend on missing helper
lemmas (ADDS/ADC carry-propagation; SUBS/SBC borrow-propagation; halves-distribute
over bitwise, blocked by Rocq 9 `Z.mod_mod`).

**Falsification statement.** v0.9.0 is wrong if (a) any of the 35 newly-T1 i64
theorems is shown to disagree with the WASM reference for a value pair the
theorem covers (the `_spec` axioms are inconsistent with `Compilation.v`),
(b) any of the 5 honest-Admitted carry-overs is claimed `Qed.` anywhere in the
release artifacts, (c) `bazel test //coq:verify_proofs` goes red on a clean
v0.9.0 checkout, or (d) any newly-added `_spec` axiom claims a result the Rust
codegen does not actually produce (cross-checked against `docs/analysis/I64_CODEGEN_SURVEY.md`).

### Added

- **i64 pseudo-op result-correspondence axioms (v0.9.0 PR 1 precursor).**
  `coq/Synth/ARM/ArmSemantics.v` gains 26 new `_spec` axioms that pin the
  axiomatic i64 pseudo-op result functions (`i64_const_lo`, `i64_divs_pair`,
  `i64_mul_lo_bits`, etc., introduced as opaque types by v0.8.0 #150) to the
  WASM-spec operation on the combined 64-bit operand pair via the new
  `combine_i32 / lo_of_i64 / hi_of_i64` helpers in `Common/Integers.v`. Each
  axiom is cross-referenced to `docs/analysis/I64_CODEGEN_SURVEY.md` and to
  the `instruction_selector.rs` line numbers that emit the pseudo-op. This
  layer was the missing precursor blocking PRs 2-5 of umbrella #152.
- **5 i64 T1 admit discharges (v0.9.0 PR 1).** `i64_const_correct` in
  `CorrectnessSimple.v` and `i64_{divs,divu,rems,remu}_correct` in
  `CorrectnessI64.v` are now `Qed` via the new spec axioms. Each theorem is
  restated with dual-register hypotheses and dual-register post-conditions
  (R0 = lo_of_i64 result, R1 = hi_of_i64 result), reflecting that an i64
  result spans both halves of the (R0, R1) register pair.
- `I64.rems` and `I64.remu` definitions in `Common/Integers.v` to provide a
  WASM-spec target for the new `i64_rems_pair_spec` / `i64_remu_pair_spec`
  axioms (previously only `I64.divs` and `I64.divu` were defined).

## [0.8.0] - 2026-05-26

**Theme: honest i64 verification foundation.**

v0.8.0 was originally scoped as "i64 T1 result-correspondence parity"
(umbrella issue #147). A clean-room check of the first foundation PR
(#149) surfaced that `coq/Synth/Synth/Compilation.v` modeled i64 ops
as single 32-bit ARM instructions (e.g., `I64Add → [ADD R0 R0 R1]`,
inline comment: *"Simplified: just add low 32 bits"*) while the real
Rust compiler at `crates/synth-synthesis/src/instruction_selector.rs:1450`
emits proper register-pair sequences (`ADDS R0,R0,R2; ADC R1,R1,R3`).
The umbrella's own falsification clause forbade shipping T1 proofs
that "prove a different operation than the compiler emits."

Rather than overclaim or paper over the gap, v0.8.0 ships the
**aligned model + proof tooling** layer, and the actual T2→T1
promotions become v0.9.0's theme. This is a smaller user-visible
delta but a much bigger verification-soundness delta: the existing
i64 proofs now reason about the operation the compiler actually
emits, instead of a degenerate 32-bit slice of it.

**Falsification statement.** v0.8.0 is wrong if (a) the aligned
`Compilation.v` clauses do not match what the Rust compiler emits
(cross-checked against the per-op survey in
[`docs/analysis/I64_CODEGEN_SURVEY.md`](docs/analysis/I64_CODEGEN_SURVEY.md)),
(b) `bazel test //coq:verify_proofs` goes red on a clean v0.8.0
checkout, or (c) any of the 5 strategically-`Admitted` i64 theorems
(4 div/rem + 1 i64_const) are claimed to be Qed anywhere in the
release artifacts.

### Changed
- **`coq/Synth/Synth/Compilation.v` aligned with real Rust i64 codegen** (PR #150).
  28 i64 op clauses updated: I64Add/Sub now emit `ADDS R0,R0,R2; ADC R1,R1,R3`
  (and SUBS/SBC); I64And/Or/Xor emit parallel lo/hi binops; i64 comparison ops
  emit a single `I64SetCond[Z]` pseudo-op; div/rem/mul/shifts/rotates/bit-manip
  emit ArmOp::I64* pseudo-ops mirroring the Rust ArmOp variants. ArmSemantics.v
  gains the real ADDS/ADC/SUBS/SBC instructions plus ~25 axiomatized result
  functions for the pseudo-ops (parallel to how VFP is axiomatized).
  Per-op cross-check against the Rust source is documented in
  [`docs/analysis/I64_CODEGEN_SURVEY.md`](docs/analysis/I64_CODEGEN_SURVEY.md).
- ~36 existence-only (T2) i64 proofs re-proved against the aligned model
  using the existing `solve_single_arm` / `solve_cmp_mov` / `solve_mem_single`
  tactics. **Net: previously had 29 i64 theorems Qed against a model that
  proved the wrong operation; now has 36 i64 theorems Qed against the
  correct model, plus 5 strategically-Admitted theorems pending the
  v0.9.0 lift queue.**

### Added
- **Proof tooling for i64 T1 lifts** (PR #149). Three new tactics in
  `coq/Synth/Synth/Tactics.v`: `synth_binop_proof_i64`,
  `synth_cmp_binop_proof_i64`, and `synth_cmp_unop_proof_i64`. Eleven
  new i64 flag-correspondence lemmas in `coq/Synth/ARM/ArmFlagLemmas.v`
  (`z_flag_sub_eq_i64`, `flags_ne_i64`, `nv_flag_sub_lts_i64`,
  `flags_ltu_i64`, `flags_ges_i64`, `flags_geu_i64`, `flags_gts_i64`,
  `flags_gtu_i64`, `flags_les_i64`, `flags_leu_i64`,
  `z_flag_sub_eqz_i64`), plus 14 supporting boundedness helpers. All
  proofs Qed; 0 Admitted in #149's diff. These are the infrastructure
  the v0.9.0 lift PRs will consume.

### Documentation
- **Architectural finding: ARMv7-M FPv5 has no F64↔I64 VCVT** (PR #148).
  The four WASM ops `F64ConvertI64S/U` and `I64TruncF64S/U` listed under
  v0.7.0's "Deferred to follow-up" cannot be implemented as
  single-instruction VCVTs on Cortex-M7DP — the 64-bit integer ↔
  floating-point VCVT encodings are ARMv8-A FEAT_FP only, not present
  in M-profile FPv5-D16. Closing these requires a multi-instruction
  software sequence plus WASM-trap integration plus matching Rocq
  proofs — deferred to a later floating-point milestone. Full analysis
  in [`docs/analysis/ARMV7M_F64_I64_VCVT_FINDING.md`](docs/analysis/ARMV7M_F64_I64_VCVT_FINDING.md).
  Selector continues to surface a typed `Error::Synthesis`; no
  behavior change vs. v0.7.0.
- **I64 codegen survey** at [`docs/analysis/I64_CODEGEN_SURVEY.md`](docs/analysis/I64_CODEGEN_SURVEY.md):
  per-op extraction of what the Rust compiler emits for every i64 WASM
  op, with line citations into `instruction_selector.rs`. Reviewers
  audit Compilation.v against the Rust source mechanically using this
  file.

### Fixed
- **Bazel rocq_library dep wiring**. `rules_rocq_rust` requires every
  `Require Import Synth.X.Y.` in a `.v` file to be matched by a
  corresponding `:y` target in the library's `deps` list — transitive
  deps through intermediate targets do **not** propagate the `-Q`
  flags to `coqc`. Synth's `:arm_instructions`, `:arm_semantics`,
  `:compilation`, `:tactics`, and `:correctness_*` rocq_libraries were
  relying on transitive resolution that happened to work on main only
  because cached `.vo` files masked the missing flags. PR #150's
  alignment changes broke the happy accident; the deps are now
  explicit (matches the pattern in
  `pulseengine/loom/proofs/BUILD.bazel`).

### Deferred to v0.9.0
- **i64 T1 result-correspondence promotions.** The original umbrella's
  scope: 30 T2 → T1 lifts (arithmetic, bitwise, shifts/rotates,
  comparisons, bit-manip) plus discharging the 5 admits #150 introduced
  (4 div/rem T1 + 1 i64_const T1). These now ride into v0.9.0 as the
  primary theme, against the now-aligned model. Tracked in #147.
- F64↔I64 conversion implementations (see Documentation section).
- F32DemoteF64 (deferred from v0.7.0).

## [0.7.0] - 2026-05-25

Floating-point breadth + verifiable signing CI — synth now compiles
WASM modules with double-precision FP on Cortex-M7DP targets (i.MX RT1062
class), and the sigil keyless-signing path is now exercised end-to-end
in CI against a sha256-pinned wsc v0.9.0. PRs #140 (Phase 5 e2e),
#141 (f64 codegen).

**Falsification statement.** v0.7.0 would be wrong if (a) a WASM module
using only the f64 ops listed below produces an ELF that fails to link,
returns a synthesis error on a Cortex-M7DP target, or computes a result
that disagrees with the WASM reference on a covered op; or (b) the new
`signing-e2e.yml` workflow goes red on a clean `v0.7.0` checkout (cases
1 and 2 must remain hard checks; case 3 is xfail against
[sigil#135](https://github.com/pulseengine/sigil/issues/135)).

### Added

#### f64 codegen — ARM VFP-D end-to-end
- **WASM f64 modules now compile on Cortex-M7DP targets**
  (double-precision FPU, `FPUPrecision::Double`). The non-optimized
  selector (`InstructionSelector::select_with_stack`) lowers every
  f64 op for which the backend has a direct VFP-D encoding:
  arithmetic (`F64Add/Sub/Mul/Div`), comparison
  (`F64Eq/Ne/Lt/Le/Gt/Ge`), unary math
  (`F64Abs/Neg/Sqrt/Ceil/Floor/Trunc/Nearest`), binary math
  (`F64Min/Max/Copysign`), constants (`F64Const`), memory
  (`F64Load/Store`), and the i32/f32 conversion / bitcast family
  (`F64ConvertI32S/U`, `F64PromoteF32`, `F64ReinterpretI64`,
  `I64ReinterpretF64`, `I32TruncF64S/U`). Values live in VFP
  D-registers (D0..D15), allocated via a wrap-around counter
  mirroring the f32 S-register allocator.
- **Targets without double-precision FPU fail cleanly.** F64 ops
  on Cortex-M3 (no FPU) or Cortex-M4F (single-precision only) now
  surface a typed `Error::Synthesis` whose message names the
  missing capability ("target {} has no FPU" or "target {} lacks
  double-precision FPU"). Replaces the previous blanket "F64 not
  supported" path, and matches the existing validate_instructions
  feature-gate behavior. Silent miscompilation or panic is
  impossible — every f64 op is matched explicitly.
- **VFP-D encoding test coverage.** 24 new byte-level encoder
  tests cross-checked against the ARMv7-M Architecture Reference
  Manual (Section A7.5) cover VADD/VSUB/VMUL/VDIV.F64,
  VABS/VNEG/VSQRT.F64, VLDR/VSTR.64, VCVT.F64.F32, and
  VMOV core ↔ D-register. The coprocessor-11 (cp11 / 0xB)
  selection bit is verified independently from each arithmetic
  op's bit pattern.
- The optimized path (`optimize_full` in `synth-synthesis`) still
  declines modules containing f64 ops and falls back to the
  non-optimized selector (PR #126 behavior, unchanged); the
  fallback path is what now compiles f64 modules end-to-end.

#### Deferred to follow-up
- f64 ↔ i64 conversions (`F64ConvertI64S/U`, `I64TruncF64S/U`)
  remain unimplemented — they require i64 register-pair handling
  in the VFP-D backend. The selector emits a typed error
  mentioning "i64 register pairs on 32-bit ARM" when these ops
  are encountered, consistent with the existing f32 behavior.
- `F32DemoteF64` (round f64 to f32) is not yet handled — needs a
  `VCVT.F32.F64 Sd, Dm` ArmOp variant in the encoder.
- Extending the optimized IR path (`wasm_to_ir` → `ir_to_arm`) to
  model f64 is a separate, larger feature.

### Internal
- CI: `signing-e2e.yml` workflow added (Phase 5 end-to-end). Runs three
  wsc keyless cases against a sha256-pinned wsc v0.9.0. Case 3
  (tamper-negative) is `xfail` against current wsc — see
  [pulseengine/sigil#135](https://github.com/pulseengine/sigil/issues/135):
  `wsc verify --keyless` accepts WASM modules whose signed payload has
  been byte-modified after signing. Documented in
  `docs/sigil-integration.md`.

## [0.6.0] - 2026-05-24

Supply-chain close-out — synth produces all six evidence layers from
rivet#107's table (SLSA + cosign + SBOM + build-attest + signed-output
+ sbom-record). PRs #135 (Phase 5) and #136 (Phases 4 + 6).

### Added

#### CLI — sign synth's output ELF binaries (release roadmap Phase 5)
- **`synth compile --sign-output`** invokes sigil's
  `wsc sign --keyless --format elf` after writing the ELF, attaching a
  Sigstore keyless signature in place. Off by default — opt in per
  invocation; the unsigned compile path is unchanged for consumers
  without `wsc` installed. Composes with `--all-exports` (one signing
  call covers the multi-function ELF) and with `--sbom` (the SBOM
  records the unsigned synth output; the on-disk ELF after this
  command is the signed version). When `wsc` is missing, synth exits
  non-zero with an actionable error pointing at sigil's install
  instructions. See [`docs/sigil-integration.md`](docs/sigil-integration.md)
  for the trust model, verification command, and the wsc-version
  contract assumption.

#### Release pipeline — Phases 4 + 6
- **Phase 4 — crates.io trusted publishing.** New workflow
  `.github/workflows/publish-to-crates-io.yml` publishes the
  workspace's public crates (`synth-cli`, `synth-core`, `synth-frontend`,
  `synth-synthesis`, `synth-backend`, `synth-backend-{awsm,wasker,riscv}`,
  `synth-cfg`, `synth-opt`, `synth-verify`) on every `v*` tag via
  crates.io OIDC trusted publishing — no stored `CRATES_IO_TOKEN`.
  Internal-only crates (`synth-analysis`, `synth-abi`, `synth-memory`,
  `synth-qemu`, `synth-test`, `synth-wit`) carry `publish = false`.
  Dependency-order walk lives in `scripts/publish.rs` (compiled by
  `rustc` at workflow start). User-side step still required:
  per-crate trusted-publisher registration on crates.io.
- **Phase 6 — toolchain SBOM auto-emit.** `release.yml` now installs
  `cargo-cyclonedx` and writes `synth-v<VERSION>.cdx.json` (CycloneDX
  1.5 JSON) into the release assets before the SHA256SUMS step, so the
  existing cosign signature over `SHA256SUMS.txt` transitively covers
  the SBOM. Complements (does not replace) the per-compilation SBOM
  from `synth compile --sbom`.

### Changed
- Workspace `version` bumped from `0.1.0` to `0.6.0` to support
  crates.io trusted publishing (real semvers required) and to align
  the in-tree version with the next release tag. Going forward the
  workspace version is bumped pre-tag in lockstep with the release
  tag. Every published crate's internal `path` deps now also carry
  an explicit `version = "0.6.0"` so `cargo publish` can resolve
  them on crates.io.

## [0.5.0] - 2026-05-23

Verification & robustness release. Three workstreams: prototype-to-
production validator pattern, panic-free optimized lowering with the
gating fuzz harness restored, and the RV32 i64 integer surface
completed.

### Added

#### Verification — validator pattern reaches production (#76)
- **`Z3ArmValidator` now covers the full i32 + i64 op surface** —
  arithmetic, logic, shifts/rotates, comparisons, unary ops, div/rem
  for i32; the same arithmetic/logic/shift/comparison surface for
  i64, modeled as 64-bit bitvectors and decomposed into the (lo, hi)
  register pair the ARM lowering uses. Per-op Z3 SMT validation
  replaces hand-written Rocq lemmas for the i64 surface (the layer
  where Rocq is most painful). Negative tests confirm the validator
  rejects deliberately wrong lowerings. **133 synth-verify tests.**
  Closes #76 (CompCert-style untrusted-solver + trusted-validator
  strategy); sidesteps #73 (Rocq divergence). (#133)

#### RISC-V — i64 div/rem (Phase 3 completes the i64 integer surface)
- **`I64DivS` / `I64DivU` / `I64RemS` / `I64RemU`** lower to inline
  software long division (one shared 64-iteration restoring-binary-
  division core; signed wrappers compute magnitudes via branchless
  abs and fix the result sign). Wasm trap semantics honored:
  divide-by-zero traps via 64-bit-or-of-halves; `INT64_MIN / -1`
  overflow trap is emitted only for `div_s` — `rem_s` correctly does
  not trap there. **+11 tests, 158 RV32 selector tests.** (#131)

### Fixed

#### Optimized path — panic-free, fuzz re-gated
- **`ir_to_arm` returns `Result` instead of panicking** on an
  unmapped vreg. The `get_arm_reg` defensive panic (PR #101) was the
  last remaining panic site in the optimized lowering pipeline;
  166 call sites threaded through `?`. The backend falls back to
  the direct selector on `Err` (same shape as the issue-#120 float
  fallback). The diagnostic content of the original panic is
  preserved in the `Err` message — the bug-finder role still holds.
- **`pop_i32_unary!` macro converted to `?`** — sibling fix. The
  earlier slot_stack Result conversion missed this macro because
  its `.expect(...)` ended with `,` (macro-arg) not `;`
  (statement); the re-gated fuzz harness caught it on the first
  run.
- **`wasm_ops_lower_or_error` fuzz harness re-promoted to gating**
  (`gating: true`) — closes debt open since v0.3.1 / PR #117. The
  gating harness now serves as a permanent clean-room verifier of
  the panic-free invariant. (#132)

## [0.4.0] - 2026-05-22

### Added

#### RISC-V backend — i64 Phase 2
- **16 new i64 ops** in the RV32IMAC selector, building on the Phase 1
  typed register-pair model (v0.3.1):
  - `I64Mul` — low-64 product via `mul` + `mulhu`.
  - `I64Shl` / `I64ShrS` / `I64ShrU` — runtime-amount shifts with the
    cross-word (`shamt >= 32`) case handled.
  - `I64Rotl` / `I64Rotr` — composed from cross-word shifts.
  - `I64Clz` / `I64Ctz` / `I64Popcnt` — base-ISA software sequences
    (no Zbb dependency).
  - `I64{Lt,Le,Gt,Ge}{S,U}` — the hi-then-lo 64-bit comparison ladder.
  - `I64Extend8S` / `I64Extend16S` / `I64Extend32S`.
- i64 `div`/`rem` remain deferred to Phase 3 (need a `__divdi3`-style
  runtime); they fail loudly with `Unsupported`, not silently. (#128)

#### Supply chain — CycloneDX SBOM
- **`synth compile --sbom`** writes a CycloneDX 1.5 JSON SBOM
  (`<output>.cdx.json`, or an explicit path) documenting the synth
  compiler, the input WASM module (SHA-256 + size), the output ELF
  (SHA-256, size, target triple, backend), and the WASM module's
  imports as a dependency graph. This is the artifact consumed by
  `rivet import --format cyclonedx` for rivet #107's `sbom-record`.
  See `docs/sbom.md`. (#129)

### Changed
- Closed #72 (explicit WASM value-stack tracking): the production
  lowering path (`select_with_stack`) already tracks the value stack
  deterministically, and the `Replacement::Var`/`Inline` silent-`Nop`
  variants now error. The round-robin `select_default` flagged by the
  issue is test-only and never reaches a compiled binary.

## [0.3.1] - 2026-05-21

First release built and published by the automated release pipeline:
cross-platform binaries, SHA256 checksums, SLSA build provenance, and
cosign keyless signatures (see `docs/release-process.md`).

### Added

#### RISC-V backend — toward ARM parity
- **`WasmOp::Call` leaf-call lowering** — arguments marshalled into
  `a0..a7` per the RV psABI, label-based `RiscVOp::Call` resolved by the
  ELF builder. i64 call args and back-to-back calls with surviving
  results are deferred to v0.4 (need function-signature plumbing). (#116)
- **i64 Phase 1** — the selector's value stack is now a typed
  `Vec<VstackVal>` (`I32` / `I64 { lo, hi }`). i64 const, add, sub,
  and/or/xor, eq/ne/eqz, extend_i32_s/u, wrap_i64, and load/store. (#119)

#### Binary safety — Phase 1
- **`--safety-bounds` umbrella flag** (`mpu` / `software` / `mask` /
  `none`) with `--bounds-check` kept as a deprecated alias. RV32
  software bounds checks (`bgeu` + `ebreak` trap block), RV32 signed
  division overflow trap, and `safety-manifest.json` emission. (#115)

#### Verification
- **Validator-pattern prototype** — `CertifiedSelection` + `Validator`
  trait + `Z3ArmValidator` for `I32Add`. First step of the CompCert-
  style certifying-validator strategy toward retiring divergent Rocq
  proofs. (#113, issues #73 / #76)

#### Release engineering
- **Automated release pipeline** (`release.yml`) — tag-triggered
  cross-platform binary matrix, `SHA256SUMS.txt`, SLSA provenance via
  `actions/attest-build-provenance`, cosign keyless signing, GitHub
  release automation. `docs/release-process.md` documents the process
  and a 5-phase rollout plan. (#123)

### Fixed

#### Silicon-blocking codegen
- **`wasm_to_ir` slot-model rewrite** — `inst_id` was overloaded as both
  the unique IR id and the vreg-slot index, so any op that consumed a
  stack slot without producing one (`Drop`, `LocalSet`, stores, …)
  corrupted downstream back-references — a silent miscompilation Gale
  caught on real silicon. Decoupled via an explicit `slot_stack`. (#122,
  issue #121)
- **f32/f64 in the optimized path** — float ops fell through to
  `Opcode::Nop`, leaving downstream consumers with unmapped vregs and
  tripping the defensive panic. `optimize_full` now declines float
  modules with a typed error and the backend falls back to the
  non-optimized selector, which lowers f32 via VFP/FPU. (#126, issue
  #120)

#### Robustness
- **Pre-flight wasm stack-underflow check** (`wasm_stack_check`) — the
  lowering pipeline returns a typed `Err` on malformed input instead of
  panicking. `wasm_to_ir` now returns `Result` and propagates
  slot-stack underflow rather than `.expect()`-panicking. (#117)
- **`synth verify` exits non-zero** when the binary was built without
  `--features verify`, instead of printing a hint and exiting
  success-shaped — a no-op verify step silently passing CI is a
  correctness-of-process bug. (#125, issue #124)

### Changed
- CHANGELOG backfilled with per-version sections for v0.1.1–v0.3.0. (#114)

### Internal
- cargo-fuzz harness `i64_lowering_doesnt_clobber_params` gained a
  carve-out for return-value-placement dead stores. (#118, closes #112)
- `fuzz/seed_corpus/` directory layout for committed regression seeds;
  the fuzz-smoke workflow replays them on every run.

## [0.3.0] - 2026-05-15

### Added

#### Optimizations
- **`(i32.const C)(i32.load offset=O)`** folds to a single 4-byte
  `LDR rd, [base, #(C+O)]` when `C+O ≤ 4095`. Drops from ≥10 bytes
  (MOVW+MOVT+LDR triplet). Applies to load/store + sub-word variants. (#96)
- **u64-packed FFI return extraction**: `(i64.shr_u 32; i32.wrap_i64)`
  and friends lower to a direct hi/lo register rename. **83% size
  reduction** on the canonical pattern (48 bytes → 8 bytes). (#98)

#### Test + verification infrastructure
- 59 new semantic-correctness tests covering every i64 wasm op. Closes
  the gap that allowed #93 to ship. (#99)
- 37 tests of coverage uplift for the v0.1.1 diff. (#92)
- 4 cargo-fuzz harnesses + CI smoke gate (#100):
  - `wasm_ops_lower_or_error` (gating) — arbitrary `Vec<WasmOp>` through
    both lowering paths, asserts no panic / no unencodable instruction
  - `wasm_to_ir_roundtrip_op_coverage` (gating) — value-producing ops
    must emit live IR (catches the #93-class silent-drop bug)
  - `i64_lowering_doesnt_clobber_params` (exploration) — random
    i64/i32-param mixes, asserts AAPCS preservation
  - `encoder_no_panic` (exploration) — random ArmOp values, encoder
    panic-freedom
- Spectre/csdb policy doc + aarch64 CVE audit (CVE-2026-34971 /
  CVE-2026-34944) + arXiv 2604.17391 citation. (#105)
- 842-line binary-safety design covering MPU/PMP/CFI/PAC/BTI/MSPLIM with
  per-target applicability matrix and 5-phase roadmap. (#110)

### Fixed

#### AAPCS bug class — systematic closure
- 24 i64 ops (Eq/Ne/Lt/Le/Gt/Ge × Signed/Unsigned, Mul/Div/Rem,
  Rotl/Rotr, Clz/Ctz/Popcnt, Extend8/16/32 Signed, I32WrapI64)
  re-routed through `alloc_consecutive_pair`. (#106, #103)
- CSE missing arms for `MemLoad`/`MemStore`/`Extend` consumers added —
  fixes silent miscompile when CSE killed a duplicate load. (#107, #104)
- **Systematic audit**: 47 hardcoded R0..R3 sites swept, 6 new `Opcode`
  variants, 27 regression tests. (#108)
- `WasmOp::Call` had no `wasm_to_ir` handler — fell through to `Nop`,
  causing recursive `fib` to silently miscompile. (#109)
- **Defensive panic** on unmapped vreg replaces the silent `R0` fallback.
  Future wasm_to_ir gaps now crash the compiler with a diagnostic instead
  of producing miscompiled firmware. (#101)
- `I32WrapI64` no longer preassigns R0 — defers to function-return
  epilogue. (#111)

### CI / infrastructure
- Test + Clippy moved back to ubuntu-latest (smithy runners couldn't
  hold the z3-sys C++ build's intermediate files). (#102)
- Fuzz workflow split into gating (2 harnesses) + exploration (2 harnesses,
  `continue-on-error: true`). Promotion criterion documented.

## [0.2.1] - 2026-05-10

### Fixed
- **Silicon-blocking memset i64-codegen non-terminating loop** on
  Cortex-M. `optimizer_bridge::wasm_to_ir` had no handler for
  `I64ExtendI32U` / `I64ExtendI32S` / `I32WrapI64` — their result vregs
  were never mapped to ARM registers, and `get_arm_reg`'s silent R0
  fallback caused subsequent i64 shifts to read R0 as `rm_lo`/`rm_hi`,
  destroying memset's destination pointer. Discovered on real
  STM32G474RE silicon at `memset+0x4c` during Zephyr's `z_bss_zero`.
  Synth-emitted memset was 454 bytes vs picolibc's ~80 and looped
  forever. (#93 / #97)

## [0.2.0] - 2026-05-10

### Added — RISC-V RV32IMAC GA

- New `synth-backend-riscv` crate: RV32IMAC encoder, ELF builder
  (EM_RISCV=0xF3), PMP allocator, instruction selector, bare-metal
  startup + linker script generators.
- CLI: `--backend riscv`, `--target riscv32imac/rv32imac/rv32i/rv32gc/rv64imac/rv64gc`.
- New `synth riscv-runtime` command emits `startup.c` + `linker.ld` for
  cross-compilation with `riscv64-unknown-elf-gcc`.
- Selector covers the i32 surface (arithmetic, logic, shifts,
  comparisons, division with trap-on-zero), `i32.load/store` +
  sub-word load8/16 + store8/16, and control flow (block, loop,
  if/else, br, br_if). Locals for params 0..7.
- 98 RISC-V backend tests passing; encoder cross-validated against
  canonical RV32 hex encodings.
- Renode RV32IMAC platform (`tests/renode/synth_riscv.repl`) wired into
  Bazel CI.
- Offline integration smoke + end-to-end calculator demo.

### Known gaps (deferred to v0.3.x)
- i64 lowering for RV32 (register pairs)
- RV32F/D floating point
- br_table jump-table emission
- Cross-function calls + relocations
- RISC-V Rocq proofs

## [0.1.1] - 2026-05-10

### Fixed — AAPCS regalloc bugs (real-hardware-found via gale silicon tests)
- **Optimized path** — `optimizer_bridge::ir_to_arm` no longer hardcodes
  i64 ops to R0:R1 / R2:R3. New `alloc_i64_pair` picks free callee-saved
  pairs (R4..R11) skipping live param registers. Fixes silent corruption
  of i32 params when an i64 op ran before all params were read.
- **No-optimize path** — `select_with_stack` now allocates a stack frame
  for non-param locals and uses 8-byte STR/LDR for i64 locals so the
  upper half doesn't get dropped. Fixes corruption of the callee-saved
  spill area when a function has any non-param local.

### Added
- `HardwareCapabilities::imxrt1062()` — Cortex-M7 single-precision FPU,
  16 MPU regions, 8 MB QSPI flash, 1 MB OCRAM.
- `HardwareCapabilities::stm32h743()` — Cortex-M7 double-precision FPU,
  16 MPU regions, 2 MB Flash, 1 MB RAM.
- CLI `--hardware {imxrt1062,stm32h743}` and target-info wired up.
- Renode `synth_cortex_m7.repl` profile + `cortex_m7_test.robot`.
- MPU allocator tests proving 16-region operation on M7-class parts.
- CLI `--relocatable` flag — forces ET_REL output even when the wasm
  has no imports, for linking into a host build system (e.g. Zephyr).

### Toolchain hygiene
- 8 clippy errors fixed (Rust 1.95 lint refresh): `unnecessary_sort_by`,
  `collapsible_match`, `collapsible_if`, `manual_checked_division`.

## [0.1.0] - 2026-03-21

### Added

#### Compiler
- WebAssembly-to-ARM Cortex-M AOT compiler
- ~93 WASM opcodes compile to ARM (i32, i64, f32); SIMD/Helium encoding experimental; f64 decoded but not compiled
- Full control flow (block, loop, if/else, br, br_if, br_table, call)
- Sub-word memory operations (load8/16, store8/16)
- memory.size / memory.grow
- Globals, select, i64 register pairs
- ARM Thumb-2 instruction encoding
- VFP/FPU support (f32; f64 not yet supported in instruction selector)
- WASM SIMD to ARM Helium MVE (Cortex-M55) — encoding and instruction selection implemented, unit-tested only

#### Output
- ELF binary output with vector table and startup code
- Linker script generation (STM32, nRF52840, generic)
- MPU region configuration
- `synth compile --link` cross-compilation pipeline via arm-none-eabi-gcc

#### CLI
- `synth compile` -- compile WASM/WAT to ARM ELF
- `synth disasm` -- disassemble ARM ELF binaries
- `synth verify` -- Z3 SMT translation validation
- `synth backends` -- list available compilation backends
- Target profiles: cortex-m3, cortex-m4, cortex-m4f, cortex-m7, cortex-m7dp, cortex-m55

#### Verification
- Rocq mechanized proofs (233 Qed / 10 Admitted)
- All i32 operations (arithmetic, division, comparison, bit-manip, shift/rotate) have T1 result-correspondence proofs
- Z3 SMT translation validation (53 verification tests)
- STPA safety analysis (losses, hazards, UCAs, constraints)
- Rivet SDLC artifact traceability (250+ artifacts)

#### Testing
- 895 tests, all passing
- 227/257 WebAssembly spec test files compile
- Renode ARM Cortex-M4 emulation tests via Bazel

#### Examples & Integrations
- Zephyr RTOS integration examples
- Anti-pinch window controller (automotive safety demo)
- OSxCAR WASM compilation test

---

## Pre-release Development

### 2025-11-21
- Completed Phase 3a: 100% WASM Core 1.0 coverage (151 operations)
- Added Loom ASIL evaluation and integration analysis
- Added Bazel build system infrastructure

### 2025-11-17
- Initial codebase with 14 Rust crates
- Z3 verification framework
- ARM instruction encoding
- ELF generation
