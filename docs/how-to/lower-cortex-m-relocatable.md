# Lower a module to a relocatable Cortex-M object

You have a WebAssembly module and your own firmware build (a linker script, a
startup file, an RTOS) that should call into it. This page produces an ELF
relocatable object (`ET_REL`) for a Cortex-M7 with double-precision FPU that
you link like any other `.o`.

<a id="module"></a>
## The module

The commands below compile `counter.wat`, a module with one active data
segment and one global with a nonzero initializer:

```wat
(module
  (memory (export "memory") 1)
  (data (i32.const 16) "\2a\00\00\00")
  (global $ticks (mut i32) (i32.const 100))
  (func (export "tick") (result i32)
    (global.set $ticks (i32.add (global.get $ticks) (i32.load (i32.const 16))))
    (global.get $ticks)))
```

<a id="compile"></a>
## Compile

<!-- snippet:lower-cortex-m-relocatable command -->
```sh
synth compile counter.wat -t cortex-m7dp --cortex-m --relocatable --embedder-data-init --embedder-global-init -o counter.o
```

<!-- snippet:lower-cortex-m-relocatable output -->
```text
Compiled 1 functions to counter.o
  Total code size: 24 bytes
  ELF size: 452 bytes
  Relocations: 0 (requires linking with Kiln bridge)
  ELF type: relocatable object (ET_REL)

  Link with: arm-none-eabi-ld -o firmware.elf counter.o <objects defining the imports and your startup>
  (each wasm import is an undefined symbol named by its bare field name; the embedder sets R11/R10/R9 before any export runs — docs/embedder-abi-relocatable-arm.md)

Function addresses:
  Use 'synth disasm counter.o' or 'objdump -t counter.o' to see symbols
```

synth also prints `INFO` log lines with timestamps. They are left out here.

- `-t cortex-m7dp` selects Thumb-2 with the double-precision FPU. Other targets
  are listed by `synth compile --help`.
- `--relocatable` emits an object for your linker instead of a complete image.
  Each wasm import becomes an undefined symbol named by its bare field name.
- `--embedder-data-init` and `--embedder-global-init` say that **your
  embedder** writes the module's data segments into linear memory and seeds the
  globals table with the initial values before any export runs. The object
  carries neither.

<a id="refusal"></a>
## Without the two flags, synth refuses

A relocatable object cannot initialize memory or globals itself. Without the
flags, synth refuses rather than emit code that would read whatever the target
memory holds:

<!-- snippet:lower-cortex-m-relocatable-refused command -->
```sh
synth compile counter.wat -t cortex-m7dp --cortex-m --relocatable -o counter.o
```

<!-- snippet:lower-cortex-m-relocatable-refused output -->
```text
Error: module carries 1 active data segment(s), but the ARM relocatable object does not materialize data segments on this path (no code references a __synth_wasm_data region, so no data section is emitted) — a load from the initialized region would silently read whatever the target memory holds at runtime; refusing (#1041). Compile self-contained (drop --relocatable; the multi-function Cortex-M image ships the segments and copies them at reset, #758), use --native-pointer-abi (the region ships as .data), or pass --embedder-data-init to declare that your embedder populates the segments at instantiation. Relocatable data-segment init in the object itself is a documented follow-on (VCR-REACH-002).
```

The exit code is 1. A module with a nonzero global initializer and no data
segments is refused the same way until you pass `--embedder-global-init`.

<a id="embedder-contract"></a>
## What your embedder must do

Before calling any export, set R11 to the linear-memory base, R10 to its size
in bytes and R9 to the globals-table base, and never let linked code write
them. Copy the data segments and global initial values from the wasm module.
The full contract, with the emitting code cited, is
[docs/embedder-abi-relocatable-arm.md](../embedder-abi-relocatable-arm.md);
`synth verify-embedder <linked-elf>` checks the register half of it.

Both commands on this page run in synth's CI on every change
(`scripts/docs_snippets.sh`, snippets `lower-cortex-m-relocatable` and
`lower-cortex-m-relocatable-refused`).
