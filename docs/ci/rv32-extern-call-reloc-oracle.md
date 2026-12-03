# ci.yml notes: job `rv32-extern-call-reloc-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#871: the gale thin-seam driver shape — exported functions calling an
imported 2-function mmio seam — must LOWER on `-b riscv --relocatable`
(pre-fix: every seam-using export was skipped, so no driver could
dissolve to RISC-V). The differential verifies (1) every export emits +
`nm -u` lists exactly the imports, (2) each `.rela.text` entry is a real
R_RISCV_CALL_PLT at a placeholder auipc/jalr pair with the right symbol
(a wrong offset/symbol is a silent link-time miscompile), (3) ARM-shape
parity on the same wasm, (4) a REAL link (ld.lld) against mmio stubs,
and (5) execution of the linked image under unicorn (UC_ARCH_RISCV) vs
wasmtime ground truth. Isolated job: emulation deps pip-installed here.
```

<a id="note-2"></a>
## Note 2

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
