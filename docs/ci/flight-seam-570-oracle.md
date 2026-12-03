# ci.yml notes: job `flight-seam-570-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #212/#215, #570): EXECUTE the two flight_seam silicon
fixtures (inlined w/ internal `bl filter_step`, and flat fully-dissolved)
compiled via the SHIPPED direct path (--relocatable) under unicorn
(UC_ARCH_ARM / Thumb) and diff flight_algo's result vs wasmtime (anchor
0x07FDF307). Guards the #212 R12-scratch reservation and #215 exposure on
the relocatable path. Previously a dev-only script: it drifted silently
when the #394 name work changed symbol naming (#570) — CI-gating it here
so harness drift reddens instead of rotting. Symbols come from the ELF
symtab, not `synth disasm` text (host-dependent, PR #489). Isolated job:
emulation deps pip-installed here ONLY.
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
