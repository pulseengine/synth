# ci.yml notes: job `stack-args-503-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-ORACLE-001 (#242, #503): EXECUTE functions that need the AAPCS
stack-argument path with >8 scalar i32 params/args under unicorn
(UC_ARCH_ARM / Thumb), via the SHIPPED direct path (--relocatable, what
falcon uses), and diff the result vs wasmtime. Guards the #503 fix: the arm
backend used to SKIP (emit no code for) any function with >8 scalar params
or a call passing >8 args — 3 reachable falcon helpers were dropped. The fix
lifts the conservative caps over the already-generic incoming_params /
emit_stack_args machinery, leaning on the existing 12-bit [sp,#imm] guards.
Covers a HIGH param count (sum25, reading param 24) and an outgoing 10-arg
call. The 64-bit stack-param case stays refused (a #503 follow-up). Isolated
job: emulation deps pip-installed here ONLY.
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
