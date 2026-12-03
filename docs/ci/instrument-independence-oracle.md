# ci.yml notes: job `instrument-independence-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
THE LESSON THIS JOB PINS. v0.53 proved BY MUTATION that emptying
`cfg_exit_observable` — the exit contract the join-aware graph allocator
and its own CFG validator SHARE — emits code leaving the return value in
the WRONG REGISTER, and that BOTH per-compilation validators accept it
(`validate_cfg_rewrite` -> Ok, VCR-RA-003 -> Consistent). Only execution
caught it: two independent-LOOKING instruments, one shared blind spot,
and a counterexample to the claim that per-compilation validation is an
independent check on the code generator.

This job re-applies that EXACT mutation (the committed patch, not a
reconstruction) and asserts on ONE compilation that the two dataflow
validators are still GREEN while VCR-VER-004 `validate_abi_contract`
REJECTS with a concrete violation naming the ABI result register — i.e.
that the class is now caught STATICALLY, and by an instrument that fails
DIFFERENTLY (forward value analysis, obligation = the AAPCS result
registers hard-named in its own source, CFG re-derived from both streams,
nothing taken from the pass).

It asserts the BASELINE direction FIRST — the unmutated compiler must
still apply AND must not be rejected — so a false-rejection regression
(the v0.50 `JoinValueNotAvailable{R8}` class) fails this job before it
ever reaches the mutation. Isolated job: the script mutates the working
tree and rebuilds, then always restores it.
```

<a id="note-2"></a>
## Note 2

```text
THE DEFAULT PATH, not the spike. The gate above guards the flag-OFF
graph-colouring allocator; this step asks the same ABI question of the
allocator every `synth compile` actually runs, and holds the answer to a
floor: ZERO violations (a violation is either a real shipping miscompile
or — far likelier, since the shipping bytes are frozen-pinned and
execution-differentialed — a FALSE REJECTION by the new instrument, and
neither may pass silently), plus a pinned `Holds` count so a change that
makes the checker SEE LESS of the shipping path is visible instead of
absorbed. Red-first in both directions (injected violation; stub binary
emitting no verdicts) — see the script docstring.
```

<a id="note-3"></a>
## Note 3

```text
The grep asserts the machine-readable 4/4 AND a non-zero OK count (#890):
exit 0 alone is not trusted, and a run that silently skipped every
assertion would otherwise pass while gating nothing.
```

<a id="note-4"></a>
## Note 4

```text
#910: close the job with what it EXECUTED. Asserts every oracle
met its declared floor AND that the expected number of them
reported at all — a step deleted, commented out, or skipped by an
early exit leaves the ledger short, which is a red job rather than
a quietly smaller number. Also writes the measured totals to the
step summary, per unit, never summed.
```
