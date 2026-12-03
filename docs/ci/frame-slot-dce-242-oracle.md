# ci.yml notes: job `frame-slot-dce-242-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-RA frame-slot DCE (#242): EXECUTE flat_flight (stack-reload forwarding +
dead-frame-store elimination, DEFAULT-ON since the #242 feature-loop flip)
under unicorn (UC_ARCH_ARM / Thumb) and diff flight_algo's return value vs
wasmtime across several sensor inputs, in BOTH the shipped default AND the
SYNTH_NO_STACK_FWD=1 opt-out (a default flip is only safe if the shipped path
AND its rollback both match), with linear memory seeded exactly as wasmtime's.
Also asserts the two configs emit DIFFERENT bytes (the flip is engaged). The
paired passes turn frame reloads into register moves and remove the now-dead
stores (flight_algo sp-traffic 20→7, 139→135 insns). Isolated job: emulation
deps pip-installed here ONLY.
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
