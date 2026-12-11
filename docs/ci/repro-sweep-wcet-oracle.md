# ci.yml notes: job `repro-sweep-wcet-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#890: the SOUNDNESS evidence for --emit-wcet. The cargo gate
(wcet_bound_gate.rs) pins the bounds analytically; these five harnesses
are the only thing that EXECUTES the fixtures under unicorn and checks
`bound_cycles >= executed_instructions`, i.e. that the bound synth
publishes is actually an upper bound. They were unwired — the soundness
claim in CLAUDE.md rested on a hand-run script.
SYNTH must be ABSOLUTE here: these harnesses chdir into a temp dir.
```

<a id="note-2"></a>
## Note 2

```text
#890: these oracles were never CI-run, so their host deps were never
discovered. wat2wasm is absent on the runner and several fixtures
build their .wasm from .wat at test time (the #850/#881 class).
Since 2026-12-11 (wat2wasm-source) the assembler is `wasm-tools parse`
from the varve layer (.github/actions/wasm-tools), not apt's wabt: an
`apt-get update` 403 from packages.microsoft.com once left wabt
uninstalled and no oracle ran (run 48833722033). Equivalence vs wabt
1.0.42 over the fixtures: identical once custom sections are
stripped (the only difference is wasm-tools' `name` section).
```

<a id="note-3"></a>
## Note 3

```text
RQ-71-STACKDEPTH (#1341): the stack figure is not a WCET phase — it is a
sibling pass with a different composition rule (MAX over the call tree,
not a trip-weighted sum) and a different decline set. It rides in this
job because it needs the same unicorn dependency, which the cargo gates
do not have.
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
