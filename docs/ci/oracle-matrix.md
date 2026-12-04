# ci.yml notes: jobs `oracle-matrix-plan` and `oracle-matrix`

<a id="note-1"></a>
## Note 1

```text
The uniform execution oracles run from ONE data file,
.github/oracle-matrix.yaml, instead of one copy-pasted job each. An entry
names a repro script and a runner pool, nothing else. This job builds
`oracle-matrix` (crates/synth-oracle/src/bin/oracle-matrix.rs) and runs it
twice:

1. On a PLANTED fixture
   (crates/synth-oracle/tests/fixtures/oracle-matrix/shell-command.yaml)
   whose `script` carries a shell command. It must exit 1 and refuse that
   entry for its shape; the grep pins the reason, so a validator that
   stopped checking the shape (and refused it only because no such file
   exists) turns this step red.
2. On the real data file, emitting the matrix as a job output. Any problem
   (unknown key, a path outside scripts/repro/<[A-Za-z0-9_]+>.py, a missing
   or non-`wired` script, a duplicate, a pool outside {rust-cpu, light}, an
   empty list) fails the job, and no leg starts.
```

<a id="note-2"></a>
## Note 2

```text
One leg per data-file entry. The command is fixed here:
    python scripts/oracle_run.py "$ORACLE_SCRIPT"
with ORACLE_SCRIPT set from `${{ matrix.script }}` through the step's env,
so the value never becomes shell text even before validation. The pool maps
to a label set behind the same fail-closed fork guard as the *fc-* anchors.

Wiring: scripts/oracle_wiring_check.py (and its Rust port, kept equivalent
by the oracle-wiring-port-equivalence job) count a listed script as RUN by a
workflow only when that workflow holds this step (env exactly
`${{ matrix.script }}`, executable run text using "$ORACLE_SCRIPT") AND an
executable mention of the data file (the plan step). Commenting out either
leaves all listed scripts INERT, red.

The 17 entries replaced jobs that were exactly the shared template
(checkout, synth-bin, setup-python, emulation deps, one oracle_run.py step,
the evidence ledger). Each entry's comment names the job it replaced and
that job's own note in docs/ci/. stack-args-503 needed capstone, now
installed for every leg. mutation_survey.py's derive_suite expands the step
into one L1 entry per script; its RISC-V legs stay out of frame as the
`rv32-*` job ids were.
```
