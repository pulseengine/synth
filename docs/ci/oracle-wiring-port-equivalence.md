# ci.yml notes: job `oracle-wiring-port-equivalence`

<a id="note-1"></a>
## Note 1

```text
`crates/synth-oracle/src/bin/oracle-wiring-check.rs` is a Rust port of
`scripts/oracle_wiring_check.py`. The Python stays, unchanged, as the
REFERENCE: this job builds the port and the harness
(`crates/synth-oracle/src/bin/owc-equivalence.rs`) into a fresh target
dir and runs both implementations on the real tree (22 flag/ref
combinations, `--floor-base` against real history, hence fetch-depth 0)
and on 250 seeded mutated trees, asserting byte-identical stdout, exit
code, `--json` file and `$GITHUB_STEP_SUMMARY` append.

The harness FAILS, never skips, when the reference cannot run: it first
runs the reference on the unmutated skeleton and requires exit 0 and its
summary line. `RIVET` comes from the rivet-yaml action (the concrete
varve-pinned binary; a varve shim refuses the skeleton, which has no
varve.toml).

Three planted behaviour changes in the reference (MIN_REASON_CHARS 20 -> 21;
`h >= b` -> `h > b` in the floor comparison; the oracle-matrix rule accepting
any mention of ORACLE_SCRIPT instead of a quoted "$ORACLE_SCRIPT") must each
make cases differ, and the grep requires all three. The corpus also applies
`mx-*` mutations to .github/oracle-matrix.yaml and the matrix step, and the
last grep requires that some were applied.

One named normalisation: the text after `regex does not compile: `
(Python `re.error` vs the Rust `regex` crate). Not compared: stderr and
`--help` text.
```
