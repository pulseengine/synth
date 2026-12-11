# ci.yml notes: job `lever-docs`

<a id="note-1"></a>
## Note 1

```text
Every SYNTH_* environment variable the compiler reads in non-test code must
have an entry in docs/levers.md, and every entry must name a variable that
still exists. The census is derived from the source by
crates/synth-oracle/src/bin/lever-docs.rs (any SYNTH_* token on a non-comment,
non-test line under crates/*/src and crates/*/build.rs is a candidate; a
candidate is documented or sits in the bin's NOT_A_LEVER allowlist with a
reason), not from a list of call shapes, so a read spelled in a way the
scanner does not model is still counted.

This job builds the checker and runs it twice:

1. On a PLANTED fixture (crates/synth-oracle/tests/fixtures/lever-docs/): a
   tiny tree that reads SYNTH_PLANTED_UNDOCUMENTED while its docs/levers.md
   names it only in prose. It must exit 1 and name the lever; the grep pins
   the name, so a checker that stopped looking (or one that counted a prose
   mention as an entry) turns this step red.
2. On the real tree. The summary must report at least one lever and
   "0 undocumented, 0 stale"; the grep pins the shape of that line so an empty
   or reworded run cannot pass. (An empty derived population is exit 2 in the
   checker itself, which fails the step.)

The fixture lives under tests/, which the scan skips, so the live run never
reads it.
```
