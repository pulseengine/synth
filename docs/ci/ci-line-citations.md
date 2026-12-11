# ci.yml notes: job `ci-line-citations`

<a id="note-1"></a>
## Note 1

```text
A citation of a workflow by LINE NUMBER (the file name, a colon and digits)
goes stale on the next edit that adds or removes a line above it, and the
sentence keeps reading as true while naming a different step: the v0.72 and
v0.88 cold reviews each recorded one. Cite the JOB or STEP NAME instead.

This job builds `ci-line-citations`
(crates/synth-oracle/src/bin/ci-line-citations.rs) and runs it twice:

1. On a PLANTED page
   (crates/synth-oracle/tests/fixtures/ci-line-citations/planted.md) named
   with `--paths`. It must exit 1, print the finding as `path:line: citation`
   and the REFUSED line; a checker that stopped matching turns this step red.
2. On the tracked tree (`git ls-files`, run from the checkout root). The
   summary line pins that the scan was not vacuous (`[1-9][0-9]* file(s)
   scanned`) and found 0 findings. A git failure is exit 2, never an empty
   population.

EXCLUDED from the tree scan, by name in the checker's EXCLUDED_PREFIXES: the
checker's own source and the fixture directory (the planted control cites a
line on purpose). Only ci.yml is gated: at authoring there were 48 such
citations of ci.yml and 15 of other workflows (release.yml, spec-suite.yml,
compliance.yml and others); the 48 were rewritten to job/step names, the 15
were left.
```
