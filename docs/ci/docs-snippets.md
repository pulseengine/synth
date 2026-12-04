# ci.yml notes: job `docs-snippets`

<a id="note-1"></a>
## Note 1

```text
A docs snippet (docs/snippets/<id>/) is a command, its expected output and
exit code, the normalisations it declares, and the page that shows it. This
job runs every snippet against the synth binary this commit built
(target/debug/synth from the synth-bin artifact) with
scripts/docs_snippets.sh, which fails on a different exit code, a different
output after normalisation, or a page that no longer shows the command and
the expected output verbatim. That is what lets a snippet carry
`evidence: tested` in the docs inventory (docs-contribution skill).

The planted fixture (scripts/fixtures/docs-snippets-planted) declares an
output its command does not print; the runner must exit 1 with "output
differs", so a runner that stopped comparing turns this job red. The last
grep refuses a run that checked zero snippets.
```
