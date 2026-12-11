# ci.yml notes: job `docs-snippets`

<a id="note-1"></a>
## Note 1

```text
A docs snippet (docs/snippets/<id>/) is a command, its expected output and
exit code, the normalisations it declares, and the page that shows it. This
job runs every snippet against the synth binary this commit built
(target/debug/synth from the synth-bin artifact) with
scripts/docs_snippets.sh, which fails on a different exit code, a different
output after normalisation, or a page that does not quote the snippet in
its two marked blocks. Each marker sits on its own line directly before its
fence, appears exactly once, and its block must equal the snippet's file:

    <!-- snippet:<id> command -->   then a ```sh block   = command
    <!-- snippet:<id> output -->    then a ```text block = expected.txt

That is the format the site reads (pulseengine.eu#460), and it is what lets
a snippet carry `evidence: tested` in the docs inventory (docs-contribution
skill).

The planted fixture (scripts/fixtures/docs-snippets-planted) holds two
controls. `wrong-output` declares an output its command does not print, on a
correctly marked page; the runner must exit 1 with "output differs" and no
page failure, so a runner that stopped comparing turns this job red.
`unmarked-page` prints what it declares, but its page quotes it without
markers; the runner must report "page 0 marker(s)", so a runner that stopped
checking the page turns this job red. The last grep refuses a run that
checked zero snippets.
```
