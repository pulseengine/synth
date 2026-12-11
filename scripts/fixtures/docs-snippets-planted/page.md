# PLANTED CONTROL for scripts/docs_snippets.sh (ci.yml job docs-snippets)

The snippet `wrong-output` runs `echo the real output` and declares the
expected output below. They differ on purpose, so the runner must exit 1 with
"output differs". If it passes, the runner compares nothing. The page quotes it
in the marked form, so the page check passes and the output is its only failure.

<!-- snippet:wrong-output command -->
```sh
echo the real output
```

<!-- snippet:wrong-output output -->
```text
the planted output
```

The snippet `unmarked-page` prints exactly what it declares, but this page
quotes it without the snippet markers:

    echo unmarked

    unmarked

so the runner must exit 1 with "page 0 marker(s)". If it passes, the runner no
longer checks the page.
