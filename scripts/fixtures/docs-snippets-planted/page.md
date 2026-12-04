# PLANTED CONTROL for scripts/docs_snippets.sh (ci.yml job docs-snippets)

The snippet `wrong-output` runs `echo the real output` and declares the
expected output below. They differ on purpose, so the runner must exit 1 with
"output differs". If it passes, the runner compares nothing.

    echo the real output

    the planted output
