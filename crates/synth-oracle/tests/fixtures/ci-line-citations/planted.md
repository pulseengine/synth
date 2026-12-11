# Planted control for the ci-line-citations checker

This page is a NEGATIVE CONTROL. It cites a workflow by line number, the
shape the checker exists to refuse: the step runs at .github/workflows/ci.yml:1250
today and elsewhere after the next edit. The checker must exit 1 on this file
when it is named explicitly with `--paths`, and the default scan of the repo
must skip this directory (see EXCLUDED_PREFIXES in the checker).
