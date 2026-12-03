# ci.yml notes: job `script-portability`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
Committed scripts get run on macOS, where /bin/bash is 3.2 and
/usr/bin/python3 is 3.9, while every other job here runs newer tools, so
nothing caught a script that only works on the newer ones. Both tools are
pinned: shellcheck by sha256 into a job-local path (called as
"$SHELLCHECK", never by PATH lookup), Python by setup-python's interpreter
path. curl, not `gh`: self-hosted runners do not have the GitHub CLI.
```

<a id="note-2"></a>
## Note 2

```text
SHELLCHECK_SHA256 is the release asset's `digest` for
shellcheck-v0.11.0.linux.x86_64.tar.gz from
https://github.com/koalaman/shellcheck/releases/tag/v0.11.0,
re-hashed locally on 2026-10-29. .tar.gz, not .tar.xz: no xz needed.
```

<a id="note-3"></a>
## Note 3

```text
Under 3.9 the compile step is the real 3.9 parser; the AST pass catches
what parses on 3.9 but fails when it runs (unguarded tomllib, `X | None`
annotations without `from __future__ import annotations`, ...). The
self-test first: a checker only ever seen to pass could not fail.
```
