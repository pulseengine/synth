# ci.yml notes: job `wast-conformance-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-56-CONF (#928). tests/wast/ carries 381 `assert_return` and 2
`assert_trap`, and until this job NONE of them were checked: the only CI
path over those files asserted that `synth compile` exits 0 and discarded
the expected values. The backend's primary correctness suite graded "did
an ELF come out", not "is it right" — the exit-0 vacuity class (#911) on
the correctness suite itself, and why three silent miscompiles (#929,
#930, #931) shipped and were found from outside.

Isolated job for the same reason as cmp-select: unicorn/wasmtime are
pip-installed here ONLY, so `cargo test --workspace` is not taxed with a
C-library build graph.
```
