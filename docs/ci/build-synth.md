# ci.yml notes: job `build-synth`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
One `cargo build -p synth-cli` per run. Every job below that `needs:` this
takes the binary with ./.github/actions/synth-bin, which verifies the build
fingerprint and fails on a mismatch instead of rebuilding. Why, and what is
in the fingerprint: .github/actions/synth-bin-build/action.yml.
```
