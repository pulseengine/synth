# ci.yml notes: job `kani`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
Stays GitHub-hosted (ubuntu-24.04): Kani-CBMC bundle is not yet provisioned
in the smithy toolchains role (tracked in playbook out-of-scope
table). Move once smithy ships kani-verifier + CBMC.
```
