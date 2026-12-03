# ci.yml notes: job `advisories-and-vex`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
THE ADVISORY SOURCE. This repo had no `deny.toml` and no cargo-deny in
any workflow — #1359 said so and it was re-measured at the v0.72 cut.
A VEX asserting `not_affected` needs something that can say `affected`;
without this the document would be a statement about nothing.
```

<a id="note-2"></a>
## Note 2

```text
THE RULE THAT MAKES THE DOCUMENT WORTH TRUSTING: a `not_affected` may
come only from a human-written `{ id, reason }` in deny.toml. The
emitter REFUSES an ignore entry with no reason, because that is a
`not_affected` nobody can check — which is the machine-guess trap
#1359 names.
```
