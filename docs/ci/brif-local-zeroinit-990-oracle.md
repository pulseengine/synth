# ci.yml notes: job `brif-local-zeroinit-990-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#990 (RQ-59-ZEROINIT): the PLAIN-LOCAL half of the #970 class. A
non-param local written on only ONE arm of a `br_if` (or an `if` without
else, or one `br_table` arm) was never zero-initialised: the shared
`read_before_write_locals` classifier walked the op stream in LINEAR
order, so the conditionally-skipped write suppressed the #457 zero-init
even though it does not dominate the merge-point read. The skipping path
returned previous-frame stack bytes — information disclosure. Both
harnesses POISON every stack word below the entry SP (0xDEADBEEF) and
every unused argument register (0xFEEDFACE), the #970 evidence pattern.

Measured RED on 32c7e195 (the unfixed v0.58 tree): 22/34 on EACH
backend, 9 memory-poison leaks each — the classifier is SHARED, so the
same 12 vectors leak on both. GREEN after the domination fix: 34/34, 0
leaks, and the fixture's guard exports pin the shapes the fix must not
change (straight-line write-then-read, #457 read-before-write, #970's
conditionally-written param). The two oracles are INDEPENDENT evidence
per backend, per the #970 two-leg precedent.
```
