# ci.yml notes: job `provenance-gate`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-DEC-003 (#396, witness#130): the source-to-object branch-transformation
map. Compiles a fixture that FOLDS (select->IT predication) and SPLITS
(br_table) branches, then reconciles every REAL object conditional branch
(from the BranchMap side-table) back to its source WASM condition. The gate
is the non-vacuous check that a folded/eliminated condition is recorded AS
folded with its object realization, never silently dropped. Runs in the
workspace test set too, but named here so a provenance regression is a
visible, self-describing red — witness's MC/DC object-certification depends
on this contract holding.
RQ-61-CICAP (#1062) increment 1 — the FIRST retarget, deliberately a
NON-REQUIRED job. 56 of 63 job definitions name ubuntu-latest while 7
of 8 idle org runners carry `rust-cpu`; measured on four PRs, every one
reached exactly 3/9 required contexts within minutes and then stalled —
the three that passed being the three already on self-hosted. This job
needs only `dtolnay/rust-toolchain`, the same shape as `Rivet
Validation`, which already runs on this pool successfully. A REQUIRED
context is not moved until this one has a full green cycle, because a
required check whose label no runner satisfies never runs and deadlocks
every merge in the repo.
```
