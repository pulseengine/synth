# ci.yml notes: job `pin-sweep`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
Issue #145: fail at PR time if [workspace.package].version drifts from
any intra-workspace path-dep `version =` pin or MODULE.bazel — the
v0.7.0-class desync that breaks release.yml + publish at tag-push time.
```

<a id="note-2"></a>
## Note 2

```text
RQ-81-PINSWEEP (#1457): the gate above had NO TEST for nine releases
while standing between a desynced pin and a tag, with two recorded
incidents behind it (#145 sank the v0.7.0 tag; #924 found a Cargo.lock
holding zero entries at the new version AFTER a bump). Two blind spots
were measured with paired controls and are closed by parsing TOML
instead of lines; these tests are the red-first evidence, and three of
them FAIL against the pre-fix gate.
```

<a id="note-3"></a>
## Note 3

```text
#924: the OTHER lockfile failure. `check_version_pins.py` above asserts
every workspace member is in Cargo.lock at the workspace version — that
catches a lock left BEHIND at the previous release. It does not catch a
lock whose versions are all correct but which is stale in a different
way: a dependabot manifest bump that orphans a transitive entry.

That one is not theoretical. `main` was red on VCR-VER-004 from
3eec0d37 (wit-component 0.254->0.255) until 2026-08-12, because an
orphaned `wasm-encoder 0.254.0` entry meant the first cargo invocation
in any job regenerated the lock and its `git diff --exit-code` cleanup
assert failed. The oracle in that job PASSED; only the tree-restore
check went red, in a job with nothing to do with dependencies.

`--locked` is the direct check: it fails if the lock would need
updating. Usable here because every path dep is intra-workspace — a
repo with sibling-repo path deps has inherent lock churn and cannot
use it. `cargo metadata` resolves without compiling, so this is fast.
```
