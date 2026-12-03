# ci.yml notes: job `vcr-sel-005-cross-backend-op-parity-gate`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-SEL-005 (#242, #223, #232): the "selector missed an op" class was never
a silent miscompile — it was a silent cross-backend DIVERGENCE: ARM lowered
an op RV32 loud-declined, so a function compiled on Cortex-M but was skipped
on RISC-V and nothing caught it until gale ran it on qemu. This gate makes
the divergence visible: for every WasmOp variant (a no-wildcard match — a
new op fails to compile until classified, so the universe is
compiler-enforced complete), the integer core is probed on BOTH the ARM
(select_with_stack) and RV32 selectors and must be at parity — both lower,
both decline, OR a ledgered one-sided divergence with a written reason. A
NEW un-ledgered one-sided gap FAILS the gate; a ledgered gap that has CLOSED
FAILS as stale. Float/f64/SIMD are StructurallyExcluded (their ARM lowering
is target-parameterized), tracked as separate parity gaps.
  RED-FIRST non-vacuity: red_first_unledgered_one_sided_gap_is_caught drops
  the real i32.rotl ledger entry and asserts the gate reports it as an
  unexpected divergence on the REAL backends — proving it detects a genuine
  one-sided op-gap, not a synthetic one, with no shipping-code change.
Test-only: emits nothing (.text byte-identical; frozen 10/10 unaffected).
RQ-72-CIPOOL (#1062 increment 3): moved off the GitHub-hosted quota.
This job is PURE cargo — actions/checkout, dtolnay/rust-toolchain,
actions/cache and nothing else — which is the same shape as `Clippy`,
a REQUIRED context that has run on this pool since increment 2. It is
NOT required, so the worst case of a pool problem here is a red to
revert, never a deadlocked merge.
```
