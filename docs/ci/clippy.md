# ci.yml notes: job `clippy`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-61-CICAP (#1062) increment 2. The z3-sys disk pressure that forced
ubuntu-latest is gone (#553), and this job is plain cargo — no external
toolchain, unlike Z3/Bazel/Kani, which the artifact holds back until
their toolchains are proven on this pool.

Why rust-cpu is safe for a REQUIRED context: three jobs already run
there, and increment 1's `synth-provenance-v1 reconciliation gate`
has been green on it for 5/5 consecutive main runs. The job NAME is
unchanged, so the required context still reports — a failure would
block PRs (recoverable by revert, whose own CI runs the reverted
config) rather than DEADLOCK them, which is what a renamed or
never-running required context would do.

Capacity, sampled rather than read off one instant (the correction in
#1062): across 10 samples over ~9 minutes with 2-5 runs QUEUED, the
self-hosted pools were idle throughout - rust-cpu 2/7 falling to 0/7,
lean-mem 0/4, light 0/1 - while 56 of 65 job definitions (86.2%) queued
against the GitHub-hosted quota. An earlier point reading of 7/7 was a
merge-wave transient and is corrected on the issue.
Routes fork PRs to GitHub-hosted runners by default. This is NOT a security
boundary: a fork PR can edit this file. Isolation is enforced by the org's
smithy runner-group policy and fork-PR approval (pulseengine/warte#35).
```

<a id="note-2"></a>
## Note 2

```text
RQ-80-TOOLCHAIN (#1459): WHICH COMPILER GRADED THIS PR? Until now the only
answer was inside the job log, so a required check's verdict could not be
explained without downloading logs. `@stable` resolves to whatever stable
each self-hosted runner has ALREADY CACHED (both logs report the toolchain
"unchanged"), and the 66 `@stable` uses in this file all share that.

MEASURED over a 26-run Clippy sample spanning six of the SEVEN runners that
served 46 Clippy jobs on 2026-10-01..02. The seventh, 01-5, has exactly ONE
usable observation (1.99.0), because its other Clippy job failed at `Set up
job`; one observation cannot show a transition. Every sampled runner
transitions EXACTLY ONCE from 1.98.1 to 1.99.0 and never back — 6/6
monotone. So this is not a standing lottery, it is a TRANSIENT CONVERGENCE
WINDOW after each rustc release: last 1.98.1 at 12:12, last laggard flipped
at 15:59, about 3h47m wide. v0.79 cut INSIDE that window, which is exactly
why Clippy passed on main and failed on the branch with zero Rust changed.

This writes the resolved compiler to the job SUMMARY, which is readable
from the run page. It asserts nothing and cannot fail the job: pinning a
toolchain changes a REQUIRED check's behaviour, which this repo's own rule
says is not safe to do casually, so the window is made VISIBLE rather than
closed. Next time a release lands, the disagreement is one glance away.
```

<a id="note-3"></a>
## Note 3

```text
#1279 (RQ-68-CLAIMSDRIFT): synth-memory declares
`#![cfg_attr(not(feature = "std"), no_std)]`, yet `--no-default-features`
failed with six `Vec` errors and no job built that configuration. It is
built and linted here on a real no_std target, with each platform feature,
so the declared configuration cannot rot silently again.
```
