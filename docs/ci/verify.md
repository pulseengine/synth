# ci.yml notes: job `verify`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#553 steps 3/4: this is now the ONLY job that pulls in z3 (feature
`z3-solver`) — the trusted-reference differential oracle, not the default
engine. SYNTH_SOLVER_DIFF=1 routes every query through BOTH engines
(ordeal + Z3); any decided-verdict disagreement is a hard error. Do not
delete this job: it is the standing cross-check that keeps the pure-Rust
default honest.
Links the SYSTEM libz3 (`sudo apt-get install -y libz3-dev`): the
`z3-solver` feature no longer enables `static-link-z3`, so z3-sys links
`-lz3` (via its `#[link(name="z3")]`) against the apt-installed shared
library instead of compiling z3 from source OR downloading a prebuilt —
this removes the flaky `z3-sys build.rs` GitHub download (HTTP 403/502)
that blocked releases. Stays GitHub-hosted (ubuntu-24.04) for `sudo` (smithy runners
have no sudo); move once libz3-dev is in the smithy toolchains role.
```

<a id="note-2"></a>
## Note 2

```text
Outer wall-clock guard (#849) — this job hung for 4-6 h alongside `test`
on the same unbounded 64-bit bvsrem/bvurem queries. Inner floor: the
per-query deadline (`SYNTH_ORDEAL_DEADLINE_MS`, #848), applied to the Z3
oracle too.
```

<a id="note-3"></a>
## Note 3

```text
Point z3-sys bindgen at the apt header (libz3-dev installs it here);
without this it would fall back to the crate's wrapper.h + pkg-config
include path. Set explicitly so the system-link path is unambiguous.
```
