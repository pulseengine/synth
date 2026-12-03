# ci.yml notes: job `arm64-linux-native`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
The claim is "links into a normal arm64-Linux static library and runs".
The unicorn and qemu-user legs in `aarch64-oracle` emulate that; this
job is the thing itself: a GitHub-hosted arm64-Linux runner builds
synth, links the object with the distro's ld.lld, and RUNS the linked
image with no emulator anywhere (REQUIRE_NATIVE=1 — a non-arm64 or
non-Linux host is RED, never a skip). Same oracle, same wasmtime-first
expected values; the unicorn leg still runs here too, so the
`# ci-checks: emulations` floor holds on every invocation.
NOT a required check (a new runner pool must not be able to deadlock
merges — see the branch-protection note); it is the evidence the
feature-matrix row cites.
```
