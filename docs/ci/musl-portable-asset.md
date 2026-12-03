# ci.yml notes: job `musl-portable-asset`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
SELF-HOSTED on purpose. 52 of this file's 71 job definitions target
`ubuntu-latest` (re-derived by `ci_pool_tripwire.py`; this read
"56 of 67", which was the SUBSTRING-inflated count even when written
— `ubuntu` also matches `ubuntu-24.04-arm` — and then went stale twice
more inside v0.72),
which RQ-61-CICAP measured as THE bottleneck: runs queue for hours beside
idle self-hosted machines, because the constraint is the GitHub-hosted
quota and not the fleet. A new job defaulting to ubuntu-latest makes that
worse for every other lane, so this one goes to the pool that has capacity.
```

<a id="note-2"></a>
## Note 2

```text
`musl-gcc` is the linker driver rustc invokes for this target IF it is
not self-containing the link. v0.71 recorded as UNVERIFIED whether
rust's bundled musl crt + `rust-lld` make it unnecessary for a
pure-Rust workspace, because it could not be checked on the macOS host.

ANSWERED IN v0.72 (RQ-72-ARM64MUSL, #1349), and the answer is YES —
but read what it is evidence OF. `arm64-musl-portable-asset` ABOVE
(not below; this file orders it first) CROSS-builds this workspace
from x86_64 with `RUSTFLAGS="-C linker=rust-lld -C
link-self-contained=yes"` and no musl cross-gcc on the runner at all:
link successful in 199 s, and the resulting binary passes
`elf_static_check.py`. Its FIRST attempt, which left the linker to
`cc`, failed — Debian/Ubuntu ship no `aarch64-linux-musl-gcc`, so
there was no driver. Naming rust-lld is what made it work.

That measures the CROSS path, which is NOT what release.yml performs
for a musl target: release.yml sets no RUSTFLAGS and links natively
through musl-gcc, which is this step. So this step IS still
load-bearing for the shipped x86_64 asset, and the rust-lld result
stands as the answer to v0.71's recorded UNVERIFIED question rather
than as a licence to delete this one. `arm64-musl-native-execution`
is the job that proves the shipping path, on the shipping flags.

This step is therefore KEPT, and for a stronger reason than the first
draft gave: it is the linker driver the release actually uses. The
rust-lld flags are a PROVEN alternative, not a supersession — if this
step is ever dropped, they are the replacement and the cross job above
is the evidence they suffice.
```

<a id="note-3"></a>
## Note 3

```text
The PROPERTY, read from the ELF — not `file`'s wording. The first
version of this grepped `file` for "statically linked", which rustc's
musl target never produces: its spec sets crt-static-default AND
static-position-independent-executables, so the link is `-static-pie`
and `file` says "static-pie linked". That gate would have REFUSED A
CORRECT ARTIFACT (v0.71 cold review). "No loader" is exactly "no
PT_INTERP", which is read directly and needs no `file` and no `strings`.
```

<a id="note-4"></a>
## Note 4

```text
POTENCY: the SAME check must FAIL on the gnu build, or it proves nothing
about this binary — it would pass on anything. This now exercises BOTH
assertions (PT_INTERP and GLIBC_), which the previous version did not:
its gnu block never asserted the loader was present, so the musl
`interpreter` assertion had no negative control (v0.71 cold review).
```
