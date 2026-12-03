# ci.yml notes: job `arm64-musl-native-execution`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
THE SHIPPING PATH, PROVEN AS SHIPPED. This job exists because the leg
above proves a DIFFERENT link than the release would perform, and a CI
job that proves the wrong path is worth less than no job:

  above      cross from x86_64, `-C linker=rust-lld -C link-self-contained=yes`
  release.yml  native, NO RUSTFLAGS at all, `musl-tools` supplying musl-gcc

`release.yml` sets no RUSTFLAGS anywhere (checked, not assumed), so its
musl entry links through `musl-gcc` exactly as the shipped x86_64 musl
asset already does. This job is that entry, one release early: same host
class, same packages, same flags, same command.

`ubuntu-24.04-arm` is a GitHub-hosted arm64-Linux pool ALREADY used by
`arm64-linux-native` in this file, which is green on main. It is NOT
`ubuntu-latest`, so it does not count against the RQ-72-CIPOOL ceiling
and does not contend with the queue that lane measured — verified by
running `scripts/ci_pool_tripwire.py` against this edit, whose
EXACT_LABEL match is what makes that true rather than a hope.

NOT a required check: a new runner pool must never be able to deadlock
merges. Same reasoning as `arm64-linux-native`, and the same reasoning
RQ-72-CIPOOL applies to the four required contexts it declined to move.
```

<a id="note-2"></a>
## Note 2

```text
THE HOST IS ASSERTED, NEVER SKIPPED. A non-arm64 host is RED. The
failure this guards is the one that makes an execution gate vacuous:
if this job ever lands on an x86_64 runner, `./synth --version` would
fail on `Exec format error` and a `|| true` would turn that into a
green tick claiming the binary ran. `arm64-linux-native` uses the same
REQUIRE_NATIVE discipline for the same reason.
```

<a id="note-3"></a>
## Note 3

```text
Exactly what release.yml's `Install musl toolchain` step does. On this
host `musl-tools` supplies an AARCH64 musl-gcc, which is why the
native build needs no RUSTFLAGS and no cross toolchain.
```

<a id="note-4"></a>
## Note 4

```text
NO RUSTFLAGS — deliberately. release.yml sets none, and proving a
link the release does not perform is how a gate goes vacuous while
staying green.
```

<a id="note-5"></a>
## Note 5

```text
POTENCY, on this host's own dynamically linked build. Native gnu is
the host default here, so the control needs no cross toolchain — the
same argument the x86_64 leg above makes, one architecture over.
```
