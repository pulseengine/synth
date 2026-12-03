# ci.yml notes: job `arm64-musl-portable-asset`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
WHY THIS JOB EXISTS BEFORE THE RELEASE-MATRIX ENTRY. `create-release`
depends on `build-binaries`, so a matrix entry that cannot build means
NO RELEASE AT ALL — v0.71 shipped exactly that shape (a musl gate that
could never pass) and the cold review caught it before the tag. The
matrix entry is added only once THIS job is green.

The local attempt is recorded rather than hidden: the cross build was
tried on the macOS dev host, where it compiled the whole dependency
graph and then failed at LINK with `ld: unknown options: --as-needed
-Bstatic ...`. That is Apple's `ld` refusing GNU linker options — a
fact about THAT HOST, not about this target, and explicitly not a
prediction about this runner, where `cc` is gcc.
```

<a id="note-2"></a>
## Note 2

```text
THE LINKER IS NAMED EXPLICITLY, because the first attempt left it to
`cc` and the build FAILED on this runner. `musl-tools` provides an
x86_64 `musl-gcc` only — Debian/Ubuntu ship no `aarch64-linux-musl-gcc`
— so the aarch64 musl link had no driver, which is what #1349's own
analysis predicted ("needs a musl cross toolchain, `cross`, or an arm64
runner").

`rust-lld` + rust's bundled musl crt is the fourth option, and whether
it suffices for a pure-Rust workspace is the question v0.71 recorded as
UNVERIFIED and could not answer on a macOS host. This step is that
experiment. The linker in use is printed so the answer is in the log
rather than inferred from a green tick.
```

<a id="note-3"></a>
## Note 3

```text
The PROPERTY, read from the ELF. `scripts/elf_static_check.py` is
arch-agnostic — it reads PT_INTERP and GLIBC_ symbol references, not
`file`'s wording, which is what made the x86_64 gate correct at v0.71.
```

<a id="note-4"></a>
## Note 4

```text
POTENCY, on the NATIVE gnu target rather than the aarch64 one.

The first version built `aarch64-unknown-linux-gnu` as the control and
FAILED — measured on this runner. rust-lld can self-contain a musl link
because rustc ships the musl crt; it cannot conjure a glibc sysroot, so
the aarch64 GNU cross link has no libc to bind against. That failure
said nothing about the musl artifact, which had already passed the
check two steps earlier — it only made a green result unobtainable.

`elf_static_check.py` reads PT_INTERP and GLIBC_ symbol references,
both architecture-independent, which is exactly why it was written that
way at v0.71 instead of grepping `file`'s wording. So a NATIVE
x86_64-unknown-linux-gnu binary exercises both assertions and needs no
cross toolchain at all. Same control, obtainable.
```

<a id="note-5"></a>
## Note 5

```text
THERE IS NO EXECUTION STEP IN THIS JOB, and the reason is measured.

The first version asked "can qemu-aarch64 run a static-pie musl binary
WITHOUT the `-L /usr/aarch64-linux-gnu` sysroot?" and asserted it here.
It went RED — and the red was NOT that question being answered `no`.
`qemu-aarch64: command not found`, exit 127: qemu was never invoked, so
the step produced ZERO evidence about qemu either way. Reading that red
at its label would have promoted a shell error into a fact about an
emulator that never ran.

The step that actually failed is the INSTALL step above, which reported
`success`:

    sudo: The "no new privileges" flag is set, which prevents sudo
          from running as root.

`no_new_privs` is set on this runner pool's containers, so NO
self-hosted job can `apt-get install` anything, ever — and the
`|| echo "install failed; letting the build be the judge"` swallowed
it into a green tick. That fallback is right for the LINKER (the build
below is the judge, and it succeeded with no cross-gcc at all) and
wrong for an interpreter nothing else checks. A precondition step that
cannot fail its own precondition is this project's recurring
"can this gate fail?" class.

So execution moved to `arm64-musl-native-execution` below, on a real
arm64 runner, where the binary runs with NO emulator at all. That is
strictly stronger evidence than the qemu leg would have been, and it
retires the sysroot question rather than answering it.
```
