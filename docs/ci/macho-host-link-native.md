# macos.yml notes: job `macho-host-link-native`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

The job itself now lives in `.github/workflows/macos.yml` (owner decision
macos-off-gate, 2026-12-10): it runs on push to `main`, nightly and on
`workflow_dispatch`, never on `pull_request` or `merge_group`, and it is
not a required context. A red run or a runner no-show opens or updates the
tracking issue "macOS CI: hosted macOS job red or no-show". The notes
below are kept verbatim; where they say "gate" or point at a job
"above", they describe the ci.yml placement they were written for.

<a id="note-1"></a>
## Note 1

```text
The claim is "`--object-format macho` links with the macOS host linker
and the linked code runs with results matching wasmtime".
`aarch64-oracle` checks the container is byte-identical to the ELF one
on every accepted module (host-independent); this job is the thing
itself: an arm64 macOS runner (macos-latest is arm64 — the
`aarch64-native-matrix` precedent) builds synth, links the object with
Apple ld through the clang driver against a GENERATED C harness
(`-arch arm64 -ffixed-x28`, an x28 shim, libSystem, ad-hoc signed) and
RUNS it natively against wasmtime-first values (REQUIRE_NATIVE=1 — any
other host is RED, never a skip). RED-FIRST controls run every time:
the ELF twin of the SAME module must be refused by Apple ld (`unknown
file type` — the container is the blocker, measured), a missing
`_host_add` refused by name, the Mach-O refused by ld.lld, and the
mutated object linked and run must mismatch. RQ-65-FUNCN (#1180): a
SECOND synth Mach-O (its own _func_1 / ___synth_globals /
___synth_func_table) must link into the same executable with Apple ld
UNAIDED and the pair must EXECUTE (23 values vs wasmtime); the binding
red-first (synth.o linked with itself: exports collide, locals do
not) is required. NOT a required check (#1179 precedent: a
runner pool GitHub cannot schedule must not be able to deadlock
merges); it is the evidence the feature-matrix row cites.
```

<a id="note-2"></a>
## Note 2

```text
`lld`, NOT `llvm`: brew's llvm formula does not ship `ld.lld`, and
`brew --prefix llvm` prints a path whether or not the formula is even
installed — so the old `"$(brew --prefix llvm)/bin/ld.lld"` was a path
that never exists. The `lld` formula provides it and symlinks it onto
PATH. (Measured on an arm64 Darwin host with llvm 22.1.8 present:
`/opt/homebrew/opt/llvm/bin/ld.lld` absent,
`/opt/homebrew/opt/lld/bin/ld.lld` present.)
```

<a id="note-3"></a>
## Note 3

```text
REQUIRE, do not probe: the oracle itself SKIPS its ld.lld
reverse-refusal control when the tool is missing, and a skipped
red-first control is the silent-skip failure this repo keeps finding.
We control this runner, so the tool's absence is an ERROR here and the
control stays non-vacuous.
```
