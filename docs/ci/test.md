# ci.yml notes: job `test`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
NOTE: stays GitHub-hosted (pinned ubuntu-24.04) for now. It originally moved here from
[self-hosted, linux, x64, rust-cpu] because z3-sys's C++ build exhausted
the smithy runners' temp disk — that pressure is gone (#553: synth-verify
defaults to the pure-Rust ordeal engine, z3 is behind the off-by-default
`z3-solver` feature), so moving back is a possible follow-up.
```

<a id="note-2"></a>
## Note 2

```text
Outer wall-clock guard (#849). This job ran 4-6 h and timed out on the
GitHub default on EVERY run for three days because nothing anywhere
bounded a solver query. The per-query deadline in synth-verify
(`SYNTH_ORDEAL_DEADLINE_MS`, #848) is the inner floor; this is the outer
one, so a future cliff costs one red job in <1 h, not a burned day.
```

<a id="note-3"></a>
## Note 3

```text
The `--debug-line` DWARF gate's Oracle I
(emitted_dwarf_verifies_with_llvm_dwarfdump_394) validates synth's
emitted `.debug_info`/`.debug_line` with the INDEPENDENT LLVM parser
(`llvm-dwarfdump --verify`), not gimli::read. That test FAILS (never
skips) when the tool is absent, so it must be present here. The `llvm`
package provides the unversioned `llvm-dwarfdump` on PATH.
```

<a id="note-4"></a>
## Note 4

```text
Full workspace, synth-verify included (#553 steps 3/4): with ordeal as
the default solver there is no z3-sys / C++ build on the default
feature set, so the long-standing `--exclude synth-verify` (the #306
disk-exhaustion workaround) is gone. The z3-solver feature path is
covered by the dedicated `Z3 Verification` differential job below.
```

<a id="note-5"></a>
## Note 5

```text
#1309: the proven_safe fixtures lived at a FIXED `temp_dir()` path, so
every process that ran these tests wrote the same file names — two
`cargo test` invocations, or two jobs on one self-hosted runner, of
which this project has several. Measured on the pre-fix tree: 8
concurrent processes x 6 rounds = 48 runs, 16 FAILED (33 %).

The unit tests assert the INVARIANT (unique per run, carries the pid,
removed on drop). This step asserts the OBSERVABLE the invariant is
for: the same binary, run many times at once, still passes. It builds
once and then spawns the binary N times — N concurrent `cargo test`s
would serialize on the target-dir lock and never overlap, which is a
vacuous probe rather than a cheap one.

The verdict is the PRINTED line, not the exit code: a run that spawned
nothing exits 0 while checking nothing, and this project has shipped
that shape before.
```

<a id="note-6"></a>
## Note 6

```text
The soundness gate for --emit-wcet: bound >= actual on loop-free +
const-loop fixtures, EXACT-literal composed bounds over the direct call
graph (leaf->mid->root; a callee in a proven loop counted trip×), and the
decline-honesty matrix — recursion (`recursion`), indirect
(`indirect-call`), external/import (`call`), and declined-callee
(`callee-unbounded`) still LOUD-DECLINE. Phase 4 (#49): a masked
single-self-call chain with a VERIFIED depth hint is BOUNDED (derived
depth 15, frame_count 16, 752 cyc); a too-low hint / tree (fib) / uncapped
countdown / mutual recursion STAY declined with the specific machine
reason (hint-below-derived-depth / hint-unverifiable-recursion). Phase 5
(#778): a DATA-DEPENDENT masked-ceiling loop bound (`i REL (x & K)`) with a
VERIFIED loop_bounds hint is BOUNDED (derived trip = both-endpoints max,
source `mask-ceiling`); the count-DOWN case's worst case is the rhs=0
endpoint (a single-endpoint seed would undercount); unhinted / too-low /
UNMASKED `i < param` STAY declined (`loop` + hint-below-derived-trip /
hint-unverifiable-induction). Covered by `cargo test --workspace` above;
run explicitly so a WCET-soundness regression is unmissable in the log.
```

<a id="note-7"></a>
## Note 7

```text
The #77 checked property: an inconsistent execution/memory-space
pairing (bare-metal + OS-mapped, hosted + physical, FP-requiring space
on an FPU-less core) is REJECTED by synth_memory::space::validate().
Red-first unit tests (both directions of each invariant); covered by
`cargo test --workspace` above, run explicitly so a regression in the
space-consistency model is unmissable in the log.
```

<a id="note-8"></a>
## Note 8

```text
The #80 gate: the ONE lowered async op (error-context.drop) compiles
to a field-name BL call site; every declined intrinsic (error-context.new
/.debug-message, stream, future, waitable-set, task) LOUD-DECLINES the
compile by name. Runs the classifier unit tests + the CLI end-to-end
gate so an accidental silent-lower of a declined op is unmissable.
P3-BUILTINS I1 (pulseengine/meld#693): a declined import with NO
reference (no call/return_call/ref.func, elem entry, export or start)
is accepted and emits no symbol; the gate pins that positive plus four
LIVE negatives (called, elem segment, ref.func, re-exported) that must
keep the #80 wording unchanged, on ARM relocatable, --cortex-m and RV32.
P3-BUILTINS I4 (#1786): meld's pulseengine:async-edges section is carried
byte for byte on the ARM relocatable object with R_ARM_ABS32 edge
pointers; async_edges_1786 pins meld-fused v1/v2/v3 fixtures, a rust-lld
link (each pointer = its export with the Thumb bit), one negative control
per refusal, and the by-name refusal on every output that cannot carry it.
```
