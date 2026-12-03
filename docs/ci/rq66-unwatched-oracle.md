# ci.yml notes: job `rq66-unwatched-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
v0.66's own rule: every v0.65 finding is WATCHED (an oracle catches it),
FIXED (red-first, pin moves same PR) or DELETED (proven unreachable) —
no fourth disposition. Auditing the v0.65 window against its own oracles
found four findings with none of the three: no pin, no CI assertion, no
test, no script naming them (`grep -rl "#N" scripts/ .github/workflows/
claims.yaml crates/*/tests crates/*/src` came back empty for all four).
This job converts all four into pinned, CI-gated counts.

  #1207 — `synth compile` ACCEPTS invalid WASM (13 curated fixtures x 3
          backends; ARM/RISC-V accept all 13, AArch64 accepts 12/13).
  #1229 — the ARM/RISC-V direct selectors REJECT valid WASM (dead code
          after an unconditional terminator) — 74 arm + 56 riscv false
          rejects, pinned per file.
  #1230 — VCR-RA-003 refuses synth's own emitted stream (originally 5
          declines, R4/R5 join-value-not-available; RE-MEASURED after
          RQ-66-BOTHWRONG #1210 landed mid-PR and touched this same
          selector — 2 of 5, both containing `call`, are VERIFIED
          FIXED by BOTHWRONG's unrelated call-arity fix; 3 call-free
          survivors remain, byte-identical pre/post-BOTHWRONG) — PLUS
          a frozen-fixture dynamic proof (poisoned-register unicorn
          replay, RE-VERIFIED against a fresh post-BOTHWRONG capture)
          that the refused bytes are a REAL miscompile, not a
          validator false positive: verdict is "the allocator is
          wrong, the validator is right."
  #1231 — the AArch64 selector confuses GP/FP operand classes on
          `local.set` (4 instances across 3 sources, one a single-
          module extraction of a shape the file-level census cannot
          see at all — see that oracle's docstring for the correction
          to the issue's own file-level table).

#1207 and #1229 share ONE root cause (see the #1229 oracle's docstring
for the code-site evidence): the ARM/RISC-V direct selectors lack the
reachability + end-of-block value-arity tracking AArch64's selector
already has (`WasmOp::End`,
`crates/synth-backend-aarch64/src/selector.rs:2207`). Filed as WATCHED,
not fixed, per this lane's mandate.
```

<a id="note-2"></a>
## Note 2

```text
RQ-73-FALCONFIXTURE (#1318): 6 of the 7 declines in the reporter's
opt.wasm are ONE shape — a value-carrying branch at float type — and
the module was obtainable from the issue attachment all along. The i32
cells are the CONTROL and the aarch64 cells prove the capability exists
here; both must stay green or this oracle has stopped discriminating.
```

<a id="note-3"></a>
## Note 3

```text
RQ-75-REPLAY (#1318): the step ABOVE is satisfied by a script that
compiles NOTHING if the differential ever stops asking what it was
handed — v0.73 proved that with a 16-line stub and v0.74 disclosed that
a replay of pre-recorded ELFs would still pass. This rebuilds both
adversaries from the binary under test and REQUIRES the differential to
refuse each, so "a replay is refused" is re-earned every run rather
than remembered from a docstring. Nothing recorded is committed.
```
