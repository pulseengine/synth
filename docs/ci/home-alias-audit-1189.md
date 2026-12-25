# ci.yml notes: job `home-alias-audit-1189`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-65-ALIASCLASS: `local.get` of a register-homed local pushes THE HOME
REGISTER uncopied on the ARM direct selector; #677, #989 and #1189 were
three consumers that wrote it, each a silent wrong answer found one at a
time. `synth_synthesis::home_alias::audit` (exhaustive over all 222
`ArmOp` variants, no wildcard) runs inside `select_with_stack` on every
compile (RQ-93-WRITECHECK; `SYNTH_HOME_ALIAS_AUDIT` holds its flags) and turns any write to a LIVE local's home
(other than that local's own set/tee, a write that IS or runs straight
into the inline epilogue `pop {…, pc}`, or the save/restore round trip
of a VFP home around a `bl` — calls carry the AAPCS VFP clobber, so a
MISSING restore is a hit) into a loud decline naming the instruction.
Both exemptions are proven on the stream, never from the op name. This job
compiles the pinned spec testsuite + tests/wast + tests/wat + fixtures +
scripts/repro on both ARM paths x {cortex-m4, cortex-m4f} with it armed
and requires ZERO UNEXPLAINED hits — over floors on the WORK DONE
(functions audited, homes watched, attributed instructions), so a sweep
that silently did less is red, not green (#1113), and — because a
population floor proves the sweep RAN, not that the DETECTOR FIRES — a
POTENCY self-test runs first: `SYNTH_HOME_ALIAS_AUDIT=verbose,plant`
plants one synthetic home write per function of three fixtures and
EXACTLY the pinned number must decline per (fixture, leg), 0 without the
plant. A hit whose defect is filed and open is pinned EXACTLY so the fix
must flip the pin (today: none as a WRITE). #1226, stated plainly: it is
a mis-HOMING — the `.wast` driver path threads NO declared-width tables,
so on any `.wast` an i64/f32/f64 param whose width body inference cannot
recover is homed as i32 — which this audit cannot see as a write because
it trusts the selector's home table; the 16 hits it once carried were a
symptom that the #1222 declared-width gate removed by changing the
EMISSION on that shape, not the walk (no coverage of home WRITES was
lost). It is pinned red-first on the `homes=` count of the same module
text as `.wast` vs `.wat` instead. Needs the suite submodule: the
numbers below are measured WITH it (1045 module-leg pairs); a checkout
without it fails loudly at 0 audited, never 0/0.
```

<a id="note-2"></a>
## Note 2

```text
The `ci-checks: stdout /^functions audited: (\d+)$/ >= 7059` header
floors the audited population; the greps pin the printed totals
EXACTLY (the #1112 pattern) so a corpus or hook change is a visible
diff here, and `hits: 0` is what the artifact claims. RQ-66-BOTHWRONG
(#1210) re-derived these a second time: `refuse_memory64_module`
(#1209) now refuses every memory64 module outright, so the ~13
memory64-only spec files drop out of the corpus across all 4 legs —
940 -> 928 (module, leg) pairs, 7191 -> 7059 functions, 8100 -> 8056
homes, 219807 -> 216333 attributed instructions (`hits: 0` on this
run, so it is corpus shrinkage from a deliberate refusal, not a new
home-alias defect — see scripts/repro/home_alias_audit_corpus_1189.py
for the full derivation and the first RQ-65-MVPCORE fall it follows).
```
