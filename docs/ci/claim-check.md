# ci.yml notes: job `claim-check`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
claim-verification gate: README/CLAUDE.md/coq/STATUS.md load-bearing
claims (proof counts, "verified" wording, DSL rule coverage, trusted-base
sizes) are pinned in claims.yaml and RE-DERIVED from source here — a
hand-maintained number that drifts from the tree fails the build.
When a proof/rule lands, update the docs AND claims.yaml together.

Since the claim-surface extension, the same script run ALSO
 * staleness-gates the machine-derived artifacts/status.json (the README
   badges' data source) and the GENERATED docs/status/FEATURE_MATRIX.md —
   regenerate with `python3 scripts/claim_check.py claims.yaml
   --emit-status` and commit the result;
 * closes the README linked-doc surface (every relative .md link must be
   claim-covered, generated, or allowlisted with a rationale).

RQ-62-CLAIMCHECK (#1062): self-hosted since v0.62 — this was the last
required context with no system dependency still queueing against the
GitHub-hosted quota (measured on its OWN numbers: 12-18s of execution
behind 4m15s-7m09s of queue wait, 5-run window 2026-09-05). python-only;
the rivet-yaml action (the pinned rivet, YAML reader) is its whole setup. `light` satisfies
the REDUNDANCY INVARIANT the 2026-09-02 outage produced (a required
context must not target a label satisfiable by fewer than two ONLINE
runners — 3 online at retarget time): scripts/runner_redundancy_check.py
is the enforcement; run it live before retargeting any required context.
SAFETY: the job NAME must stay `Claim Check` — a renamed required
context never reports and DEADLOCKS all merges.
```

<a id="note-2"></a>
## Note 2

```text
fetch-depth: 0 — the status-evidence gate (RQ-60-FLIPCOUPLE, #1064)
scans first-parent commit SUBJECTS for delivery commits ("RQ-N-FOO:
..." must be acknowledged by RQ-N-FOO's artifact). A shallow checkout
would scan one subject and pass vacuously; the gate's in-script
delivery floor (28) turns that into a RED, and this line is what
keeps it green the honest way.
```

<a id="note-3"></a>
## Note 3

```text
RQ-89-SWEEPMUTANT (#1611): no mutation-survey mutant may be committed.
Four v0.89 lanes found one in their tree after a local sweep's timeout
killed the survey's wrapper shell (the survey ran on orphaned, or was
SIGKILLed mid-mutant). The survey now mutates only a shadow copy; this
is the commit-side guard that would have caught every incident anyway:
every mutant and control `after` block the ledger catalogues, plus the
survey's own probe/DROPMOV markers, must be ABSENT from the tree.
stdlib-only, ~0.1 s. The self-test plants every control and the first
mutant of each operator kind — chosen STRUCTURALLY from the live ledger,
never by id, because a re-anchor renames ids (#1602) — plus a reach-probe
and a DROPMOV marker into a scratch copy (each must red) before the real
check, so a check that went blind fails here too. The `planted=` field is
a floor of 2 (at least one control and one mutant).
```

<a id="note-4"></a>
## Note 4

```text
RQ-58-METRIC (#242) — THE SUBTRACTION METRIC. Epic #242 exists to
REPLACE the patch-accreting code generator; measured v0.42.0 -> v0.57.0
it went the other way (selector non-test code 14,694 -> 18,480 lines,
verified rules flat at 50 since v0.45.0) and nothing noticed, because
nothing measured it. The `kind: ratchet` pins in claims.yaml are
DIRECTED (ceilings must fall, the rule floor must rise) and SLACK-FREE
(the ledger must carry the live number exactly), so adding a
hand-written lowering arm without deleting one is red.

`--metric` prints the table with each pin's delta from baseline, so the
trend is readable in the job log and not only in a failed assertion —
and it FAILS if the pin population is empty, because deleting a ceiling
must never be the cheapest way to satisfy it.

RQ-66-PINDEBT (#242): the same table carries the PIN DEBT —
`known_open_pins`, a ceiling DERIVED (an `ast` walk, never a tally)
from the oracles' own known-open suppression tables (the parity
KNOWN table, the corpus sweep's KNOWN_ARM_MISMATCHES, the home-alias
KNOWN_OPEN / KNOWN_OPEN_HITS), with the summed pinned cases tracked
beside it. A pin added without one closed reds the re-derive step
above; no separate job, for the standing reason below.

Lives in the already-REQUIRED claim-check job for the same reason the
oracle-wiring gate below does: a brand-new job is not a required
context on main, so it could sit red for weeks blocking nothing.
```

<a id="note-5"></a>
## Note 5

```text
The gate that polices the checkers does not get to be the unchecked
one. v0.57 found 5 of its 10 defects in checking machinery; this drives
the ratchet predicate and the region/counting primitives through every
branch, including the ones that must PASS. Mutation-verified at
authoring: stubbing check_ratchet to return no failures kills 18 of 32.
```

<a id="note-6"></a>
## Note 6

```text
#965 RQ-59-MINORHOLD: the dependabot 0.x-minor hold classifier is a
NEW checker, and new checkers are new defect surfaces (five releases
running found the defect in checking machinery). Table-driven potency
test — breaking 0.x-minors (the #938 `object` and ordeal specimens),
0.0.x, majors, prereleases, downgrades, unparseable/empty metadata
(the pre-#965 fail-open hole) and grouped updates must HOLD; 0.x
patches and >=1.0 minors must AUTOMERGE, because a gate that blocks
everything is as useless as one that blocks nothing.
Mutation-verified at authoring: 5/5 seeded classifier mutations red
the suite (transcript in the RQ-59-MINORHOLD PR). Lives in the
already-REQUIRED claim-check job for the standing reason: a brand-new
job is not a required context on main, so it could sit red blocking
nothing.
```

<a id="note-7"></a>
## Note 7

```text
#867: coverage OF the ISA semantics model. Re-derives
artifacts/model-coverage.json (static heuristic, documented in the
script) and fails if the committed artifact is stale or hand-edited;
prints the COMPLEMENT — modelled ISA behaviours no proof exercises —
loudly in the job log. The tier counts flow into status.json via
claims.yaml, so this step is what keeps those numbers honest.
```

<a id="note-8"></a>
## Note 8

```text
RQ-60-CFOBLIG (#1057): the WASM-op -> correctness-theorem manifest
(artifacts/proof-inventory.json) that consumers read INSTEAD of
guessing theorem names from rule kinds (the brif_correct fused-name
class: a CamelCase->snake_case guess misses 29 of 138 constructors).
Since RQ-61-WASMOP (schema v2) its universe is the shipped WasmOp
enum, so an op with no Rocq constructor is a modeled:false ROW, not a
missing row. Re-derives the manifest from coq/Synth/**/*.v plus
crates/synth-core/src/wasm_op.rs and fails if the
committed artifact is stale or hand-edited — a renamed/added/removed
theorem or WasmOp variant without a regenerated manifest is RED here,
not discovered downstream. Its Qed re-count is additionally pinned
EQUAL to the ledger's independent rocq_qed derivation
(SYNTH-PROOF-INVENTORY-CROSSCHECK-1057, fields-equal), and its
variant count EQUAL to the tripwire test's hand-pinned
WASM_OP_VARIANT_COUNT (SYNTH-PROOF-INVENTORY-UNIVERSE-1057), so the
readers of either source cannot silently disagree. Lives in the
already-REQUIRED claim-check job for the standing reason above.
```

<a id="note-9"></a>
## Note 9

```text
RQ-64-CFOBLIG (#1057): the constructor<->variant join now carries ONE
Rocq-keyword escape (`End_` -> `End`, because `End` is reserved). An
escape that strips underscores is one step from the alias table the
join exists to forbid, so both branches are unit-driven: the keyword
joins, a non-keyword trailing underscore still refuses, and the real
tree's `End` row is keyed by op with the real constructor name.
```

<a id="note-10"></a>
## Note 10

```text
#890: the ORACLE-WIRING gate. scripts/repro/*.py are the execution
oracles; 69 of 150 were referenced by no workflow at all and nothing
distinguished "manual by design" from "forgotten". Every script now
declares `# ci-status: wired|manual|unwired`, a `wired` declaration is
VERIFIED against this file (the "green board, inert gate" defect), and
an undeclared script is a hard failure so new oracles must CHOOSE.

This gate lives in the already-REQUIRED claim-check job on purpose: a
brand-new job is not a required context on main, so it could be red for
weeks without blocking anything — which is the same failure mode the
gate exists to kill.

ANTI-VACUITY: it must not become the thing it polices.
  * `set -euo pipefail` EXPLICITLY. A bare `| tee` reports tee's status
    (always 0), and — found by mutating this very step — `pipefail`
    WITHOUT `-e` is not enough either: the script's status is its LAST
    command's, so the inert-gate mutation greened the step while the
    gate itself printed FAIL and exited 1. Actions' default shell is
    `bash -e`, but this step does not lean on that default.
  * The verdict is re-derived from the summary the gate WROTE, not from
    exit 0: a non-empty script set, a non-zero wired count, zero
    undeclared, zero wired-but-unreferenced, and zero failures.
#910 adds `--min-emulation-floor`: the summed `# ci-checks: emulations`
floors, i.e. the emulator entries the wired oracle surface ASSERTS on
every CI run. It is a RATCHET (direction: up) and a separate population
from the `Rust-test Line Coverage` percentage — which cannot see any of
it, because the oracles run the compiler as an uninstrumented
subprocess from other jobs. The literal below is pinned in claims.yaml
against the same number in scripts/repro/ORACLE_WIRING.md, so the gate
and the doc cannot drift apart.
RQ-56-CITE / #911 — the SAME shape as the oracle-wiring gate below, on
the artifacts surface, which never had one. `cargo test -- <filter>`
exits 0 when the filter matches NOTHING, so a rivet artifact could claim
verification by a test that does not exist. v0.55.0 shipped two such
citations; a post-release sweep found them, no gate did.

Scoped to CLAIMING statuses (implemented/verified/accepted): under
draft/proposed a forward-looking citation is a plan, and flagging it
would make this gate noisy. A noisy gate gets ignored — that is how
codecov/patch stopped being read (#923).
```

<a id="note-11"></a>
## Note 11

```text
RQ-87-BASEMOVE (#1269): the release-lane hold window, stated with numbers.
The refuting command ("count open dependabot PRs with auto-merge ENABLED;
a zero means the hazard is not live") was run and REFUTED the lane for
this cycle — zero across ALL authors, not just dependabot.

But the criterion is NARROWER than the hazard it names. #1269 established
that CHECK2 is branch CURRENCY, so a lane goes behind when its base moves
by ANY mechanism — and the release's OWN serialized merges are one, with
no dependabot involved at all. That route is guaranteed rather than
contingent and an auto-merge census cannot see it. It is why v0.86
consolidated six PRs into one.

Both inputs to the window are DERIVED. The lane count partitions open PRs
on `user.type == "Bot"` and NOT on a login spelling, which is load-bearing:
REST reports `dependabot[bot]` while the gh CLI renders the same account
`app/dependabot`, and a filter written against one spelling fails silently
against the other — that exact error inflated this lane's first reading
from 3 lanes to 4. The cycle cost is the MEDIAN wall-clock of completed CI
runs, not a best case, and an empty run population is REFUSED as vacuous
rather than reported as a clean zero.

Only `--self-test` is a gate: the report samples the live API.
```

<a id="note-12"></a>
## Note 12

```text
RQ-78-FEATURESET: "is the binary we deliver the full feature set, or is
capability hiding behind a flag?" was answerable only by reading 128
source files. This derives it. The CENSUS is a measurement with no
expected value, so only `--self-test` is a gate — and its assertion floor
is ARITHMETIC, inside the script, because `grep -qE '[0-9]+ assertions'`
accepts zero and would pass a self-test whose body stopped running (the
#1435 digit-class defect, one layer up from where this job already fixed
it). Hermetic: no corpus, no synth binary.
```

<a id="note-13"></a>
## Note 13

```text
AND THE CENSUS ITSELF, because it DOES carry an expected value: `main()`
returns 1 when any flag is UNDETERMINED. Wiring only `--self-test` left the
name-decided bucketing unexercised — v0.78's round-1 gate review deleted the
whole MEASURE_ONLY/DIAG/SOLVER_BUDGET block, watched the answer move from 4
hidden capabilities to 15 with 2 undetermined, and CI stayed GREEN.
```

<a id="note-14"></a>
## Note 14

```text
RQ-81-COMPLIANCE (#1453): a workflow whose only automatic trigger CANNOT
FIRE. `compliance.yml` declares `release: published`, and GitHub raises no
workflow runs for events caused by GITHUB_TOKEN, which is how this repo
publishes — so it ran 19 times EVER and not once in 44 consecutive
releases, with no red check anywhere, because a workflow that never starts
has no conclusion to be red. BOTH halves run: `--self-test` is the
potency evidence (9 assertions including the pre-fix shape, the
workflow_dispatch-does-not-count control and the bare-`on:`-key
trap), and the bare run is the live assertion over this tree's own
workflows. Red-first on the real tree: deleting release.yml's
`compliance-report` job gives rc=1 with the mechanism named.
```

<a id="note-15"></a>
## Note 15

```text
RQ-81-JESSDIVERGE3 (#1436): the gravity-compensation comparison. Only
`--self-test` is a gate, and for a reason worth stating rather than
inheriting from the step above: the MODULE this oracle compares lives in
pulseengine/jess, not here, so a CI run of the comparison itself would
have nothing to compare and would pass vacuously. What CAN rot in this
repo is the oracle's own power — the two regex matchers and the four
injected mechanisms — so that is what runs. Hermetic: no module, no
objdump, no synth binary.
```

<a id="note-16"></a>
## Note 16

```text
RQ-80-SENTENCE (#1461): v0.79 shipped with `claim_check` at 75/75 while
its cold-review record enumerated TWENTY defect items in PROSE. The gates
read fields, counts and populations; a sentence is none of those. This reads
the one part of the prose that is structured enough to check — the LEADING
VERDICT of `verified-by:` — against the artifact's own status/disposition.
The citable instance reached main at 28196ec7: `status: proposed` +
`disposition: partial` beside prose opening `LANDED.`, which R11 did not
merely miss — R11 was SATISFIED BY IT, since R11 only requires a disposition
to be PRESENT.

`--self-test` FIRST and separately, because it is the potency evidence and it
must be able to fail on its own: it holds the fields constant and swaps only
the verdict (prose-sensitivity), holds the prose constant and swaps the status
(field-sensitivity), and replays the real 28196ec7 -> f8809521 pair. The
verdict run alone would go green the moment the rule stopped reading prose.
```

<a id="note-17"></a>
## Note 17

```text
AND THE VERDICT, which reds when any artifact's leading verdict contradicts
its own structured fields. A population of ZERO is a REFUSAL (rc=2), not a
pass, so the field moving or the vocabulary rotting cannot read as success.
```

<a id="note-18"></a>
## Note 18

```text
RQ-78-RITUAL (#1440): the script EVERY merge goes through had no test, no
CI reference and an UNBOUNDED wait loop whose failure mode was a hang.
Three releases have had to repair it. The timeout half is an EXECUTION
test — it extracts the shipped loop text and runs it against a stub `gh`,
so the lines under test are the lines that ship; the rest are structural
and each is proven non-vacuous by a mutation. Hermetic: no PR, no network.
```

<a id="note-19"></a>
## Note 19

```text
RQ-80-RITUAL3 (#1440): the OTHER release-critical script had NO test for
NINE releases — `grep -rn tag_release` found zero tests and zero CI
references, and v0.72's cold review recorded that same absence. Its four
weaknesses were hand-guarded by the operator at every tag, and W2b could
PUBLISH A PRE-FIX COMMIT: the tag was created before its own decision, a
refusal left it behind, and the next run checked only its SHAPE, never its
COMMIT. PART 1 EXECUTES the shipped script against a throwaway repo; PART 2
asserts the rest statically with every assertion proven non-vacuous.
```

<a id="note-20"></a>
## Note 20

```text
RQ-60-FLIPCOUPLE / #1064 — the status-evidence gate. v0.58 made
release readiness a QUERY over rivet statuses, and SEVEN measured
instances across v0.59/v0.60 showed nothing ties "the code landed" to
"the artifact says so" — six stale `proposed` over shipped code, one
premature `implemented` over an unmet definition of done. Both
directions are the same substitution ("the PR merged" read as "the
stated outcome holds"), so every release artifact >= v0.60 now
declares `done-when` evidence and every id-first delivery commit must
be acknowledged by its artifact. Full rules + stated residuals in the
script's docstring; all seven instances are replayed as fixtures by
the unit test below on every run.

Lives in the already-REQUIRED claim-check job for the standing
reason: a brand-new job is not a required context on main, so it
could sit red for weeks blocking nothing.
RQ-72-CIPOOL (#1062 increment 3). Lives in THIS job, on the
self-hosted `light` pool, rather than in a new job of its own: a
tripwire about pool share that itself consumed a GitHub-hosted slot
would be its own counterexample. It is inside a REQUIRED context on
purpose — a ratchet nothing blocks on is a number, not a ratchet.

The deadlock guard runs from a PINNED contract in the script and needs
no network. The first version read the required-context list via `gh`
and skipped when it was unavailable — and no other job in this file
calls `gh`, so on this runner it did not skip gracefully, it FAILED the
required context it lives in. A guard that cannot execute where it is
installed is the "gate nobody asks" defect one lane over, reproduced by
the lane meant to fix the pool. The API is now a CROSS-CHECK only: it
reports drift between the pin and branch protection when reachable, and
says so plainly when not.
RQ-72-RITUAL (#1269): the merge ritual's decidable half. Committing a
script CI never runs would be one more hand-maintained artifact to
drift — this is what stops that. It asserts the two distinctions #1269
named and the old ritual could not draw: a branch POINTED at a current
base is not the same as a branch that IS current, and a 0-line
head-vs-merge diff means nothing on a stale one.
```

<a id="note-21"></a>
## Note 21

```text
RQ-87-PINDEBT12 (#1428): the suppression-table ESCAPE, narrowed and named.
The refuting command ran and did NOT refute: a three-entry suppression
table planted as `SUPPRESSED_CASES` left `claim_check` at rc=0 with both
pin numbers unchanged, while the SAME table under `KNOWN_PROBE_CASES` red
at once ("derived 13 != documented 12"). A PAIRED control, so the
mechanism is proven to discriminate on the NAME alone.

CLOSING IT BY A NAME-INDEPENDENT POPULATION IS REFUSED WITH NUMBERS: 179
top-level dict/set bindings in the repro corpus against 12 pinned tables,
so pinning all of them would move on every unrelated fixture table (SIGS,
CASES, WATS, BASES) — the RQ-74-STALEMSG trap of a gate nobody can move
honestly. So this is a NARROWING: suppression-SHAPED non-matching
bindings must each be CLASSIFIED with a reason, a new one reds, and a name
carrying none of the shape tokens still escapes.

The classification found NO unaccounted pin debt — 7 decline pins (the
ledger's own stated exclusion), 2 red-half fixtures, 3 config, 1 envelope
entry named explicitly — so the escape is LATENT rather than EXPLOITED,
a fact about today's tree and not a property of the gate.

The self-test carries an INDEPENDENCE CHECK: this scan's AST walk must
agree with the ledger's regex on the pinned count. Making them agree
exposed this lane's own first error — counting only `ast.Assign` read 3
where the ledger reads 12, because an ANNOTATED binding is an `AnnAssign`
and the ledger's pattern admits one deliberately.
```

<a id="note-22"></a>
## Note 22

```text
RQ-75-CALLSITE (#1269): the step ABOVE exercises the arithmetic and
never reaches `gate()` or `main()` — the two functions the merge ritual
actually runs. Ten mutations to those two leave it green; all ten turn
this step red. Offline by construction: every `subprocess.run` is
answered from a recorded table, and an unrecorded call raises rather
than defaulting, so the step cannot pass by reaching nothing.
```

<a id="note-23"></a>
## Note 23

```text
RQ-75-APTSHAPE (#1062): the step ABOVE runs the tripwire against the LIVE
ci.yml — one input, which changes under you, and which cannot express a
job that WOULD be blocked. (An earlier version of this comment said
"no required context is self-hosted today, so the decisive branch is
never taken" — FALSE on both counts: five required contexts run
self-hosted, and the required-context branch fires four times on the live
file. What is empty is the intersection the apt guard exists for.) This
drives `pep668_pool_ready` against recorded job dicts, including the
negative controls and the boundary that stays unmatched.
```

<a id="note-24"></a>
## Note 24

```text
The gate that polices the statuses does not get to be the unchecked
one (six releases running found the defect in the CHECKER). This
replays all seven measured miss instances — reconstructed from the
real historical statuses at d656fb8a/e1a7b57d/f1e2e7bc/3267e0d3/
f8036ec1/e6a3b27a plus the reverted VFPPRESSURE flip — and asserts
the gate reds on each, plus green/red controls for every rule.
```

<a id="note-25"></a>
## Note 25

```text
RQ-82-COMPLIANCE2 (#1453): compliance.yml's externals-sync step reported
`synced N of N` with rc=0 while every external directory was EMPTY --
`dest.exists()` read existence as synced, and the non-vacuity check
compared a counter its OWN loop incremented against the population, so
it was unreachable by construction. This runs the SHIPPED heredoc
extracted from the workflow (never a copy) over five cases, including
the branch that could not previously fire, and is potency-controlled
against the pre-fix script.
```

<a id="note-26"></a>
## Note 26

```text
RQ-71-ISSUESCOPE (#1250): the gate deciding which issues a release may
close does not get to be the unchecked one. Each rule is proven
red-first against synthetic artifacts, and the suite REPLAYS v0.70 — a
shipped, frozen release that closed exactly five issues and left #1331
and #1318 open on purpose — so it also proves the rule would have
caught the thing it was built for.
RQ-87-CLOSEWINDOW (#1478) added `GH_TOKEN` here for ONE case: the two
state surfaces (`gh issue list --json` and `gh api repos/{repo}/issues`)
must AGREE on the open set, and the REST surface's `pull_request == null`
filter is the part most needing a control — without it the open set gains
every open PR number and an artifact citing a PR starts reading as
"authorised but still open". Without a token BOTH calls return None and
that case prints a LOUD SKIP rather than passing, so this step does not
become flaky; it also means the case is NOT CI potency evidence on a run
where the state cannot be read.
```

<a id="note-27"></a>
## Note 27

```text
RQ-87-CLOSEWINDOW (#1478): the step ABOVE tests the gate's RULES against
synthetic artifacts and a frozen replay. Nothing ran the gate on the LIVE
tree inside a context that can BLOCK — `tag_release.sh` asks it at GATE5,
AFTER the tag is pushed, with `--allow-unclosed`, printing into a log
nobody re-reads. A gate positioned past the last moment it could block
says nothing, however potent it is.

MEASURED on the v0.87 planning tree before this step existed. Plant an
`issue-scope: outlives` over CLOSED #1183 on an otherwise-valid claiming
artifact, with an OPEN-issue arm (#1476) as the paired control, and run
every artifact-READING step of every required context — all five in this
job plus `rivet validate`; the other seven required contexts contain no
step touching artifacts/ at all. Every one is GREEN on both arms. Only
this gate separates them, and it is not required.

WHY THIS EXACT INVOCATION, each flag paid for by a measurement:
  --from-anchor  the release is DERIVED from ANCHOR_TAG, so this does not
                 become a seventh anchor site that nobody moves and that
                 then checks the PREVIOUS release while reading green.
  --closed ''    the HELD-OPEN direction only. With `--since-tag` the
                 closed-but-not-authorised direction runs on every PR, so
                 any unrelated issue closed mid-release would red every
                 open PR for something its diff did not do. Both
                 directions still run at the tag.
  --allow-unclosed            a closure legitimately lags the tag.
  --allow-vacuous-authorised  a PLANNING PR is legitimately vacuous —
                 nothing is `implemented` yet. Unconditional, this one
                 failure red all four invocation modes at plan time,
                 which is why no mode could be wired before now. The TAG
                 ritual does NOT pass it, so v0.85's vacuous-authorised
                 finding stays a failure where it is actionable.
  --require-state  FAIL CLOSED. With the state read broken the gate falls
                 back to the window, and an empty window flags nothing:
                 measured exit 0, no finding printed, on the planted
                 falsehood. It was loud and not blocking. If this job's
                 token cannot read issue state the step now exits 2 —
                 visibly broken rather than falsely green, which is the
                 right failure for a guard.
```

<a id="note-28"></a>
## Note 28

```text
RQ-77-STDERR (#1419): `oracle_run.py` drives 206 oracles in CI and had
NO tests and NO wiring. The defect it shipped with: an oracle refusing
via `sys.exit("REFUSE: ...")` had its REASON discarded, because a
non-int `SystemExit.code` was coerced to 1 without being printed. Under
a plain interpreter CPython prints it; this driver catches SystemExit
first, so it never did. The exit code always propagated — so never a
false pass — but CI showed only "VACUOUS ... measured 0" with no cause.
188 of the 206 oracles this driver runs refuse that way. (Derived
continuation-aware: 18 invocations here continue onto a `\` line, and
reading only same-line paths gives a narrower 170-of-188 — corrected by
v0.77's round-1 cold review.)
```

<a id="note-29"></a>
## Note 29

```text
RQ-73-PINDEBT (#1373): a red-first pin keeps CI green without hiding the
bug, and `known_open_pins` makes the COUNT a ratchet — but nothing made a
pin's ISSUE mean anything. #1229 was CLOSED on 2026-09-10 by the very PR
that shipped its oracle, from a sentence describing a HYPOTHETICAL future
fix, while that oracle went on observing 130 false rejections of valid
WASM on every run. The board said fixed, the compiler said otherwise, and
for two weeks nothing looked. This is that look. REST, not `gh` — absent
on this pool, and a missing binary raises rather than returning non-zero.
```

<a id="note-30"></a>
## Note 30

```text
RQ-62-LOOPCONFORM (#1136): the standing release authorization is
conditional on the release running the feature loop, and
scripts/loop_conformance_check.py is the gate that DERIVES that
conformance (release trees + check-run conclusions + tag workflow
runs + crates.io) instead of trusting the cutter's say-so. The
conformance check itself gates the TAG moment, not the merge path
(its scope bound), so it is deliberately NOT run per-PR — but the
checker does not get to be the unchecked one: this replays its
derivation branches on fixtures (both red corpora shapes, the
verdict's own vacuity refusal) exactly like the mcdc/status-evidence
potency tests above.
```

<a id="note-31"></a>
## Note 31

```text
RQ-87-ARCHMODEL6 (#1136): the recurring steps-1-2 N/A filing must be
VISIBLE TO THE MATCHER for the release being cut, asked HERE rather than
only at the tag.

The refuting command ran and CONFIRMED the premise. The ordinal derived
by ARTIFACT IDENTITY is 25 (v0.63..v0.87), and exactly ONE of the 25 was
matcher-invisible: v0.87's own, tagged `feature-loop` + `process` but
carrying NEITHER `aadl` NOR `spar`. The matcher asked for v0.87 returned
RQ-63-ARCHMODEL — a filing from TWENTY-FOUR releases earlier — marked
stale, and the conformance slot reported DERIVED-FAIL. A tagging
regression: v0.85 and v0.86 both carry `aadl`.

PLACEMENT is why this step exists beside that slot. The slot is asked
only by tag_release.sh. It DOES block (PRETAG gates the tag push), so it
is not toothless — but it blocks after every lane has merged, where a
one-word tag slip costs another merge-and-revalidate cycle. Asked on the
PR it costs one push. Same gate, same potency, earlier window.

It IMPORTS the shipped matcher rather than re-implementing "visible", and
derives the release under cut TWICE — anchor+1 and max() over the artifact
tree — REFUSING when they disagree, because picking the wrong release
would let a previous release's filing discharge this one's.
```

<a id="note-32"></a>
## Note 32

```text
RQ-70-RIVETNOTES (#1337): the release-notes DERIVATION gets the same
treatment. Its load-bearing test re-derives the generator's own
`PINNED_RIVET` from THIS file rather than restating it, so the two
cannot drift: a generator that accepted a rivet older than the one CI
installs would emit a confidently clean answer from a tool that never
resolved the graph (0.32 prints "0 broken cross-refs" where 0.37 prints
"cross-refs NOT CHECKED"). The generator itself is release-time, not
per-PR — but its refusals are checked here, every PR.
```

<a id="note-33"></a>
## Note 33

```text
RQ-67-NOTESGATE (#1259): the release NOTES were the one surface with
no gate, and in v0.66 they carried two defects to the tag candidate
past the release PR, a clean-room review and 67 green checks. The new
changelog-structure slot ships with its own potency tests, and its
red-first is FREE — 0cfcc160 (tag candidate, `## [Unreleased]` over
115 lines) reds and 2e1a8287 (the tag) greens, two commits that
already exist. The history-backed cases SKIP on a shallow clone
rather than passing vacuously, so `fetch-depth: 0` is what makes them
real here.
```

<a id="note-34"></a>
## Note 34

```text
RQ-88-PREPBUMP (#1550): the same release-identity rule pretag step 0
enforces, asked on EVERY PR instead of only at the tag. v0.87's release
prep shipped the [0.87.0] notes with the workspace at 0.86.0 and every PR
gate stayed green. The check imports step 0's own workspace_version and
changelog_structure_verdict, so the two cannot disagree. Its self-test
runs on real commits: d3c13c83 reds, f69d3548 and the mid-release
897dbf69 green. fetch-depth: 0 above supplies them; missing history
FAILS rather than skips.
RQ-88-STRICTWIRE (#1552): the other half of the strictness wiring. The
Workflow Strictness workflow covers ci.yml when ci.yml cannot parse; this
step covers workflow-strict.yml from the other side.
```

<a id="note-35"></a>
## Note 35

```text
RQ-86-SPELLSCAN (#1515): the release file's statistics scan, in BOTH
spellings. v0.85 shipped a figure its own round-1 review had proven
false, spelled as a WORD, through three commits where the digit-only
check read CLEAN at every one -- and the commit that fixed its twin
reported the file "re-verified free of statistics", truthfully, by a
scan that could not see it. A census is bounded by its pattern's
spellings. The scan itself is a REPORTER, not an oracle (560 word-number
hits across the tree's release files are overwhelmingly idioms), so what
CI gates is its SELF-TEST: that the blindness is still reproduced and
that each case still fails under removal of its own subject. Three
negative controls were executed at authoring; one of them found a
VACUOUS case in this very self-test, which asserted on the probe LINE
instead of the matched TOKEN and stayed green with `nineteen` removed
from the pattern -- the line also contains `two`.
```

<a id="note-36"></a>
## Note 36

```text
SUPERSEDED BY v0.89 (RQ-89-WIDEFILE11): the rung IS now reached locally
(wide60/wsum60 in vfp_local_pressure_1069.wat) and EXECUTED by the #1069
differential below; only the parser self-test remains gated here.
RQ-87-WIDEFILE10 (#1439): the `vfp-wide-file` rung's unobservability,
ACCEPTED with a denominator and a mechanism rather than restated. The
refuting command ran over a DERIVED population -- 24 float-bearing
fixtures, not the "four" the previous pass reported, which is not a number
this tree can re-derive -- across three float targets, 72 invocations.

THE POSITIVE CONTROL IS THE LOAD-BEARING PART, because a zero try count
has two readings and only one is a finding: the sweep records 75 tries on
FIVE OTHER rungs, so the ladder demonstrably runs and `vfp-wide-file` is
simply never the rung it reaches. The sweep REFUSES a zero taken over an
inactive ladder as VACUOUS instead of reporting it clean.

AND THE MECHANISM: six purpose-built high-pressure probes (20/28/40 live
f32 locals, and 12/20/30 live across a call) all compiled rc=0, rescued by
pool-grow, because pool-grow's depth is DERIVED from the local-target
count -- so any shape whose pressure scales with local count is always
rescued and the ladder never descends. The reporter's own failure is
register-file exhaustion, which local-count pressure cannot reproduce.

Only `--self-test` is a gate: the sweep needs a built binary and 72
compiler invocations. Its parser carries a positive control on a frozen
real sample, so the live zero is a property of the tree, not of the regex.
```

<a id="note-37"></a>
## Note 37

```text
RQ-86-SELFTEST2 (#1515). The vacuity sweep is the instrument whose ABSENCE
cold review found: the artifact's figures came from a script in no commit.
It is committed now, so its own self-test is wired here -- an instrument
whose self-test nothing runs is the same gap one layer in. Derived at the
v0.86 cut: 13 scripts define a self-test and CI wired 11; this was one of
the two it missed, and it was the one this release ADDED.
ONLY `--self-test` runs in CI. The report form MUTATES scripts in the tree
(it neutralises one function at a time and restores it), so it is run
deliberately, by hand, in a disposable checkout -- never in a job.
```

<a id="note-38"></a>
## Note 38

```text
RQ-87-MEMLAYER4 (#1145): the multi-memory width scoping, with BOTH SIDES
OF THE COMPARISON DERIVED -- the reporter's exercised widths parsed from
the committed fixture (adopted verbatim from their own kill criterion),
phase-one's reach parsed out of the selector's `MultiMemory` arm. Neither
is a hand-written list, so widening or narrowing either moves the number.

IT HALF-REFUTES ITS OWN LANE'S PREMISE, which was that phase one reaching
"the i32 family ONLY" leaves a blocker for any other width. The reporter
uses NO other width: `i32.load8_u` and `i32.store8`, both inside the
family, so the WIDTH refusal never reaches them. The two refusals are not
symmetric -- `--safety-bounds software|mask` declines ANY memory-k access
regardless of width, because the guard reads R10, which is MEMORY 0's
size. So the lift to cost is a per-memory size source, not width coverage.
(That lift landed in v0.90, #1619: software reads __synth_mem_size_k.)

The pin reds when either side moves. Both negative controls were executed
against mutated copies; one of them fired by RAISING rather than
over-reading, and the file records that mechanism rather than the one it
was written to expect.
```

<a id="note-39"></a>
## Note 39

```text
RQ-86-PROVENANCE2 (#1516): a shipped record's METHOD is as checkable as
its figures. A cold-review record cites COMMITS and TOOL PATHS as its
evidence and nothing tested either. Measured over the last three records:
the ABSENT-TOOL half is clean (the earlier defect, two records citing a
script that was in no commit on any branch, is fixed by tracking it),
while the ANCESTRY half is not -- v0.83's record cites SEVEN pre-squash
branch shas, v0.84's one, v0.85's two. This repo squash-merges, so a
branch head never becomes an ancestor of main.

CI gates the SELF-TEST, not the report. The gating form defaults to the
NEWEST record, which today is v0.85's and carries two of those shas, so
wiring it to gate would red on day one over history it cannot change --
the RQ-74-STALEMSG trap this repo has already measured. The obligation is
FORWARD-ONLY: the record being written cites merged shas, and the gating
form is run against it by hand at review time.
```

<a id="note-40"></a>
## Note 40

```text
The cold review's round 2 derives its attack queue from the numbers round
1 introduced, using `extract_r1_numbers.py` -- and that script was in NO
WORKFLOW at all until this step. Its self-test existed, carried a vacuity
guard and a leave-one-out derivation, and nothing ever ran it: defined but
not enforced, which is not a gate. Measured in the v0.86 audit, in both
directions. REFUTED: the worry that the `sha` scrubber eats an uncommaed
seven-digit byte count -- every all-digit token it removes across the six
shipped records is an identifier, two of them genuine all-digit git shas,
so the obvious narrowing would have leaked real shas as quantities.
CONFIRMED: the `version` scrubber necessarily eats a bare two-component
decimal, and that class is MIXED (a ratio and a crate version share the
shape), so those tokens are now PRINTED in their own hand-triage bucket
rather than dropped. The case that forced it: v0.85 round 1's "twelve" was
rounded from a ratio the tool could not see.

Both halves of the new bucket are negative-controlled, which is why they
are worth gating: an INERT bucket reds the positive half, a bucket widened
to eat `v`-prefixed versions reds the negative half. The REPORT form needs
a record path and the record under review may not exist yet, so only
`--self-test` is a gate.
```

<a id="note-41"></a>
## Note 41

```text
RQ-87-RUNNERSHAPE4 (#1451): the no-show/cancel split is NOT ESTABLISHED,
and this step gates a REFUTATION OF THE LANE'S OWN FIRST ATTEMPT, which
concluded "non-derivable, PINNED" and should not have.

Three things were wrong with it, each found by re-measuring. The SAMPLE
NUMBERS were wrong: a helper returned None on failure and the caller made
that an empty job list, so two passes over IMMUTABLE data disagreed (49
unserved, then 41) and HTTP 502 was later seen live on that endpoint;
re-measured in one pass with retries it is 68 cancelled / 67 unserved,
per-run 18/9/5/18/18 which SUMS to its total — the consistency check the
original numbers could not have passed, now asserted here. A CANDIDATE
SEPARATOR was measured and then left out of the field set: the job's own
SPAN, which runs 1246-14421s across every cancelled-unserved job measured
while the recorded no-show is "600s" in this file's own prose — BELOW the
whole observed range. And the comparison has a THIRD ARM nobody counted:
four cancelled-and-unstarted jobs sit in runs concluding FAILURE, a
fail-fast cascade, two of them LONE — so lone-ness does not identify a
no-show either, which v0.85 had already measured via the straggler.

The arm the question turns on was NEVER MEASURED: the first attempt's
NO_SHOW fixture was hand-typed from prose while claiming to be captured
from the live API. What IS settled is the refuting command's literal
question — a no-show is separable from an ordinary QUEUED job by
status+conclusion — and that half is kept as the positive control.

Only `--self-test` is a gate; the report is a window sample.
```

<a id="note-42"></a>
## Note 42

```text
RQ-62-CLAIMCHECK (#1062): the runner-redundancy invariant, enforced
rather than remembered. On 2026-09-02 the `light` pool had exactly
one runner, it went offline, and NOTHING IN THE REPO COULD MERGE —
two required contexts assigned to a dead machine, 600s, zero steps.
The invariant: a required context must not target a label set
satisfiable by fewer than two ONLINE runners.

SPLIT ON PURPOSE, stated so nobody reads more than is checked here:
 * The workflow GITHUB_TOKEN cannot read the org runner inventory
   (org-admin scope), so the FLEET half of the gate cannot run per-PR.
   It runs LIVE (an authenticated human / the release ritual):
     python3 scripts/runner_redundancy_check.py
   and red-first cheap: `--require-label <thin-label>` must refuse.
 * What CI CAN check without a token, it does, every run:
   the potency replay below drives the gate through the 2026-09-02
   instance itself (1-online pool, lone-runner-offline, registered
   != online), the rename/deadlock class, the empty-inventory and
   parse-drift vacuity refusals, and green controls; and the
   structural pass asserts every required context still matches a
   job name in THIS file — the never-reports deadlock class.
```

<a id="note-43"></a>
## Note 43

```text
RQ-66-VARVE (#1236): the `rivet-federated` job's shadowing gate reads
`varve verify` output against a KNOWN-OPEN pin table
(scripts/check_varve_shadow_pins.py) rather than hard-failing on any
shadow — the checker does not get to be the unchecked one either.
Fixtures are REAL captured `varve verify` output (the two actual CI
runs this pin was authored from, plus a real clean run and a real
multi-tool-shadow run from the authoring machine), not synthesized
text, so this replay is a replay of what was actually measured.
```

<a id="note-44"></a>
## Note 44

```text
RQ-91-SUPPORTLEVELS (#1286): each backend's support level (L1-L3) is
held by its evidence. The checker re-derives every criterion named in
claims.yaml `support_levels:` (the oracle is wired, the L1 differential,
WCET gate and proof compile run in a REQUIRED check, the evidence
invokes THIS backend) and compares the level with the
`## Support levels` table of docs/status/FEATURE_MATRIX.md. A demotion
reds here; so does a level raised by assertion. The self-test runs one
mutation per way a level can lie, against a synthetic tree.
```

<a id="note-45"></a>
## Note 45

```text
THE FLOOR (#910). Every wired oracle declares `ci-checks: emulations
>= N` in its own header and scripts/oracle_run.py enforces it on every
run. What this step adds is that a declared floor cannot SHRINK
silently: `--floor-base` compares EACH oracle against the tree this
change lands on — the merge ref's first parent on a pull request, the
pushed-over commit on a push — and a lowered floor, a status flip, a
mode change or a deleted oracle is red unless waived where it happens
(a `# ci-checks-shrink:` header line, or a scripts/repro/retired/
tombstone). See scripts/oracle_wiring_check.py.
History: v0.62 (#1145 review) tightened a lower bound that had
drifted 1,892 emulations of slack; RQ-63-FLOOREQ (v0.63) made the
SUMMED floor an equality with a number pinned here. RQ-91-EMUFLOOR
(v0.91) retired that pin: every oracle PR edited the same line (all 9
ci.yml commits of v0.90 moved it), and a sum is blind to one oracle
falling by exactly what another rose — measured, -10/+10 gave rc 0
on eab66646. The per-oracle comparison holds both directions with no
shared number. An unresolvable or empty base FAILS (fetch-depth: 0
above is what makes the base readable).
```

<a id="note-46"></a>
## Note 46

```text
RQ-64-HISTOGRAM (#1159): the census INSTRUMENT's self-test — the hex
numeric-payload mask on the two shapes that fragmented the ranked
blocker histogram in the wild, and the printed-rows sum invariant
with its negative control. Hermetic (no corpus, no synth binary), so
it lives in this required job. The census modes of the same script
remain a local measurement; only `--self-test` is a gate. Driven by
oracle_run so the `ci-checks: stdout` floor (assertion COUNT) is
enforced — a self-test whose body stopped running cannot pass green.
```

<a id="note-47"></a>
## Note 47

```text
The GitHub About surface (description + topics) is pinned verbatim in
claims.yaml's repo_metadata section. API/network failure = LOUD SKIP
(exit 0) so a flake can't block merges; a real mismatch = red.
```
