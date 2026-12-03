# ci.yml notes: job `mutation-survey-discrimination`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-65-MUTANTS: docs/status/mutation_survey.json is the committed ledger
of a seeded mutation survey over five codegen regions (frame, operators,
suite and every verdict recorded; report in docs/status/MUTATION_SURVEY.md;
survival numbers pinned in claims.yaml). Re-running the survey per PR is
unaffordable (each byte-changing mutant is a build plus the derived
oracle suite), so this job pins the HARNESS'S DISCRIMINATION instead:
it replays the ledger's fixed `ci_subset` — known-KILLED red-first
controls (the #1189 aliasing copy disabled, the select operands swapped,
the startup R10 seed written into R9), whose recorded killer step must
go red again, and known-SURVIVED / EQUIVALENT / DEAD mutants, whose
recorded byte-triage (the exact set of corpus objects that change) and
reach-probe verdicts must reproduce exactly. A control that stops being
killed means an oracle lost its power; a survivor whose byte delta
moved means the triage went blind; either direction is red. The
`MUTANTS-CI` summary line is grepped so an empty or one-sided subset
cannot pass (the #1112 pattern: assert the printed counts, not exit 0).
It runs no new emulation oracle of its own — every step it replays is
an already-declared scripts/repro/ oracle, so the summed
`ci-checks: emulations` floor is untouched.

RQ-66-DELETE (#242, #1238): the four v0.65 DEAD sites turned out
REACHABLE under configurations the corpus never compiles (a hard-float
target for the VFP retry ladder, SYNTH_GRAPH_ALLOC=1 for the arbiter).
Their ledger entries carry `want_reach_wide` witnesses, replayed under
REACH_CFGS by the same `ci` run: a witness that goes silent — the code
deleted, made unreachable, or the probe blind — is red HERE, with the
`MUTANTS-REACH-WIDE` line grepped so a subset with no such entry
cannot pass either.
```

<a id="note-2"></a>
## Note 2

```text
Fail-open path filter: the heavy steps are skipped only when every
changed path is skip-safe (docs, artifacts YAML, claims.yaml, other
*.md outside crates/). Push to main always runs. .github/actions/codegen-changed.
```

<a id="note-3"></a>
## Note 3

```text
RQ-71-MUTANTDRIFT (#1189) — REFUTED, and the record is here because a
refutation nobody can find gets re-filed. v0.71 set out to make this
job re-locate drifted anchors itself, on the premise that a drifted
site "names neither the drift nor the remedy". MEASURED: it names
both. A stale anchor does not resolve in `enumerate_sites()`, so the
replay reports
  "<id>: site no longer exists on this tree (re-anchor the ledger)"
and `Edit` separately raises "site drifted: <id>" with have-vs-want.
The premise came from reading this STEP NAME rather than the log.

So CI deliberately does NOT re-anchor automatically. Doing so would
either mutate a committed ledger from CI, or mask real drift behind a
green run. A loud red naming the remedy is the better behaviour and
is what already shipped.

THE REMEDY, when this step reds on a drifted anchor:
  python3 scripts/mutation_survey.py reanchor
It re-locates every site by its stored `before` text. Do NOT reach for
`pin-subset`: that RE-BASELINES coverage rather than re-locating a
site, and silently accepts whatever the tree does now. After running
it, check mutants/controls/ci_subset/UNTESTED are UNCHANGED — equal
counts are what distinguishes a re-location from a re-baseline.
```
