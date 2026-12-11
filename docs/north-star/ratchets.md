# The ratchets, and how to move them

Moved from `CLAUDE.md`. The rule itself stays there in one paragraph; this page
is the full statement, the reasons, and the escapes that were measured. Live
values, baselines, deltas, waiver counts and held lengths are NOT copied here:
`python3 scripts/claim_check.py claims.yaml --metric` prints them on every CI
run, derived from `claims.yaml`. Figures that do appear below are dated
measurements of one experiment, named with their release.

## The ratchet

**The ratchet, and how to move it.** Fifteen `kind: ratchet` pins in
`claims.yaml` (seven from RQ-58-METRIC, plus v0.65's `mutants_untested` —
the mutation survey's surviving-mutant ceiling over
`docs/status/mutation_survey.json`, RQ-65-MUTANTS — plus v0.66's
`known_open_pins` / `known_open_pinned_cases`, the pin debt, below, plus
v0.91's `rv32_selector_lines_code` / `aarch64_selector_lines_code`, the
RV32 and AArch64 selector ceilings, RQ-91-LEVELGATE, plus v0.91's
`x86_selector_lines_code` (tracked until x86-64 reaches L2, then a ceiling),
the independent floor `x86_ops_lowered` and the ceiling
`x86_selector_wildcard_arms_code`, RQ-91-X86SKEL;
engine + escape hatch documented in `scripts/claim_check.py`,
unit-tested in `scripts/test_claim_check.py`, printed every CI run by
`claim_check.py claims.yaml --metric`). Each carries a `value:` that must
EQUAL the live derivation — there is no "current + slack" ceiling to hide in,
so **every movement of a pinned number is a visible `claims.yaml` diff in the
PR that caused it**. Beating a baseline fails until `baseline:` is updated
too, so a win cannot be silently given back. The DIRECTED pins are
region-scoped (measured before `#[cfg(test)] mod tests`) because a large
share of the selector file is its own test module (at pin creation, v0.57:
43 of its 105 `_ =>` arms and 11,136 of its 29,616 lines; the live figures
are the `_code` and `_total` rows `--metric` prints, and are not copied here);
the whole-file counts are pinned `direction: track` — slack-free, but
asserting no direction, so adding test coverage costs a number update and not
a waiver.

This is deliberately **not a code-golf gate** — it counts hand-maintained
DECISIONS, not characters, and the ceilings are measured over the selector's
non-test region so adding tests never moves them. When a lane legitimately
needs to grow the file, the ceiling MOVES: add a `waivers:` entry whose `to:`
equals the new value with a written `reason:`, in the same PR (the #911 rule
applied to size). The waiver is bound to that value, so a second regression
needs a second waiver — permission is per-growth, never standing. Use it;
a gate people cannot move honestly is a gate they route around.

## Pin debt

**Pin debt is a ratchet too (RQ-66-PINDEBT, v0.66).** A red-first pin — an
oracle table entry saying "this function returns this wrong answer today,
issue #N", exact in both directions — keeps CI green without hiding the
bug, and the pin moving is the fix's own evidence. But nothing made a pin
TEMPORARY, and a comfortable pin is the shape of every accumulation this
project has measured and then had to correct: the selector waivers, the
verified-rule count that has not risen, and a delivery floor that sat far
below its live value until it was DERIVED from the anchor instead of typed.
THOSE FIGURES ARE DELIBERATELY NOT COPIED HERE. `claim_check.py claims.yaml
--metric` prints every pin's live value, baseline, delta, direction, waiver
count and HELD LENGTH on every CI run, derived from `claims.yaml`, and the
#1286 rule this file already applies to the acceptance ladder applies to its
own paragraph: a second copy of a measured number is how it goes stale. All
three figures HAD gone stale, in two places, before RQ-87-FLATRULES (#242)
re-measured them. The DECISION that lane recorded is NOT to pin the prose —
the metric table is already the single derived source and prints every run,
so pinning a restatement of it would add exactly the hand-maintained second
copy this paragraph warns against. So
the known-open pin count is pinned `direction: down` as `known_open_pins`,
DERIVED at check time (`kind: pin-table`, an `ast` walk over the oracle
source — never a hand tally) from the suppression tables the CI-wired
oracles consult on the LIVE compiler: the selector-parity `KNOWN` table,
the ARM corpus sweep's `KNOWN_ARM_MISMATCHES`, the home-alias class
differential's `KNOWN_OPEN`, the home-alias audit's `KNOWN_OPEN_HITS`, and
— added by RQ-66-WATCHED, v0.66, whose new oracles are what FOUND the
entries they now pin — the i64-result-pair differential's `KNOWN`
(#1204/#1240) and the self-contained boot sweep's `KNOWN` (#1204/#1211/
#1240/#1241/the `#539` grow-fails envelope). Every entry counts, the
envelope-reasoned `#539-grow-fails` ones included
— a suppression hides whatever else goes wrong behind it, whatever its
stated reason.
EXCLUDED, by design: the `PINNED_WRONG` red-half fixtures (recorded wrong
values of FROZEN pre-fix bytes — the oracles' potency evidence, which never
shrinks when a fix lands), the `EXPECTED_DECLINES`/`EXPECTED_SKIPS` decline
pins (a loud refusal is reach, not silent wrongness) and the ci.yml
`# ci-checks:` floors; the population itself is pinned, so a new
`KNOWN*`/`PINNED*` table must be listed or excluded, never unnoticed — that
tripwire matches a top-level `NAME = {` opening — which is NOT the same as "only a
dict LITERAL", and an earlier version of this paragraph said that and was wrong in a
way a lane then certified as accurate. MEASURED, at the v0.79 cut: a dict
COMPREHENSION matches the regex like any literal AND is read by `_pin_table` through
`_count_dict_comp`, and the live counter-example is the LARGEST table in the
population (`invalid_accept_1207_differential.py:133`, 39 of the 84 entries) — so it
escapes neither layer. (That example is HISTORICAL since the #1207 fix: every input
module is validated before decode, the 39 cells are refused, and the table is an
empty literal. No comprehension table remains in the population, so the
comprehension path is now exercised by `scripts/test_claim_check.py` alone.) The escapes that are real are narrower and differently
shaped: `NAME = dict(...)` has no `= {`, so the regex misses it; `NAME = {}` followed
by `.update()` calls DOES match the regex and IS read by `_pin_table`, which returns
**0** without raising — a silent UNDERCOUNT rather than an escape, and strictly worse,
because the table sits inside the pinned population contributing nothing. Both remain
a review-time obligation, not a caught one. **It is also scoped BY NAME**
(`^(?:KNOWN|PINNED)[A-Z0-9_]*`) — and what that scoping lets through is
ADDITION, not RENAMING, which is the opposite of what this paragraph said until
v0.86 measured it. A THREE-WAY control in which ONLY THE NAME differs between
runs (RQ-86-PINDEBT11, #1428): renaming a LISTED table out of the pattern
**REDS** — and by ONE mechanism, not two. The rename is applied in the oracle
AND in the ledger's name field, so the explicit table list STILL RESOLVES and
only the NAME differs between runs; what reds is the POPULATION half, a
count-equality pin over the name pattern, whose count falls below its pinned
value, and the ledger then drops a claim. Adding a NEW table under a non-matching
name — `SUPPRESSED_CASES`, say — leaves the ledger fully **GREEN** with the pin
count and the summed case count BOTH unchanged, although that table pins real
cases; and the SAME table under a MATCHING name **REDS**. So a table counts when
its name matches the pattern AND it is enumerated in the ledger's list; nothing
forces a NEW table to be enumerated, so addition is a review-time obligation
like the two shapes above, while a rename is caught. The v0.73 round-2 reading,
"a byte-identical table under a non-matching name left `claim_check` at 75/75",
is consistent with the ADDITION case and NOT with a rename, which moves the
pinned count; read as covering a rename it is false. The
summed pinned case count rides beside it as `known_open_pinned_cases`
(`direction: track`). **What that actually catches is a merge that MOVES the
case total** — proven potent: changing one entry's count 2 -> 9 reds with
"tracked number 'known_open_pinned_cases' MOVED". It does NOT catch the merge
the earlier wording claimed it did: merging two per-function pins into one
wildcard while SUMMING their cases leaves the total at 158, so `direction:
track` stays silent, `known_open_pins` falls 85 -> 84, and the operator adds
the `waivers:` entry the ratchet's own error message instructs them to add.
That path was executed in round 2 and every claim held. So a case-preserving
pin merge is a REVIEW-TIME obligation, not a caught one — this file previously
said it "cannot read as progress", which was false about a safeguard. A
release that ends with more pins than it began is red; adding a pin is
paid for by closing one, or by a `waivers:` entry with a written reason in
the same PR.
