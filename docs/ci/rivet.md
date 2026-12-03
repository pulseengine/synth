# ci.yml notes: job `rivet`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
Cache the rivet-cli BINARY keyed on its pinned version, NOT on Cargo.lock.
The old key (hashFiles Cargo.lock) invalidated on every release version
bump, forcing a full rebuild of rivet-cli's HiGHS C++ dependency — which
filled a self-hosted runner's disk and red-failed the v0.14.0 release
(No space left on device). Version-keying means a Cargo.lock change no
longer triggers the rebuild; the cached binary is reused.
```

<a id="note-2"></a>
## Note 2

```text
PIN rivet to a release tag (was `--branch main`, unpinned). Unpinned, an
upstream schema/behaviour bump silently reddened the gate on unchanged
artifacts (rivet 0.15.0 promoted a WARN→ERROR, #229), which is why every
bump is MEASURED on this repo's artifacts before it lands, never taken
on the release notes.

v0.23.0 -> v0.37.0 (2026-09-18). Both versions were built side by side
and the EXACT gate below was replayed under each, on the same tree, with
`externals:` stripped:

            errors that gate (OURS)   total errors   warnings   artifacts
  v0.23.0            0                  40 (xref)      463       584 / 8 skipped
  v0.37.0            0                  40 (xref)      461       584 / 8 skipped

Identical gating set (empty), identical artifact loading — so the
non-vacuity floor below is unaffected. 0.37 reports two FEWER warnings
and NO new ones: it stopped calling `unit-verification` and
`sw-integration-verification` invalid `verifies` satisfiers, which is
rivet's REQ-339 (dev verification measures may verify dev types). What
the upgrade buys: `rivet release notes` (generate the note from the
trace, REQ-327) and release-readiness scoped to local artifacts
(REQ-338). Skip the (expensive) build entirely on a cache hit.
```

<a id="note-3"></a>
## Note 3

```text
THIS GATE HAD TWO HOLES, and v0.55 (#893) found them by finding two
OURS-not-theirs errors sitting in a green tree. Both are fixed below;
both fixes are red-first — replay this step's logic against the
pre-fix artifacts and it reports 2, against the fixed ones 0.

 (1) `^  ERROR:` anchored on two-space-indented lines. rivet prefixes
     SOME diagnostics with the source file instead
     (`gale-integration.yaml: ERROR: …`), so that whole class was
     invisible here — including "artifact id X is declared more than
     once … the second definition silently overwrites the first",
     which is how GI-FPU-002 could be `implemented` in one file and
     `proposed` in another with this job green. Now every line
     containing `ERROR:` is considered.
 (2) The exemption `targets '.*:.*' which does not exist` exempted ANY
     target containing a colon — including `synth:396`, i.e. OUR OWN
     repo prefix. A `synth:`-prefixed target that does not resolve is
     not a cross-repo link into an un-rivet'd sibling; it is a broken
     link in our own graph (there, an issue NUMBER written where an
     artifact id belongs). Exemption is now "any prefix EXCEPT ours".

Deliberately still exempt: kiln/gale/sigil/scry/jess/witness/loom/meld
targets, because those repos have no rivet project at the configured
path and the errors are unresolvable from this repo. Not an allowlist —
the rule is structural ("a foreign prefix"), so a new sibling repo does
not need this file edited, and our own prefix can never slip back in.
```

<a id="note-4"></a>
## Note 4

```text
------------------------------------------------------------------
#1091 V-CLOSURE FLOOR — `rivet coverage` must ASSERT, not print.

release-execution names the traceability completeness gate as THE
release blocker, and it had never fired: this step ran
`rivet coverage`, which printed `sys2-has-verification 61/165`
into a log nobody reads and EXITED 0 at any percentage — 60/60
release artifacts across v0.56–v0.60 carried no linked
sys-verification while the job stayed green. Third instance of a
validator reporting success about work it never did (#1012, #1064).

NOT "unverified work": the verification EXISTS (unicorn execution
differentials, ld.lld-linked run evidence, Rocq proofs with
red-first transcripts, mutation-killed gates). What was missing is
the TYPED `verifies` LINK that makes it queryable by the trace
graph. This floor pins the covered count so links, once added,
cannot silently rot away again.

Same discipline as ARTIFACT_FLOOR above: the number may only rise,
and a PR that adds coverage raises the floor in the same PR (the
visible-diff rule). Floor measured 2026-09-01 under the pinned
rivet v0.23.0 with the externals block stripped (this job's own
conditions): sys2-has-verification 61 covered of 165 system-reqs.
61 -> 69 in the same PR: the #1091 v0.60 backfill pilot added 8
sys-verification artifacts (VER060-001..008) transcribing the
evidence the RQ-60-* artifacts already name; re-measured 69/165
(41.8%) under the same conditions.
69 -> 82: #1091 increment 2 — sys-verification-v0.61.yaml links the
13 implemented RQ-61-* artifacts (VER061-001..013). Re-measured
82/167 (49.1%) under the same conditions (pinned 0.23.0, externals
stripped). DECIDED under #1091, recorded here because this comment
is where the "per-release backfill discipline" was delegated to:
from v0.60 on, every release's artifacts get transcription links in
the PR wave that implements them; the 52 pre-v0.60 release
artifacts (v0.56-v0.59) are EXEMPT — they predate the mandatory
done-when/verified-by fields (RQ-60-FLIPCOUPLE), so linking them is
archaeology (~15-25 h measured), not transcription (~5-10
min/artifact measured twice). Their verification exists in their
release notes; it is not queryable by the trace graph, and that is
a recorded limitation, not a debt being serviced.

WHAT THIS FLOOR CAN DETECT: a lost `verifies` edge (deleted, or
spliced away — the #1059 shape); a sys-verification source file
going invisible to the loader (the #1064 shape — covered drops by
that file's whole contribution); a rivet output/rule rename (the
row disappears → unmeasurable → RED, never green).
WHAT IT CANNOT DETECT, stated so nobody reads more into it:
(a) NEW system-reqs landing without verification — the DENOMINATOR
grows, the ratio decays, and this covered-count floor does not
move; that direction is owned by the per-release backfill
discipline decided under #1091, not by this pin. (b) a
sys-verification artifact whose cited evidence is weak, stale, or
restated prose — the floor counts typed links; judging the
evidence lives in scripts/status_evidence_check.py and review.

RED-FIRST (2026-09-01, locally under the pinned 0.23.0): pinned at
62 with 61 measured, this step exits 1 with the below-floor error;
at 61 it exits 0; on output missing the sys2 row entirely, the
unmeasurable branch exits 1.
```
