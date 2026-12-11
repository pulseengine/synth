# ci.yml notes: job `rivet-federated`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
---------------------------------------------------------------------------
Rivet Federated Graph — ADVISORY (deliberately NOT in the required set).

#1012: the required job above validates ONLY the synth-local half (it strips
the externals block), so the entire federated half of the trace graph was
unchecked — six dead `path: $HOME_VOLUME/...` entries poisoned resolution
for months and nothing noticed. This job owns the federated half: it syncs
the sibling repos and validates every cross-repo traces-to link.

WHY ADVISORY, stated as the tradeoff it is: resolving the federated graph
makes network access AND seven sibling repos' current heads a CI dependency
(`rivet sync` tracks `ref: main` — rivet has no `sync --locked` mode, so the
committed rivet.lock pins for reproducibility/impact tooling but does not
pin what CI fetches). A sibling deleting an artifact synth links to SHOULD
turn this red — that is a real broken trace — but it must not block synth
merges that didn't cause it, and a GitHub/network hiccup must not deadlock
the queue. So: visible red, non-blocking. Promote to required only if it
stays quiet long enough to earn it (and then only with a lock-pinned sync).

RQ-66-VARVE (#1236, v0.66): rivet now comes from the checked-in varve pin
(`varve.toml` + `varve-realms.toml`; layer 2026.11.50, rivet 0.43.3, since
v0.92 — the measurements below were taken at 2026.10.9 / rivet 0.40.0)
instead of a hand-typed `cargo install --git --tag`. This was the FIRST CI
job converted — chosen because it is advisory: a real `ghcr.io` reachability
or version-drift surprise from switching toolchain source lands here as
visible red, not a merge-blocking one. When this was wired (v0.66), `varve
install` of layer 2026.09.2 plus the SAME filters the required job above
applies were run locally against this repo's rivet.yaml under the
resulting RIVET 0.35.0: non-cross-repo errors = 0, artifacts loaded = 551
(floor 526), and a full `sync` + federated `validate` passed clean
(Cross-repo backlinks: 1032, matching the count at #1012's authoring).

THOSE NUMBERS BELONG TO RIVET 0.35.0 AND DO NOT HOLD AT THE v0.83 PIN.
Measured on the SAME TREE, as a paired control, before bumping the layer:

  rivet 0.37.0 (required job, cargo-installed)  PASS (863 warnings), 0 errors   common@0.3.0
  rivet 0.40.0 (layer 2026.10.9)                FAIL (29 errors, 950 warnings)  common@0.3.1

So the delta is the VERSION, not the tree. The embedded `common` schema
moved 0.3.0 -> 0.3.1 and promoted coverage gaps to errors — the #229
WARN->ERROR class this very comment block warns about. Eight of the 29 are
printed, over exactly four artifacts — the v0.64 deferrals RQ-64-ARCHMODEL,
-CFOBLIG, -MACHO and -MVLOWER — each failing twice: "link 'derives-from'
requires at least 1 target, found 0", and the derived rule that a system
requirement must derive from a stakeholder-req.

THE CAUSE IS NOT DIAGNOSED AND IS DELIBERATELY NOT GUESSED AT HERE. What is
MEASURED: all four DO carry `links: [{type: derives-from, target: BR-001}]`
(PyYAML reads it; indentation matches a passing artifact; the file has no
duplicate keys), BR-001 IS a `stakeholder-req`, and 315 other sites target
it across 241 files without erroring. And `rivet get RQ-64-MACHO` prints NO
Links section under 0.37.0 EITHER, while it prints
`derives-from -> BR-001` for a v0.83 artifact under 0.40.0. So the link is
unresolved under BOTH versions and 0.40.0 only promoted the existing
silence to an error — which makes this a latent traceability hole in those
four artifacts that predates the bump, not a regression the bump caused.
Its own lane.

THIS JOB IS THEREFORE EXPECTED RED AT `validate` UNDER THE v0.83 PIN, and
that is a real finding about this repo's artifacts rather than a CI-
environment one. It is advisory BY NAME and blocks no merge. The REQUIRED
`Rivet Validation` job is UNAFFECTED: it installs rivet from release tag
v0.37.0 via cargo (see its cache key), never from the varve layer, so the
two jobs deliberately run different rivets and only the advisory one sees
0.40.0. Clearing those four artifacts is what would let the required
rivet-cli pin move to 0.40.0 later. The former "own --root, never
clobbers ~/.cargo/bin/rivet" concern is now moot: varve's core is
content-addressed under `~/.varve/realms/<realm-hash>/core/sha256-<digest>/`,
distinct per pinned layer by construction, so two jobs pinning different
layers already can't collide — no `--root` bookkeeping needed.

NEW dependency this introduces: `varve install` fetches from
`oci://ghcr.io/pulseengine/layers` (the realm's registry), which this
workflow has never talked to before — every other job in this file reaches
only crates.io, github.com and (kani) nothing external. If self-hosted
egress doesn't reach ghcr.io, THIS is where that surfaces, isolated from
the required gate.
---------------------------------------------------------------------------
```

<a id="note-2"></a>
## Note 2

```text
On the self-hosted pool ~/.varve persists across jobs AND repos. A
newer layer installed there by another repo raises the line's
anti-rollback high-water mark, and this job's pinned layer was then
refused ("rollback refused: layer presents counter 10 but the
2026.10 line's high-water mark is 39"), so `varve verify` never ran
and this job was red on every run. Worse, the old step re-installed
varve 0.33.0 over the shared "$VARVE_INSTALL_DIR/varve" ("replaced varve
0.47.0"), downgrading it for every other repo on that runner. Same
pattern as ordeal#322: VARVE_ROOT and VARVE_INSTALL_DIR live under
$RUNNER_TEMP, so nothing this job does touches ~/.varve.
```

<a id="note-3"></a>
## Note 3

```text
0.47.0 is the floor the owner decided (varve#256): it installs a
digest-pinned supported layer past a raised mark with a note instead
of refusing. Pinned exactly, like every other tool in this file.
0.48.3 since the covalent pin (wat2wasm-source, 2026-12-11): its
varve-realms.toml is the first to name the covalent realm.
```

<a id="note-4"></a>
## Note 4

```text
Fetches from oci://ghcr.io/pulseengine/layers per varve-realms.toml.
Signature + per-platform digest verification happens here, offline
thereafter; `varve verify` below re-checks without re-fetching.
```

<a id="note-5"></a>
## Note 5

```text
This IS the shadowing check the RQ-66-VARVE brief asked for — varve
already ships one (`varve verify` / `varve which` both exit 1 when a
dispatched tool's name resolves to something other than the pinned
binary on PATH), so this step wires the existing oracle rather than
hand-parsing warning text (a mirror of a shipped thing is the failure
class this project's own North Star names). A self-hosted runner is a
PERSISTENT machine shared with the `rivet` job above, which installs
its own rivet-cli into ~/.cargo/bin via actions/cache restore — if
that leaks onto this job's PATH, this step is exactly what catches it
instead of the two jobs silently dispatching different rivets.

continue-on-error here on PURPOSE: `varve run` below dispatches the
pinned binary DIRECTLY (it never resolves through $PATH), so a
shadowed PATH cannot corrupt this job's own sync/validate result —
the two findings (is the graph federated-valid; is PATH shadowed)
are independent, and blocking the first on the second would hide a
real answer to the first behind an unrelated hazard. The
"Shadowing gate" step below reads this step's captured output
against a KNOWN-OPEN pin table rather than hard-failing on any
shadow at all — see that step's comment for why.
```

<a id="note-6"></a>
## Note 6

```text
#1143: AUTHENTICATE FOR QUOTA, NOT FOR ACCESS. All seven siblings are
PUBLIC, so this clone needs no permission — but GitHub rate-limits
ANONYMOUS git traffic, and hard from datacenter address space, which
is exactly where the self-hosted fleet lives. A throttled response
makes git fall back to interactive auth, and on a tty-less runner
that surfaces as the confusing
  fatal: could not read Username for 'https://github.com'
— which reads like a permissions failure and is not one. This job had
been failing that way on EVERY commit since 2026-09-02, so the
federated graph went unvalidated for a whole release while the job
sat advisory-red. Independently corroborated: the same limiter hit
unrelated infrastructure elsewhere in the same period.

GITHUB_TOKEN is repo-scoped and that is fine — we need the
authenticated RATE LIMIT, not cross-repo permission. The rewrite is
scoped to this step's git invocations rather than persisted.
```

<a id="note-7"></a>
## Note 7

```text
The #1012 signature was "FAIL (50 errors, ..., 0 broken cross-refs)":
zero broken cross-refs beside dozens of link errors because rivet
never RESOLVED the graph (dead paths), not because it was clean. A
validator reporting N errors and 0 <thing the errors are about> has
usually not gotten far enough to look. Guard: a resolved graph loads
external artifacts that link back to synth ("Cross-repo backlinks:
N"), and N was 1032 at authoring — if resolution ever silently stops
again, N reads 0 and this step goes red even though validate PASSed.
```

<a id="note-8"></a>
## Note 8

```text
Reads the `varve verify` step's captured output through
scripts/check_varve_shadow_pins.py. THIS IS THE THIRD DESIGN —
both earlier ones were wrong, and the history is worth keeping
visible (full account in the script's own docstring):

 1. Hard-fail on any `varve verify` failure. Found a REAL hazard
    (`rivet` shadowed by the required `rivet` job's own
    `~/.cargo/bin/rivet`, no `--root`) but made the job red on
    EVERY run, since the hazard isn't fixable inside this change —
    violates this release's "watched, fixed, or deleted" rule (a
    gate red every run is ignored, not watched).
 2. An EXACT-MATCH known-open pin (parity-oracle / home-alias
    `KNOWN_OPEN` shape): green iff the observed shadow set equals
    the pinned set, red if a pinned tool ever goes UNobserved too
    (the "improvement must be captured" ratchet rule). This is
    the RIGHT shape for a REPRODUCIBLE CODE DEFECT. It is the
    WRONG shape here: a fourth real run, on a fourth distinct
    runner (`rust-cpu-runner-6`), came back with `varve verify`
    completely CLEAN — no shadow at all, same commit, same pin.
    The observable is RUNNER STATE (has this specific shared,
    persistent machine run the sibling job before), not a repo
    property, so exact-match-on-presence made the gate FLAKY:
    green or red depending on which machine picks up the job —
    worse than either a clean green or an honest red, because a
    flaky gate is how a real regression gets waved through as
    "just the runner again" (the coordinator's diagnosis,
    confirmed by run 4's clean log).
 3. THIS ONE: report the already-known, runner-state-driven
    observation (present or absent, either way, every run) but
    gate ONLY on something no runner-state story can explain: a
    shadowed tool NOT in KNOWN_OPEN at all, or the known tool
    shadowed via a path that does NOT match its pinned shape (a
    different mechanism under the same name). Presence/absence of
    the already-pinned (tool, path) pair is printed, never gated.

`always()` is REQUIRED, not decoration: an `if:` with no
status-check function gets an implicit `success()` ANDed in by
Actions, so without it this step would never run once an earlier,
UNRELATED step (Sync externals, Validate) fails — found for real at
PR #1244 authoring on design #1 above.

NOT wired into claims.yaml's `known_open_pins` ratchet
(RQ-66-PINDEBT, landed on main after this branch's own base):
deliberately, not just because #1242 wasn't merged when this was
first written. That ratchet's population is REPRODUCIBLE CODE
DEFECTS an oracle proves identically every run (its own
`claims.yaml` comment already excludes loud-decline pins and
ci.yml floors as a different kind of thing); this hazard is a
THIRD kind — non-deterministic shared-infrastructure state — and
belongs in that population no more than a flaky network timeout
would. Verified directly, not assumed: the population tripwire's
glob (`scripts/repro/**/*.py`) does not match this file's path,
and `claim_check.py claims.yaml` / `--metric` are unaffected
(65/65 hold, `known_open_pins` stays 104/104) with this file
present.
```
