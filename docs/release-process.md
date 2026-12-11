# Release Process

How synth cuts a release: cross-platform binaries, SHA256 checksums, SLSA
build provenance, and Sigstore keyless signatures. The pipeline lives in
`.github/workflows/release.yml` and is modelled on the sibling PulseEngine
release workflows (`pulseengine/witness`, `pulseengine/rivet`, and the
supply-chain reference `pulseengine/sigil`).

## TL;DR — cutting a release

```bash
# 1. land all changes on main, with a green CI run
# 2. bump the workspace version + update CHANGELOG (see checklist below)
# 3. tag and push
git tag -a v0.3.1 -m "synth v0.3.1"
git push origin v0.3.1
```

Pushing a `v*` tag triggers `release.yml`. No further manual steps are
required — the workflow builds the binaries, signs them, and publishes the
GitHub Release. If a run fails partway, re-run it from the Actions tab via
the `workflow_dispatch` trigger, passing the existing tag name.

## What the workflow does

Trigger: `push` of a tag matching `v*` (or manual `workflow_dispatch` with
an existing tag).

1. **`build-binaries`** — builds the `synth` CLI (`cargo build --release -p
   synth-cli`) for a host matrix:
   - `x86_64-unknown-linux-gnu`
   - `aarch64-unknown-linux-gnu` (via `cross`)
   - `x86_64-unknown-linux-musl` — **the portable payload**, statically
     linked (RQ-71-MUSL, #1349; see *Linux portability* below)
   - `aarch64-apple-darwin` (no `x86_64-apple-darwin` since 2026-11-20:
     the org stopped Intel macOS builds)

   Each target is stripped, packaged as `synth-<version>-<target>.tar.gz`
   (with `README.md` + `LICENSE`), and uploaded as a workflow artifact.

   The build enables the `verify` feature on every target
   (`cargo build --release -p synth-cli --features verify`).

   CORRECTED v0.71 (RQ-71-MUSL). This paragraph said the `verify` feature was
   **not** enabled and that turning it on "remains a deliberate follow-up
   decision". That decision was TAKEN in v0.58 — RQ-58-SHIPVERIFY (#1000, PR
   #1002) put `--features verify` on both the native and the `cross` build
   lines — and the sentence has been false for thirteen releases. Measured on
   the published v0.70.0 x86_64 asset: 19 `ordeal` byte-occurrences
   (case-sensitive) and ZERO
   occurrences of the degraded-path message, so `synth verify` WORKS in a
   released binary. Historically the feature pulled `z3-sys` (a vendored C++ Z3
   build), which is why it was once excluded; since #553 it is pure Rust.

2. **`create-release`** — collects all archives, then:
   - Generates a CycloneDX 1.5 JSON SBOM for the synth toolchain via
     `cargo cyclonedx` (Phase 6) and writes it to
     `release-assets/synth-<VERSION>.cdx.json`.
   - Generates `SHA256SUMS.txt` over every archive *and* the SBOM.
   - Generates **SLSA build provenance** for every `.tar.gz` via
     `actions/attest-build-provenance` (GitHub-native attestation).
   - Signs `SHA256SUMS.txt` with **cosign keyless** (Sigstore), emitting
     `SHA256SUMS.txt.cosign.bundle`, `.sig`, and `.pem`. The signature
     transitively covers the SBOM (its digest is in SHA256SUMS.txt).
   - Captures a `build-env.txt` (rustc / cargo / cosign / runner versions).
   - Creates (or updates, idempotently) the GitHub Release and attaches all
     assets.

3. **`publish-to-crates-io.yml`** (parallel workflow, same `v*` trigger)
   — see Phase 4 below. Pushes the publishable workspace crates to
   crates.io via OIDC trusted publishing.

4. **`release-npm.yml`** (chained via `workflow_run` after `release.yml`
   completes) — publishes the `@pulseengine/synth` npm wrapper. See the
   "npm distribution channel" section below.

## Linux portability — which asset a pinned layer should take

RQ-71-MUSL (#1349). The two `-linux-gnu` assets are built on `ubuntu-latest` and
are dynamically linked against that image's glibc. MEASURED on the published
v0.70.0 x86_64 asset with the issue's own two commands:

```
$ file synth
ELF 64-bit LSB pie executable, dynamically linked,
interpreter /lib64/ld-linux-x86-64.so.2
$ strings -a synth | grep -oE 'GLIBC_[0-9.]+' | sort -V | tail -1
GLIBC_2.39
```

A **2.39** floor excludes Ubuntu 22.04 (2.35), Debian 12 bookworm (2.36), RHEL 9
and Amazon Linux 2023 (2.34), Ubuntu 20.04 (2.31), and Alpine / distroless-static
entirely.

That is not only a convenience problem. These binaries are ingested into the
varve `pulseengine` realm's rolling layer — the pinned toolchain an air-gapped or
enterprise consumer installs — and **a layer's portability is the MAXIMUM floor
across its payloads**, so one 2.39 payload sets the floor for everything pinned
beside it.

### The rule

| asset | take it when |
|---|---|
| `x86_64-unknown-linux-musl` | **A varve layer, a container image, or any host whose glibc you do not control.** Statically linked: no loader, no glibc floor at all. This is the payload a pinned layer should reference. |
| `x86_64-unknown-linux-gnu` | A glibc host at 2.39 or newer that you control, and you want the dynamically-linked build. |
| `aarch64-unknown-linux-gnu` | arm64 Linux. **Still carries a glibc floor** — there is no arm64 musl asset yet; see *Residual*. |

### How it is enforced

Both the release job and a per-PR CI job (`musl-portable-asset`) run the issue's
two acceptance commands against the built binary: it must be `statically linked`,
must carry no `interpreter`, and must contain **zero** `GLIBC_` version symbols.
The CI job additionally builds the **gnu** target on the same runner and asserts
those checks FAIL there — otherwise they would pass on anything and prove nothing.

The per-PR job exists because `release.yml` only runs on a tag push: a target
added there is unverified until the tag, and changing the release workflow
between an RC and its tag is the unreviewed late change this process exists to
prevent. (v0.70 shipped the 2.39 floor rather than make one.)

### Residual, named rather than implied

- **arm64 Linux is still glibc-floored.** Only `x86_64-unknown-linux-musl` is
  published. An `aarch64-unknown-linux-musl` asset needs the `cross` path and its
  own measurement, and is not claimed here.
- The musl build is **additive**: the gnu assets keep their names, their
  consumers and their attestation path unchanged. Nothing that works today
  changes.

## Provenance and signing model

synth uses **two complementary mechanisms**, matching the sibling repos:

### SLSA build provenance (GitHub-native)

`actions/attest-build-provenance` produces an in-toto SLSA v1 provenance
statement for every release binary archive. The attestation is signed
keyless via Sigstore (Fulcio mints a short-lived certificate bound to the
workflow's OIDC identity) and logged in the Rekor transparency log. GitHub
also stores it as a first-class attestation on the repo.

Consumer verification:

```bash
gh attestation verify synth-v0.3.1-x86_64-unknown-linux-gnu.tar.gz \
  --repo pulseengine/synth
```

This proves the archive was built by `release.yml` in `pulseengine/synth`,
from a specific commit, without anyone holding a long-lived signing key.

### Sigstore keyless signature on SHA256SUMS

`SHA256SUMS.txt` is signed with `cosign sign-blob` (keyless OIDC). This
closes the gap where an attacker able to replace a release asset could also
replace a plain, unsigned checksum file. The `.cosign.bundle` is the
self-contained verification artifact (no Rekor round-trip needed).

Consumer verification:

```bash
cosign verify-blob \
  --certificate-identity-regexp \
    'https://github.com/pulseengine/synth/.github/workflows/release.yml@.*' \
  --certificate-oidc-issuer \
    'https://token.actions.githubusercontent.com' \
  --bundle SHA256SUMS.txt.cosign.bundle \
  SHA256SUMS.txt

# then verify your downloaded binary against the trusted checksums
sha256sum --check --ignore-missing SHA256SUMS.txt
```

No long-lived keys exist anywhere: the trust anchor is the GitHub Actions
OIDC identity (workflow ref + repo + commit). There is nothing to rotate.

## Release checklist

Before pushing a `v*` tag:

- [ ] All target changes merged to `main`; CI green on the merge commit.
- [ ] **Release readiness (rivet ≥ v0.22.0, `release` command, #516):** if the
      release's scope is tracked in rivet via the `release:` field, the burn-down
      gate is cuttable. Scope artifacts with
      `rivet modify <ID> --set-release vX.Y.Z` (or re-target with
      `rivet release move <ID> vX.Y.Z`), then:
      ```bash
      rivet release status vX.Y.Z            # ✓ Cuttable / ✗ NOT cuttable + the unverified set
      rivet release status vX.Y.Z --format json   # machine-readable {cuttable, not_verified, …}
      ```
      `rivet release status` exits non-zero while any scoped artifact is not yet
      `verified`/`accepted`, so it gates cleanly in a script. (synth historically
      scopes releases with `release-vX.Y.Z` *tags* in `tags:`; the `release:`
      field is the first-class planning dimension the `release` command reads —
      adopt it per-release as scope is assigned. CI pins rivet to the validated
      version; bumping that pin re-runs the `validate`/`coverage` gate first, per
      the #229 regression lesson.)
- [ ] `cargo test --workspace` passes locally.
- [ ] `cargo clippy --workspace --all-targets -- -D warnings` clean.
- [ ] `cargo fmt --check` clean.
- [ ] Version bumped in `Cargo.toml` (`[workspace.package] version`) — all
      crates inherit it via `version.workspace = true`.
- [ ] `Cargo.lock` updated (run `cargo build` after the bump, commit it).
- [ ] `CHANGELOG.md` updated (see mapping below).
- [ ] Tag name matches the `Cargo.toml` version exactly (`v0.3.1` ↔ `0.3.1`).

After the workflow finishes:

- [ ] GitHub Release page shows 5 `.tar.gz` archives + `SHA256SUMS.txt` +
      `SHA256SUMS.txt.{cosign.bundle,sig,pem}` + `build-env.txt` +
      `synth-<VERSION>.cdx.json` (toolchain SBOM, Phase 6).
- [ ] Spot-check one binary: download, `gh attestation verify`, run
      `synth --version`.
- [ ] `publish-to-crates-io.yml` ran green: confirm
      `cargo install synth-cli` works on a clean machine, or check
      <https://crates.io/crates/synth-cli> shows the new version.

## Closing issues on the tag — run the gate, do not eyeball it

Closing the release's issues is the last step and was, until v0.72, the only
one performed entirely by hand. `scripts/issue_closure_check.py` was written
in v0.71 to check it, proven able to fire by mutation — and then **asked by
nothing**: repo-wide its only references were its own docstring, its unit
test, and a CI step that ran the TEST rather than the CHECK. An unasked gate
is indistinguishable from an absent one.

After the tag is published, and after every closure comment is posted:

```bash
python3 scripts/issue_closure_check.py --release vX.Y.0 --since-tag vX.Y.0
```

It compares the issues the release actually closed against the set its
artifacts AUTHORISE — imported from `status_evidence_check.authorised_close_set`,
the same function whose census line prints on every CI run, because two
derivations of one set is how the closed set and the authorised set drift
apart. It checks **both** directions:

- **CLOSED BUT NOT AUTHORISED** — an issue closed that no delivered artifact
  entitles the release to close. This is the v0.69 accident, where the
  substring `close #N` inside a PR body closed an external reporter's live
  blocker.
- **HELD OPEN BUT CLOSED** — an artifact declared `issue-scope: outlives`, so
  its issue asks a wider question than the artifact delivered, and it was
  closed anyway.
- **AUTHORISED BUT STILL OPEN** — delivered, entitled, and the issue is open
  right now.

The last two are judged against the issue's **state**, not against the window
of "what closed since the tag". Judging them by the window made the gate state
a falsehood at the v0.71 tag: it printed `AUTHORISED BUT NOT CLOSED: #1250`
while `gh issue view 1250` said CLOSED — closed on 2026-09-17, simply *before*
the tag. If the live state cannot be read the gate says so and falls back to
the window, rather than dressing a sentence about timing as one about state.

- [ ] `issue_closure_check.py` run for this tag, exit 0.
- [ ] `closedAt > <today>` audited afterwards: posting a residual note on an
      issue is itself a chance to auto-close one.

## npm distribution channel

Alongside crates.io, synth publishes an npm CLI wrapper — `@pulseengine/synth`
— so the compiler can be installed with `npm install -g @pulseengine/synth` or
run one-shot with `npx @pulseengine/synth --version`. The package lives in
`npm/`.

### How the wrapper works

The package ships **no binaries**. It has no third-party dependencies. On
install, its `postinstall` hook (`npm/install.js`):

1. Detects the platform + arch and maps them to the Rust target triple
   (`npm/index.js` — the single source of truth, mirroring the four targets
   `release.yml` builds; there is no Windows build).
2. Downloads the matching `synth-v<version>-<triple>.tar.gz` from the GitHub
   Release whose tag equals the package version.
3. Fetches `SHA256SUMS.txt` from the same release and **verifies** the
   tarball's SHA-256 against it *before* extracting — a mismatch aborts the
   install. This reuses the release's existing signed checksum manifest (the
   same one covered by the cosign signature above) as the trust anchor.
4. Extracts `synth` into `npm/bin/` and `run.js` execs it.

Because the wrapper downloads at install time, publishing it does not require
the binaries to exist at publish time — only at first user install, which is
always after the Release page exists. That ordering is why `release-npm.yml`
triggers on `workflow_run` after `release.yml`, not on tag push.

This is a deliberate deviation from rivet's npm layout (one bundled binary
package per platform, no checksum check). synth uses a single
download-and-verify package because (a) checksum verification is a first-class
requirement for the canonical Track-A supply-chain reference, (b) synth ships
four targets and no Windows build, and (c) it keeps the maintainer surface to
one package.

### Publishing (automated)

`release-npm.yml` runs after `release.yml` succeeds, resolves the version from
the tag, pins `npm/package.json`'s `version` to it (so no manual bump is
needed in the release commit), and runs `npm stage publish`. That puts the
version in npm's **staging area**; it is not installable until a maintainer
approves it.

**Approve the staged version (a person, with 2FA), once per release:**

- on npmjs.com: the package page, **Staged Packages** tab, **Approve**; or
- in a logged-in shell (npm 11.15.0 or later):
  `npm stage list @pulseengine/synth`, then `npm stage approve <stage-id>`.

Why staged: the last successful run published 0.69.0 on 2026-09-18 (#1460).
The 18 failed runs from 2026-09-22 to 2026-10-22 stopped at the `npm whoami`
preflight (the token no longer authenticated). The token was replaced that
day, and the 5 failed runs since authenticate and then fail at `npm publish`
with `E403 ... This token can only publish to a staging area. Run npm stage
publish to publish this version, then approve it. (E_STAGE_REQUIRED)`.
`NPM_TOKEN` is now a granular token with the
"Read and write (stage only)" permission, which npm rejects for a direct
publish. Legacy (classic) tokens no longer exist, and npm's token
documentation says direct publishing with a granular token is removed in
January 2027, so the workflow stages instead of asking for a wider token.

Requirements: Node 22.14.0 or later and npm 11.15.0 or later (the workflow
uses Node 24 and checks the npm version first). A preflight `npm whoami` step
fails loud + early if the token cannot authenticate. Backfill a missed release
with the manual `workflow_dispatch` (pass the existing tag), then approve it
the same way.

The unattended alternative is npm trusted publishing (OIDC): a trusted
publisher for `pulseengine/synth` + `release-npm.yml` whose allowed actions
include `npm publish`, `id-token: write` on the job, and no token on the
publish step. This workflow does not use it.

### Publishing (manual fallback)

If the workflow is unavailable, a maintainer with publish rights can release
the wrapper by hand from a clean checkout of the tag:

```bash
cd npm
npm version 0.3.1 --no-git-tag-version   # match the release tag (bare semver)
npm test                                 # platform->tarball mapping unit tests
npm pack --dry-run                        # sanity-check the file list
npm publish --access public               # a logged-in maintainer; prompts for 2FA
```

Then smoke-test: `npx @pulseengine/synth@0.3.1 --version` on macOS and Linux.

### Release-checklist additions

Add to the post-workflow checks below:

- [ ] `release-npm.yml` ran green (or was backfilled via `workflow_dispatch`),
      the staged version was **approved**, and
      <https://www.npmjs.com/package/@pulseengine/synth> shows the new version
      (`npm view @pulseengine/synth version`). A green run alone means staged,
      not published.
- [ ] `npx @pulseengine/synth@<version> --version` prints the matching version
      on a clean machine (verifies the download + checksum path end-to-end).

## `release:` on rivet artifacts — a work-item field, not a timestamp

`release:` names the release a piece of work is **targeted at or shipped in**.
It is how "what is left in vX.Y?" becomes a query instead of an opinion.

**Most artifacts legitimately have none, and that is not a backlog item.**
263 of 288 carry no `release:`, and #912/RQ-57-BACKFILL established in v0.57
that back-filling them mechanically would corrupt the very query the field
exists to serve.

The tempting derivation — *"the first tag containing the artifact"* — runs
cleanly (0 undecidable across 288, 24 distinct tags) and answers the **wrong
question**: it yields when an artifact *entered the plan*, not when its work
shipped. The repo supplies its own control case:

| | `VCR-RA-001` |
|---|---|
| `release:` set by hand | **v0.24.0** — the release the allocator work shipped in |
| first tag containing its introducing commit | **v0.11.30** |

It is the *only* artifact in `verified-codegen-roadmap.yaml` that already had a
`release:`, and the mechanical rule disagrees with it. Applying that rule to the
other 32 roadmap entries would have written 32 false values, with the one
correct pre-existing value sitting beside them as the disproof.

At scale it is worse: **190 of the 263 resolve to `v0.1.1`**, the initial
artifact import — the standing requirement base (architecture, stakeholder and
system requirements, component model, target platforms). Tagging those
`release: v0.1.1` would assert that the entire foundational requirement base was
targeted at the first tag, and would make *"what is in v0.1.1?"* return 190
artifacts including work that shipped forty releases later.

**The convention, therefore:**

- **Per-release plan artifacts** (`artifacts/release-v0.5x.yaml`) carry
  `release:` — they are work items by construction, and already do.
- **Standing artifacts** — the foundational base, and roadmap entries that
  legitimately span many releases — carry it **only when the shipping release
  is known**, as `VCR-RA-001` does. Otherwise they carry none.
- Setting `release:` on a standing artifact is a **per-artifact judgement with
  evidence** (the CHANGELOG entry that shipped it), never a sweep.

A missing `release:` here is a justified state. A wrong one is worse than a
missing one — the #911 lesson applied to planning data.


## CHANGELOG.md mapping

synth keeps a [Keep a Changelog](https://keepachangelog.com/) file. The
`v0.3.x` series has per-version sections (`## [0.3.0] - <date>`, etc.).

When cutting `vX.Y.Z`:

1. Rename the existing `## [Unreleased]` section to
   `## [X.Y.Z] - YYYY-MM-DD`.
2. Add a fresh empty `## [Unreleased]` section above it.
3. Keep the `### Added` / `### Fixed` / `### Changed` subsection structure.

The workflow's GitHub Release body is auto-generated from commit history
(`gh release create --generate-notes`); the hand-curated `CHANGELOG.md`
section remains the canonical, human-readable record. The two are
complementary — do not drop the CHANGELOG.

## Build tooling decision: hand-rolled, not cargo-dist

None of the three sibling repos (`witness`, `rivet`, `sigil`) use
`cargo-dist`. They all hand-roll a build matrix with `dtolnay/rust-toolchain`
+ `cross` + `actions/upload-artifact`, and publish via `gh release`. synth
follows the same pattern for consistency across the org and to keep the
workflow auditable. If the org later standardises on `cargo-dist`, synth can
migrate — but adopting it unilaterally here would diverge from the siblings.

---

# Release Pipeline — Phased Plan

The maintainer asked for the rollout to be staged. The committed
`release.yml` already implements **Phases 1–3**; Phases 4–5 are future work.

## Phase 1 — Binaries + checksums + GitHub Release  ✅ implemented

- **Delivers:** cross-platform `synth` binaries (4 host targets) packaged as
  `.tar.gz`, a `SHA256SUMS.txt`, and an automated GitHub Release on tag push.
- **Effort:** ~0.5 day (done).
- **Depends on:** nothing. This is the foundation.

## Phase 2 — SLSA build provenance  ✅ implemented

- **Delivers:** an in-toto SLSA v1 provenance attestation per binary
  archive, via `actions/attest-build-provenance`, verifiable with
  `gh attestation verify`.
- **Effort:** ~0.25 day (done) — one workflow step + the `attestations:
  write` and `id-token: write` permissions.
- **Depends on:** Phase 1.

## Phase 3 — cosign / Sigstore keyless signing  ✅ implemented

- **Delivers:** a Sigstore keyless signature over `SHA256SUMS.txt`
  (`.cosign.bundle` + `.sig` + `.pem`), verifiable with `cosign
  verify-blob`. Trust anchored to the workflow's OIDC identity.
- **Effort:** ~0.25 day (done) — `sigstore/cosign-installer` + one
  `sign-blob` step.
- **Depends on:** Phases 1–2 and the `id-token: write` permission.

## Phase 4 — crates.io publishing  ✅ implemented

- **Delivers:** the workspace's publishable crates are pushed to crates.io
  on every `v*` tag, in parallel with `release.yml`. The workflow is
  `.github/workflows/publish-to-crates-io.yml`; the dependency-order walk
  is in `scripts/publish.rs` (compiled at workflow start by `rustc`).
  Final user-visible result: `cargo install synth-cli` works after the
  first release that runs this pipeline.
- **Pre-flight check (#146).** Before publishing, the workflow runs
  `./publish verify`, which packages the whole publishable set in one
  `cargo package -p a -p b …` invocation. Packaging every member together
  lets cargo verify-build each against the locally packaged tarballs at
  the new version, so it sidesteps the crates.io chicken-and-egg that a
  per-crate `cargo package` (or `cargo publish --dry-run`) hits on a first
  publish, while still catching broken metadata and non-compiling code.
  This needs no registry token.
- **Trust model:** an org-wide `CRATES_IO_TOKEN` secret on the
  `pulseengine` GitHub organization, inherited by this repo. The
  workflow exports it as `CARGO_REGISTRY_TOKEN` for `./publish publish`.
  Migration to OIDC trusted publishing (to
  match sigil) is tracked as future work — see "Phase 4 — auth model"
  below; we chose the token path first because the org secret already
  exists and OIDC requires per-crate trusted-publisher registration
  (11 forms) before any publish succeeds.
- **Versioning convention.** Trusted publishing requires a real semver, so
  the workspace `version` is now bumped pre-tag in lockstep with the
  release tag (e.g. `v0.6.0` ⇔ `version = "0.6.0"`). The publish workflow
  verifies the tag matches the `[workspace.package]` version and refuses
  to run otherwise.
- **Published crate set (curated, conservative — leans toward
  *less* publishing).** Internal-only crates are marked
  `publish = false` and never reach crates.io.

  | Crate                  | Published? | Notes |
  | ---------------------- | ---------- | ----- |
  | `synth-cli`            | yes        | the public CLI |
  | `synth-core`           | yes        | dep of CLI |
  | `synth-frontend`       | yes        | dep of CLI |
  | `synth-synthesis`      | yes        | dep of CLI |
  | `synth-backend`        | yes        | dep of CLI |
  | `synth-backend-aarch64`| yes        | hard, always-on dep of CLI (#538) |
  | `synth-backend-awsm`   | yes        | optional dep of CLI |
  | `synth-backend-wasker` | yes        | optional dep of CLI |
  | `synth-backend-riscv`  | yes        | default optional dep of CLI |
  | `synth-cfg`            | yes        | transitive dep |
  | `synth-opt`            | yes        | transitive dep |
  | `synth-verify`         | yes        | optional `verify` feature |
  | `synth-analysis`       | no         | not on the public face |
  | `synth-abi`            | no         | not on the public face |
  | `synth-memory`         | no         | not on the public face |
  | `synth-qemu`           | no         | dev/test only |
  | `synth-test`           | no         | dev/test binary |
  | `synth-wit`            | no         | not on the public face |

  Crates marked `publish = false` can be promoted later; promotion only
  requires removing the line, adding `description`/`license` if not
  inherited, and updating `scripts/publish.rs` so the order is right.
- **Internal path deps.** Every published crate's internal deps now carry
  both `path` and `version` (e.g. `synth-core = { path = "../synth-core",
  version = "0.6.0" }`). cargo uses `path` for in-workspace builds and
  rewrites to `version` on publish; both must be kept in lockstep with the
  workspace version bump.

### Phase 4 — auth model

The current workflow uses an **org-wide `CRATES_IO_TOKEN`** secret
inherited from `pulseengine`. No per-crate registration is required.
The token's scope (which crates it can publish) is determined by the
crates.io account that issued it; for fresh crate names the token's
owner must have the right to claim them.

**First-time publishes** still need a one-time manual step per crate
to claim each name on crates.io (crates.io rejects automated publishes
of crate names that have never existed). After the manual claim, every
subsequent `v*` tag publishes that crate automatically.

For each crate in the "Published? yes" table above that has never been
published:

```bash
# Get the token from `pulseengine` org settings or your crates.io account
export CARGO_REGISTRY_TOKEN=<token>
cargo publish -p <crate>   # in dependency order — see scripts/publish.rs
```

After this one-time claim, the automated workflow takes over on every
`v*` tag.

**Future work — migrate to OIDC trusted publishing.** Matching sigil's
pattern is the long-term plan (short-lived tokens, no stored secret),
but requires per-crate trusted-publisher registration on crates.io
(11 forms). Tracked as a follow-up; not blocking v0.6.x / v0.7.x.

## Phase 5 — signing synth's *output* ELF binaries  ✅ compiler-side implemented + CI-validated end-to-end

- **Delivers:** `synth compile --sign-output` invokes sigil's `wsc sign
  --keyless --format elf` after writing the ELF, attaching a Sigstore
  keyless signature in place. Off by default — opt in per-invocation; the
  unsigned compile path is unchanged for consumers without `wsc` installed.
  See [`sigil-integration.md`](sigil-integration.md) for the full design,
  trust model, verification command, and the wsc-contract assumption.
- **Status:** compiler-side wired (`crates/synth-cli/src/sign.rs`); the
  signing subprocess shape, missing-wsc error path, and `--all-exports`
  interaction are unit-tested. End-to-end against a real `wsc` binary is
  CI-validated via `.github/workflows/signing-e2e.yml` +
  `tests/wsc_sign_e2e.sh`:
  - The workflow downloads a sha256-pinned `wsc` (currently
    `pulseengine/sigil` `v0.9.0`) and runs the e2e script on every PR
    that touches `crates/synth-cli/src/sign.rs`, `main.rs`, or the test
    itself, plus on every `v*` tag push.
  - Three cases are checked: (a) WASM keyless sign+verify round-trip,
    (b) synth's actual `--sign-output` invocation against ELF, and
    (c) a tamper-negative on the case-(a) signed WASM. Case (b)
    currently pins the **known sigil-v0.9.0 ELF-keyless gap** (sigil
    rejects keyless ELF with an explicit usage error); the test
    asserts the gap and emits a GitHub `::notice::` annotation if
    sigil ever lifts it, alerting us to promote the test to a real
    "signed ELF" assertion.
- **Pipeline integration is out of scope here** — wiring `--sign-output`
  into `release.yml` (and uploading signed firmware as a release asset) is
  blocked on sigil shipping keyless-ELF support. Once the e2e job starts
  producing a real signed ELF (case (b) flips to positive), the release
  workflow can add a signing step alongside Phase 6's SBOM emission.

## Phase 6 — CycloneDX SBOM auto-emit  ✅ implemented

- **Delivers:** the release workflow emits a CycloneDX 1.5 JSON SBOM for
  the **synth toolchain itself** and attaches it to the GitHub Release.
  Asset name: `synth-v<VERSION>.cdx.json` (e.g. `synth-v0.6.0.cdx.json`).
  The SBOM is produced by `cargo cyclonedx --format json --spec-version
  1.5 -p synth-cli` and covers every Rust dependency that goes into the
  released `synth` binary.
- **Two distinct SBOMs.** Do not conflate them — see [`docs/sbom.md`](sbom.md)
  for the full distinction.
  - The **toolchain SBOM** added in Phase 6 (this section) is shipped
    *with the release* and documents what synth itself is built from.
  - The **per-compilation SBOM** emitted by `synth compile --sbom` (added
    in #129) is produced *by* synth at use time and documents one
    compilation transaction (compiler + input WASM + output ELF + WASM
    imports).
- **Signing.** The toolchain SBOM is written into `release-assets/`
  *before* the SHA256SUMS step, so its digest is captured in the
  signed checksum manifest. The cosign keyless signature over
  `SHA256SUMS.txt` (Phase 3) transitively covers the SBOM — no
  separate signing step is needed.
- **Depends on:** Phase 1 (Release-asset upload path; the new step
  reuses `release-assets/` and the existing `gh release upload`).
