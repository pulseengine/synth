#!/usr/bin/env python3
"""oracle_wiring_check — gate the EXECUTION-ORACLE surface against CI wiring.

The problem this exists to kill (#890): `scripts/repro/*.py` are synth's
execution oracles — the differentials that catch silent miscompiles. Writing an
oracle and WIRING an oracle are two steps, and the second is the one that gets
dropped under release pressure. Before this gate, 69 of 150 repro scripts were
referenced by no workflow at all, and nothing in the tree distinguished

    "manual by design — needs gale's pinned drop / real silicon / a toolchain
     CI does not install"

from

    "somebody forgot".

A forgotten gate is indistinguishable from an intentional one, so the only way
to tell was to read all 150 and reason about each — an audit that kept
rediscovering the same defect one instance at a time. v0.53 hand-wired three
and the unwired count still went UP: instances were fixed, the factory was not.

THE MECHANISM — a declared status per script, in a header comment
--------------------------------------------------------------------------
Each `scripts/repro/*.py` (and `*.sh`) carries EXACTLY ONE declaration line:

    # ci-status: wired
    # ci-status: manual (hardware) — needs a real STM32H743; no emulator path
    # ci-status: unwired — needs a compile line + ELF arg; no blocker

Chosen over a central manifest deliberately:

  * LOCALITY. The declaration lives in the file it describes, so it shows up in
    the diff of the PR that adds the script — the author cannot add an oracle
    without meeting the convention. A manifest is edited far from the script and
    goes stale on rename/delete.
  * NO SECOND SOURCE OF TRUTH. A manifest entry can disagree with reality
    (script deleted, entry left behind); a header cannot outlive its file.
  * The repo already reserves the central-ledger shape (`claims.yaml`) for
    claims that have NO natural home (prose spread across many docs). A script's
    CI status has a natural home: the script.

THREE STATUSES, on purpose
--------------------------------------------------------------------------
  wired    — at least one `.github/workflows/*.yml` STEP runs the file.
             VERIFIED here: declaring `wired` without one is a hard failure —
             the exact "green board, inert gate" defect. "References" is derived
             from the PARSED workflow (a step's `run:` body plus its
             `with:`/`env:` values), never a raw grep: a mention in a COMMENT
             would otherwise satisfy the gate, and a gate satisfiable by prose
             is the very shape this check exists to reject.
             A script listed in `.github/oracle-matrix.yaml` is run by the
             fixed matrix job instead, whose step names no script; see
             `matrix_runners` for what makes that count as RUN.
  manual   — legitimately NOT CI-runnable. Requires a CATEGORY from the fixed
             list below plus a reason. Categories are a closed set so the manual
             surface stays groupable and arguable, not a free-text dumping
             ground.
  unwired  — KNOWN DEBT: no blocker, simply not wired yet. Separated from
             `manual` so honest blockers and backlog cannot hide in each other.
             This is the count that must ratchet DOWN (pinned in claims.yaml).

Undeclared = failure. New scripts are FORCED to choose.

Exit: 0 = every script declared and consistent · 1 = drift
"""

import argparse
import glob
import json
import os
import pathlib
import re
import sys

from rivet_yaml import RivetYamlError, load_text

# The closed set of `manual` categories. Adding one is a deliberate code change
# (and a review conversation), not a free-text escape hatch.
MANUAL_CATEGORIES = {
    "hardware": "needs real silicon / a board CI does not have",
    "toolchain": "needs a toolchain CI does not install (cross binutils, qemu, ...)",
    "external-input": "needs an input that is not in-tree (a pinned vendor drop, a gist)",
    "network": "fetches over the network at run time",
    "measurement": "produces a REPORT, not a pass/fail verdict — nothing to gate on",
    "superseded": "the behaviour is gated elsewhere; kept as historical repro only",
    "red-first": "asserts a defect that is still OPEN — expected to fail today",
    "scratch": "ad-hoc probe kept for provenance; carries no assertions",
    "slow": "runtime is prohibitive for per-PR CI",
}

def _load_oracle_run():
    """Import the `# ci-checks:` parser from its owner, by path.

    Deliberately NOT a re-implementation: two hand-maintained copies of a
    declaration grammar are the mirror-drift shape this repo keeps paying for.
    The driver that ENFORCES the floor and the gate that SUMS the floors must
    read the header the same way, so they share one parser.
    """
    import importlib.util

    p = pathlib.Path(__file__).resolve().parent / "oracle_run.py"
    spec = importlib.util.spec_from_file_location("oracle_run", p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_ORACLE_RUN = _load_oracle_run()
parse_checks_decl = _ORACLE_RUN.parse_decl


DECL_RE = re.compile(
    r"^#\s*ci-status:\s*(?P<status>[A-Za-z-]+)"
    r"(?:\s*\((?P<category>[a-z-]+)\))?"
    r"\s*(?:[-—:]+\s*(?P<reason>.*))?$",
    re.MULTILINE,
)

PLACEHOLDER_RE = re.compile(r"^\s*(todo|tbd|t\.b\.d\.?|n/?a|xxx|fixme|-+)\s*$", re.I)

MIN_REASON_CHARS = 20


def repo_root():
    return pathlib.Path(__file__).resolve().parent.parent


def collect(root):
    scripts = sorted(
        glob.glob(str(root / "scripts/repro/*.py"))
        + glob.glob(str(root / "scripts/repro/*.sh"))
    )
    workflows = sorted(
        glob.glob(str(root / ".github/workflows/*.yml"))
        + glob.glob(str(root / ".github/workflows/*.yaml"))
    )
    return scripts, workflows


_PURE_ECHO = re.compile(r"\s*echo\b")


def step_chunks(st):
    """The EXECUTABLE text of one workflow step: its `run:` body with shell
    comments and pure `echo` lines dropped, plus its `with:`/`env:` values.

    Factored out of `executable_surface` unchanged (RQ-91-SUPPORTLEVELS), so
    `scripts/support_level_check.py` can ask which JOB runs an oracle with the
    same reading of "runs" this gate uses, instead of a second copy of it.
    """
    chunks = []
    if not isinstance(st, dict):
        return chunks
    if isinstance(st.get("run"), str):
        # Strip SHELL comments before counting a reference.
        #
        # The gate's whole point is that a mention must be something
        # that RUNS. YAML eats `#` only in a single-line plain scalar;
        # in a `run: |` block — which is nearly every oracle step here
        # — the `#` survives into the script body, so commenting the
        # body out left the script still "referenced" and the gate
        # GREEN while the step executed nothing. Commenting out a
        # flaky step is the most common way a gate goes inert, i.e.
        # precisely the #890 failure this exists to reject.
        # Found by the v0.54 cold review; the earlier
        # comment-demotion mutation passed only because it happened
        # to target a single-line `run:`.
        for line in st["run"].splitlines():
            code = line.split("#", 1)[0]
            if not code.strip():
                continue
            # (v0.73 cold review round 2, finding 13) A bare `echo`
            # PRINTS the path; it does not run it. The reviewer
            # replaced the falcon step's body with
            # `run: echo scripts/repro/falcon_opt_1318_differential.py`
            # and this gate stayed GREEN — while its own docstring
            # says "a gate satisfiable by prose is the very shape
            # this check exists to reject". A mention inside a
            # comment was already rejected; a mention inside an echo
            # is the same class one layer in.
            #
            # Narrow on purpose: only a PURE echo is dropped. A line
            # that pipes or chains (`echo x | python3 -`,
            # `echo a && run b`) still counts, because something
            # there does execute.
            if (_PURE_ECHO.match(code)
                    and not any(t in code for t in ("|", "&&", ";", "$("))):
                continue
            chunks.append(code)
    for block in ("with", "env"):
        for v in (st.get(block) or {}).values():
            chunks.append(str(v))
    return chunks


def executable_surface(workflows):
    """Map workflow filename -> the text a runner would actually EXECUTE.

    A raw grep of the .yml would count a mention in a COMMENT as "wired" — a
    gate satisfied by prose, which is the failure shape this whole check exists
    to reject. So references are derived from the PARSED workflow: each step's
    `run:` body plus its `with:`/`env:` values. A workflow that will not parse
    is a hard error, never a silent pass.
    """
    surface, raw = {}, {}
    for w in workflows:
        name = os.path.basename(w)
        raw[name] = pathlib.Path(w).read_text(errors="ignore")
        try:
            doc = load_text(raw[name], name=name) or {}
        except RivetYamlError as exc:
            raise RuntimeError(f"workflow {name} does not parse: {exc}") from exc
        chunks = []
        for job in (doc.get("jobs") or {}).values():
            if not isinstance(job, dict):
                continue
            for st in job.get("steps") or []:
                chunks.extend(step_chunks(st))
            for v in (job.get("env") or {}).values():
                chunks.append(str(v))
        surface[name] = "\n".join(chunks)
    return surface, raw


MATRIX_DATA = ".github/oracle-matrix.yaml"
MATRIX_ENV = "ORACLE_SCRIPT"
MATRIX_VALUE = "${{ matrix.script }}"


def matrix_scripts(root):
    """The `script` paths `.github/oracle-matrix.yaml` lists (empty when the
    file is absent). Shape is validated by the `oracle-matrix` binary before
    any leg runs; this reads only what it needs and never raises on shape. An
    unparsable file is a hard error, as an unparsable workflow is."""
    p = pathlib.Path(root) / MATRIX_DATA
    if not p.is_file():
        return set()
    try:
        doc = load_text(p.read_text(errors="ignore"), name=MATRIX_DATA)
    except RivetYamlError as exc:
        raise RuntimeError(f"{MATRIX_DATA} does not parse: {exc}") from exc
    items = doc.get("oracles") if isinstance(doc, dict) else None
    out = set()
    for e in items if isinstance(items, list) else []:
        s = e.get("script") if isinstance(e, dict) else None
        if isinstance(s, str):
            out.add(s)
    return out


def matrix_runners(workflows, wf_text):
    """Workflow filenames that RUN the oracle matrix. Both must hold in one file:
    a step whose `env:` sets ORACLE_SCRIPT to exactly `${{ matrix.script }}` and
    whose executable `run:` text uses "$ORACLE_SCRIPT", and an executable
    mention of the data file (the step that validates it and emits the matrix).
    Commenting out either step therefore reads as inert, as it does for a
    named script."""
    out = set()
    for w in workflows:
        name = os.path.basename(w)
        if MATRIX_DATA not in wf_text.get(name, ""):
            continue
        doc = load_text(pathlib.Path(w).read_text(errors="ignore"), name=name)
        jobs = doc.get("jobs") if isinstance(doc, dict) else None
        for job in jobs.values() if isinstance(jobs, dict) else []:
            steps = job.get("steps") if isinstance(job, dict) else None
            for st in steps if isinstance(steps, list) else []:
                if not isinstance(st, dict):
                    continue
                env = st.get("env")
                if not (isinstance(env, dict) and env.get(MATRIX_ENV) == MATRIX_VALUE):
                    continue
                if any(f'"${MATRIX_ENV}"' in c for c in step_chunks({"run": st.get("run")})):
                    out.add(name)
    return out


def classify(root, scripts, workflows):
    """Return (records, failures). One record per script; failures are strings."""
    wf_text, wf_raw = executable_surface(workflows)
    listed = matrix_scripts(root)
    runners = matrix_runners(workflows, wf_text) if listed else set()

    records, fails = [], []
    for path in scripts:
        rel = os.path.relpath(path, root)
        name = os.path.basename(path)
        text = pathlib.Path(path).read_text(errors="ignore")
        refs = sorted(w for w, t in wf_text.items() if name in t)
        if rel in listed:
            refs = sorted(set(refs) | runners)

        decls = list(DECL_RE.finditer(text))
        if not decls:
            fails.append(
                f"{rel}: UNDECLARED — add a `# ci-status:` header line "
                f"(wired | manual (<category>) — reason | unwired — reason). "
                f"An oracle nothing runs must SAY so."
            )
            records.append({"script": rel, "status": "undeclared", "workflows": refs})
            continue
        if len(decls) > 1:
            fails.append(
                f"{rel}: {len(decls)} `# ci-status:` lines — exactly one is allowed"
            )
        m = decls[0]
        status = m.group("status").lower()
        category = (m.group("category") or "").lower() or None
        reason = (m.group("reason") or "").strip()

        rec = {
            "script": rel,
            "status": status,
            "category": category,
            "reason": reason,
            "workflows": refs,
        }
        records.append(rec)

        # ------------------------------------------------------------------
        # #910 F10 — the SECOND declaration. `ci-status` says a step runs the
        # oracle; it says NOTHING about what that step attests. 152 of 160
        # oracle steps asserted only the process exit code, and exit 0 does not
        # distinguish "emulated 240 vectors" from "the loop never ran". So a
        # `wired` oracle must also declare a FLOOR that scripts/oracle_run.py
        # enforces at run time. Only `wired` scripts: a manual/unwired oracle
        # has no run to measure.
        # ------------------------------------------------------------------
        if status == "wired":
            decl, err = parse_checks_decl(text, rel)
            if err:
                fails.append(err)
            else:
                rec["checks_mode"] = decl.mode
                rec["checks_floor"] = decl.minimum

        if status == "wired":
            if not refs:
                mentioned = [w for w, t in wf_raw.items() if name in t]
                where = (
                    f" It IS mentioned in {', '.join(mentioned)}, but only in a "
                    f"COMMENT or a bare `echo` — neither runs an oracle."
                    if mentioned
                    else ""
                )
                fails.append(
                    f"{rel}: declares `wired` but NO workflow STEP runs it — "
                    f"the gate is INERT.{where} Wire it in .github/workflows/, "
                    f"or downgrade the declaration to `unwired`/`manual`."
                )
            if category:
                fails.append(f"{rel}: `wired` takes no category (got {category!r})")
        elif status in ("manual", "unwired"):
            if refs:
                fails.append(
                    f"{rel}: declares `{status}` but IS referenced by "
                    f"{', '.join(refs)} — flip the declaration to `wired`."
                )
            if not reason or PLACEHOLDER_RE.match(reason) or len(reason) < MIN_REASON_CHARS:
                fails.append(
                    f"{rel}: `{status}` needs a REAL reason (>= {MIN_REASON_CHARS} "
                    f"chars, not a placeholder); got {reason!r}"
                )
            if status == "manual":
                if not category:
                    fails.append(
                        f"{rel}: `manual` needs a category: "
                        f"{', '.join(sorted(MANUAL_CATEGORIES))}"
                    )
                elif category not in MANUAL_CATEGORIES:
                    fails.append(
                        f"{rel}: unknown manual category {category!r} — "
                        f"allowed: {', '.join(sorted(MANUAL_CATEGORIES))}"
                    )
            elif category:
                fails.append(f"{rel}: `unwired` takes no category (got {category!r})")
        else:
            fails.append(
                f"{rel}: unknown ci-status {status!r} — "
                f"expected wired | manual | unwired"
            )

    # Reverse direction: a workflow STEP may not run a repro script that is gone
    # (a rename that half-landed leaves a step that can never run). Scoped to the
    # executable surface on purpose — a stale mention in a comment is untidy
    # prose, not a broken gate, and calling it one would be a false red.
    on_disk = {os.path.basename(p) for p in scripts} | {
        os.path.basename(p) for p in glob.glob(str(root / "scripts/repro/*"))
    }
    exec_blob = "\n".join(wf_text.values())
    for ref in sorted(set(re.findall(r"scripts/repro/([\w.\-]+)", exec_blob))):
        if ref not in on_disk:
            fails.append(
                f".github/workflows: references scripts/repro/{ref}, which does "
                f"NOT exist — dangling CI step"
            )

    return records, fails


# ---------------------------------------------------------------------------
# RQ-91-EMUFLOOR (#910, v0.91) — the per-oracle floor compared against a BASE.
#
# Until v0.91 the summed `ci-checks: emulations` floors had to EQUAL a number
# pinned literally in ci.yml (`--exact-emulation-floor N`) and mirrored in
# claims.yaml. That pin had exactly one job left: make a SHRINK cost a second,
# visible edit. It cost every oracle PR an edit to the same line — measured over
# c20d37b2..2945628c (v0.90): 9 commits touched ci.yml and all 9 moved that
# line, so every pair of oracle PRs conflicted on it. And it was BLIND to the
# shrink it existed for whenever another oracle grew by the same amount:
# lowering one oracle by 10 and raising another by 10 left it at rc 0 on
# eab66646, because a sum cannot tell one oracle's loss from another's gain.
#
# The replacement compares EACH oracle against the tree the change lands on
# (`--floor-base REF`: the merge ref's first parent on a pull request, the
# pushed-over commit on a push). For every script that is `wired` with
# `ci-checks: emulations >= N` in the base, the checked tree must still declare
# it `wired` / `emulations` with a floor >= N. Nothing is pinned, so two PRs
# adding two oracles touch no shared line; and the comparison is per oracle, so
# a compensating move is a red build.
#
# A legitimate shrink is WAIVED where it happens:
#   * lowered floor / flipped status / changed mode — in the oracle's own header:
#         # ci-checks-shrink: emulations 1541 -> 905 — <reason, >= 20 chars>
#   * deleted or renamed oracle — a tombstone, one FILE per retirement (no
#     shared line), `scripts/repro/retired/<name>.retired`, carrying the same
#     line with `-> 0`.
# A waiver authorises exactly the base->current transition it names. It may stay
# as history while its `to` equals the current floor; once that floor moves it
# is STALE and red — and the PR that moves it is already editing that file, so
# the cleanup never lands on an unrelated PR. A tombstone whose script exists
# again is red, so a retirement cannot linger as a standing licence.
#
# Fails CLOSED: an unresolvable base, a base that does not parse, or a base with
# no wired emulations oracle (which would make every oracle look like an
# addition) is a red build, never a vacuous green.
# ---------------------------------------------------------------------------

SHRINK_RE = re.compile(
    r"^#\s*ci-checks-shrink:\s*(?P<body>.*)$",
    re.MULTILINE,
)
SHRINK_BODY_RE = re.compile(
    r"^emulations\s+(?P<frm>\d+)\s*->\s*(?P<to>\d+)\s*[-—:]+\s*(?P<reason>.*)$"
)
RETIRED_DIR = "scripts/repro/retired"
RETIRED_SUFFIX = ".retired"


def emulation_floor_of(text):
    """The `ci-checks: emulations` floor a script attests, or None.

    None unless the script is `wired` AND declares mode `emulations` — the only
    population the emulation floor ever counted. Status is read from the header
    alone: at a BASE ref that tree's own gate already held header and wiring
    consistent, and at HEAD `classify` checks it.
    """
    decls = list(DECL_RE.finditer(text))
    if len(decls) != 1 or decls[0].group("status").lower() != "wired":
        return None
    decl, err = parse_checks_decl(text, "-")
    if err or decl.mode != "emulations":
        return None
    return decl.minimum


def parse_shrinks(text, rel):
    """Return (list of (frm, to, reason), failures) for `ci-checks-shrink:` lines."""
    out, fails = [], []
    for m in SHRINK_RE.finditer(text):
        b = SHRINK_BODY_RE.match(m.group("body").strip())
        if not b:
            fails.append(
                f"{rel}: malformed `ci-checks-shrink:` line {m.group(0)!r} — "
                f"want `# ci-checks-shrink: emulations <from> -> <to> — <reason>`"
            )
            continue
        reason = b.group("reason").strip()
        if len(reason) < MIN_REASON_CHARS or PLACEHOLDER_RE.match(reason):
            fails.append(
                f"{rel}: `ci-checks-shrink:` needs a REAL reason "
                f"(>= {MIN_REASON_CHARS} chars, not a placeholder); got {reason!r}"
            )
            continue
        out.append((int(b.group("frm")), int(b.group("to")), reason))
    if len(out) + len(fails) > 1:
        fails.append(
            f"{rel}: {len(out) + len(fails)} `ci-checks-shrink:` lines — at most "
            f"one is allowed (it names the ONE transition it authorises)"
        )
    return out, fails


def _git(root, *args, input_bytes=None):
    import subprocess

    return subprocess.run(
        ["git", "-C", str(root), *args],
        input=input_bytes,
        capture_output=True,
        timeout=120,
    )


def base_floors(root, ref):
    """Return (sha, {script basename: floor}, failures) for the tree at `ref`."""
    r = _git(root, "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}")
    sha = r.stdout.decode().strip()
    if r.returncode != 0 or not sha:
        return None, {}, [
            f"floor-base: cannot resolve {ref!r} to a commit — the per-oracle "
            f"comparison has NO reference, and a gate with no reference passes "
            f"everything. Fetch the base (Claim Check uses fetch-depth: 0) or "
            f"pass a resolvable --floor-base."
        ]
    ls = _git(root, "ls-tree", "--name-only", sha, "scripts/repro/")
    if ls.returncode != 0:
        return sha, {}, [f"floor-base: `git ls-tree` failed at {sha[:12]}: "
                         f"{ls.stderr.decode().strip()}"]
    paths = [
        p for p in ls.stdout.decode().splitlines()
        if p.count("/") == 2 and (p.endswith(".py") or p.endswith(".sh"))
    ]
    floors = {}
    if paths:
        req = "".join(f"{sha}:{p}\n" for p in paths).encode()
        cat = _git(root, "cat-file", "--batch", input_bytes=req)
        if cat.returncode != 0:
            return sha, {}, [f"floor-base: `git cat-file` failed at {sha[:12]}"]
        buf, pos = cat.stdout, 0
        for p in paths:
            nl = buf.index(b"\n", pos)
            header = buf[pos:nl].decode().split()
            if len(header) != 3 or header[1] != "blob":
                return sha, {}, [f"floor-base: cannot read {p} at {sha[:12]}"]
            size = int(header[2])
            body = buf[nl + 1:nl + 1 + size].decode(errors="ignore")
            pos = nl + 1 + size + 1
            f = emulation_floor_of(body)
            if f is not None:
                floors[os.path.basename(p)] = f
    if not floors:
        return sha, {}, [
            f"floor-base: VACUOUS — the base {sha[:12]} has NO wired "
            f"`ci-checks: emulations` oracle, so every oracle here would read as "
            f"an addition and nothing could shrink. Wrong ref, or a broken read."
        ]
    return sha, floors, []


def compare_floors(root, base, head_texts):
    """Per-oracle comparison of `base` {name: floor} against the checked tree.

    `head_texts` maps script basename -> text for scripts/repro/*.{py,sh} in the
    checked tree. Returns (stats, failures).
    """
    fails = []
    head_floors = {}
    waivers = {}
    for name, text in head_texts.items():
        f = emulation_floor_of(text)
        if f is not None:
            head_floors[name] = f
        w, wf = parse_shrinks(text, f"scripts/repro/{name}")
        fails += wf
        if w:
            waivers[name] = w
            cur = f if f is not None else 0
            for frm, to, _ in w:
                if to != cur:
                    fails.append(
                        f"scripts/repro/{name}: STALE `ci-checks-shrink: "
                        f"emulations {frm} -> {to}` — the script now attests "
                        f"{cur}. A shrink waiver names one transition; once the "
                        f"floor moves again it authorises nothing. Delete it in "
                        f"this PR (or replace it, if this PR shrinks again)."
                    )

    tomb_dir = pathlib.Path(root) / RETIRED_DIR
    tombs = {}
    for t in sorted(tomb_dir.glob(f"*{RETIRED_SUFFIX}")) if tomb_dir.is_dir() else []:
        name = t.name[: -len(RETIRED_SUFFIX)]
        rel = f"{RETIRED_DIR}/{t.name}"
        w, wf = parse_shrinks(t.read_text(errors="ignore"), rel)
        fails += wf
        if not w and not wf:
            fails.append(f"{rel}: a tombstone must carry one "
                         f"`# ci-checks-shrink: emulations <from> -> 0 — <reason>`")
        for frm, to, _ in w:
            if to != 0:
                fails.append(f"{rel}: a tombstone retires to 0, not {to}")
        if name in head_texts:
            fails.append(
                f"{rel}: tombstone for scripts/repro/{name}, which EXISTS — a "
                f"re-added oracle must delete its tombstone, or the old "
                f"retirement stays a standing licence to delete it again."
            )
        tombs[name] = w

    stats = {"compared": len(base), "unchanged": 0, "raised": 0,
             "waived": 0, "added": 0}
    for name, b in sorted(base.items()):
        h = head_floors.get(name)
        if h is not None and h >= b:
            stats["unchanged" if h == b else "raised"] += 1
            continue
        now = h if h is not None else 0
        if name in head_texts:
            have = waivers.get(name, [])
            where = f"scripts/repro/{name}"
            if h is None:
                what = ("is no longer a wired `ci-checks: emulations` oracle "
                        "(status flipped, or mode changed)")
            else:
                what = f"declares `emulations >= {h}`"
            hint = (f"add `# ci-checks-shrink: emulations {b} -> {now} — "
                    f"<reason>` to its header")
        else:
            have = tombs.get(name, [])
            where = f"scripts/repro/{name}"
            what = "is GONE (deleted or renamed)"
            hint = (f"add {RETIRED_DIR}/{name}{RETIRED_SUFFIX} carrying "
                    f"`# ci-checks-shrink: emulations {b} -> 0 — <reason>`")
        if any(frm == b and to == now for frm, to, _ in have):
            stats["waived"] += 1
            continue
        fails.append(
            f"{where}: emulation floor SHRANK against the base — it was a wired "
            f"`emulations >= {b}` oracle there and {what}. That is the failure "
            f"#910 exists to catch: an oracle that lost execution. If the loss is "
            f"genuine and justified, {hint}; never lower a floor to green a build."
        )
    stats["added"] = sum(1 for n in head_floors if n not in base)
    return stats, fails


def summarize(records):
    out = {"total": len(records), "wired": 0, "manual": 0, "unwired": 0, "undeclared": 0}
    by_cat = {}
    for r in records:
        s = r["status"]
        out[s] = out.get(s, 0) + 1
        if s == "manual" and r.get("category"):
            by_cat[r["category"]] = by_cat.get(r["category"], 0) + 1
    out["manual_by_category"] = dict(sorted(by_cat.items()))
    # The INERT-GATE count, carried in the summary on purpose: a consumer must
    # be able to reach the verdict from the summary ALONE, without trusting an
    # exit status. (Found by mutation: with only `pipefail` and no `-e`, a shell
    # wrapper whose last command was the summary check greened this very case.)
    out["wired_unreferenced"] = sum(
        1 for r in records if r["status"] == "wired" and not r["workflows"]
    )

    # ------------------------------------------------------------------
    # #910 — the CHECK-FLOOR ledger, reported PER MODE and never summed
    # across modes. Emulator entries, compilations and printed counts are
    # three different units; adding them would produce one impressive number
    # that means nothing, which is the defect this lane exists to fix (the
    # coverage percentage that silently spanned two populations). The
    # emulations floor is the one that ratchets.
    # ------------------------------------------------------------------
    modes = {}
    for r in records:
        if r["status"] != "wired":
            continue
        m = r.get("checks_mode")
        if not m:
            continue
        e = modes.setdefault(m, {"scripts": 0, "floor": 0})
        e["scripts"] += 1
        e["floor"] += r.get("checks_floor", 0)
    out["checks_by_mode"] = dict(sorted(modes.items()))
    out["checks_undeclared"] = sum(
        1 for r in records if r["status"] == "wired" and not r.get("checks_mode")
    )
    out["emulation_floor"] = modes.get("emulations", {}).get("floor", 0)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--json", metavar="PATH", help="write the summary as JSON")
    ap.add_argument("--list", action="store_true", help="print every script + status")
    ap.add_argument(
        "--min-emulation-floor",
        type=int,
        metavar="N",
        help="fail if the summed `ci-checks: emulations` floors drop below N "
        "(the #910 ratchet; direction is UP)",
    )
    ap.add_argument(
        "--floor-base",
        metavar="REF",
        help="RQ-91-EMUFLOOR: compare EACH wired oracle's `ci-checks: "
        "emulations` floor against the tree at REF (the commit this change "
        "lands on); a lowered floor, a flipped status, a changed mode or a "
        "deleted oracle is red unless waived where it happens. Replaces the "
        "summed `--exact-emulation-floor` pin every oracle PR conflicted on.",
    )
    args = ap.parse_args()

    root = repo_root()
    scripts, workflows = collect(root)

    # ------------------------------------------------------------------
    # ANTI-VACUITY. This gate must not become the thing it polices: a check
    # that measures nothing and exits 0. If the globs come up empty (moved
    # directory, renamed workflows, run from the wrong root) that is a HARD
    # failure, never a silent pass.
    # ------------------------------------------------------------------
    if not scripts:
        sys.exit("oracle_wiring_check: VACUOUS — scripts/repro/*.py matched NO files")
    if not workflows:
        sys.exit("oracle_wiring_check: VACUOUS — .github/workflows/*.yml matched NO files")

    records, fails = classify(root, scripts, workflows)
    summary = summarize(records)

    if summary["wired"] == 0:
        fails.append(
            "VACUOUS — zero scripts classify as `wired`; the reference "
            "derivation is broken (did the workflow layout move?)"
        )

    # #910: the check-floor ledger, and its own anti-vacuity. A run in which
    # NOTHING declares an emulation floor has not measured the population it
    # claims to; that is a broken derivation, not a clean sheet.
    if summary["emulation_floor"] == 0:
        fails.append(
            "VACUOUS — no `wired` oracle declares `ci-checks: emulations`; the "
            "execution population is unmeasured."
        )
    # RQ-63-FLOOREQ (#910, v0.63) made the summed floor an EQUALITY with a
    # number pinned in ci.yml, because a lower bound let declared > enforced
    # slack reopen silently. RQ-91-EMUFLOOR (v0.91) replaces that pin with a
    # per-oracle comparison against the base tree: there is still no slack to
    # drift into (every oracle's floor is held individually), no shared number
    # for oracle PRs to conflict on, and a compensating move — one oracle
    # down, another up by the same amount, which a sum cannot see — is red.
    if args.floor_base is not None:
        sha, base, bfails = base_floors(root, args.floor_base)
        fails += bfails
        if not bfails:
            head_texts = {
                os.path.basename(s): pathlib.Path(s).read_text(errors="ignore")
                for s in scripts
            }
            stats, cfails = compare_floors(root, base, head_texts)
            fails += cfails
            summary["floor_base"] = sha
            summary["floor_base_compared"] = stats["compared"]
            summary["floor_base_raised"] = stats["raised"]
            summary["floor_base_waived"] = stats["waived"]
            summary["floor_base_added"] = stats["added"]
        else:
            summary["floor_base_compared"] = 0
    if args.min_emulation_floor is not None:
        if summary["emulation_floor"] < args.min_emulation_floor:
            fails.append(
                f"check-floor RATCHET BROKEN: summed `ci-checks: emulations` "
                f"floors {summary['emulation_floor']} < recorded minimum "
                f"{args.min_emulation_floor}. An oracle lost execution, or a "
                f"floor was lowered. Lower the ledger only when the evidence "
                f"genuinely weakened — never to green a build."
            )

    if args.list:
        for r in sorted(records, key=lambda r: (r["status"], r["script"])):
            tag = r["status"] + (f"({r['category']})" if r.get("category") else "")
            where = ",".join(r["workflows"]) or "-"
            print(f"  {tag:<22} {os.path.basename(r['script']):<52} {where}")
        print()

    print(
        f"oracle wiring: {summary['total']} repro scripts — "
        f"{summary['wired']} wired, {summary['manual']} manual, "
        f"{summary['unwired']} unwired(debt), {summary['undeclared']} UNDECLARED"
    )
    if summary["manual_by_category"]:
        print(
            "  manual by category: "
            + ", ".join(f"{k}={v}" for k, v in summary["manual_by_category"].items())
        )
    # Per mode, never summed across modes — three different units.
    for mode, e in summary["checks_by_mode"].items():
        print(
            f"  ci-checks {mode:<11} {e['scripts']:>4} scripts, "
            f"floor total {e['floor']}"
        )
    if summary["checks_undeclared"]:
        print(f"  ci-checks UNDECLARED: {summary['checks_undeclared']}")
    if summary.get("floor_base"):
        print(
            f"  floor-base {summary['floor_base'][:12]}: compared "
            f"{summary['floor_base_compared']} base emulations oracles — "
            f"{summary['floor_base_raised']} raised, "
            f"{summary['floor_base_waived']} waived shrink(s), "
            f"{summary['floor_base_added']} new"
        )

    summary["failures"] = len(fails)

    if args.json:
        pathlib.Path(args.json).write_text(
            json.dumps(
                {"summary": summary, "scripts": records}, indent=2, sort_keys=True
            )
            + "\n"
        )

    # A GitHub step summary keeps the manual/unwired backlog visible on every
    # run instead of only in a log nobody opens.
    step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if step_summary:
        with open(step_summary, "a") as fh:
            fh.write("### Oracle wiring (#890)\n\n")
            fh.write(
                f"| total | wired | manual | unwired (debt) | undeclared |\n"
                f"|---|---|---|---|---|\n"
                f"| {summary['total']} | {summary['wired']} | {summary['manual']} "
                f"| {summary['unwired']} | {summary['undeclared']} |\n\n"
            )
            debt = [r for r in records if r["status"] == "unwired"]
            if debt:
                fh.write("**Unwired debt** (wire these; the count must ratchet down):\n\n")
                for r in sorted(debt, key=lambda r: r["script"]):
                    fh.write(f"- `{os.path.basename(r['script'])}` — {r['reason']}\n")
                fh.write("\n")

            fh.write("### Oracle check floors (#910)\n\n")
            fh.write(
                "What each wired oracle ASSERTS beyond exit 0, enforced per run "
                "by `scripts/oracle_run.py`. Reported per mode and **not summed "
                "across modes** — emulator entries, compilations and printed "
                "counts are three different units.\n\n"
            )
            fh.write("| mode | oracles | floor total |\n|---|---|---|\n")
            for mode, e in summary["checks_by_mode"].items():
                fh.write(f"| `{mode}` | {e['scripts']} | {e['floor']} |\n")
            fh.write(
                "\nThis is a separate population from the "
                "`Rust-test Line Coverage` percentage, which cannot see any of "
                "it (the oracles run the compiler as an uninstrumented "
                "subprocess, from other jobs). Do not add them together.\n\n"
            )

    if fails:
        print()
        for f in fails:
            print(f"FAIL {f}")
        print(f"\n{len(fails)} oracle-wiring failure(s).")
        return 1
    print("all repro scripts declare a CI status, and every `wired` one is wired.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
