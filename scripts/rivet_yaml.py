# rivet: verifies RQ-92-RIVETYAML
"""Read YAML through `rivet yaml to-json` — the gates' only YAML reader.

The gates used PyYAML. PyYAML keeps the LAST value of a duplicate key
silently, so three gates carried their own duplicate-refusing loaders, and
every job that ran a gate needed a pip install first. `rivet yaml to-json`
(REQ-408) prints a document as rivet's own parser reads it and refuses
duplicate keys itself. The rivet is the varve.toml layer's (0.43.3; 0.40.0
has no `yaml` subcommand).

    load_path(path)            -> the document at `path`
    load_text(text, name=...)  -> the document in `text` (piped on stdin)

Both raise `RivetYamlError` when rivet REFUSES the document (a parse error, a
duplicate key, a tag, a multi-document stream); its `str()` is rivet's own
`file:line:col: message`. A document rivet accepts never raises.

A missing or too-old rivet is NOT a document error, and must never read as an
empty or malformed document: it raises `RivetNotFound`, a `SystemExit`, so a
gate's `except Exception` cannot swallow it and the run exits non-zero with
the message (a usage error, exit 2, is how a rivet without `yaml` answers).
The binary is `$RIVET` when set and non-empty, else `rivet` on PATH.

YAML 1.2 typing, unlike PyYAML's 1.1: `on:` is the string key "on" (PyYAML:
True), `yes`/`no` and dates stay strings, and integer/bool mapping keys come
back as their text.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess


class RivetYamlError(ValueError):
    """rivet refused the document; the message is rivet's stderr."""


class RivetNotFound(SystemExit):
    """No usable `rivet yaml to-json` — fatal, never a document verdict."""


def _binary() -> str:
    env = os.environ.get("RIVET")
    found = env or shutil.which("rivet")
    if not found or not (os.path.isfile(found) and os.access(found, os.X_OK)):
        raise RivetNotFound(
            "rivet_yaml: no rivet binary ("
            + (f"$RIVET={env!r} is not an executable file" if env else "$RIVET unset and no `rivet` on PATH")
            + ") — the gates read YAML through `rivet yaml to-json` (the varve.toml layer's rivet); "
            "install the pinned varve layer (varve.toml) or set RIVET")
    return found


def _run(arg: str, stdin: bytes | None, name: str):
    exe = _binary()
    p = subprocess.run([exe, "yaml", "to-json", "--compact", arg],
                       input=stdin, capture_output=True)
    err = p.stderr.decode("utf-8", "replace").strip()
    if p.returncode == 1:
        # rivet's documented refusal: exit 1, `file:line:col: msg`, no stdout.
        if stdin is not None:
            err = err.replace("<stdin>", name)
        raise RivetYamlError(err or f"{name}: rivet refused the document (no message)")
    if p.returncode != 0:
        # Not a document verdict: a usage error (exit 2) is a rivet without the
        # `yaml` subcommand (0.40.0 answers that way).
        raise RivetNotFound(
            f"rivet_yaml: `{exe} yaml to-json` exited {p.returncode} — not a "
            f"YAML verdict (a rivet without `yaml to-json`?): {err}")
    out = p.stdout.decode("utf-8")
    if not out.strip():
        raise RivetNotFound(f"rivet_yaml: `{exe} yaml to-json` exited 0 with no output for {name}")
    return json.loads(out)


def load_path(path) -> object:
    """The YAML document at `path`, as rivet reads it."""
    return _run(os.fspath(path), None, os.fspath(path))


def load_text(text: str, name: str = "<stdin>") -> object:
    """The YAML document in `text`; `name` replaces `<stdin>` in rivet's errors."""
    return _run("-", text.encode("utf-8"), name)
