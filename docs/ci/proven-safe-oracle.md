# ci.yml notes: job `proven-safe-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
VCR-MEM-004 (#901): `--proven-safe` consumes scry's safe-accesses.json
(schema scry/safe-accesses/v1, scry#114) and elides the
`--safety-bounds software` inline guard at the access sites scry PROVED
in-bounds. This job gates the three safety properties, not the speedup:
  (1) FAIL CLOSED on module_sha256 / memory_min_bytes / malformed input;
  (2) ABSENCE MEANS "NOT PROVEN" — a partial verdict list leaves exactly
      the unproven guards standing, and their out-of-bounds accesses
      still TRAP under execution;
  (3) a genuine elision that is result-identical to wasmtime.
The differential's fail-closed leg is a permanent regression gate: it
applies one module's verdicts to a MUTATED module whose keys all still
validate, so deleting the hash comparison turns it RED with a real
UC_ERR_READ_UNMAPPED (verified by mutation when #901 landed).
Isolated job: emulation deps pip-installed here ONLY.
RQ-73-CIPOOL (#1062 increment 4): moved off ubuntu-latest. This job
needs python + pip only, and its `pip install` now carries the PEP
668 fallback, so it runs where `no_new_privs` forbids apt but pip
is fine. NOT a required context — retargeting one of those leaves a
NAME that never runs and deadlocks every merge, with no red to
revert.
```
