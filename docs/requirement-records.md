# Requirement statements and requirement records

A synth requirement (`system-req` or `sw-req`) states one need in one sentence, and one test, gate, proof or measurement decides it. The design plan, research, status and measurement narrative behind it lives in a separate **requirement record**.

## Layout

- The requirement keeps its id, type, status, fields (`done-when`, `verified-by`, `issue` and the rest) and links. Its `description` is the statement.
- The record is `<id>-REC` in `artifacts/requirement-records-<source>.yaml`, where `<source>` names the file or release directory the requirement lives in.
  - Its type is `system-arch-component` for a `system-req` and `sw-arch-component` for a `sw-req`.
  - It is linked to the requirement with `allocated-from`.
  - Its `description` is the requirement's former description, verbatim.
  - It carries the tag `requirement-record`.

The release gates (`status_evidence_check.py`, `issue_closure_check.py`, `loop_conformance_check.py` and the others) read the requirement's fields, which did not move.

## Writing a statement

- One sentence, at most 400 characters, with exactly one "shall" and no other modal verb ("should", "must", "will").
- A named subject: synth, `synth compile`, a backend, a named CI job or script, the release workflow, `claims.yaml`. No "it shall be ensured".
- One need. A second obligation is a second requirement.
- Decidable: name the deciding test, oracle, CI job, proof or `claims.yaml` pin when one exists. No comparative without a number ("near zero", "toward", "reduce").
- No weak words: support, enable, appropriate, sufficient, ready, in time, consistent, promptly.
- For status `implemented` or `verified`, the statement is already true. Parts that are still open, partial or deferred stay in the record and out of the statement.
- Say what must hold, not which tool or design produces it, unless the mechanism is the requirement.

These rules follow the statement lint proposed in rivet#1393 (one modal, a length cap, a weak-word list), with a tighter length cap.

## Known limits

- A requirement whose only deliverable is a record (a re-checked upstream issue, a maintainer decision or a blocked-at-source report) has a statement that is checked by reading, not by a test. The recurring `*-ARCHMODEL*` filings are the largest group.
- Measurement narrative sits in the record, not in a verification type: aspice's `verification-execution` has no link to a requirement. Typed evidence stays in the `sys-verification` and `sw-verification` artifacts and their `verifies` links.
