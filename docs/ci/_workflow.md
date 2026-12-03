# ci.yml notes: the workflow header

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
#910: where scripts/oracle_run.py appends one JSON record per oracle it
drives. Workflow-level so no oracle job can forget it; jobs that run no
oracle simply never create the file.
```
