# Track A — core

Moved from `CLAUDE.md`. Part of the phased **VCR-\*** rivet program (epic #242,
`artifacts/verified-codegen-roadmap.yaml`); the other tracks are indexed in
[history.md](history.md). Figures are dated measurements at the release named beside them.

- **Track A (core):** `VCR-RA-001` allocator with Belady spilling — **verified,
  default-on since v0.24.0** (`SYNTH_SPILL_REALLOC`; `SYNTH_SPILL_ON_EXHAUST`
  built flag-off, silicon-gated #580). Next: `VCR-SEL-001` Rocq-discharged
  verified selector DSL (increments 1–6 shipped **default-on**, 80 rules / 80 Qed;
  the Rocq-proved rules are the ONLY lowering path for their 60 covered ops —
  RQ-58-RETIRE (v0.58) deleted the superseded hand-written arms byte-identically,
  and with them the `SYNTH_SEL_DSL`/`SYNTH_NO_SEL_DSL` lever and the mirror-pin
  gates, both vacuous once the second implementation was gone) and
  `VCR-PERF-002` proof-carrying specialization (#494,
  0.45× floor; phase 1 facts ingestion landed, PR #624).
