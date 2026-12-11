# North Star — the detail behind `CLAUDE.md`

`CLAUDE.md` holds the binding rules in one paragraph each and is capped in
size by `claims.yaml` (`SYNTH-CLAUDE-MD-SIZE-CEILING`). Everything that
explains, measures or records how a rule was earned lives here.

| Page | What it holds |
|------|---------------|
| [history.md](history.md) | The v0.60 extension (two invariants), the v0.58 correction (subtraction), the strategic note, the shipped default-on levers |
| [ratchets.md](ratchets.md) | The `kind: ratchet` pins, the waiver rule, pin debt and its measured escapes |
| [rules-in-full.md](rules-in-full.md) | The compliance envelope, trap preservation and the meaning of an issue number in a diagnostic, in full |
| [track-a-core.md](track-a-core.md) | Track A: the allocator and the verified selector DSL |
| [track-b-semantics.md](track-b-semantics.md) | Track B: the Sail-generated ISA model, the WasmCert source semantics |
| [track-c-validation.md](track-c-validation.md) | Track C: differential oracles, the static-data validator, gate `VCR-VER-001` |
| [track-d-schedulability.md](track-d-schedulability.md) | Track D: the sound WCET bound, phase by phase |
| [proof-notes.md](proof-notes.md) | The common Rocq proof pattern and the detail behind the headline proof count |

Live numbers are not kept on these pages:
`python3 scripts/claim_check.py claims.yaml --metric` prints every ratchet's
value, baseline, waivers and held length, and
`docs/status/ACCEPTANCE_LADDER.md` holds the acceptance figures.

## Crate map detail

The two host-native backend rows as `CLAUDE.md` carried them before it was
slimmed. What each backend lowers today is derived in
`docs/status/FEATURE_MATRIX.md`; these rows are a dated description.

| Crate | Purpose |
|-------|---------|
| `synth-backend-aarch64` | AArch64 (A64) host-native backend — i32/i64 core, complete scalar f32/f64, globals, `call_indirect`, bounds-checked linear memory, `memory.copy`/`memory.fill` (whole range checked before the first byte), memory 0's active data segments (shipped inside a `__synth_init_memory(base)` entry the embedder calls once, base in x0; a segment past the initial size is refused); `-b aarch64` |
| `synth-backend-x86_64` | x86-64 (SysV AMD64) host-native backend, lanes X1-X5 — i32/i64 integer code in leaf functions (const, locals, ALU, shifts, compares, extensions, `select`, `div`/`rem` with `ud2` trap guards, `clz`/`ctz`/`popcnt`) and structured control flow (`block`/`loop`/`if`/`br`/`br_if`/`br_table` ≤16 targets/`unreachable`/`return`) into an ELF64 `ET_REL`; block params, multi-value, float block results, `br_table` > 16, calls, globals, memory and floats are refused by name; `-b x86_64` (VCR-X86-001, #1741) |
