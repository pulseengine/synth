# ci.yml notes: job `home-alias-class-1189-oracle`

Moved verbatim from `.github/workflows/ci.yml`, where each note was a
comment block; the workflow keeps a `# Rationale:` pointer in its place.

<a id="note-1"></a>
## Note 1

```text
RQ-65-ALIASCLASS: the EXECUTION half — every consumer family (i32/i64
binary, compare, unary, conversions, loads/stores with a home as
address and as value, select, function-level br_if, br_table, block
params, block fall-through, a param-bounded loop, set/tee of another
local, the #989 WAR, bulk memory) fed register-homed params and
re-reading them, on ARM relocatable, ARM self-contained (the OPTIMIZED
selector aliases too), RV32 (promoted locals alias) and AArch64 (leaf
params alias). Its first run on main found THREE silent wrong answers:
#1221 (aarch64 rotl negates the count IN PLACE in a param's home),
#1222 (the direct selector's local.set/tee of an i64 param writes only
the lo half), #1223 (the optimized path folded (x-x)+x to 0 — an IR
defect; CLOSED BY A FIX in RQ-74-PINDEBT2, v0.74). The committed
fixture holds main's (af819788) own objects for the five affected
(module, leg) pairs and the 10 recorded wrong values must reproduce
every run; the live half must match wasmtime on ALL four legs, with no
exception — the #1223 vector was the last pinned-open one and it now
matches, which is why the known-open grep below reads 0 (of 0).
Declines per leg are pinned EXACTLY (reach moved = red).
```

<a id="note-2"></a>
## Note 2

```text
`ci-checks: emulations >= 1629` counts fixture + live unicorn
entries; it cannot see the wrong/match partition, the known-open
pin or a dropped leg, so the script floors each and the greps pin
the printed counts (the #1112 pattern).
```
