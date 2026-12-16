#!/usr/bin/env python3
# ci-status: wired
# ci-checks: emulations >= 6000
# rivet: verifies RQ-92-WCETFILL
"""#1846 fill-loop bound soundness cross-check: execute the functions of gale's
WCET fixture that the register-counter (`memory.fill`) proof and the relaxed
branch discipline newly BOUND, under unicorn (Thumb-2), over many entry states,
and confirm every measurement stays under what synth emitted.

What synth claims (crates/synth-backend/src/wcet_loops.rs, `RegProof`): a
`memory.fill` of a CONSTANT length `len` lowers to

    end = base + (x + len);  ptr = base + x
  head:  cmp ptr, end;  bhs done;  strb v, [ptr];  add ptr, ptr, #1;  b head

and runs AT MOST `len` times from ANY entry state: `end - ptr == len` mod 2^32
whatever `base` and `x` hold, and if `ptr + len` wraps past 2^32 the unsigned
exit fires at once (0 iterations). No caller premise, no hint.

What this script measures, per function and per entry state:

  1. PER LOOP: the number of iterations really executed (head executions minus
     one) is <= the emitted `trip_count` (40 / 64). This checks the derived
     trip directly, independent of the cycle table.
  2. PER FUNCTION: the emitted `cycles` bound is >= the machine instructions
     executed (every instruction costs >= 1 cycle), for the five functions the
     proof bounds and the three callers that are bounded by composition.
     `func_25` holds two proven fill loops but stays `callee-unbounded` (it
     calls the scheduler loop `func_26`), so only (1) applies to it; the call
     is returned from at once.

Entry states are deterministic (an xorshift stream, no `random`): argument
registers, the linear-memory base register R11, and the contents of the
module's static data. They are built to reach both ends of the claim:

  - FULL fills: some state must run each loop its whole 40 / 64 iterations
    (otherwise "<= trip" would be vacuous);
  - WRAPPING fills: R11 is chosen so `ptr + len` crosses 2^32. The loop must
    then run 0 times, and at least one such state must be observed per loop.

The red half (decline honesty, re-checked on every run):
  - hints 40 / 64 on the fill loops are accepted, 39 / 63 are REJECTED
    `hint-below-derived-trip`, and the emitted trip stays synth's derived one;
  - the other 24 loops of the fixture still decline `loop`, each offered hint
    `hint-unverifiable-induction`, and none of their functions is bounded;
  - a fill whose LENGTH is a runtime value stays declined (no const distance);
  - a counter initialised on ONE arm of an `if` stays declined (the path merge
    must not keep one side's value), while its two controls are bounded.

`.text` is not allowed to move: the object compiled with hints is compared
byte for byte with the object compiled without.

Usage:
    SYNTH=/path/to/synth python3 scripts/repro/wcet_phase8_1846_fill_soundness.py
Requires: pip install unicorn pyelftools
"""
import hashlib
import json
import os
import struct
import subprocess
import sys

from unicorn import (
    Uc, UcError, UC_ARCH_ARM, UC_MODE_THUMB, UC_HOOK_CODE, UC_HOOK_MEM_WRITE,
)
from unicorn.arm_const import (
    UC_ARM_REG_R0, UC_ARM_REG_SP, UC_ARM_REG_LR, UC_ARM_REG_PC,
    UC_ARM_REG_R9, UC_ARM_REG_R10, UC_ARM_REG_R11,
)
from elftools.elf.elffile import ELFFile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from wcet_phase2_778_unicorn_soundness import (  # noqa: E402
    load_elf, run_func, sidecar_entry, LINMEM_BASE,
)

SYNTH = os.environ.get("SYNTH", "synth")
TMP = os.environ.get("WCET_REPRO_DIR", "/tmp/wcet_phase8_1846")
FIXTURE = os.path.join(HERE, "wcet_fill_1846", "gustos.loom.wasm")
FIXTURE_SHA256 = "62acd3a96e35c9831329b0b8689818047022e8cdc20d16294bac9475bb55c031"
GALE_FLAGS = ["--target", "cortex-m3", "--all-exports", "--relocatable",
              "--native-pointer-abi", "--emit-wcet"]

# Functions bounded by the fill proof itself: two fills each, 40 then 64 bytes.
# Since #1828 a fill is a WORD loop plus a byte TAIL loop (both bottom-test,
# down-counting `subs len, len, #step`), so each function holds FOUR loops; the
# derived trips are 40/4 = 10 and 64/4 = 16, and both tails are 0 (unreached:
# 40 and 64 are multiples of 4).
FILL_TRIPS = [10, 0, 16, 0]
FILL_BOUNDED = ["gust:sched/tasks@0.1.0#state", "func_22", "func_27", "func_28",
                "exec_state"]
# Proven loops, but the function stays declined (calls func_26).
FILL_LOOPS_ONLY = "func_25"
# Bounded by composition once the fill functions are.
CASCADED = ["gust:sched/tasks@0.1.0#set-deadline",
            "gust:sched/tasks@0.1.0#slept-status", "gust:sched/tasks@0.1.0#wake"]
BOUNDED_BEFORE = ["gust:os/time@0.1.0#deadline", "gust:os/time@0.1.0#elapsed",
                  "gust:os/time@0.1.0#resolution"]
# The other 24 loops: function -> number of loops (#1846 sizing classes B..G,
# plus the class-A fills that sit beside a class C/D loop). #1828: each fill
# and the class-B copy is now a word loop plus a tail loop (16 -> 24).
OTHER_LOOPS = {
    "gust:os/log@0.1.0#line": 1,
    "cabi_realloc_wit_bindgen_0_52_0": 4,
    "exec_admit": 5,
    "exec_poll_round": 5,
    "func_24": 5,
    "func_26": 3,
    "func_32": 1,
}

TEXT_ADDR = 0x08000000
DATA_ADDR = 0x20001000
BSS_ADDR = 0x20004000
RAM_ADDR, RAM_SIZE = 0x20000000, 0x40000
STACK_TOP = 0x2003FF00
RETURN_MAGIC = 0x0800FFFE  # even, inside the mapped .text pages, past the code
LOW_ADDR, LOW_SIZE = 0x0, 0x10000          # where a wrapped pointer lands
HIGH_ADDR, HIGH_SIZE = 0xFFFF0000, 0x10000  # the top of the address space
MASK = 0xFFFFFFFF


class Xorshift:
    """A fixed pseudo-random stream — the states must not depend on the
    Python version's `random` implementation."""

    def __init__(self, seed):
        self.s = seed & MASK or 1

    def next(self):
        s = self.s
        s ^= (s << 13) & MASK
        s ^= s >> 17
        s ^= (s << 5) & MASK
        self.s = s
        return s

    def pick(self, seq):
        return seq[self.next() % len(seq)]


def compile_gustos(tag, hints=None):
    obj = os.path.join(TMP, tag + ".o")
    cmd = [SYNTH, "compile", FIXTURE] + GALE_FLAGS + ["-o", obj]
    if hints is not None:
        hp = os.path.join(TMP, tag + ".hints.json")
        json.dump({"schema": "synth-wcet-hints-v1", "functions": hints}, open(hp, "w"))
        cmd += ["--wcet-hints", hp]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    assert r.returncode == 0, r.stderr
    return json.load(open(obj + ".wcet.json")), obj


def link(obj_path):
    """Lay the relocatable object out at fixed addresses and apply its
    relocations (R_ARM_ABS32 literals, R_ARM_THM_CALL calls). Undefined
    functions (the wasm imports) resolve to a `bx lr` stub."""
    with open(obj_path, "rb") as fh:
        elf = ELFFile(fh)
        secs = list(elf.iter_sections())
        text = bytearray(elf.get_section_by_name(".text").data())
        data = bytes(elf.get_section_by_name(".data").data())
        bss_size = elf.get_section_by_name(".bss")["sh_size"]
        base_of = {}
        for i, s in enumerate(secs):
            if s.name == ".text":
                base_of[i] = TEXT_ADDR
            elif s.name == ".data":
                base_of[i] = DATA_ADDR
            elif s.name == ".bss":
                base_of[i] = BSS_ADDR
        assert DATA_ADDR + len(data) <= BSS_ADDR and BSS_ADDR + bss_size < STACK_TOP - 0x8000
        stub = TEXT_ADDR + ((len(text) + 3) & ~3)
        text += b"\x00" * (stub - TEXT_ADDR - len(text)) + b"\x70\x47\x00\xbf"  # bx lr; nop
        symtab = elf.get_section_by_name(".symtab")
        funcs = {}

        def sym_addr(sym):
            shndx = sym["st_shndx"]
            if shndx == "SHN_UNDEF":
                return stub | 1
            return base_of[shndx] + sym["st_value"]

        for sym in symtab.iter_symbols():
            if sym["st_info"]["type"] == "STT_FUNC" and sym["st_shndx"] != "SHN_UNDEF":
                funcs[sym.name] = (sym_addr(sym) & ~1, sym["st_size"])
        counts = {}
        for rs in secs:
            if rs["sh_type"] != "SHT_REL" or secs[rs["sh_info"]].name != ".text":
                continue
            for rel in rs.iter_relocations():
                off = rel["r_offset"]
                s = sym_addr(symtab.get_symbol(rel["r_info_sym"]))
                rtype = rel["r_info_type"]
                counts[rtype] = counts.get(rtype, 0) + 1
                if rtype == 2:  # R_ARM_ABS32: S + A, addend in place
                    (a,) = struct.unpack_from("<I", text, off)
                    struct.pack_into("<I", text, off, (s + a) & MASK)
                elif rtype == 10:  # R_ARM_THM_CALL: BL, +/-16 MiB
                    hi, lo = struct.unpack_from("<HH", text, off)
                    sbit = (hi >> 10) & 1
                    j1, j2 = (lo >> 13) & 1, (lo >> 11) & 1
                    i1, i2 = 1 - (j1 ^ sbit), 1 - (j2 ^ sbit)
                    a = (sbit << 24) | (i1 << 23) | (i2 << 22) | ((hi & 0x3FF) << 12) | ((lo & 0x7FF) << 1)
                    if a & (1 << 24):
                        a -= 1 << 25
                    disp = (s & ~1) + a - (TEXT_ADDR + off)
                    assert -(1 << 24) <= disp < (1 << 24) and disp % 2 == 0
                    sbit = 1 if disp < 0 else 0
                    i1, i2 = (disp >> 23) & 1, (disp >> 22) & 1
                    j1, j2 = (1 - i1) ^ sbit, (1 - i2) ^ sbit
                    hi = 0xF000 | (sbit << 10) | ((disp >> 12) & 0x3FF)
                    lo = 0xD000 | (j1 << 13) | (j2 << 11) | ((disp >> 1) & 0x7FF)
                    struct.pack_into("<HH", text, off, hi, lo)
                else:
                    raise AssertionError(f"unhandled relocation type {rtype}")
        assert counts.get(2, 0) > 0 and counts.get(10, 0) > 0, counts
        assert TEXT_ADDR + len(text) < RETURN_MAGIC
        return bytes(text), data, bss_size, funcs


class Image:
    def __init__(self, obj_path):
        self.text, self.data, self.bss_size, self.funcs = link(obj_path)

    def run(self, name, args, r11, data, bss, watch, skip=(), first_writes=None):
        """Execute `name`. Returns (instructions executed, {addr: hits}) or
        None when the state faults (an address outside the mapped ranges).
        `first_writes`, when given, receives {loop head: address of the first
        byte the loop at that head stores}."""
        mu = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        mu.mem_map(TEXT_ADDR, 0x10000)
        mu.mem_write(TEXT_ADDR, self.text)
        mu.mem_map(RAM_ADDR, RAM_SIZE)
        mu.mem_map(LOW_ADDR, LOW_SIZE)
        mu.mem_map(HIGH_ADDR, HIGH_SIZE)
        mu.mem_write(DATA_ADDR, data)
        mu.mem_write(BSS_ADDR, bss)
        mu.reg_write(UC_ARM_REG_SP, STACK_TOP)
        mu.reg_write(UC_ARM_REG_LR, RETURN_MAGIC | 1)
        mu.reg_write(UC_ARM_REG_R9, 0)
        mu.reg_write(UC_ARM_REG_R10, 0x10000)
        mu.reg_write(UC_ARM_REG_R11, r11)
        for i, v in enumerate(args):
            mu.reg_write(UC_ARM_REG_R0 + i, v)
        state = {"n": 0}
        hits = dict.fromkeys(watch, 0)
        skip = set(skip)

        def hook(mu_, addr, _size, _):
            if addr in skip:
                # Return from the callee at once (not counted as executed).
                mu_.reg_write(UC_ARM_REG_PC, mu_.reg_read(UC_ARM_REG_LR))
                return
            state["n"] += 1
            if addr in hits:
                hits[addr] += 1
            if state["n"] > 2_000_000:
                mu_.emu_stop()

        mu.hook_add(UC_HOOK_CODE, hook)
        if first_writes is not None:
            def on_write(mu_, _access, address, size, _value, _):
                pc = mu_.reg_read(UC_ARM_REG_PC)
                for head in watch:
                    # A fill loop body is at most 16 bytes long; the word
                    # loop stores 4 bytes, the tail loop 1 (#1828).
                    if size in (1, 4) and head <= pc < head + 16:
                        first_writes.setdefault(head, address)

            mu.hook_add(UC_HOOK_MEM_WRITE, on_write)
        addr = self.funcs[name][0]
        try:
            mu.emu_start(addr | 1, RETURN_MAGIC, timeout=20_000_000)
        except UcError:
            return None
        if mu.reg_read(UC_ARM_REG_PC) & ~1 != RETURN_MAGIC:
            raise AssertionError(
                f"{name}: did not return after {state['n']} instructions — a loop "
                f"ran past every bound (pc={mu.reg_read(UC_ARM_REG_PC):#x})")
        return state["n"], hits


def entry_states(image, rng):
    """Deterministic (args, data image, bss image) triples."""
    shipped = image.data
    zero_bss = bytes(image.bss_size)
    arg_values = [0, 1, 2, 7, 8, 255, 0x7FFFFFFF, 0x80000000, MASK]
    images = [
        (shipped, zero_bss),
        (bytes([0xFF]) * len(shipped), bytes([0xFF]) * image.bss_size),
        (bytes(len(shipped)), zero_bss),
        (bytes([0x01]) * len(shipped), bytes([0x01]) * image.bss_size),
    ]
    # Shipped data with scattered bytes forced to the values the code tests for.
    for _ in range(12):
        d = bytearray(shipped)
        for _ in range(len(d) // 3):
            d[rng.next() % len(d)] = rng.pick([0, 1, 0xFF, rng.next() & 0xFF])
        b = bytearray(image.bss_size)
        for _ in range(len(b) // 3):
            b[rng.next() % len(b)] = rng.pick([0, 1, 0xFF, rng.next() & 0xFF])
        images.append((bytes(d), bytes(b)))
    states = []
    for data, bss in images:
        for a0 in (0, 3, 7, 8, MASK):
            states.append(((a0, rng.pick(arg_values), rng.pick(arg_values),
                            rng.pick(arg_values)), data, bss))
    return states


def check_fixture(report, obj):
    image = Image(obj)
    rng = Xorshift(1846)
    states = entry_states(image, rng)
    func26 = image.funcs["func_26"][0]
    totals = {"runs": 0, "faults": 0, "full": 0, "wrapped": 0, "loops": 0, "over": 0}
    measured = {}

    for name in FILL_BOUNDED + [FILL_LOOPS_ONLY] + CASCADED:
        f = sidecar_entry(report, name)
        addr = image.funcs[name][0]
        loops = []
        if name in FILL_BOUNDED:
            assert f["status"] == "bounded", f"{name}: expected bounded, got {f}"
            loops = [(addr + l["head_offset"], l["trip_count"]) for l in f["loops"]]
            assert [t for _, t in loops] == FILL_TRIPS, f"{name}: {f['loops']}"
            assert all(l["source"] == "static" for l in f["loops"]), f
        elif name == FILL_LOOPS_ONLY:
            assert f["status"] == "declined" and f["reason"] == "callee-unbounded", f
        else:
            assert f["status"] == "bounded" and not f.get("loops"), f
        bound = f.get("cycles")
        skip = (func26,) if name == FILL_LOOPS_ONLY else ()

        # Pass 1 (R11 = 0): find where each fill really starts, so wrapping
        # bases can be aimed at it. For func_25 the loop heads come from the
        # hinted sidecar (a declined function lists no loops).
        if name == FILL_LOOPS_ONLY:
            loops = [(addr + h, t) for h, t in FUNC25_LOOPS]
        watch = [h for h, _ in loops]
        r11s = [0]
        if loops:
            # A wrapping base for a fill that starts at native address X when
            # R11 = 0: R11 = -(X + k) puts `ptr` k bytes below 2^32, so
            # `ptr + len` wraps for every k <= len. X is read off a real run.
            starts = {}
            live = [h for h, t in loops if t > 0]  # the word loops (#1828)
            for args, data, bss in states:
                image.run(name, args, 0, data, bss, live, skip, first_writes=starts)
            assert sorted(starts) == sorted(live), (
                f"{name}: no state with R11 = 0 reached every fill: {starts}")
            for (head, trip) in loops:
                if trip == 0:
                    continue
                nbytes = 4 * trip  # a word loop's trip counts words
                for k in (1, nbytes // 2, nbytes - 1, nbytes, nbytes + 1, 2 * nbytes):
                    r11s.append((-(starts[head] + k)) & MASK)
        seen_full = [False] * len(loops)
        seen_wrapped = [False] * len(loops)
        worst = 0
        runs = faults = 0
        for r11 in r11s:
            for args, data, bss in states:
                out = image.run(name, args, r11, data, bss, watch, skip)
                if out is None:
                    faults += 1
                    continue
                runs += 1
                n, hits = out
                worst = max(worst, n)
                if bound is not None and n > bound:
                    totals["over"] += 1
                    raise AssertionError(
                        f"{name}: UNSOUND — bound {bound} cyc < {n} executed "
                        f"instructions (args={args}, r11={r11:#x})")
                for i, (head, trip) in enumerate(loops):
                    # Bottom-test loops (#1828): the head is the first body
                    # instruction, so its hit count IS the body executions.
                    iters = hits[head]
                    if iters > trip:
                        totals["over"] += 1
                        raise AssertionError(
                            f"{name} loop {i}: UNSOUND — {iters} iterations > "
                            f"derived trip {trip} (args={args}, r11={r11:#x})")
                    if trip == 0:
                        continue  # an unreached tail: 0 <= 0 is all it can show
                    if iters == trip:
                        seen_full[i] = True
                    if iters == 0 and r11 != 0:
                        seen_wrapped[i] = True
        assert runs >= len(states), f"{name}: only {runs} states completed"
        word = [i for i, (_, t) in enumerate(loops) if t > 0]
        if loops:
            assert all(seen_full[i] for i in word), (
                f"{name}: no state ran every fill in full: {seen_full}")
            assert all(seen_wrapped[i] for i in word), (
                f"{name}: no wrapping state reached every fill: {seen_wrapped}")
        totals["runs"] += runs
        totals["faults"] += faults
        totals["loops"] += len(loops)
        totals["full"] += sum(seen_full[i] for i in word)
        totals["wrapped"] += sum(seen_wrapped[i] for i in word)
        measured[name] = (worst, bound, runs, faults)
        tail = f"<= bound {bound} cyc" if bound is not None else "(declined callee-unbounded: per-loop check only)"
        print(f"  OK {name}: worst {worst} insns over {runs} states "
              f"({faults} faulted) {tail}")
    return totals, measured


FUNC25_LOOPS = []  # (head_offset, derived trip), filled from the hint rejections


def check_hints_and_declines(unhinted, obj):
    fill_funcs = FILL_BOUNDED + [FILL_LOOPS_ONLY]

    def hints(a, b):
        # Loops 0 and 2 are the word loops, 1 and 3 the (unreached) tails.
        return {n: {"loop_bounds": [a, 0, b, 0]} for n in fill_funcs}

    raw = open(obj, "rb").read()
    rep, o = compile_gustos("h_10_16", hints(10, 16))
    assert open(o, "rb").read() == raw, "hints moved a byte of the object"
    for n in fill_funcs:
        assert not sidecar_entry(rep, n).get("hint_rejections"), sidecar_entry(rep, n)
        assert sidecar_entry(rep, n) == sidecar_entry(unhinted, n), n
    print("  OK hints 10 / 16 accepted on all 12 word fill loops (trip stays derived, source static)")

    rep, o = compile_gustos("h_9_15", hints(9, 15))
    assert open(o, "rb").read() == raw, "hints moved a byte of the object"
    for n in fill_funcs:
        f = sidecar_entry(rep, n)
        got = [(r["loop_index"], r["hint"], r["reason"]) for r in f.get("hint_rejections", [])]
        assert got == [(0, 9, "hint-below-derived-trip"), (2, 15, "hint-below-derived-trip")], \
            f"{n}: {got}"
        u = sidecar_entry(unhinted, n)
        assert (f["status"], f.get("cycles"), f.get("loops")) == \
            (u["status"], u.get("cycles"), u.get("loops")), n
        if n == FILL_LOOPS_ONLY:
            FUNC25_LOOPS[:] = [(r["head_offset"], t) for r, t in
                               zip(f["hint_rejections"], (10, 16))]
    print("  OK hints 9 / 15 rejected hint-below-derived-trip on all 12 word fill loops")

    big = 1 << 20
    rep, _ = compile_gustos("h_other", {n: {"loop_bounds": [big] * k}
                                         for n, k in OTHER_LOOPS.items()})
    assert sum(OTHER_LOOPS.values()) == 24
    for n, k in OTHER_LOOPS.items():
        for r in (rep, unhinted):
            f = sidecar_entry(r, n)
            assert f["status"] == "declined" and f["reason"] == "loop", f"{n}: {f}"
        got = [(r["loop_index"], r["reason"]) for r in sidecar_entry(rep, n)["hint_rejections"]]
        assert got == [(i, "hint-unverifiable-induction") for i in range(k)], f"{n}: {got}"
    print("  OK the other 24 loops still decline `loop` + hint-unverifiable-induction")

    bounded = [f["name"] for f in unhinted["functions"] if f["status"] == "bounded"]
    assert sorted(bounded) == sorted(BOUNDED_BEFORE + FILL_BOUNDED + CASCADED), bounded
    print(f"  OK {len(bounded)} of {len(unhinted['functions'])} functions bounded "
          f"({len(BOUNDED_BEFORE)} before #1846 + {len(FILL_BOUNDED)} fill + "
          f"{len(CASCADED)} by composition)")


PLANTED_WAT = r"""
(module
  (memory (export "memory") 1)
  (func (export "onearm") (param i32) (result i32)
    (local i32 i32)
    (if (local.get 0) (then (local.set 1 (i32.const 5))))
    (block
      (loop
        local.get 1 i32.const 10 i32.lt_s i32.eqz br_if 1
        local.get 2 i32.const 1 i32.add local.set 2
        local.get 1 i32.const 1 i32.add local.set 1
        br 0))
    local.get 2)
  (func (export "botharms") (param i32) (result i32)
    (local i32 i32)
    (if (local.get 0)
      (then (local.set 1 (i32.const 5)))
      (else (local.set 1 (i32.const 5))))
    (block
      (loop
        local.get 1 i32.const 10 i32.lt_s i32.eqz br_if 1
        local.get 2 i32.const 1 i32.add local.set 2
        local.get 1 i32.const 1 i32.add local.set 1
        br 0))
    local.get 2)
  (func (export "sidearm") (param i32) (result i32)
    (local i32 i32)
    (if (local.get 0) (then (local.set 2 (i32.const 5))))
    (block
      (loop
        local.get 1 i32.const 10 i32.lt_s i32.eqz br_if 1
        local.get 2 i32.const 1 i32.add local.set 2
        local.get 1 i32.const 1 i32.add local.set 1
        br 0))
    local.get 2)
  (func (export "fill40") (param i32)
    (memory.fill (local.get 0) (i32.const 0xAB) (i32.const 40)))
  (func (export "fillif") (param i32 i32) (result i32)
    (if (local.get 1)
      (then (memory.fill (local.get 0) (i32.const 7) (i32.const 64))))
    (i32.const 3))
  (func (export "filldyn") (param i32 i32)
    (memory.fill (local.get 0) (i32.const 1) (local.get 1))))
"""


def check_planted():
    wat = os.path.join(TMP, "planted.wat")
    elf = os.path.join(TMP, "planted.elf")
    open(wat, "w").write(PLANTED_WAT)
    r = subprocess.run([SYNTH, "compile", wat, "-o", elf, "-t", "cortex-m4", "--emit-wcet"],
                       capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stderr
    rep = json.load(open(elf + ".wcet.json"))
    text, text_addr, syms = load_elf(elf)
    runs = 0

    def bounded(name, *trips):
        f = sidecar_entry(rep, name)
        assert f["status"] == "bounded", f"{name}: {f}"
        assert [(l["trip_count"], l["source"]) for l in f["loops"]] == \
            [(t, "static") for t in trips], f
        return f["cycles"]

    # The path merge: one arm only -> declined; the real worst case (param 0)
    # runs 10 iterations, twice what the `then` arm's value would have claimed.
    f = sidecar_entry(rep, "onearm")
    assert f["status"] == "declined" and f["reason"] == "loop", \
        f"UNSOUND — a counter initialised on ONE arm was bounded: {f}"
    r0, n0 = run_func(text, text_addr, syms["onearm"], (0,))
    r1, n1 = run_func(text, text_addr, syms["onearm"], (1,))
    assert (r0, r1) == (10, 5) and n0 > n1, (r0, r1, n0, n1)
    runs += 2
    print(f"  OK onearm: declined `loop` (param 0 runs 10 trips / {n0} insns, "
          f"param 1 runs 5 / {n1})")
    for name, trip, want in (("botharms", 5, (5, 5)), ("sidearm", 10, (10, 15))):
        bound = bounded(name, trip)
        for arg, r0_want in zip((0, 1), want):
            r0, n = run_func(text, text_addr, syms[name], (arg,))
            assert r0 == r0_want, f"{name}({arg}): r0={r0}"
            assert bound >= n, f"{name}({arg}): UNSOUND — bound {bound} < {n} insns"
            runs += 1
        print(f"  OK {name}: trip {trip} static, executed <= bound {bound} cyc")

    # Fills on a self-contained image (R11 = LINMEM_BASE). The wrapping entry
    # state: a wasm address that puts `ptr` just below 2^32.
    wrap = (-(LINMEM_BASE + 1)) & MASK
    b40 = bounded("fill40", 10, 0)
    worst = 0
    for dst in (0, 100, 0xFFD8, wrap, (wrap - 38) & MASK, (wrap - 39) & MASK):
        _, n = run_func(text, text_addr, syms["fill40"], (dst,))
        assert b40 >= n, f"fill40({dst:#x}): UNSOUND — bound {b40} < {n} insns"
        worst = max(worst, n)
        runs += 1
    _, n_wrap = run_func(text, text_addr, syms["fill40"], (wrap,))
    _, n_full = run_func(text, text_addr, syms["fill40"], (0,))
    # #1828: str, add, subs, bhs — four machine instructions per word, ten
    # words, plus the replicate/entry code the wrapped entry skips.
    assert n_full - n_wrap >= 10 * 4, (
        f"fill40: a full fill must execute at least 10 iterations of 4 "
        f"instructions more than a wrapped one, got {n_full} vs {n_wrap}")
    runs += 2
    print(f"  OK fill40: worst {worst} insns <= bound {b40} cyc; wrapped entry "
          f"runs 0 iterations ({n_wrap} insns vs {n_full} in full)")
    b64 = bounded("fillif", 16, 0)
    for dst, flag in ((0, 1), (0, 0), (wrap, 1), (0xFFC0, 7)):
        r0, n = run_func(text, text_addr, syms["fillif"], (dst, flag))
        assert r0 == 3 and b64 >= n, f"fillif({dst:#x},{flag}): r0={r0} {n} vs {b64}"
        runs += 1
    print(f"  OK fillif: executed <= bound {b64} cyc on taken / skipped / wrapped")
    f = sidecar_entry(rep, "filldyn")
    assert f["status"] == "declined" and f["reason"] == "loop", \
        f"UNSOUND — a fill with a RUNTIME length was bounded: {f}"
    print("  OK filldyn (runtime length): declined `loop`")
    return runs


# #1828: the word-wise memory.fill / memory.copy loops, every constant length
# 0..64 and 768, under --safety-bounds none and software.
SWEEP_LENS = list(range(65)) + [768]
FILL_DSTS = (0x1000, 0x1001, 0x1002, 0x1003)
# (dst, src): disjoint aligned, disjoint unaligned, and both overlap
# directions with an unaligned distance (backward: dst > src).
COPY_ARGS = ((0x1000, 0x3000), (0x1001, 0x3002), (0x1003, 0x1001), (0x1001, 0x1003))


def sweep_wat():
    fs = []
    for n in SWEEP_LENS:
        fs.append(f'(func (export "fill_{n}") (param i32) '
                  f'(memory.fill (local.get 0) (i32.const 0xA5) (i32.const {n})))')
        fs.append(f'(func (export "copy_{n}") (param i32 i32) '
                  f'(memory.copy (local.get 0) (local.get 1) (i32.const {n})))')
    return '(module (memory (export "memory") 1)\n' + "\n".join(fs) + ")"


def run_hits(text, text_addr, addr, args, watch):
    """Execute on a self-contained image; (instructions, {head: hits})."""
    mu = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
    base = text_addr & ~0xFFF
    size = ((text_addr + len(text) - base) + 0xFFF) & ~0xFFF
    mu.mem_map(base, max(size, 0x1000))
    mu.mem_write(text_addr, text)
    mu.mem_map(0x20000000, 0x40000)
    mu.mem_map(0x0000F000, 0x1000)
    mu.reg_write(UC_ARM_REG_SP, 0x2003FF00)
    mu.reg_write(UC_ARM_REG_LR, 0x0000FFFE | 1)
    mu.reg_write(UC_ARM_REG_R10, 0x10000)  # memory size (software guard)
    mu.reg_write(UC_ARM_REG_R11, LINMEM_BASE)
    for i, v in enumerate(args):
        mu.reg_write(UC_ARM_REG_R0 + i, v)
    st = {"n": 0}
    hits = dict.fromkeys(watch, 0)

    def hook(mu_, a, _size, _):
        st["n"] += 1
        if a in hits:
            hits[a] += 1

    mu.hook_add(UC_HOOK_CODE, hook)
    mu.emu_start(addr | 1, 0x0000FFFE, timeout=20_000_000)
    assert mu.reg_read(UC_ARM_REG_PC) & ~1 == 0x0000FFFE, "did not return"
    return st["n"], hits


def check_word_sweep():
    """Every function bounded with static trips; per loop, body executions <=
    the derived trip; per run, executed instructions (each >= 1 cycle) <= the
    emitted cycle bound; and every word loop of every length >= 4 seen run its
    FULL derived trip at least once (the check is not vacuous)."""
    wat = os.path.join(TMP, "sweep.wat")
    open(wat, "w").write(sweep_wat())
    tot = {"funcs": 0, "runs": 0, "loops": 0, "full": 0, "need_full": 0}
    for bounds in ("none", "software"):
        elf = os.path.join(TMP, f"sweep-{bounds}.elf")
        r = subprocess.run([SYNTH, "compile", wat, "-o", elf, "-t", "cortex-m4",
                            "--safety-bounds", bounds, "--emit-wcet"],
                           capture_output=True, text=True, timeout=600)
        assert r.returncode == 0, r.stderr
        rep = json.load(open(elf + ".wcet.json"))
        text, text_addr, syms = load_elf(elf)
        for n in SWEEP_LENS:
            for op, argsets in (("fill", [(d,) for d in FILL_DSTS]), ("copy", COPY_ARGS)):
                name = f"{op}_{n}"
                f = sidecar_entry(rep, name)
                assert f["status"] == "bounded", f"{bounds} {name}: {f}"
                assert all(l["source"] == "static" for l in f["loops"]), f
                fa = syms[name] & ~1
                loops = [(fa + l["head_offset"], l["trip_count"]) for l in f["loops"]]
                full = [False] * len(loops)
                for args in argsets:
                    ins, hits = run_hits(text, text_addr, fa, args, [h for h, _ in loops])
                    tot["runs"] += 1
                    if ins > f["cycles"]:
                        raise AssertionError(
                            f"{bounds} {name}{args}: UNSOUND — bound {f['cycles']} cyc "
                            f"< {ins} executed instructions")
                    for i, (h, trip) in enumerate(loops):
                        if hits[h] > trip:
                            raise AssertionError(
                                f"{bounds} {name}{args} loop {i}: UNSOUND — {hits[h]} "
                                f"body executions > derived trip {trip}")
                        full[i] |= hits[h] == trip
                # Word loops (the loops whose trip counts words) of a length
                # >= 4 must have run their whole trip in some run.
                need = [i for i, (_, t) in enumerate(loops) if t > 0]
                assert all(full[i] for i in need), f"{bounds} {name}: {full} {loops}"
                tot["funcs"] += 1
                tot["loops"] += len(loops)
                tot["need_full"] += len(need)
                tot["full"] += sum(full[i] for i in need)
        print(f"  OK --safety-bounds {bounds}: {2 * len(SWEEP_LENS)} functions bounded, "
              f"executed <= bound")
    return tot


def main():
    os.makedirs(TMP, exist_ok=True)
    got = hashlib.sha256(open(FIXTURE, "rb").read()).hexdigest()
    assert got == FIXTURE_SHA256, f"fixture hash {got} != gale's {FIXTURE_SHA256}"

    print("== gale's fixture: hints, declines and what is bounded ==")
    unhinted, obj = compile_gustos("unhinted")
    check_hints_and_declines(unhinted, obj)

    print("== gale's fixture: executed iterations and instructions vs the bound ==")
    totals, _ = check_fixture(unhinted, obj)

    print("== planted shapes: path merge, runtime length, wrapping entry ==")
    planted_runs = check_planted()

    print("== #1828 word loops: fill / copy, len 0..64 and 768, none / software ==")
    sw = check_word_sweep()
    print(f"WCET-WORD-1828: PASS — {sw['funcs']} functions, {sw['runs']} runs, "
          f"{sw['loops']} loops; {sw['full']} of {sw['need_full']} loops with a "
          "non-zero trip seen at their full trip; 0 body executions over a derived "
          "trip, 0 runs over a bound")

    assert totals["loops"] == 22 and totals["full"] == 12 and totals["wrapped"] == 12, totals
    assert totals["over"] == 0
    print(f"\n(fixture: {totals['runs']} states completed, {totals['faults']} faulted "
          f"on an unmapped address; planted: {planted_runs} runs)")
    print("WCET-FILL-1846: PASS — 9 functions and 22 fill loops (12 word, 10 tail) executed; "
          f"{totals['full']} loops seen in full, {totals['wrapped']} seen wrapped "
          "(0 iterations); 0 iterations over a derived trip, 0 runs over a bound")


if __name__ == "__main__":
    main()
