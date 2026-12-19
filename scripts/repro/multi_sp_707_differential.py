#!/usr/bin/env python3
# ci-status: wired
# ci-checks: emulations >= 13
"""#707: `--shadow-stack-size` moves every stack-pointer slot that starts at the
old stack top, and the code still reaches the reservation.

The reservation `__synth_wasm_data` is linked at a NONZERO address and nothing is
mapped near address 0, so an access that uses a plain wasm address faults. (Until
v0.92.0 this script mapped memory at 0, which hid exactly that.) The three
exports each do a stack roundtrip through $sp1 on a fresh instance: the value
must come back, the frame must lie inside the reservation, and all three slots
must hold the budget B afterwards.

Compile (co-rebased):
  synth compile scripts/repro/mem707_multi_sp.wat -o /tmp/mem707.o \
        --target cortex-m3 --native-pointer-abi --all-exports --relocatable \
        --shadow-stack-size 512
Run:
  <venv>/bin/python scripts/repro/multi_sp_707_differential.py /tmp/mem707.o [expected_sp_init]
"""
import struct
import sys

from elftools.elf.elffile import ELFFile
from unicorn import Uc, UcError, UC_ARCH_ARM, UC_MODE_THUMB
from unicorn.arm_const import (
    UC_ARM_REG_R0,
    UC_ARM_REG_R11,
    UC_ARM_REG_LR,
    UC_ARM_REG_SP,
)

ELF = sys.argv[1] if len(sys.argv) > 1 else "/tmp/mem707.o"
# The re-based SP init the slots must hold after each roundtrip (budget B, or the
# original 4096 with no flag). Defaults to the shrunk budget the doc-comment uses.
EXP_SP = int(sys.argv[2]) if len(sys.argv) > 2 else 512
ABS32 = 2

# Native-pointer derefs are absolute (R11 = 0). The reservation (.bss) gets its
# own region; address 0 and everything below CODE stay UNMAPPED on purpose.
CODE, DATA, BSS = 0x10000, 0x40000, 0x80000
MAPSZ = 0x10000

e = ELFFile(open(ELF, "rb"))
text = bytearray(e.get_section_by_name(".text").data())
data = bytearray(e.get_section_by_name(".data").data())

symtab = [s for s in e.iter_sections() if s["sh_type"] == "SHT_SYMTAB"][0]
syms = {s.name: s["st_value"] for s in symtab.iter_symbols()}

# Relocate every R_ARM_ABS32 literal-pool word in place (REL: final = base + sym
# + in-place addend). `__synth_globals` lives in .data; text/code stay in .text.
secname_by_idx = {i: s.name for i, s in enumerate(e.iter_sections())}
for r in e.get_section_by_name(".rel.text").iter_relocations():
    if r["r_info_type"] != ABS32:
        continue
    sym = symtab.get_symbol(r["r_info_sym"])
    shndx = sym["st_shndx"]
    base = {".data": DATA, ".bss": BSS, ".text": CODE}[secname_by_idx[shndx]]
    (add,) = struct.unpack_from("<I", text, r["r_offset"])
    struct.pack_into("<I", text, r["r_offset"], (base + sym["st_value"] + add) & 0xFFFFFFFF)

mu = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
for base in (CODE, DATA, BSS):
    mu.mem_map(base, MAPSZ)
mu.mem_write(CODE, bytes(text))

RET = CODE + 0xFFF0
mu.mem_write(RET, b"\x00\xbf\x00\xbf")

GLOBALS = DATA + syms["__synth_globals"]
RESERVED = e.get_section_by_name(".bss")["sh_size"]
ok = True
for fn in ("f0", "f1", "f2"):
    entry = CODE + syms[fn]
    for v in (7, -123456, 0x7FFFFFFF, 0):
        # Fresh instance per call: re-init the .data global slots + zero the
        # reservation, exactly as wasmtime instantiates fresh each invocation.
        mu.mem_write(DATA, bytes(data))
        mu.mem_write(BSS, b"\x00" * MAPSZ)
        mu.reg_write(UC_ARM_REG_R0, v & 0xFFFFFFFF)
        mu.reg_write(UC_ARM_REG_R11, 0)  # native deref base = 0
        mu.reg_write(UC_ARM_REG_SP, DATA + 0x8000)  # a real machine SP pad
        mu.reg_write(UC_ARM_REG_LR, RET | 1)
        fault = ""
        try:
            mu.emu_start(entry | 1, RET, timeout=5_000_000)
        except UcError as err:
            fault = f" FAULT {err}"
        got = mu.reg_read(UC_ARM_REG_R0)
        exp = v & 0xFFFFFFFF
        slots = struct.unpack("<3i", mu.mem_read(GLOBALS, 12))
        frame = struct.unpack("<I", mu.mem_read(BSS + EXP_SP - 16, 4))[0]
        ok_run = (
            not fault
            and got == exp
            and frame == exp
            and EXP_SP <= RESERVED
            and slots == (EXP_SP,) * 3
        )
        ok &= ok_run
        print(
            f"{fn}({v}) = {got:#x} (expect {exp:#x}), slots after = "
            f"{slots} (expect {EXP_SP}){fault}  {'OK' if ok_run else 'MISMATCH'}"
        )

# The immutable `$konst` (slot 3) coincides with sp_init but is NOT a stack
# pointer — the shrink must leave it at its original 4096, and getk() must
# still return 4096 (re-basing it would corrupt a program constant).
mu.mem_write(DATA, bytes(data))
mu.mem_write(BSS, b"\x00" * MAPSZ)
mu.reg_write(UC_ARM_REG_R11, 0)
mu.reg_write(UC_ARM_REG_SP, DATA + 0x8000)
mu.reg_write(UC_ARM_REG_LR, RET | 1)
mu.emu_start((CODE + syms["getk"]) | 1, RET, timeout=5_000_000)
getk = mu.reg_read(UC_ARM_REG_R0)
konst_slot = struct.unpack("<i", mu.mem_read(GLOBALS + 3 * 4, 4))[0]
ok_konst = getk == 4096 and konst_slot == 4096
ok &= ok_konst
print(
    f"getk() = {getk} (expect 4096), konst slot = {konst_slot} (expect 4096, "
    f"immutable — never re-based)  {'OK' if ok_konst else 'MISMATCH'}"
)

print("ORACLE: PASS" if ok else "ORACLE: FAIL")
sys.exit(0 if ok else 1)
