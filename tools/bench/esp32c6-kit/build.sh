#!/bin/sh
# build.sh SYNTH_OBJ BOUNDS_LABEL [NATIVE_LIB]   ->  bench-<label>.elf / .bin   (synth + native)
# ENGINES=native ./build.sh [NATIVE_LIB]         ->  bench-native.elf / .bin    (native only:
#     no synth object is linked; prints CALIB, OVERHEAD, the native RESULT and DONE)
# Needs: clang + ld.lld + llvm-objcopy with the RISC-V target (LLVM >= 17).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
CC=${CC:-clang}; LD=${LD:-ld.lld}; OBJCOPY=${OBJCOPY:-llvm-objcopy}
FLAGS="--target=riscv32-unknown-elf -march=rv32imac_zicsr -mabi=ilp32 -Os -ffreestanding -fno-pic -nostdlib -Wall -Wextra"
case "${ENGINES:-synth,native}" in
  native)
    LABEL=native; NAT=${1:-$HERE/libnativeref.a}; OBJ=""
    DEFS="-DNATIVE_ONLY -DSYNTH_BOUNDS=\"native\"" ;;
  synth,native)
    OBJ=$1; LABEL=$2; NAT=${3:-$HERE/libnativeref.a}
    DEFS="-DSYNTH_BOUNDS=\"$LABEL\"" ;;
  *) echo "ENGINES must be 'native' or 'synth,native'" >&2; exit 2 ;;
esac
# shellcheck disable=SC2086
$CC $FLAGS -DEXPECT_HASH=0x635c447bu $DEFS ${CONSOLE:+-DCONSOLE_$CONSOLE} -c "$HERE/main.c" -o "$HERE/main-$LABEL.o"
$CC $FLAGS -c "$HERE/start.S" -o "$HERE/start.o"
if [ -n "$OBJ" ]; then
  # The wasm export names contain '@', which ld.lld reads as symbol versioning: rename first.
  P='wasm-embedded:monitors/monitors@0.1.0#'
  $OBJCOPY --redefine-sym "${P}configure=mon_configure" --redefine-sym "${P}temp=mon_temp" \
      --redefine-sym "${P}door=mon_door" --redefine-sym "${P}tick=mon_tick" "$OBJ" "$HERE/synth-$LABEL.o"
  OBJ="$HERE/synth-$LABEL.o"
fi
# shellcheck disable=SC2086
$LD -m elf32lriscv -T "$HERE/link.ld" --gc-sections -Map "$HERE/bench-$LABEL.map" \
    "$HERE/start.o" "$HERE/main-$LABEL.o" $OBJ "$NAT" -o "$HERE/bench-$LABEL.elf"
$OBJCOPY -O binary "$HERE/bench-$LABEL.elf" "$HERE/bench-$LABEL.bin"
echo "$HERE/bench-$LABEL.bin"
