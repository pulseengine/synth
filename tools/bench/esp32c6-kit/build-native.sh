#!/bin/sh
# build-native.sh: build nativeref/ (the native rustc riscv32imac reference) from the pinned
# sources with the committed Cargo.lock. Prints the path of libnativeref.a.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/sources.pin"
"$HERE/verify-sources.sh" >&2
cargo "+${NATIVE_TOOLCHAIN}" build --locked --release --target riscv32imac-unknown-none-elf \
    -Zbuild-std=core,alloc --manifest-path "$HERE/nativeref/Cargo.toml" >&2
T=${CARGO_TARGET_DIR:-$HERE/nativeref/target}
echo "$T/riscv32imac-unknown-none-elf/release/libnativeref.a"
