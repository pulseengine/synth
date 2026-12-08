#!/bin/sh
# fetch-sources.sh: check out the three source repositories the native reference is built from,
# each at a PINNED commit, under ./sources/ (git-ignored). The benchmark's own setup script
# leaves wohl and relay unpinned; these are the commits the emulated numbers in the README were
# measured with. Re-running is safe: an existing checkout is only verified.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/sources.pin"
mkdir -p "$HERE/sources"
fetch() { # name url sha
  d="$HERE/sources/$1"
  if [ ! -d "$d/.git" ]; then
    git init -q "$d"
    git -C "$d" remote add origin "$2"
    git -C "$d" fetch -q --depth 1 origin "$3"
    git -C "$d" checkout -q --detach FETCH_HEAD
  fi
}
fetch wasm-embedded "${WASM_EMBEDDED_URL:-https://github.com/cpetig/wasm-embedded}" "$WASM_EMBEDDED_SHA"
fetch wohl "${WOHL_URL:-https://github.com/pulseengine/wohl}" "$WOHL_SHA"
fetch relay "${RELAY_URL:-https://github.com/pulseengine/relay}" "$RELAY_SHA"
# monitors-core path-depends on third_party/wohl, and wohl on ../relay.
mkdir -p "$HERE/sources/wasm-embedded/third_party"
ln -sfn ../../wohl "$HERE/sources/wasm-embedded/third_party/wohl"
ln -sfn ../../relay "$HERE/sources/wasm-embedded/third_party/relay"
"$HERE/verify-sources.sh"
