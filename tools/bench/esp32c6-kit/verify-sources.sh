#!/bin/sh
# verify-sources.sh: fail unless ./sources/{wasm-embedded,wohl,relay} are exactly the pinned
# commits with no local modification to a tracked file.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/sources.pin"
check() { # name sha
  d="$HERE/sources/$1"
  [ -d "$d/.git" ] || { echo "verify-sources: $d is missing; run ./fetch-sources.sh" >&2; exit 1; }
  head=$(git -C "$d" rev-parse HEAD)
  [ "$head" = "$2" ] || { echo "verify-sources: $1 is at $head, pinned $2" >&2; exit 1; }
  dirty=$(git -C "$d" status --porcelain --untracked-files=no)
  [ -z "$dirty" ] || { echo "verify-sources: $1 has local modifications:" >&2; echo "$dirty" >&2; exit 1; }
}
check wasm-embedded "$WASM_EMBEDDED_SHA"
check wohl "$WOHL_SHA"
check relay "$RELAY_SHA"
echo "verify-sources: wasm-embedded $WASM_EMBEDDED_SHA, wohl $WOHL_SHA, relay $RELAY_SHA"
