#!/usr/bin/env bash
# docs_snippets.sh — run every docs snippet and compare it with its expected
# output (docs-contribution skill: a snippet is `tested` when the owning repo's
# CI runs it and fails on a difference).
#
# A snippet is a directory docs/snippets/<id>/ holding:
#   command       one line, run with bash from that directory (synth on PATH)
#   expected.txt  combined stdout+stderr
#   exit          expected exit code
#   normalise     perl expressions applied to both sides (optional)
#   page          the docs page that shows it (repo-relative); the page must
#                 contain the command and expected.txt verbatim
# plus any input files the command reads. Outputs are written to a scratch
# copy, never into the tree.
#
# Usage: scripts/docs_snippets.sh [snippets-dir]   (default docs/snippets)
# Exit 0 = every snippet matched; 1 = a mismatch or a malformed snippet;
# 1 also when there are no snippets (a run that checked nothing is not a pass).
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
dir=${1:-$root/docs/snippets}
fails=0 n=0
norm() { # $1 = normalise file (may be absent); stdin -> stdout
  if [ -f "$1" ]; then perl -pe "$(grep -v '^[[:space:]]*#' "$1" | grep -v '^[[:space:]]*$')"; else cat; fi
}
for s in "$dir"/*/; do
  [ -d "$s" ] || continue
  id=$(basename "$s")
  n=$((n + 1))
  for f in command expected.txt exit page; do
    if [ ! -f "$s/$f" ]; then echo "snippet $id: MALFORMED, missing $f"; fails=$((fails + 1)); continue 2; fi
  done
  work=$(mktemp -d)
  cp -R "$s"/. "$work"/
  cmd=$(cat "$s/command")
  out=$(cd "$work" && bash -c "$cmd" 2>&1); rc=$?
  rm -rf "$work"
  want_rc=$(tr -d '[:space:]' < "$s/exit")
  got=$(printf '%s\n' "$out" | norm "$s/normalise")
  want=$(norm "$s/normalise" < "$s/expected.txt")
  ok=1
  if [ "$rc" != "$want_rc" ]; then echo "snippet $id: exit $rc, expected $want_rc"; ok=0; fi
  if [ "$got" != "$want" ]; then
    echo "snippet $id: output differs (after normalisation):"
    diff <(printf '%s\n' "$want") <(printf '%s\n' "$got") | sed 's/^/    /'
    ok=0
  fi
  page="$root/$(tr -d '[:space:]' < "$s/page")"
  if [ ! -f "$page" ]; then echo "snippet $id: page $(cat "$s/page") does not exist"; ok=0
  else
    grep -qF -- "$cmd" "$page" || { echo "snippet $id: page does not show the command verbatim"; ok=0; }
    perl -0777 -e 'open my $p,"<",$ARGV[0] or die; my $pg=do{local $/;<$p>}; open my $e,"<",$ARGV[1] or die; my $ex=do{local $/;<$e>}; exit(index($pg,$ex)>=0?0:1)' "$page" "$s/expected.txt" \
      || { echo "snippet $id: page does not show expected.txt verbatim"; ok=0; }
  fi
  if [ $ok = 1 ]; then echo "snippet $id: tested OK (exit $rc)"; else fails=$((fails + 1)); fi
done
if [ $n = 0 ]; then echo "docs-snippets: no snippets under $dir; nothing was checked"; exit 1; fi
echo "docs-snippets: $n snippet(s), $fails failure(s)"
[ $fails = 0 ]
