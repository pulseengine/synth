#!/usr/bin/env bash
# rivet: verifies RQ-92-CLOSE1819
# docs_snippets.sh — run every docs snippet and compare it with its expected
# output (docs-contribution skill: a snippet is `tested` when the owning repo's
# CI runs it and fails on a difference).
#
# A snippet is a directory docs/snippets/<id>/ holding:
#   command       one line, run with bash from that directory (synth on PATH)
#   expected.txt  combined stdout+stderr
#   exit          expected exit code
#   normalise     perl expressions applied to both sides (optional)
#   page          the docs page that shows it (repo-relative). The page quotes
#                 the snippet in two marked blocks, the format the site reads
#                 (pulseengine.eu#460), each marker on its own line directly
#                 before its fence:
#                   <!-- snippet:<id> command -->   then a ```sh block = command
#                   <!-- snippet:<id> output -->    then a ```text block = expected.txt
#                 Each marker appears exactly once and each block equals its
#                 file exactly (trailing newlines aside).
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
    for part in command:sh:command output:text:expected.txt; do
      IFS=: read -r kind lang file <<< "$part"
      why=$(perl -0777 -e '
        my ($pg, $id, $kind, $lang, $want) = @ARGV;
        open my $p, "<", $pg or die; my $t = do { local $/; <$p> };
        open my $w, "<", $want or die; my $x = do { local $/; <$w> };
        my $m = "<!-- snippet:$id $kind -->";
        my @hits = ($t =~ /^\Q$m\E[ \t]*$/mg);
        if (@hits != 1) { print scalar(@hits), " marker(s) \"$m\", expected 1"; exit 1 }
        $t =~ /^\Q$m\E[ \t]*\n```\Q$lang\E[ \t]*\n(.*?)^```[ \t]*$/ms
          or do { print "marker \"$m\" is not directly followed by a ```$lang block"; exit 1 };
        my $got = $1;
        s/\n+\z// for $got, $x;
        if ($got ne $x) { print "the $kind block differs from ", $want =~ s{.*/}{}r; exit 1 }
        exit 0' "$page" "$id" "$kind" "$lang" "$s/$file") \
        || { echo "snippet $id: page $why"; ok=0; }
    done
  fi
  if [ $ok = 1 ]; then echo "snippet $id: tested OK (exit $rc)"; else fails=$((fails + 1)); fi
done
if [ $n = 0 ]; then echo "docs-snippets: no snippets under $dir; nothing was checked"; exit 1; fi
echo "docs-snippets: $n snippet(s), $fails failure(s)"
[ $fails = 0 ]
