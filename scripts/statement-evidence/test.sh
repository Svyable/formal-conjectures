#!/usr/bin/env bash
set -euo pipefail
p="$PWD/scripts/statement-evidence"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for side in before after; do
  mkdir -p "$tmp/$side"
  cp "$p/$side/Probe.lean" "$tmp/$side/Probe.lean"
  lake env lean -Dwarn.sorry=false -DwarningAsError=true -o "$tmp/$side/Probe.olean" --root="$tmp/$side" "$tmp/$side/Probe.lean"
  for n in strengthened weakened linkOnly categoryOnly renamedOld conditionalLink; do
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true --run scripts/statement_evidence.lean Probe "$2"' _ "$tmp/$side" "FCStatementProbe.$n" > "$tmp/$side-$n.json" || { cat "$tmp/$side-$n.json"; exit 1; }
  done
done
for n in good wrong usesPlaceholder missing; do
  lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true --run scripts/statement_evidence.lean Probe FCStatementProbe.target Probe "$2"' _ "$tmp/before" "FCStatementProbe.$n" > "$tmp/$n.json" || { cat "$tmp/$n.json"; exit 1; }
done
python3 "$p/test.py" "$tmp"
