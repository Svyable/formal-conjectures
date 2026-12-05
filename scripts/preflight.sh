#!/usr/bin/env bash
# Read-only transport gate. Run from the canonical proof checkout.
set -euo pipefail
fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
[[ $# -eq 1 || $# -eq 2 ]] || fail 'usage: bash preflight.sh NNN [--remote]'
[[ "$1" =~ ^[0-9]+$ ]] || fail 'expected an Erdos problem number'
[[ $# -eq 1 || "$2" == --remote ]] || fail 'unknown argument'
n="$1"
root=$(git rev-parse --show-toplevel) || fail 'not a Git working tree'
cd "$root"
[[ $(git rev-parse --show-object-format) == sha1 ]] || fail 'repository must use SHA-1; do not truncate a SHA-256 hash'
[[ $(git symbolic-ref --quiet --short HEAD) == main ]] || fail 'expected checked-out main branch'
[[ -z $(git status --porcelain --untracked-files=normal) ]] || fail 'working tree is not clean'
sha=$(git rev-parse HEAD)
[[ "$sha" =~ ^[0-9a-f]{40}$ ]] || fail 'expected a full 40-character commit'
for file in Challenge.lean Solution.lean comparator.json formalization.yaml lean-toolchain lake-manifest.json LICENSE; do
  git cat-file -e "HEAD:$file" || fail "$file missing from committed snapshot"
  [[ -s "$file" ]] || fail "$file empty"
done
if grep -n 'TEMPLATE:' formalization.yaml; then fail 'template placeholders remain'; fi
if [[ $# -eq 2 ]]; then
  expected="https://github.com/Svyable/erdos-$n.git"
  [[ "$n" != 1218 ]] || expected='https://github.com/Svyable/erdos-1218-palomar.git'
  url=$(git remote get-url origin) || fail 'origin missing'
  [[ "$url" == "$expected" || "$url" == "${expected%.git}" || "$url" == "git@github.com:${expected#https://github.com/}" ]] || fail 'origin does not match the registered proof repository name'
  remote=$(git ls-remote --exit-code origin refs/heads/main) || fail 'cannot verify remote main'
  [[ $(printf '%s\n' "$remote" | cut -f1) == "$sha" ]] || fail 'remote main does not match local HEAD'
fi
printf 'Transport preflight PASS: Erdős %s at %s\n' "$n" "$sha"
printf 'Not a proof, metadata-schema, CI, or registry acceptance check.\n'
