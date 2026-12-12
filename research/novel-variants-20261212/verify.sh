#!/usr/bin/env bash
set -euo pipefail
proof_dir=research/novel-variants-20261212
proof_out="$PWD/.lake/collision-ledger-proof"
mkdir -p "$proof_out"
export LEAN_PATH="$proof_out:$proof_dir:$(lake env printenv LEAN_PATH)"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
git rev-parse HEAD
lean --version
python3 - "$proof_dir" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
for name in ["FiniteImage.lean","CollisionLedger.lean","SignedLayers.lean","Audit.lean"]:
    s=(p/name).read_text()
    assert not re.search(r"\b(sorry|admit|native_decide)\b",s),name
    assert not re.search(r"^\s*(axiom|unsafe)\b",s,re.M),name
print("Source policy: no admissions, custom axioms, native_decide, or unsafe code.")
PY
for mod in FiniteImage CollisionLedger SignedLayers; do
  lean -DwarningAsError=true -o "$proof_out/$mod.olean" "$proof_dir/$mod.lean"
done
lean -DwarningAsError=true "$proof_dir/Audit.lean" | tee "$proof_out/axioms.txt"
python3 - "$proof_out/axioms.txt" <<'PY'
import pathlib,re,sys
s=pathlib.Path(sys.argv[1]).read_text()
groups=re.findall(r"depends on axioms:\s*\[(.*?)\]",s,re.S)
pure=s.count("does not depend on any axioms")
assert len(groups)+pure==27,(len(groups),pure,s)
allowed={"propext","Classical.choice","Quot.sound"}
for g in groups:
    found={x.strip() for x in g.split(",") if x.strip()}
    assert found<=allowed,found
print("27 theorem declarations: standard axioms only.")
PY
python3 "$proof_dir/check.py"
python3 "$proof_dir/check_signed.py"
python3 "$proof_dir/check_ledger.py"
