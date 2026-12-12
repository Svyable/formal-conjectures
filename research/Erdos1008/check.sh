#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
failed=0
for module in CapacityCompletion Defect ColumnGeometry CompletionGeometry RepairBudget Repair; do
  if ! lake env lean -j 1 -DwarningAsError=true -o "research/Erdos1008/$module.olean" "research/Erdos1008/$module.lean"; then
    failed=1
  fi
done
if [ "$failed" -ne 0 ]; then exit 1; fi
lake env lean -j 1 -DwarningAsError=true research/Erdos1008/Audit.lean | tee research/Erdos1008/axioms.log
python3 research/Erdos1008/verify_axioms.py research/Erdos1008/axioms.log
python3 research/Erdos1008/test_repair.py
