#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for module in CapacityCompletion Defect ColumnGeometry CompletionGeometry RepairBudget Repair SharpWitness; do
  lake env lean -j 1 -DwarningAsError=true -o "research/Erdos1008/$module.olean" "research/Erdos1008/$module.lean"
done
lake env lean -j 1 -DwarningAsError=true -o research/Erdos1008/Audit.olean research/Erdos1008/Audit.lean | tee research/Erdos1008/axioms.log
python3 -I research/Erdos1008/verify_axioms.py research/Erdos1008/axioms.log
lake env leanchecker --fresh -v research.Erdos1008.Audit | tee research/Erdos1008/replay.log
python3 -I research/Erdos1008/test_repair.py
node research/Erdos1008/test_repair_independent.js
