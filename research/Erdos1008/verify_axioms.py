#!/usr/bin/env python3
"""Fail closed unless all target declarations report only standard axioms."""
import pathlib
import re
import sys

expected = set(["exists_capacity_completion","capacity_completion_iff","pair_incidence_le_capacity","defect_decomposition","extremizer_card_eq_two","exists_componentwise_repair","exists_seven_edit_repair","edge_deletion_conservation","sharp_witness_feasible","sharp_witness_edges","sharp_witness_deficit","pair_family_three_degree_le","sharp_witness_deletions","sharp_witness_lower_bound","sharp_witness_attained","sharp_witness_exact","sharp_witness_no_six"])
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = pathlib.Path(sys.argv[1]).read_text()
seen = {}
for name, body in re.findall(r"'Erdos1008Repair\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
    seen[name] = {a.strip() for a in body.replace("\n", " ").split(",") if a.strip()}
for name in re.findall(r"'Erdos1008Repair\.([^']+)' does not depend on any axioms", text):
    seen[name] = set()
missing = expected - seen.keys()
if missing:
    raise SystemExit(f"Missing axiom reports: {sorted(missing)}")
for name in sorted(expected):
    unexpected = seen[name] - allowed
    if unexpected:
        raise SystemExit(f"Unapproved axioms for {name}: {sorted(unexpected)}")
print(f"PASS: {len(expected)} declarations audited; only standard axioms")
