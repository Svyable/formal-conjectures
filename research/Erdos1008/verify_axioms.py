#!/usr/bin/env python3
"""Fail closed unless all audited declarations have only standard axioms."""
import pathlib
import re
import sys

expected = {
    "exists_capacity_completion", "capacity_completion_iff",
    "pair_incidence_le_capacity", "defect_decomposition",
    "extremizer_card_eq_two", "exists_componentwise_repair",
    "exists_seven_edit_repair",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = pathlib.Path(sys.argv[1]).read_text()
seen = {}
for name, body in re.findall(r"'Erdos1008Repair\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
    seen[name] = {a.strip() for a in body.replace("\n", " ").split(",") if a.strip()}
for name in re.findall(r"'Erdos1008Repair\.([^']+)' does not depend on any axioms", text):
    seen[name] = set()
assert expected <= seen.keys(), f"Missing axiom reports: {expected - seen.keys()}"
for name in expected:
    assert seen[name] <= allowed, f"Unapproved axioms for {name}: {seen[name] - allowed}"
print(f"PASS: {len(expected)} declarations audited; only standard axioms")
