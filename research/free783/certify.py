#!/usr/bin/env python3
"""Compile each research module and fail closed on its printed axiom closure."""
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

FILES = (
    "research/free783/ThresholdRemoval.lean",
    "research/free783/OverlapMoments.lean",
    "research/free783/RepairDefect.lean",
    "research/free25/CollisionBudget.lean",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_DECLARATIONS = {
    FILES[0]: {
        "Erdos783.ThresholdRemoval.quadratic_choice",
        "Erdos783.ThresholdRemoval.exists_cover_sq_le_orderedEnergy",
        "Erdos783.ThresholdRemoval.exists_repair_sq_le_orderedEnergy",
        "Erdos783.ThresholdRemoval.exists_harmonic_repair",
    },
    FILES[1]: {
        "Erdos783.coprime_joint_count_le",
        "Erdos783.pair_multiplicity_budget",
        "Erdos783.pairIntersections_eq_sum_choose",
        "Erdos783.excess_le_pairIntersections",
        "Erdos783.multiplicity_choose_moment_le",
        "Erdos783.two_pairIntersections_le_excess",
        "Erdos783.overlapDefect_energy_bounds",
    },
    FILES[2]: {
        "Erdos783.orderedEnergy_eq_two_overlapEnergy",
        "Erdos783.exists_harmonic_repair_sq_le_two_energy",
        "Erdos783.exists_harmonic_repair_sq_le_defect",
        "Erdos783.rational_defect_repair",
    },
    FILES[3]: {
        "Erdos25.CollisionBudget.gcd_sub_one_eq_divisor_sum",
        "Erdos25.CollisionBudget.divisor_incidence_le",
        "Erdos25.CollisionBudget.gcd_row_le",
        "Erdos25.CollisionBudget.quadratic_le_row_budget",
        "Erdos25.CollisionBudget.gcd_quadratic_le",
        "Erdos25.CollisionBudget.reciprocal_gcd_budget",
    },
}

def main():
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    expected = os.environ.get("EXPECTED_SHA", head)
    print(f"Commit: {head}", flush=True)
    if head != expected:
        raise SystemExit(f"Wrong checkout: expected {expected}")
    print("Toolchain:", pathlib.Path("lean-toolchain").read_text().strip(), flush=True)
    compiler = [os.environ["LEAN_BIN"]] if os.environ.get("LEAN_BIN") else ["lake", "env", "lean"]
    version = subprocess.check_output(compiler + ["--version"], text=True).strip()
    print("Compiler:", version, flush=True)
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit("The compiler does not match the pinned Lean 4.33.1 toolchain")
    manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
    expected_mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    mathlib_root = os.environ.get("MATHLIB_ROOT", ".lake/packages/mathlib")
    actual_mathlib = subprocess.check_output(
        ["git", "-C", mathlib_root, "rev-parse", "HEAD"], text=True).strip()
    print("Mathlib:", actual_mathlib, flush=True)
    if actual_mathlib != expected_mathlib:
        raise SystemExit(f"Wrong Mathlib commit: expected {expected_mathlib}")
    failures = []
    total = 0
    for filename in FILES:
        source_bytes = pathlib.Path(filename).read_bytes()
        source = source_bytes.decode("utf-8")
        committed_bytes = subprocess.check_output(["git", "show", f"{head}:{filename}"])
        if source_bytes != committed_bytes:
            failures.append(f"{filename}: working file differs from the named commit")
            continue
        names = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$", source, re.M)
        print(f"\nFILE {filename} SHA256 {hashlib.sha256(source_bytes).hexdigest()}", flush=True)
        if set(names) != EXPECTED_DECLARATIONS[filename] or len(names) != len(EXPECTED_DECLARATIONS[filename]):
            failures.append(f"{filename}: axiom audit declaration set changed")
        output = pathlib.Path(".lake/build/lib/lean") / pathlib.Path(filename).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        child_env = dict(os.environ)
        child_env["LEAN_PATH"] = str(pathlib.Path(".lake/build/lib/lean").resolve()) + os.pathsep + child_env.get("LEAN_PATH", "")
        process = subprocess.run(
            compiler + ["-j1", "-DwarningAsError=true", "-DautoImplicit=false", "-o", str(output), filename],
            env=child_env,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600
        )
        print(process.stdout, flush=True)
        if process.returncode:
            failures.append(f"{filename}: Lean exit {process.returncode}")
            continue
        for name in names:
            pattern = re.escape("'" + name + "'") + r"\s+depends on axioms:\s*\[([^\]]*)\]"
            match = re.search(pattern, process.stdout, re.S)
            empty = "'" + name + "' does not depend on any axioms"
            if match:
                axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
                if not axioms <= ALLOWED:
                    failures.append(f"{name}: disallowed axioms {sorted(axioms - ALLOWED)}")
                    continue
            elif empty not in process.stdout:
                failures.append(f"{name}: missing axiom output")
                continue
            total += 1
    if failures:
        print("\nCERTIFICATION FAILED", *failures, sep="\n", flush=True)
        return 1
    print(f"\nCERTIFIED {total} named declarations at {head}", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
