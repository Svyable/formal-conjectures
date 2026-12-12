#!/usr/bin/env python3
"""Compile each research module and fail closed on its printed axiom closure."""
import hashlib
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

def main():
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    expected = os.environ.get("EXPECTED_SHA", head)
    print(f"Commit: {head}", flush=True)
    if head != expected:
        raise SystemExit(f"Wrong checkout: expected {expected}")
    print("Toolchain:", pathlib.Path("lean-toolchain").read_text().strip(), flush=True)
    failures = []
    total = 0
    for filename in FILES:
        source = pathlib.Path(filename).read_text()
        names = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$", source, re.M)
        print(f"\nFILE {filename} SHA256 {hashlib.sha256(source.encode()).hexdigest()}", flush=True)
        if not names:
            failures.append(f"{filename}: no axiom audit declarations")
        output = pathlib.Path(".lake/build/lib/lean") / pathlib.Path(filename).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        compiler = [os.environ["LEAN_BIN"]] if os.environ.get("LEAN_BIN") else ["lake", "env", "lean"]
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
