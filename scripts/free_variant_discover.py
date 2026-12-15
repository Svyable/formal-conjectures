#!/usr/bin/env python3
"""Inventory provisional solved variants and gather exact-name PR collision evidence.

This deliberately limited lexical scan is not a Lean parser. A negative,
truncated or failed search never establishes availability. No write to the
ledger is performed by this tool.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
import subprocess
from pathlib import Path

from free_variant_preflight import DEFAULT_LEDGER, load_ledger

COLLECTIONS = ("LittProblems", "Kourovka", "Books", "Other", "HilbertProblems",
               "GreensOpenProblems")
DECL = re.compile(
    r"^@\[category research solved[^\]]*\]\s*\n"
    r"theorem\s+([\w.]+)\b"
    r"(?:(?!^\s*(?:@\[|theorem\b|def\b|end\b|/--)).)*?"
    r":= by\s+sorry\b",
    re.M | re.S,
)
NAMESPACE = re.compile(r"^namespace\s+([\w.]+)\s*$", re.M)


def discover(root, collections, entries):
    leads = []
    for collection in collections:
        for path in sorted((root / "FormalConjectures" / collection).rglob("*.lean")):
            source = path.read_text()
            namespaces = NAMESPACE.findall(source)
            # Skip files with ambiguous namespace structure instead of guessing.
            if len(namespaces) != 1:
                continue
            for match in DECL.finditer(source):
                name = match[1]
                if ".variants." not in name or "formal_proof" in match[0].split("theorem", 1)[0]:
                    continue
                full = namespaces[0] + "." + name
                if full not in entries:
                    leads.append({"declaration": full, "path": str(path.relative_to(root))})
    return leads


def exact_title(title, name):
    # A child/reduction suffix (e.g. .R1.H2) is not an exact target.
    return re.search(r"(?<![\w.])" + re.escape(name) + r"(?![\w.])", title) is not None


def search_prs(name, limit=30):
    command = ["gh", "search", "prs", '"' + name + '"', "--limit", str(limit),
               "--json", "title,url,state"]
    try:
        proc = subprocess.run(command, capture_output=True, text=True, timeout=25)
        if proc.returncode:
            return {"status": "search_failed", "error": proc.stderr.strip()}
        matches = json.loads(proc.stdout)
    except (OSError, subprocess.TimeoutExpired, ValueError) as exc:
        return {"status": "search_failed", "error": str(exc)}
    exact = [item for item in matches if exact_title(item["title"], name)]
    return {"status": "collision_candidate" if exact else "needs_screening",
            "exact_title_matches": exact, "returned": len(matches),
            "possibly_truncated": len(matches) >= limit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=DEFAULT_LEDGER.parents[2])
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER)
    parser.add_argument("--search", type=int, default=0, help="query first N leads (max 25)")
    args = parser.parse_args()
    if not 0 <= args.search <= 25:
        parser.error("--search must be between 0 and 25")
    leads = discover(args.root, COLLECTIONS, load_ledger(args.ledger))
    batch = leads[:args.search]
    with ThreadPoolExecutor(max_workers=3) as executor:
        for lead, result in zip(batch, executor.map(search_prs, [x["declaration"] for x in batch])):
            lead["github"] = result
    print(json.dumps(leads, indent=2))


if __name__ == "__main__":
    main()
