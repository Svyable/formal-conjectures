#!/usr/bin/env python3
"""Conservative exact-declaration exclusion filter, not a proof or availability oracle."""
import argparse
import json
from pathlib import Path

DEFAULT_LEDGER = Path(__file__).resolve().parents[1] / "research/free-variant-farm/exclusions.json"
STATES = {"existing_submission", "contested"}

def load_ledger(path):
    data = json.loads(Path(path).read_text())
    if data["schema_version"] != 1 or not isinstance(data["entries"], dict):
        raise ValueError("unsupported exclusion ledger")
    for name, entry in data["entries"].items():
        if "." not in name or entry["status"] not in STATES:
            raise ValueError(f"invalid exclusion: {name}")
        if not entry["evidence"].startswith("https://") or not entry["note"].strip():
            raise ValueError(f"missing provenance: {name}")
    return data["entries"]

def screen(names, entries):
    return [
        {"declaration": name, **entries.get(name, {
            "status": "needs_screening",
            "note": "No exclusion recorded; live checks and source verification still required."
        })}
        for name in dict.fromkeys(names)
    ]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("declarations", nargs="+", help="fully qualified Lean declaration names")
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER)
    args = parser.parse_args()
    if any("." not in name for name in args.declarations):
        parser.error("provide fully qualified declaration names")
    print(json.dumps(screen(args.declarations, load_ledger(args.ledger)), indent=2))

if __name__ == "__main__":
    main()
