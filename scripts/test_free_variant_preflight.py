import json
import tempfile
import unittest
from pathlib import Path

from free_variant_preflight import DEFAULT_LEDGER, load_ledger, screen

class PreflightTests(unittest.TestCase):
    def test_known_exclusions(self):
        entries = load_ledger(DEFAULT_LEDGER)
        self.assertGreaterEqual(len(entries), 8)
        results = screen(entries, entries)
        self.assertGreaterEqual(sum(r["status"] == "existing_submission" for r in results), 7)
        self.assertGreaterEqual(sum(r["status"] == "contested" for r in results), 1)

    def test_unknown_and_duplicate(self):
        results = screen(["A.x", "A.x", "B.x"], {"A.x": {"status": "contested"}})
        self.assertEqual([r["status"] for r in results], ["contested", "needs_screening"])

    def test_same_suffix_does_not_collide(self):
        self.assertEqual(screen(["B.x"], {"A.x": {"status": "contested"}})[0]["status"],
                         "needs_screening")

    def test_invalid_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ledger.json"
            path.write_text(json.dumps({"schema_version": 1, "entries": {
                "A.x": {"status": "existing_submission", "evidence": "", "note": "claim"}
            }}))
            with self.assertRaises(ValueError):
                load_ledger(path)

if __name__ == "__main__":
    unittest.main()
