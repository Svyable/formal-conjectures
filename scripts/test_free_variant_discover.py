import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from subprocess import CompletedProcess

from free_variant_discover import discover, exact_title, search_prs


class DiscoveryTests(unittest.TestCase):
    def test_exact_not_child(self):
        name = "N.x.variants.foo"
        self.assertTrue(exact_title("proof: " + name, name))
        self.assertFalse(exact_title(name + ".R1", name))
        self.assertFalse(exact_title(name + "_extra", name))
        self.assertFalse(exact_title("Other." + name, name))

    def test_inventory_excludes_linked_and_proved(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "FormalConjectures" / "Books"
            folder.mkdir(parents=True)
            (folder / "a.lean").write_text("""namespace N
@[category research solved, AMS 11]
theorem x.variants.foo : True := by
  sorry
@[category research solved, AMS 11]
theorem x.variants.proved : True := by
  trivial
@[category research solved, formal_proof using lean4 at "url"]
theorem x.variants.linked : True := by
  sorry
@[category research open, AMS 11]
theorem x.variants.open_case : True := by
  sorry
end N
""")
            self.assertEqual(discover(root, ["Books"], {}),
                             [{"declaration": "N.x.variants.foo",
                               "path": "FormalConjectures/Books/a.lean"}])
            self.assertEqual(discover(root, ["Books"], {"N.x.variants.foo": {}}), [])

    @patch("free_variant_discover.subprocess.run")
    def test_empty_never_clear(self, run):
        run.return_value = CompletedProcess([], 0, "[]", "")
        self.assertEqual(search_prs("N.x")["status"], "needs_screening")

    @patch("free_variant_discover.subprocess.run")
    def test_failed_never_clear(self, run):
        run.return_value = CompletedProcess([], 1, "", "rate limited")
        self.assertEqual(search_prs("N.x")["status"], "search_failed")

    @patch("free_variant_discover.subprocess.run")
    def test_child_only_never_clear(self, run):
        run.return_value = CompletedProcess([], 0,
            '[{"title":"N.x.R1","url":"https://example.com","state":"merged"}]', "")
        self.assertEqual(search_prs("N.x")["status"], "needs_screening")


if __name__ == "__main__":
    unittest.main()
