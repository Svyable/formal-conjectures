"""Check every named declaration and reject undeclared proof dependencies."""
import pathlib
import re
import sys

audit = pathlib.Path("Audit.lean").read_text()
expected = re.findall(r"^#print axioms (\S+)$", audit, re.M)
text = pathlib.Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
empty = re.findall(r"'([^']+)' does not depend on any axioms", text)
found = [name for name, _ in reports] + empty
assert len(found) == len(set(found)), "duplicate axiom reports"
assert set(found) == set(expected), (set(expected) - set(found), set(found) - set(expected))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, group in reports:
    assert {x.strip() for x in group.split(",") if x.strip()} <= allowed, (name, group)
assert "sorryAx" not in text
for path in pathlib.Path("SidonMoment").glob("*.lean"):
    source = path.read_text()
    assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", source, re.M), path
print(f"{len(expected)} named targets: standard foundational axioms only")
