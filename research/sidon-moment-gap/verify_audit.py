"""Require the declared axiom audit to contain exactly the expected results."""
import pathlib
import re
import sys
text = pathlib.Path(sys.argv[1]).read_text()
groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text)
none = text.count("does not depend on any axioms")
assert len(groups) + none == 12, text
allowed = {"propext", "Classical.choice", "Quot.sound"}
for group in groups:
    assert {x.strip() for x in group.split(",") if x.strip()} <= allowed, group
assert "sorryAx" not in text
for path in pathlib.Path("SidonMoment").glob("*.lean"):
    source = path.read_text()
    assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", source, re.M), path
print("12 named targets: standard foundational axioms only")
