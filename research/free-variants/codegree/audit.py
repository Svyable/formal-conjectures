"""Fail closed on missing declarations or nonstandard transitive axioms."""
import pathlib
import re
import sys

EXPECTED = ["twoPierceable_of_boundedCodegree","twoPierceable_of_codegree_two","extremal_star_card_le","Nine.degree_four","Nine.pairCodegree_two","Nine.edge_size_eight","Nine.edge_separation","Nine.locally_eight","Nine.not_twoPierceable","Nine.sharp_obstruction","switching_of_signedLaplacian_kernel","exists_nonzero_signedLaplacian_kernel_iff"]
text = pathlib.Path(sys.argv[1]).read_text()
matches = re.findall(r"'Erdos644\.Codegree\.([^']+)' depends on axioms: \[([^\]]*)\]", text)
observed = [name for name, _ in matches]
if sorted(observed) != sorted(EXPECTED):
    raise RuntimeError(f"Unexpected or missing axiom records: {observed!r}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in matches:
    actual = {a.strip() for a in axioms.split(",") if a.strip()}
    if not actual <= allowed:
        raise RuntimeError(f"Unexpected axioms for {name}: {actual - allowed}")
print(f"PASS: {len(matches)} exact declarations, standard axioms only")
