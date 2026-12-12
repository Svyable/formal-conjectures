"""Fail closed on missing declarations or nonstandard transitive axioms."""
import pathlib
import re
import sys

EXPECTED = [
    "twoPierceable_empty",
    "TwoPierceable.mono",
    "coversPair_twoPierceable",
    "twoPierceable_iff_pair",
    "PairCodegreeLE.mono",
    "eq_of_many_common_edges",
    "card_le_star_add_star",
    "pair_contains_center",
    "commonVertex_of_local",
    "twoPierceable_of_large_star",
    "star_card_le_of_not_twoPierceable",
    "twoPierceable_of_boundedCodegree",
    "twoPierceable_of_codegree_two",
    "extremal_star_card_le",
    "Nine.degree_four",
    "Nine.pairCodegree_two",
    "Nine.codegree_two_attained",
    "Nine.edge_size_eight",
    "Nine.edge_separation",
    "Nine.pair_at_missing",
    "Nine.locally_eight",
    "Nine.not_twoPierceable",
    "Nine.sharp_obstruction",
    "Nine.local_iff",
    "codegreeTwoCutoff_iff",
    "difference_eq_zero_of_signedEnergy_eq_zero",
    "switching_of_signedEnergy_eq_zero",
    "signedEnergy_eq_twice_quadratic",
    "signedEnergy_eq_zero_of_kernel",
    "switching_of_signedLaplacian_kernel",
    "exists_nonzero_signedLaplacian_kernel_iff"
]
text = pathlib.Path(sys.argv[1]).read_text()
matches = re.findall(
    r"'Erdos644\.Codegree\.([^']+)' depends on axioms: \[([^\]]*)\]", text
)
matches += [(name, "") for name in re.findall(
    r"'Erdos644\.Codegree\.([^']+)' does not depend on any axioms", text
)]
observed = [name for name, _ in matches]
if sorted(observed) != sorted(EXPECTED):
    raise RuntimeError(f"Unexpected or missing axiom records: {observed!r}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in matches:
    actual = {a.strip() for a in axioms.split(",") if a.strip()}
    if not actual <= allowed:
        raise RuntimeError(f"Unexpected axioms for {name}: {actual - allowed}")
print(f"PASS: {len(matches)} exact declarations, standard axioms only")
