# Bounded-codegree two-transversal research

## Exact target

For any finite indexed incidence family, if every pair of distinct vertices
is incident with at most d edges and every subfamily of at most
max(4*d+1,3*d+3) edges has a transversal of cardinality at most two,
then the whole family has such a transversal.

For d=2 the bound is nine. The explicit three-by-three-grid construction
in Codegree/Nine.lean has nine distinct nonempty edges of size eight,
on eighteen vertices. Every eight edges have a two-point transversal,
but the entire family does not. Together these statements establish the
sharp threshold h2(2)=9 once both modules compile and pass the axiom audit.

## Status at initial implementation commit

Lean proof candidates and a dedicated exact-commit CI workflow are included.
Certification is pending; a successful commit does not certify its proofs.
The local workspace went offline after exhausting its disk before compilation.
The GitHub workflow compiles the named target, prints the transitive axioms,
and rejects every axiom outside propext, Classical.choice and Quot.sound.
The full Erdős #644 conjecture and conference-matrix equivalence remain open
in this formal development. No novelty priority claim or Palomar submission.

## Definitions and proof plan

TwoPierceable uses a Finset witness of cardinality at most two. This handles
empty vertex types, empty edge families and singleton transversals correctly.
The generic proof permits repeated edge contents and does not assume uniformity.
The lower witness separately checks distinct contents and uniformity.

The upper proof forces the center of any star with at least 2*d+1 edges.
The outside edges then have a common point by a d+2 local intersection argument.
The same proof certifies that every remaining obstruction has degrees at most 2*d.

Codegree/SignedEnergy.lean replaces the maximum-coordinate argument in the
written conference proof by an exact identity: directed signed energy is twice
the signed-Laplacian quadratic form. Unit off-diagonal signs and a nonzero
kernel vector imply a vertex-sign switching; the converse also holds.
This is classical algebraic infrastructure, not an independent novelty claim.

## Hypothesis transport ledger

| Step | Source premise | Target obligation |
| --- | --- | --- |
| Incidence to forced center | Pair-codegree bound, local two-transversals | Upper.lean |
| Sharpness | Explicit nine labels and eighteen vertices | Nine.lean |
| Obstruction degree bound | d>=3, local cutoff4*d, no global transversal | extremal_star_card_le |
| Local witnesses to signed matrix | Complementary stars, distinct witnesses, four-cell counts | Not yet formalized |
| Matrix to signed kernel | A*1=0 and exact Gram entries | Not yet formalized |
| Signed kernel to switching | Unit signs, nonzero kernel vector | SignedEnergy.lean |
| Switching to conference matrix | Bordering and exact matrix identities | Not yet formalized |
| Arithmetic consequence h2(5)<=20 | Certified conference bridge plus order22 nonexistence | Not yet formalized |

## Prior art and source scope

- Original problem: https://www.erdosproblems.com/644
- Chelnokov and Dol'nikov, On transversals of quasialgebraic families of sets:
  https://arxiv.org/abs/1312.4110 . Distinguish edge-intersection bounds from
  the present dual pair-codegree bound. No identical result was located in
  the limited search; this is not a claim of original priority.
- Haemers and Parsaei Majd, Spectral symmetry in conference matrices:
  https://arxiv.org/abs/2004.05829 . Classical conference constructions and
  arithmetic restrictions are donors. No external proof code was copied.

## Replay

Use the root Lean4.33.1 and Mathlib revision from lake-manifest.json.

    lake --wfail build Codegree
    lake env lean -DwarningAsError=true research/free-variants/codegree/Codegree/Audit.lean > axiom-audit.txt
    python3 research/free-variants/codegree/audit.py axiom-audit.txt
    python3 research/free-variants/644_codegree_certificate.py
    python3 -O research/free-variants/644_codegree_certificate.py

The Python checks are computational regression evidence. They are separate from
kernel-checked Lean proofs; every check remains active under Python optimization.
