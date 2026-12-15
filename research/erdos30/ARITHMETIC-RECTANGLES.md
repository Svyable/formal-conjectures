# Arithmetic rectangle rigidity (Cook continuation)

## Scope and pinned frontier

Target remains the intermediate upper bound below 2 sqrt(2)/3, not the
full two-sided Erdős #30. Existing concrete ownership interface:
Svyable/unsolved-math-lab at 13c3ad2, research/sidon-three-defect/
OWNED-OVERLAP-MATCHING.md and FORCED-WINDOW-FUNCTIONAL.md.
The latter documents the pair-law obstruction and forced escaped ledger.
These are research inputs, not imported theorems.

Given a list A with actual Sidon sum uniqueness, an edge has four marks
a < x < y < b in A and satisfies x+a+N=y+b. Here a,b are actual left/right
endpoint coordinates, not reflected offsets. No arbitrary graph or
abstract Sidon proposition is assumed.

## Kernel-checked arithmetic advance

* two_step_signature: for two composable edges, the pair of left-label
  and right-label sums uniquely determines both ordered rows, including
  outer and middle vertices. No scale restriction.
* fixed_outer_left_sum / fixed_outer_right_sum: with fixed outer vertices,
  either side's label sum determines the midpoint.
* rectangle_four_sum: four owned seams on a distinct two-by-two endpoint
  label rectangle force y11+y22+x12+x21=y12+y21+x11+x22, with the maximum
  of y11,y22 absent from the opposite side.
* same_left_disjoint / same_right_disjoint: same-coordinate intersections
  are excluded for distinct rows sharing an endpoint label.
* rectangle_no_both_chains: opposite diagonals cannot BOTH be composable
  directed two-step paths, in either orientation.

Written consequence (multiset cancellation itself not separately Lean
formalized): in the four-sum equality only an internal chain of one
diagonal can cancel a term. Cross-diagonal source/source and target/target
matches are excluded by the disjointness results; own-row x=y is impossible;
each diagonal has at most one oriented chain by strict increase, and both
diagonals cannot chain. Hence after cancelling common terms, the remaining
identity is an irreducible three- or four-sum equality, not a two-sum
equality or trivial permutation. This is an arithmetic restriction even for
disjoint owner edges.

## From dense ownership to forced higher-order collisions (written)

Let l,r be the endpoint class sizes, E the number of OWNED escaped
seam labels (not merely escaped labels, and not an abstract edge count
without an actual A). Each (a,b) has at most one owner. In the bipartite
label graph, let P count wedges at right vertices and Q count rectangles.
For l>=2,r>=1, Cauchy--Schwarz gives

    P >= E^2/(2r) - E/2
    Q >= P^2/(2 binom(l,2)) - P/2.

Thus when l,r grow, l,r = Theta(sqrt(m)), and E >= delta*l*r for a
fixed delta>0, Q = Omega(m^2). Each rectangle produces the certified
nontrivial bulk relation; the ordered eight-coordinate record identifies
the four label rows by same_owner. This does NOT imply Omega(m^2)
different numerical sum values. The count lemma and asymptotic transfer
are written, not kernel-certified. For the existing forced escaped ledger
one still needs control of unowned distances before asserting density of
owned labels.

Highest-leverage remaining arithmetic gap: bound the capacity of these
labelled, short-gap, irreducible relations in a near-extremal Sidon middle,
with the same owners across scales, or construct an arithmetic-compatible
control that kills this route. Generic four-sum energy is too coarse.
A directed path restriction alone is not sufficient: the forced escaped
edge count can be carried by a matching with no paths. The disjoint
rectangle fixture confirms the stronger relation is not by itself a
contradiction either. No uniform D-gap, profile transfer, or coefficient
improvement is claimed.

## Replay

Standalone Lean 4.35.0-rc2, cached Mathlib pin
065356127b1dc0016f66b7283ce0ce2c4055aa55; SeamPath imports only core Omega.
Commands from the appropriate environment:

    lean -DwarningAsError=true research/erdos30/SeamPath.lean
    lake env lean -DwarningAsError=true /absolute/path/EndpointOwnership.lean
    python3 research/erdos30/seam_path_regression.py

Both final Lean invocations exited zero, no warning, no sorryAx in printed
axioms. EndpointOwnership uses Mathlib and was repaired by making the
product notation rewrite explicit. See replay logs and SHA256 file.
The first SeamPath check failed solely on an unused-binder lint; retained
in attempts/. The earlier endpoint check failed on the product rewrite
and is also retained. The repo main uses 4.33.1; compatibility and
independent external replay are not established.

Exact regression: 2036 exhaustive cases (interval lengths 1..13), 130
owned edges, no paths or rectangles in that small corpus; additionally
two explicit Sidon fixtures at N=10000 verify a disjoint rectangle
(4 edges, 1 irreducible four-sum) and a composable diagonal (4 edges,
1 path, 1 irreducible three-sum). Do not treat finite testing as
asymptotic evidence.
