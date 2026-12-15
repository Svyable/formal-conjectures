# Bounded-codegree two-transversal research

## Exact result

For every natural number r, CodegreeTwoCutoff r holds if and only if 9 <= r.
Here CodegreeTwoCutoff r says that every finite indexed incidence family with
pair-codegree at most two has a transversal of cardinality at most two whenever
each subfamily of at most r edges has such a transversal. This is the precise
minimal-cutoff formulation of h2(2)=9, proved in Codegree/Threshold.lean.

The general theorem in Upper.lean is unconditional: pair-codegree at most d and
local two-transversals through max(4*d+1,3*d+3) imply a global two-transversal.
No uniformity, finite vertex type, nonempty vertex type, or matrix-existence
assumption is needed. For d>=2, the cutoff simplifies to 4*d+1.

The explicit three-by-three-grid construction in Nine.lean has nine distinct
nonempty edges of size eight on eighteen vertices. Each vertex meets four edges,
pair-codegree is exactly two, and the family satisfies precisely the local
cutoffs r<=8. It has no global two-transversal.

## Verification status

The proof-only target compiles with Lean 4.33.1 and warnings treated as failures.
All 31 public theorem declarations have been inspected with #print axioms and
depend only on propext, Classical.choice, and Quot.sound. There are no sorry
holes, custom axioms, or native_decide calls in this target.

The initial candidate commit 5a6b4d95db3b4786c19c4519e572310e1ce79c0a did not
compile. The corrected source and the new exact-threshold wrapper belong to
this follow-up. The full exact-revision replay is performed after committing;
its revision and hashes are reported in the PR. The hosted workflow is supplied,
but local build success does not assert a hosted CI run.

The original Erdős #644 statement, full conference-matrix equivalence, and
general finite-field construction are outside this formal closure. No
mathematical priority claim or Palomar submission is made.

The recorded report and logs for proof revision 90f7dbd are in
[evidence/90f7dbd/verification.json](evidence/90f7dbd/verification.json).
A subsequent evidence-only commit is replayed independently before reporting
its status; the report includes the exact proof-input fingerprint.

## Geometry before terminology

A star is the set of edge labels containing one vertex v. If a star has
2*d+1 labels, two vertices different from v can cover at most 2*d of them.
Thus any covering pair must contain v.

Add at most d+2 edges outside that star. The other member of the covering pair
must meet them all. Any d+1 such edges identify their common vertex uniquely:
two different common vertices would exceed the pair-codegree bound. Adding
each further edge forces it through the same vertex.

Starting from a covered local family of 4*d+1 edges guarantees a star of
2*d+1. The second count needs 3*d+3 edges, producing the maximum in the bound.
For d=2, both counts are nine.

## Hypothesis transport ledger

| Step | Exact premises | Formal status |
| --- | --- | --- |
| Incidence to forced center | Pair-codegree <=d; star cardinality >2*d | pair_contains_center |
| Local to global | Pair-codegree <=d; local cutoff max(4*d+1,3*d+3) | twoPierceable_of_boundedCodegree |
| Exact cutoff nine | Universal upper bound; explicit local-eight obstruction | codegreeTwoCutoff_iff |
| Obstruction degree bound | d>=3; local cutoff4*d; no global transversal | extremal_star_card_le |
| Local witnesses to signed matrix | Complementary stars; distinct witnesses; exact four-cell counts | Not yet formalized |
| Matrix to signed kernel | A*1=0; exact Gram entries; nonzero left-kernel transport | Not yet formalized |
| Signed kernel to switching | Unit off-diagonal signs; nonzero kernel vector | exists_nonzero_signedLaplacian_kernel_iff |
| Switching to conference matrix | Bordering and exact matrix identities | Not yet formalized |
| Arithmetic consequence h2(5)<=20 | Certified conference bridge; order22 nonexistence | Not yet formalized |

SignedEnergy.lean proves an exact directed-energy identity without a symmetry
assumption. A nonzero complete signed-Laplacian kernel is equivalent to
sigma(i,j)=s(i)*s(j), where each s(i)^2=1. This is supporting classical
algebraic infrastructure; its certification does not cross the unproved
incidence-to-Gram steps.

## Falsifiers and computational replay

The Lean nine-edge construction falsifies every proposed universal cutoff <=8.
The Python checker independently verifies the Fano witness, the nine-edge
witness, and prime-field witnesses with 13,17,29,37,41 edge labels. It rejects
five invalid incidence certificates and checks two failures of the signed
bridge when a substantive premise is removed. All checks remain active with
Python optimization enabled.

The verification runner also rejects three damaged axiom reports: one missing
declaration, one duplicated declaration, and one report containing sorryAx.
These are gate tests, not additional mathematical proofs.

## Prior art and scope

- Original problem: https://www.erdosproblems.com/644
- Chelnokov and Dol'nikov, On transversals of quasialgebraic families of sets:
  https://arxiv.org/abs/1312.4110 . Their Definition 6 {1,d+1} property matches
  bounded pair-codegree; their main [d,1] edge-intersection theorem is a
  different constraint for d>=2. No identical result was located in the
  limited search. Original priority remains unestablished.
- Haemers and Parsaei Majd, Spectral symmetry in conference matrices:
  https://arxiv.org/abs/2004.05829 . Conference constructions and arithmetic
  restrictions are classical donors. No external proof code was copied.

## Replay at a clean revision

Use root Lean 4.33.1 and the Mathlib revision in lake-manifest.json. Fetch the
required cached modules using their module names:

    lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Fin Mathlib.Data.Fintype.Prod Mathlib.Data.Real.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring

Then, from a clean checkout:

    python3 research/free-variants/codegree/verify.py /tmp/codegree-evidence --fresh

The runner rebuilds only the Codegree artifacts, checks all named axioms,
replays both certificate modes, and records the exact git SHA, input SHA-256
hashes, compiler revision, Mathlib revision, command exits, and log hashes.
It fails if the revision or any proof input changes during the replay.
