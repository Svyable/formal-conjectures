# Sharp edit stability for the Folkman / Zarankiewicz extremal family

Status: unconditional written proof, computational checks locally, Lean arithmetic interface candidate only (not built). New statement relative to FC 1008, not a resolution of the already-solved main problem. Novelty provisional. AI-assisted research, not registered; do not submit upstream or Palomar without approval.

## Theorem

Let r>=2, lambda>=1 and s>=lambda*binom(r,2). A labeled family of s subsets C_i of [r] has pair multiplicities at most lambda (equivalently its incidence graph contains no oriented K_{2,lambda+1}). Set B=lambda*binom(r,2) and Delta=s+B-sum_i |C_i|. There is a family C'_i on the same labels, satisfying the same pair capacity, with sum |C'_i|=s+B and sum |C_i symmetric_difference C'_i| <= 7 Delta. The constant 7 is optimal for every r>=4, lambda>=1 and s>=B.

## Proof

Set Z=#empty columns, T=sum_{d_i>=3} binom(d_i-1,2), U=B-sum_i binom(d_i,2), D=sum_i max(d_i-2,0). The local degree identity gives Delta=Z+T+U, and D<=T. Trim each column of size >=3 to any two of its members, deleting D edges. No pair capacity is exceeded. There remain U+T+D missing pair occurrences, since each trimmed column loses binom(d_i,2)-1 units. The number of columns now of size at most one is at least this number: writing q for the number of pair columns, s-q>=B-q=U+T+D. Assign each missing pair occurrence to a distinct such column, replacing its singleton if necessary (at most one deletion). Fill the remaining empty columns with an arbitrary singleton. All pair capacities are saturated, all columns nonempty of size <=2. Thus the final edge count is s+B. The number L of deletions during the procedure is at most D+U+T+D. The symmetric difference is at most Delta+2L <= Z+3U+3T+4D <= Z+3U+7T <=7Delta.

## Sharpness

Choose left vertices 0,1,2,3. Start with one triple {0,1,2}; for each pair include lambda copies, except for the three contained in the triple include lambda-1 copies. Fill the remaining s-(B-2) columns with singleton {3}. The graph is feasible, Delta=1. Any extremizer has each pair exactly lambda times, no column of size >2, and s-B singletons (by the identity). The initial degree of vertex 3 is lambda*(r-1)+s-B+2, but the final degree is at most lambda*(r-1)+s-B. Hence at least two distinct edges incident to 3 are removed, as well as at least one edge in the triple column (disjoint). At least three deletions and four additions are necessary. The upper bound yields equality. This includes r=4,s=6,lambda=1 and the original Folkman scale s=r^2,lambda=1.

## Exact wall

Formalize pair incidence double counting, the degree defect identity, the injection from missing pair tokens into low-degree columns, and exact symmetric-difference accounting. RepairBudget.lean is only the numerical implication; it is not the graph theorem. No compiled proof or independent novelty review yet. Run python3 research/Erdos1008/test_repair.py; lake env lean research/Erdos1008/RepairBudget.lean on pinned Lean/Mathlib v4.33.1; audit #print axioms and require only standard axioms. No admissions or native_decide. A subsequent standalone graph theorem must be compiled and audited before any registration.

## Prior art and provenance

Erdos #1008 (https://www.erdosproblems.com/1008); FC 1008 records the known Folkman edge bound, not this repair theorem. Chen, Horsley, Mammoliti, Exact values for some unbalanced Zarankiewicz numbers, https://doi.org/10.1002/jgt.23068 and https://arxiv.org/abs/2202.05507, gives the classical extremal formula in this range. Independently derived repair argument; no external source code copied. Focused search did not establish a duplicate, but does not establish priority. This research branch follows repository Apache-2.0 licensing. No changes to upstream statements.
