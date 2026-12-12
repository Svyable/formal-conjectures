# Sharp edit stability for finite pair-capacity families

Status: unconditional written argument and complete Lean proof candidates. The finite
capacity-completion module and column-geometry module compiled locally with warnings
treated as errors. The complete graph theorem, sharpness witness, transitive axiom audit,
and independent replay remain **unverified**. The execution environment went offline;
GitHub returned no workflow runs for either push or pull-request events at the latest
queried code revision, f4e13b78f64928defbc77a1a624ba49171f3df19.

This is a separately named stability variant related to Erdős #1008. Its parent extremal
edge bound is known. Novelty is provisional: the focused search located no identical
sharp edit theorem, but that does not establish priority. AI-assisted research under
Apache-2.0; no external source code copied. No Palomar registration or upstream solved
status is claimed.

## Exact target

Let A be a nonempty finite left vertex set of size r and I a finite set of s column
labels. Let lam be a nonnegative integer and B = lam * choose(r, 2). Assume s >= B.
For C : I -> Finset A, suppose every two-element subset of A is contained in at most
lam columns. Set Delta = s + B - sum_i |C_i|.

There exists R on the **same labels** such that:

1. Every pair occurs exactly lam times.
2. Every column has size one or two.
3. The edge count is s + B.
4. The labelled symmetric-difference distance satisfies
   d(C,R) <= Z + 3 U + 7 T <= 7 Delta.

Here Z is the number of empty columns, Q = sum_i choose(|C_i|,2),
U = B-Q, T = sum_i choose(max(|C_i|-1,0),2), and
D = sum_i max(|C_i|-2,0). All arithmetic quantities are nonnegative.
The Lean argument supplies an arbitrary vertex v : A for filling empty columns.

For lam >= 1 this is the incidence model for exclusion of an **oriented**
K_{2,lam+1}, with its two-vertex side in A. For lam > 1 the orientation matters.
The theorem does not silently prohibit the reversed orientation.

Main declarations in namespace Erdos1008Repair:

- exists_componentwise_repair
- exists_seven_edit_repair

These are complete candidates with only intrinsic hypotheses. They do not assume the
defect identity, capacity completion, or an unproved extremal theorem.

## Backwards proof and mechanism

The apex asks for an extremizer close to the original labelled graph. Extremizers in
this range consist of B pair columns and s-B singleton columns. The bridge is a finite
assignment theorem: complete a partially occupied family of slots to prescribed fibre
capacities while preserving all occupied slots.

The local identity
1 + choose(d,2) = d + [d=0] + choose(max(d-1,0),2)
gives Delta = Z+T+U. Also D <= T.

Trim each column to at most two of its original incidences. This deletes exactly D
edges, preserves pair feasibility, and preserves which columns are empty. The trimmed
family has Q-T-D pair columns, so its missing pair occurrences total U+T+D.

There are enough free columns because s >= B. Encode each pair column as a pair label,
apply exists_capacity_completion, and realize each newly assigned pair in its column.
Replacing a singleton costs at most three edits; a leftover empty column costs one.
Thus the trimmed-to-final distance is at most 3(U+T+D)+Z. Add the D trimming edits:

d(C,R) <= Z+3U+3T+4D <= Z+3U+7T <= 7 Delta.

All pair capacities are saturated, all columns are nonempty of size at most two, and
the resulting edge count is s+B.

The capacity theorem permits heterogeneous capacities. The graph theorem in this
branch specializes it to the uniform capacity lam; it does not claim a certified
heterogeneous graph extension.

## Sharpness and the falsifier

For r=4, s=6, lam=1, use the columns

{0,1,2}, {0,3}, {1,3}, {2,3}, {3}, {3}.

Each pair appears once and the edge count is 11, so Delta=1. Every feasible twelve-edge
target on these labels consists of six pair columns. Its row at vertex 3 has degree at
most three, whereas the initial row has degree five. At least two edges at vertex 3
must be deleted. The triple column forces a separate deletion. At least three deletions
and four additions are therefore necessary: distance >= 7.

The target
{0,1}, {0,3}, {1,3}, {2,3}, {0,2}, {1,2}
attains distance seven. This refutes a universal six-edit bound and proves that seven
is the optimal universal coefficient, once the complete formal candidate is checked.

SharpWitness.lean proves the universal lower bound over all feasible targets by a
row-degree argument, not by enumerating target families. Its main declarations are:

- sharp_witness_lower_bound
- sharp_witness_attained
- sharp_witness_exact
- sharp_witness_no_six

A written extension gives sharpness for every r>=4, lam>=1 and s>=B. Begin with one
triple on vertices 0,1,2; include lam copies of each pair except only lam-1 copies for
the three pairs of that triple; fill the remaining columns with singleton {3}.
Its deficit is one and its row at vertex 3 exceeds every extremizer's possible degree
by two. The same three-deletion obstruction applies. This parameterized sharpness
extension is not currently formalized; the fixed four-vertex witness already suffices
for optimality of the universal constant.

## First theorem: finite capacity completion

For finite label and slot types, an assignment f : slots -> Option labels, and
cap : labels -> Nat, suppose each fibre of f has size at most cap and
sum cap <= number of slots. Then exists_capacity_completion constructs an extension g
which preserves every existing some-label assignment, has every fibre exactly at
capacity, and changes exactly sum cap - occupied(f) slots.

CapacityCompletion.lean compiled locally at source blob
73d268d0f58d44fe356e14ae3f8760fcfe40fc76 with Lean 4.33.1 and warnings as errors.
ColumnGeometry.lean also compiled before the environment outage.
A transitive axiom audit was attempted but did not complete; local compile success is
not being promoted to a completed submission certificate.

## Bridge ledger

| Source premise | Target counterpart | Current evidence |
| --- | --- | --- |
| Each label fibre is at most its capacity | Each trimmed pair occurs at most lam times | Repair.lean candidate |
| Total requested capacity fits the slots | B <= s | Intrinsic target hypothesis |
| Preserve existing occupied slots | Retain every trimmed pair column | CapacityCompletion compiled; composition candidate |
| Exact newly occupied count | U+T+D | Defect and Repair candidates |
| At most three edits per new pair column | Realize a pair in a free column | CompletionGeometry candidate |
| D <= T and Delta=Z+T+U | Convert local costs to seven times deficit | Defect candidate |
| Extremizer has only pair columns at s=B | Bound row 3 by its three pair fibres | Defect and SharpWitness candidates |

The graph proof inherits the plan of the compiled capacity lemma, not its certification
status. Every bridge still requires the complete connected build and axiom audit.

## Build and exact wall

Pinned toolchain: leanprover/lean4:v4.33.1.
Pinned Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474.
Run from the repository root:

```bash
lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.Card Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum
bash research/Erdos1008/check.sh
```

The check script builds all seven modules sequentially with warnings as errors, checks
the exact declarations, requests seventeen transitive axiom reports, and runs the finite
Python checker. verify_axioms.py rejects missing reports or any axiom outside propext,
Classical.choice and Quot.sound. It uses explicit runtime checks, so optimization does
not remove the audit.

Remaining wall:

1. Compile Defect, CompletionGeometry, Repair and SharpWitness successfully.
2. Resolve any remaining elaboration or linter failures; do not weaken the statement.
3. Pass all seventeen axiom reports and the finite checker.
4. Replay independently at the same immutable code revision.
5. Investigate the missing GitHub workflow trigger and obtain an actual run.
6. Complete a broader exact-statement novelty review before asserting priority.

Defect verification retries were killed with exit 247 without Lean diagnostics.
A later attempt to obtain basic toolchain diagnostics stalled as the environment
disconnected. Static review corrected realization unfolding, unused section instances,
and cardinality rewrites that could target the wrong subexpression. Those corrections
and the sharpness candidate are committed but not compiler-verified.

No mathematical oracle, conditional conjecture, custom axiom, sorry, admit, or
native_decide was introduced. This source inspection is not a substitute for
the pending transitive axiom audit.

## Computational evidence

The existing normal-mode Python checker covers 2,359 exhaustive feasible inputs,
36 parameterized sharp-family inputs, all 720 labelled pair extremizers for the fixed
witness, and a below-threshold negative control. Those checks were reported in the
preceding research stage; they were not rerun after the environment failed in this
formalization stage. Do not count python -O as a replay: the mathematical checker uses
assert statements. These finite tests are not a proof of the universal theorem.

## Prior art and scope

- Erdős problem: https://www.erdosproblems.com/1008
- Chen, Horsley and Mammoliti, Exact values for some unbalanced Zarankiewicz numbers:
  https://arxiv.org/abs/2202.05507 and https://doi.org/10.1002/jgt.23068

The cited work supplies the classical extremal edge formula in the unbalanced range.
The research target here is the labelled repair estimate and its sharp coefficient.
A failed duplicate search does not establish novelty. Keep this research in the fork
and preserve the parent statement's existing status. External submission requires the
separate approval and certification gates documented in AGENTS.md.
