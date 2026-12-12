# Collision ledger: independent written-proof candidates

Date: 2026-12-12. Svyable research branch. AI-assisted derivations; novelty not certified. Apache-2.0. No external proof code copied.

## Definitions

For finite A of integers, let D(A)=binom(|A|+1,2)-|A+A|, counting unordered representations with repetitions allowed. Let R_A(d)=|{x in A:x+d in A}| for d>0.

## T1: Popular shift obstruction (Erdos 840)
D(A) >= binom(R_A(d),2). Select the representation with largest smaller summand as canonical for each sum. For each x<y in the starts set, (x,y+d) has the same sum as the sorted pair (y,x+d), whose smaller summand exceeds x. Thus (x,y+d) is noncanonical. These pairs are distinct for distinct x,y. Counting noncanonical pairs proves the inequality. In particular max_d R_A(d)=o(|A|) in quasi-Sidon families.

## T2: Signed layer ledger (Erdos 840)
Let A be the disjoint union of A_i=c_i+sigma_i B_i, sigma_i in {-1,1}, with finite integer seeds B_i. Set r_ij=|B_i intersect B_j|. Then D(A) >= sum over same-sign i<j binom(r_ij,2) + sum over opposite-sign i<j max(r_ij-1,0).

Partition unordered representations by their unordered layer pair. In a same-sign cross block each distinct x,y from the seed intersection gives two distinct representations by swapping x,y; these pairs of representations are disjoint across unordered x,y. In an opposite-sign cross block all common diagonal seed choices give the same sum. Hence each block has at least its stated deficit. The global image is a union of block images, so global deficit is at least the sum of block deficits.

For a common nonempty Sidon seed B of size m and p positive and q negative copies, equality holds if centers are sufficiently separated with distinct unordered pair sums. The lower bound is [binom(p,2)+binom(q,2)]binom(m,2)+pq(m-1). For fixed p+q=k>=3, the asymptotic relative deficit is at least 1/9 (minimum at k=3). Thus three or more full disjoint copies of one seed cannot be quasi-Sidon. The main conjecture is not settled.

## T3: One repeated sum difference fingerprint (Erdos 864)
Suppose exactly one sum s is repeated, t>=2 is its unordered representation count, and delta is 1 if the diagonal (s/2,s/2) exists and 0 otherwise. Then every positive difference has multiplicity at most 2. Indeed three starts x<y<z for a fixed d generate three distinct repeated sums x+y+d,x+z+d,y+z+d, using T1's local witness.

The number Q of differences with multiplicity 2 equals 2 binom(t,2)-delta(t-1). For two distinct representations a+d=b+c=s with a<b<=c<d, the corresponding repeated differences are b-a=d-c and c-a=d-b; they coincide iff b=c. Conversely two starts for a repeated difference determine the two colliding sum representations. Since no difference has three starts, each label is counted once across distinct representation pairs. There are t-1 pairs involving the diagonal if it exists.

Let k=|A| and h in [1,k-1], and M=kh-h(h+1)/2. Among pairs with index gap at most h in sorted A there are at least L=max(0,M-Q) distinct positive differences, whose sum is at least L(L+1)/2. The sum of all these distances is at most diam(A) h(h+1)/2 by telescoping each index gap. Thus L(L+1)<=diam(A)h(h+1). In particular if t=o(k) along a family with k tending to infinity, choose h=o(k), h tending to infinity, and Q=o(kh); this gives k<=(1+o(1))sqrt(diam(A)). Any family exceeding the Sidon constant must have a macroscopic repeated-sum fiber. No claim of priority or of the sharp 864 constant.

## T4: Perfect-difference-set anchor deletion (Erdos 44/707 related cyclic variant)
Let D be a perfect directed difference set in a finite cyclic group, with m elements. For every anchor a not in D, if B subset D and B union {a} has unique directed nonzero differences, then |D minus B|>=ceil(m/4).

For each b in D, a-b is nonzero; let x,y in D be the unique ordered pair x-y=a-b. Then a+y=b+x. The y is different from b and x (otherwise a belongs to D), so retaining b,x,y makes two distinct unordered sum representations, equivalently a repeated directed difference. Each b occurs once in the first role, each x at most once in the second role (symmetry and uniqueness), and each y at most twice in the third role (unique unordered sums of D). Every removed element can therefore hit at most four of the m ordered witnesses. Hence at least ceil(m/4) deletions. This is cyclic, not an integer interval extension theorem.

The unordered witness hyperedges have vertex degree at most two: each element occurs in exactly one orbit of the involution b->x, and as y in at most one orbit. In the intersection graph of these hyperedges, minimum deletion to eliminate collisions involving one occurrence of a equals number of hyperedges minus maximum matching size. A selected vertex can cover at most two hyperedges; choose disjoint covered pairs, then singles. Conversely realize each matching edge by a shared vertex and hit remaining hyperedges singly. For full cyclic Sidon extension there is one further possible obstruction: b+c=2a, with b,c in D distinct. There is at most one unordered such pair because D has unique unordered sums, and the cyclic group has odd order m(m-1)+1. Thus the full optimum is between the matching-based optimum and that optimum plus one. To compute it exactly when this extra pair exists, force deletion of either b or c and solve the residual degree-two hypergraph; take the lesser cost. The lower bound ceil(m/4) is unaffected.

## Prior-art boundary
- https://www.erdosproblems.com/840 and /864: Erdős–Freud reflection construction and Pikhurko bound. FC PR 8281 already formalizes the classical construction; do not count it.
- https://github.com/google-deepmind/formal-conjectures/pull/8281
- https://arxiv.org/abs/2510.19804 and https://arxiv.org/abs/2604.25214: perfect-difference-set extension counterexamples and size-four investigations. T4 is a distinct restricted deletion question, not that conjecture.
- https://arxiv.org/abs/2606.17955: already covers the related #460/#1210 rough normal-order mechanism; not a fresh target.
- Further full-text, registry, and author checks necessary. No claim of novelty priority or registry-ready status.

## Gates
The local Lean witness file CollisionLedger.lean is a candidate without admissions. It does not formalize T1/T2/T3/T4 globally. No Lean executable in current runtime. Run from pinned FC toolchain v4.33.1: lake env lean research/novel-variants-20261212/CollisionLedger.lean. Check printed axioms (standard only). Next exact wall: prove that the cardinality of the noncanonical unordered pairs is exactly D(A), then inject the starts-pair set into it. For T2, formalize disjoint representation blocks and local injections. For T3 and T4, formalize separate exact statements.
Run python3 research/novel-variants-20261212/check.py. Finite tests are falsifier checks, not proofs.
No main edit, upstream PR, or Palomar registration.
