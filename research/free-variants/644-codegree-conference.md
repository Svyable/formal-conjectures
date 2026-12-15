# Two-piercing local-to-global threshold under bounded pair-codegree

Status (2026-12-12): the universal upper bound, exact codegree-two cutoff, obstruction degree bound, and signed-kernel switching lemma are now Lean-checked in the adjacent codegree/ modules. The full conference equivalence and general finite-field construction below remain written research claims. Candidate novelty only; no unrestricted Erdős #644 resolution or upstream submission. AI-assisted derivation on 2026-12-12. Priority and independent review remain open. The linear case is classical (see Helly–Gallai numbers for degree-one set families, https://olympiads.mccme.ru/lktg/2011/1/1-1en.pdf, problem 5.4a). The Paley/conference constructions are classical; the proposed research contribution is the exact dual-codegree threshold and extremal equivalence. Related #644 sources: https://www.erdosproblems.com/644 and https://doi.org/10.1016/S0012-365X(99)00114-4. Recent related claim: https://aixiv.online/abs/2612.03865 (not independently verified here).

## Definition and theorem

For a finite family H of distinct nonempty subsets of a finite vertex set, let tau(H) be its transversal number and let Delta2(H) be the maximum, over distinct vertices u,v, of the number of edges containing both. Let h2(lambda) be the least r such that Delta2(H)<=lambda and tau(F)<=2 for every subfamily F of at most r edges imply tau(H)<=2.

For lambda>=1,
h2(lambda)<=max(4*lambda+1,3*lambda+3).
Moreover h2(1)=6, h2(2)=9, and h2(lambda)=4*lambda+1 for every lambda>=2 for which 4*lambda+1 is an odd prime power.
For lambda>=3, h2(lambda)=4*lambda+1 if and only if a symmetric conference matrix of order 4*lambda+2 exists. Here a conference matrix of order m is a real symmetric m-by-m matrix with zero diagonal, off-diagonal entries +/-1 and C*C^T=(m-1)I. This is an exact structural equivalence, not a claim that such a matrix exists for every lambda.

## Upper bound

Put r=max(4*lambda+1,3*lambda+3). If H has at most r edges the conclusion is immediate. Otherwise choose r edges. Two vertices cover them, so one vertex v covers at least ceil(r/2)>=2*lambda+1 of these edges. Fix 2*lambda+1 edges through v. Any two-point transversal of these must contain v: any other vertex covers at most lambda of the fixed edges by the pair-codegree hypothesis. Now take any at most lambda+2 edges not containing v. Together with the fixed star they form at most r edges; a two-point transversal must contain v and its other point must hit every chosen outside edge. If there are at most lambda+1 outside edges, they have a common point directly (the empty outside family needs no point). Otherwise choose lambda+1 outside edges. Their common intersection contains exactly one vertex w, since two common vertices would have codegree at least lambda+1. Adding each further outside edge shows it contains w. Hence {v,w} hits H.

## Sharpness

For lambda=1, take the seven lines of the Fano plane on nonzero vectors of F_2^3. Any two points cover five lines, never all seven. Given any two omitted lines, their union has five points; the remaining two points cover the other five lines. Thus every at-most-five-edge subfamily is 2-pierceable. (The equality is classical.)

For q=4*lambda+1 an odd prime power, let Q and N be the nonzero squares and nonsquares of F_q. Make vertices indexed by (i,+) and (i,-), i in F_q. Their incident edge labels (stars) are i+Q and i+N. Each has size 2*lambda and the two at center i partition F_q without i. Consequently any proper subfamily of the q edges is hit by a pair of vertices, but no pair hits all q, as their total degree is at most 4*lambda.

For distinct centers the intersection of two Q-translates is lambda-1 or lambda, likewise for N-translates, and a Q- and N-translate intersect in lambda. To verify: let chi be the quadratic character with chi(0)=0. For a nonzero shift, sum_x chi(x)chi(x-a)=-1 by the bijection x -> x/(x-a) from F_q without a to F_q without 1. Also chi(-1)=1. Expanding the indicator of Q as (1+chi(x)-1_{x=0})/2 gives |Q intersect (Q+a)|=(q-3-2chi(a))/4. The N formula uses -chi, and the mixed formula follows by complementing Q in F_q without zero. The two stars at the same center are disjoint. Thus Delta2<=lambda. Every edge has degree q-1=4*lambda in this construction, so H is uniform. Combine the upper bound with q for lambda>=2. In particular q=9 gives h2(2)=9. One may test q=9 with Q the four nonzero axis points and N the four nonzero diagonal points in F_3^2 (identified with F_9).

## Extremal conference equivalence (lambda>=3)

Forward: if h2(lambda)=q=4*lambda+1, there is a counterexample for q-1. By the upper bound there is a q-edge subfamily H with tau>2, all proper subfamilies 2-pierceable. Label its edges by 1,...,q. Every vertex star has size at most 2*lambda. Otherwise fix 2*lambda+1 edges through that vertex and repeat the upper-bound proof using the local threshold q-1: the required size 3*lambda+3<=4*lambda since lambda>=3. This would give tau<=2, contradiction.

For each i the q-1 edges other than i have a transversal of two distinct vertices. Neither vertex hits i (otherwise the pair covers H), each has degree exactly 2*lambda and the two stars are disjoint. Write them as S_i^+,S_i^-; they partition all labels other than i. No vertex can be reused at two different centers: if a star S were shared by centers i and j, its complementary stars would be distinct and intersect in 2*lambda-1>lambda, impossible. Thus all 2q witnesses are distinct vertices. Consequently every pair of stars from distinct centers has intersection <=lambda.

Define A_ii=0, A_ij=+1 or -1 according to whether j is in S_i^+ or S_i^-. Row sums vanish. For i!=j, the four intersections of the two partitions have total 4*lambda-1 and each <=lambda, so exactly one is lambda-1. Its signs are (A_ij,A_ji), because precisely those row/column totals are deficient by one. Thus (A*A^T)_ij=-A_ij*A_ji, and its diagonal is q-1.

Since A*1=0, A is singular and A*A^T has nonzero kernel vector x. Pick i with |x_i| maximal and nonzero. The equation (q-1)x_i=-sum_{j!=i}(A*A^T)_ij*x_j forces equality in the triangle inequality, hence all |x_j|=|x_i|. Write s_i=sign(x_i). The same equation in each row yields (A*A^T)_ij=-s_i*s_j. Thus A_ij*A_ji=s_i*s_j. Set B=diag(s)A. Then B is symmetric, B*1=0, and B*B^T=qI-J. Border B by a row and column of ones with new diagonal entry zero to obtain a symmetric conference matrix C with C*C^T=qI.

Reverse: normalize any symmetric conference matrix of order q+1 by conjugating with a diagonal +/-1 matrix so its first row/column off-diagonal entries are all +1. Its remaining block B is symmetric, has row sums zero and B*B^T=qI-J. Use the positive and negative entries of row i as the two stars at center i. Each has size 2*lambda. For distinct rows i,j the four intersection counts can be recovered from their row sums (after removing i,j) and inner product -1: precisely one is lambda-1, the other three lambda. Thus the dual incidence hypergraph satisfies the pair-codegree bound. Every q-1 edges are covered by the two stars at the omitted center, but no two cover all q. This proves equality.

## Formalization contract

Proposed target: a separate Mathlib-only module, not an alteration of the main #644 theorem. First theorem: for any finite incidence relation with pair-codegree <= lambda and local two-pierceability of all subfamilies of size <= max(4*lambda+1,3*lambda+3), global two-pierceability follows. Define finite stars and hitting predicate directly. Second targets: q=9 explicit certificate; forward/reverse signed-matrix equivalence; finite-field construction. No axioms or admitted proof holes allowed in Solution. Require exact-head lake build, #print axioms for each exported theorem, and independent Comparator replay before Palomar. The Python certificate is evidence only, not a Lean proof. No merge or submission performed.
