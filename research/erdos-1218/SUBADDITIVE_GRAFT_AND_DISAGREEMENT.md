# Subadditive hostile graft and quantitative disagreement frontier

2026-11-27. Written proof candidates; no independent review, novelty determination or Lean verification. Corrected Erdős 1218 and its unconditional strengthening remain open. Extends EXACT_TWO_ENDED_MATRIX_CRITERION.md and SIMULTANEOUS_BUDGET_OBSTRUCTION.md. No claim that all coherent rank maps fail.

## Definitions

Let k be singular strong limit, t=cf(k), L=k⁺. Fix increasing infinite k_i (i<t) cofinal in k, with k_0≥t. A rank map d:[L]^2→t is uniformly locally small if |{x<z:d(x,z)≤i}|≤k_i for every i,z. Weak local smallness means those sets have size <k, without the uniform bounds. For x<y<z write S1 for d(x,z)≤max(d(x,y),d(y,z)), and S2 for d(x,y)≤max(d(x,z),d(y,z)).

Let g:[t]^2→omega have no nonzero monochromatic triangle or t-sized zero set; extend g(a,a)=0. The two-ended lift C uses the first positive endpoint test g(d(x,y),d(x,z)), tagged L, or g(d(x,z),d(y,z)), tagged R, otherwise zero. It has automatic nonzero-quadruple exclusion.

## 1. Grafting theorem

Suppose g admits a bad separated zero-transversal system: nonempty bounded g-zero domains S_i⊆t, sup S_i<min S_j for i<j, with a g-zero transversal through every proper initial segment.

There is a uniformly locally small S1 rank map whose lift is zero on a k-sized set in EVERY ordinal tail of L. If a uniformly locally small S1+S2 base map exists, the hostile map can satisfy S1+S2 as well. Weak local smallness is likewise preserved if the base only has weak local smallness. In particular, the exact uniform criterion for success in the earlier note does not improve by restricting to S1 maps; nor to S1+S2 maps when that uniformly locally small class is nonempty.

### 1a. Repair the diagonal of the matrix

For each j<t choose a zero transversal a_(i,j)∈S_i for i≤j. For each i let P_i consist of values appearing in row i on unboundedly many columns. P_i is nonempty since |S_i|<t and t regular. Let v_i=min P_i. For every i all sufficiently late columns use only P_i: the union of the bounded fibers of the fewer than t nonpersistent values is bounded. Let b_i be a threshold for this.

For each j choose a column ell_j≥j with ell_j≥sup_{i≤j} b_i and a_(j,ell_j)=v_j, possible by persistence and regularity. For i<j set u_ij=a_(i,ell_j). Each column {v_j}∪{u_ij:i<j} is zero; each row {v_i}∪{u_ij:j>i} lies in the zero set S_i; and v_i≤u_ij. Taking min S_i without this compatibility check is invalid (a finite regression detected this initial mistake).

Partition the ordinal k into successive blocks B_i of size k_(min S_i), whose supremum is k and whose partial ordinal sums are <k. On pairs within k assign v_i within B_i and u_ij across B_i,B_j. Call this map p. Its lift is identically zero by the row/column test. Its sublevels in an incoming column have size ≤k_b for threshold b: included earlier rows have min S_i≤b and size ≤k_b, and there are at most t≤k_b rows.

For three vertices in distinct rows i<j<l, the later row label u_jl strictly exceeds both earlier row labels u_ij and u_il, so S1,S2 hold. For two vertices in the earlier row the labels are (v_i,u_ij,u_ij), with v_i≤u_ij; for two in the later row they are (u_ij,v_j,u_ij); for a single row all coincide. These cases prove both inequalities for p.

Define R(x)=sup S_i for x∈B_i. R is nondecreasing, and p(x,y)≤R(y) whenever x<y. Also |{x<k:R(x)≤b}|≤k_b, by the same row count.

### 1b. A ZFC S1 base

For completeness, recursively for z<L take any injection e_z:z→k, and E_b(z)={x<z:e_z(x)<k_b}. Define D_b(z) to be the closure of E_b(z) under taking D_b(x) for x in the set, by countably many iterations (the earlier D_b(x) are already defined). Its size is ≤k_b, since each iteration adds at most k_b*k_b elements. The sets are increasing in b and cover z, by induction. They are transitive: x∈D_b(y) entails D_b(x)⊆D_b(y). Thus d0(x,y)=min{b:x∈D_b(y)} is uniformly locally small and satisfies S1. The construction does not claim S2.

### 1c. Graft into all packets

Use the ordinal equality k*L=L; write x=(a,s) with a<L the packet index and s<k its offset. Put
d((a,s),(b,u)) = p(s,u) if a=b,
and max(R(s),d0(a,b)) if a<b.
Here d0 is any base of the required kind.

For a fixed target (b,u) and threshold i, there are at most k_i earlier packets a with d0(a,b)≤i, each contributing at most k_i vertices with R(s)≤i, and at most k_i vertices in the target packet. This preserves uniform local smallness. The same argument uses |D_i^0(b)|*k_i<k if the base is only weakly locally small.

On three distinct packets S1 and S2 follow from the corresponding base inequalities and R(s)≤R(s) in the two edges sharing the smallest vertex. When x,y lie in one packet and z lies later, R(x)≤R(y) and p(x,y)≤R(y), so d(x,z)≤d(y,z) and d(x,y)≤d(y,z); both inequalities hold. When y,z lie in one packet and x lies earlier, d(x,y)=d(x,z), so both hold. All three in one packet use the proved property of p. Thus S1 is preserved, as is S2 if present in the base. Every complete packet is zero for the lift, and every ordinal tail contains such a packet.

### 1d. Strong unboundedness is preserved too

For a base witnessing U(L,L,t,k), meaning that for every family of L pairwise disjoint nonempty subsets of L of cardinality less than any fixed chi<k and every i<t there is a subfamily of size L with all cross-set d0-values >i, the graft has the same property. Given such a family of vertex sets, thin to L sets with pairwise disjoint packet supports: a packet has k vertices, so meets at most k of the original disjoint sets; a given set meets <k packets, so conflicts with at most k other sets. Recursion of length L selects disjoint supports. Apply the base property to those supports, each of size <chi, and use d≥d0 between packets. The fixed-size convention for U can be handled by thinning to a common support size (<k choices). Lambie-Hanson–Rinot, Knaster and friends III: Subadditive colorings, Lemma 3.13, supplies a uniformly locally small S1 base witnessing this strong unboundedness (for the appropriate increasing cardinal sequence); Lemma 3.14 treats two-sided bases under square. The exact claims above are conditional on the stated base bounds where S2 is concerned, and do not infer existence of a two-sided base in ZFC or preservation of topological closedness.

## 2. Uniform coherence is impossible even for weak locally small ranks

For x<y define Delta_d(x,y)={a<x:d(a,x)≠d(a,y)}.

**Theorem (ZFC).** For every weakly locally small d:[L]^2→t, all but at most k x<L have sup_{y>x}|Delta_d(x,y)|=k (supremum of cardinals). In fact every L-sized subset Y contains a pair with >chi disagreements inside Y for every fixed chi<k.

Proof of the latter claim: transport Y in its increasing order to L. The restricted map is still weakly locally small. Suppose all disagreements are bounded by a fixed infinite chi<k (increase a finite bound to omega). Fix i<t and let D_i(z)={a<z:d(a,z)≤i}. Claim some b_i<L satisfies |D_i(z) minus b_i|≤chi for every z>b_i. Otherwise recursively choose k many increasing z_alpha and disjoint pieces A_alpha⊆D_i(z_alpha) above all earlier z_beta, each of size >chi, using the negation of the claim. All ordinals selected are bounded below regular L. At a terminal z above them, each A_alpha loses at most chi members from D_i(z), since all its vertices precede z_alpha and are subject to the discrepancy bound. Thus D_i(z) has at least k distinct members, contradiction. Choose b=sup_{i<t}b_i<L and z=b+k<L. The interval [b,z) has size k, but is covered by t sets D_i(z) minus b each of size ≤chi, whose union has size ≤max(t,chi)<k. Contradiction.

If L many x had future disagreement supremum <k, choose L of them with one common infinite bound chi<k (there are at most k possible bounds and L is regular). Restricted to those x the just-proved claim contradicts that bound. This proves the theorem. Notice that pairwise disagreements may all have size <k; what fails is the bounded supremum per vertex. No claim that an individual disagreement has size k.

## 3. Disagreement saturation on a bad matrix

Assume the small-domain construction at mu=aleph_omega, t=mu⁺, with 2^mu=mu⁺, and its proved persistent-dispersion conclusion in SIMULTANEOUS_BUDGET_OBSTRUCTION.md. Suppose a k-sized C-zero set exists for a uniformly locally small map. Canonize and separate its block rows as in EXACT_TWO_ENDED_MATRIX_CRITERION.md, retaining t successive blocks B_i with sizes m_i increasing cofinally in k and cross-labels u_ij. The separated row domains S_i={u_ij:j>i} are g-zero, and every column gives a zero transversal of all preceding rows.

For every unbounded J⊆t, all sufficiently late rows have mu labels occurring on unboundedly many columns from J. In particular at least two such labels exist. For each sufficiently late j∈J, take y=min B_j and any z_l∈B_l for l∈J, l>j. Then

sup_{l∈J,l>j}|{x∈union_{i<j} B_i:d(x,y)≠d(x,z_l)}|
= |union_{i<j} B_i|.

Indeed for each i<j beyond the dispersion threshold, some later l∈J has u_il≠u_ij. That discrepancy contains all of B_i and has size ≥m_i. The supremum of those m_i equals the cardinality of the union of all preceding blocks once j is beyond the threshold (m_i are increasing and at least t). The reverse inequality is containment. The witness l can depend on i; we do not assert simultaneous disagreement on all blocks or attainment of the supremum.

A new sufficient coherence target is therefore to construct a locally small labeling such that every hypothetical bad separated matrix has an unbounded J of columns and unboundedly many j∈J with a strictly smaller discrepancy supremum than the size of its preceding block union. This is a quantitative stabilization criterion, weaker than requiring a uniform bound on all discrepancies. It is NOT established by S1/S2, the graft demonstrates that, nor by the global impossible uniform bound in section 2. No ZFC solution of 1218 follows yet.

## Verification

The finite regression check_rank_graft.py was actually run locally. An initial naive diagonal choice failed the zero-packet assertion; the repaired implementation exhaustively tests all 38 finite zero-transversal matrices with the required diagonal ≤ subsequent row labels, three copies of a nine-vertex packet per matrix. It passed 111,150 triples testing both subadditivity inequalities and 9,576 within-packet zero triples. Finite checks are not evidence of infinite-cardinal verification.

Sources: Lambie-Hanson and Rinot, Knaster and friends III: Subadditive colorings, JSL, Lemmas 3.13–3.14 and Corollary 3.17, https://doi.org/10.1017/jsl.2022.39 (journal article URL: https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/knaster-and-friends-iii-subadditive-colorings/FAD1D5E3AC82C4C78729E4EBD196325C); Garti–Hayut–Shelah, https://arxiv.org/html/2502.16625v2 (small-domain adaptation dependency as previously recorded). The graft, global disagreement theorem and saturation claim are written proof candidates, not attributed to those papers. Upstream PR and Postprint v0.2 unchanged.
