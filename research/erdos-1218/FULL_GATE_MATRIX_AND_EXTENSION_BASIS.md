# Full gate matrices: a structured proof plan and an extension-basis criterion

2026-11-28. Written proof candidates; not independently reviewed, Lean-verified, or established historically novel. This note is deliberately structured in the style of Lamport's hierarchical proofs: assumptions, definitions, numbered claims, and explicit dependencies. It extends OSCILLATING_SLICE_REDUCTION.md and EXACT_TWO_ENDED_MATRIX_CRITERION.md. The branch also contains the separately contributed LexColouring.lean at 0779d7b8a65dbdb3d722cc6f67d68dc03171b226; that commit reports a kernel-checked non-strong-limit result. We did not rerun Lean in this turn. The corrected GCH problem and stronger ZFC problem remain open in the strong-limit case.

## 0. Goal and proof obligations

Let k be singular strong limit, t=cf(k), L=k⁺. For the intended instance t=aleph_(omega+1)=mu⁺ and mu=aleph_omega; the extra assumption that mu is strong limit is used only in sections 3–4 (and follows from the original GCH assumption, not from k being strong limit). The target is L ↛ (k,(4)_omega)^3. The original problem assumes GCH; the stronger research goal assumes only ZFC. Do not conflate these.

<1>1. A countable triple coloring is a witness iff (Safety) no nonzero monochromatic quadruple exists and (Detection) no k-sized zero homogeneous set exists.

<1>2. In the strong-limit case, the target implies t ↛ (t,(3)_omega)^2 by the end-homogeneous extraction and block canonization in NECESSARY_PAIR_RELATION.md. For t=aleph_(omega+1) this is Problem 1168, still open without local cardinal-arithmetic assumptions. The original GCH question supplies the classical pair witness; it does not supply Detection for the triple lift.

<1>3. For the present construction family, fix g_out,g_in:[t]^2→omega, each excluding nonzero monochromatic triangles, with g_out additionally excluding t-sized zero sets. Set their diagonal values to zero. Let Q_n:t^3→{false,true}, n<omega, be arbitrary universally safe gate predicates. Use a countable palette of separately tagged tests: for x<y<z, let a=d(x,y), b=d(y,z), e=d(x,z); test g_out(a,e)>0, g_in(e,b)>0, then Q_n(a,b,e), with first-applicable priority. The labels d:[L]^2→t are uniformly locally small: for an increasing cofinal sequence of infinite cardinals k_i<k, |{x<z:d(x,z)≤i}|≤k_i for all z,i. For the local-injection subclass, take k_0≥t and k_i>sup_{h<i}k_h for i>0; this ensures that the rank shell [sup_{h<i}k_h,k_i) has size k_i.

<1>4. Safety is immediate for the first two tests: a quadruple gives a triangle on labels from its minimum or maximum vertex, respectively. For Q_n the exact six-label test is

not ( Q_n(p,q,s) and Q_n(p,v,u) and Q_n(s,r,u) and Q_n(q,r,v) )

for every six labels (repetition allowed). Disjoint tags preserve safety under priority. Detection is the remaining obligation.

## 1. Exact full-matrix theorem (ZFC)

The following equivalence holds for the entire construction family in <1>3, with no eventual stability, sparsity, or restriction on the inverse slices.

Uniform Detection over all local-injection rank maps (equivalently all uniformly locally small maps with the stated bounds) holds iff there is NO triangular matrix M=(m_ij:i≤j<t) with the following properties:

(M1) The row ranges R_i={m_ij:i≤j<t} are nonempty and bounded in t, and sup R_i<min R_j for i<j.
(M2) Every R_i is g_out-zero, and every column range C_j={m_ij:i≤j} is g_in-zero.
(M3) For all i≤j≤l<t and n<omega, Q_n(m_ij,m_jl,m_il) is false.

The diagonal entries m_ii are genuine matrix variables. In particular M3 includes i=j=l, i=j<l, i<j=l, and i<j<l. The last case retains the genuinely ternary constraints lost in a projection onto pair witnesses.

Proof.

<1>1. A bad matrix produces a bad local-injection map.
  <2>1. Partition the ordinal k into successive blocks B_i of size k_(min R_i). These sizes are nondecreasing and cofinal in k by M1. The ordinal sum is k, since all proper initial sums have cardinality <k and the union has cardinality k.
  <2>2. For x in B_i, z in B_j, x<z, prescribe d(x,z)=m_ij. For each z in B_j, map the earlier vertices in B_i injectively into the rank shell indexed by m_ij. Its cardinality is k_(m_ij)≥|B_i|. Shells for distinct rows are disjoint by M1. The union of these injections is an injection e_z:z→k. Extend arbitrarily by injections for z≥k. The induced rank map d(x,z)=min{h:e_z(x)<k_h} has exactly the prescribed labels, and satisfies uniform local smallness.
  <2>3. Every triple in k has nondecreasing block indices i≤j≤l. Its two outgoing labels lie in R_i, and its two incoming labels lie in C_l. Both endpoint tests vanish by M2 and all additional tests vanish by M3. Thus k is zero homogeneous. QED <1>1.

<1>2. A bad uniformly locally small map produces a bad matrix.
  <2>1. Assume H⊆L is a zero homogeneous set of cardinality k. Apply the pair block canonization lemma (FINITE_ARITY_FACE_COMPRESSION.md, section 1) to d on H. Obtain successive disjoint infinite blocks B_i (i<t) with sizes increasing cofinally in k, constant internal labels v_i and cross labels u_ij.
  <2>2. Set m_ii=v_i and m_ij=u_ij for i<j. Using two or three distinct vertices in each needed block, the vanishing of the original tests gives M2 and M3 before separation. For row comparisons, use two later vertices in the same or different blocks, or a second vertex of the earlier block; for column comparisons use two earlier vertices and the target block. All needed multiplicities are available because every block is infinite.
  <2>3. Each R_i is bounded: it is g_out-zero, hence has cardinality <t; t is regular. For every fixed b<t, eventually every entry of R_i is >b. For a cross entry u_ij≤b, fixing one vertex of B_j would give |B_i|≤k_b by uniform local smallness. For an internal entry v_i≤b, once |B_i|>k_b⁺ some vertex of B_i has >k_b earlier members of B_i, again a contradiction. This uses only an eventual bound, not the false assertion that |B_i|≤k_(v_i) always.
  <2>4. Recursively select t indices i whose row ranges are strictly separated. At each step the supremum of the previous ranges is <t, and all sufficiently late rows lie above it by <2>3. Restrict the matrix to these indices and reindex increasingly. Its new rows are subsets of the original rows; M1–M3 hold. QED <1>2.

<1>3. The local-injection class is contained in the uniformly locally small class. <1>1–2 prove both equivalences. QED.

This theorem includes the old two-ended criterion when all Q_n are empty (choose diagonal and cross values from independent initial transversals). For nontrivial Q_n one cannot choose the columns independently without checking M3: it couples an old entry m_ij with two entries of the new column. This is a precise online construction problem.

## 2. A genuinely interacting safe gate, and its limitation (ZFC)

Partition a label space of size t into seven disjoint classes P,S,U,A,B,R,W, each of size t. Define Q to hold precisely on the following ordered class triples:

(P,A,S), (P,B,U), (S,R,U), (A,W,B).

The directed outer support contains P→S→U and P→U, a transitive triangle. It also contains the fourth support A→B. The middle slices for these edges are entire distinct classes, so can be of size t, with co-large complements.

<1>1. Safety. If a six-label forbidden pattern occurred, its first, second and third outer edges would give a transitive triple in the support. The only possibility in class types is p∈P,s∈S,u∈U. The first two slices force q∈A,v∈B. The third requires r∈R, whereas the fourth requires r∈W. The classes are disjoint, contradiction. QED.

<1>2. Limitation. This is not a solution: any one of the seven classes has size t and Q vanishes identically on its cube. It is also a finite union of gates each supported on a directed cut. It shows that the exact disjointness mechanism admits genuine transitive outer supports, not that this produces new detection power after large restrictions.

<1>3. Pure order types are not enough. For each of the six strict orderings of a,b,e, the gate which accepts precisely that ordering on six or more ordered labels is unsafe. The following witnesses (p,q,r,s,v,u) use integers 0 through 5, possibly repeated:
a<b<e: (0,1,3,2,4,5).
a<e<b: (0,2,4,1,3,2).
b<a<e: (3,1,0,4,2,5).
b<e<a: (4,2,0,3,1,2).
e<a<b: (2,4,5,1,3,0).
e<b<a: (5,4,2,3,1,0).
In each case substitute into the four predicates of <1>4 in section 0. Thus an order-invariant safe gate cannot accept any all-distinct order pattern on an infinite label set. Genuinely ternary safe rules must use structure beyond the relative order of the three labels.

## 3. Extension-basis criterion: a sufficient constructive route

Assume t=mu⁺, mu singular strong limit of countable cofinality. Suppose g_in has the following eventual blocking property (EB):

For every g_in-zero set T⊆t of cardinality mu there is b_T<t such that no z>b_T has g_in(x,z)=0 for every x∈T.

This property is weaker than the singleton-demand consequence of SMALL_DOMAIN_STICK_TRANSFER.md. The latter supplies it under local SCH; no unconditional existence of EB plus a negative pair witness is claimed. Let g_out be any pair witness as in section 0.

For a family of mu distinct separated g_out-zero domains (S_i:i∈I) with |I|=mu and U=union_i S_i, call a trace N(z)={x∈U:g_in(x,z)=0} for z>sup U extendable if it contains a g_in-zero transversal (one element from each S_i).

**Sufficient criterion (ZFC implication).** Suppose that for EVERY separated t-row system of bounded g_out-zero domains there is some I of mu rows for which there is a family B of fewer than t g_in-zero transversals of those rows such that every extendable trace contains a member of B. Then the two-ended lift succeeds uniformly, with or without any additional safe gates.

Proof.

<1>1. Assume a bad full matrix. Choose I of mu rows and B as in the criterion. Since t is regular, I is bounded in t; U has cardinality mu.
<1>2. For every sufficiently late column j, its diagonal z=m_jj exceeds sup U. The entries m_ij for i∈I form a g_in-zero transversal and are all g_in-zero adjacent to z by M2. Hence N(z) is extendable.
<1>3. Every member T∈B has size mu, since the row domains are disjoint. By EB there is b_T above which no trace contains T. The supremum of these bounds for fewer than t members of B is <t.
<1>4. Choose a late j with m_jj above that supremum. Its trace is extendable by <1>2, but contains no member of B, contradicting the basis property. QED.

This separates two tasks: (i) construct a pair witness with eventual blocking, (ii) obtain a small extension basis on some mu rows. Unlike full-domain blocking, EB only asks to hit one fixed mu-sized zero transversal, not an entire row. The new obligation concerns the possible traces of future vertices on a family of rows. It is not proved here.

Two stronger, potentially simpler sufficient hypotheses for the basis property:
- fewer than t distinct extendable traces on U (choose one transversal per trace);
- fix U=union_{n<omega} U_n, increasing with |U_n|<mu. Every extendable trace is uniquely determined among the extendable traces by its restriction to some U_n. This gives at most sum_n 2^|U_n|≤mu traces by strong limit. No global continuity or compactness of the label product is required; the property is relative to a selected row family.

## 4. Necessary trace proliferation in every bad matrix (ZFC implication)

The EB assumption alone implies an exact quantitative test for a bad matrix, without the extra basis hypothesis.

For every I of mu row indices and every unbounded collection J of late column indices, the family of traces N(m_jj) for j∈J has cardinality t. Each trace contains a zero transversal of I; if a fixed trace repeats on t columns, one fixed transversal has t distinct common zero neighbors, violating EB. Regularity of t then gives t distinct traces.

Moreover for ANY increasing exhaustion U=union_n U_n with |U_n|<mu, all but at most mu distinct traces in this family have the following simultaneous property: for every n, t distinct traces in the family agree with them on U_n.

Proof: at each n there are at most 2^|U_n|<mu restrictions. The union of all fibers with size <t therefore has size ≤mu (each such fiber has size ≤mu). Take the union of those exceptional fibers over countably many n, still of size ≤mu. Every remaining trace has a t-sized fiber for every n. QED.

Thus a bad matrix forces a full family of mutually distinguishable traces with no short determining segment, even after restriction to arbitrary unbounded columns. This is a sharper target for a special row graph or coherent rank construction: it suffices to force a small basis, not to prove global bounded disagreement or global compactification. It does NOT contradict cardinal arithmetic: 2^mu≥t, and a product of countably many small alphabets can accommodate exactly this kind of proliferation.

## 5. Verification and remaining proof tree

Executed the accompanying check_full_gate_matrix.py locally under Python 3.13.5. It found a forbidden quadruple for each of the six pure strict-order gates, checked all 117,649 six-edge assignments for the seven-class interacting gate with no failures, and compared matrix conditions to 107,520 vertex-triple cases across 1,280 arbitrary finite gate/matrix instances (661 zero cases). The finite counts measure tested instances, not proof of infinite existence. SHA-256 of the locally executed script: fd6c1640a6085c4eafc5cd9824da95fb67b67685b29cd7b8711729d6b7ff58ac. No Lean execution in this turn.

Open obligations:
- ZFC auxiliary pair relation (1168) for the strengthened target; original GCH assumption already provides a pair witness.
- Construct a row/column witness satisfying the extension-basis criterion, or design interacting Q_n for which M3 rules out every candidate full matrix; neither achieved.
- Independently review and formalize the infinite arguments; do not infer novelty or a proof of 1218 from finite tests.
- Retain the separately contributed non-strong-limit Lean proof. Under GCH the remaining strong-limit case is precisely the original open question.

References: corrected statement https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; Garti–Hayut–Shelah, On a problem of Erdős and Hajnal, arXiv:2502.16625v2, 25 June 2026, https://arxiv.org/html/2502.16625v2 (Theorem 0.1 and Question 0.2); previous notes named above. Postprint and upstream PR #8492 unchanged.
