# Eventual middle-label gates: limiting pair reduction and mixed transversal criterion

2026-11-28. Written ZFC proof candidates, not independently reviewed, Lean-verified, or established historically novel. Extends COMPOSITION_GATE_THRESHOLD.md and EXACT_TWO_ENDED_MATRIX_CRITERION.md at e90a267. No solution of corrected Erdős 1218 or its stronger unconditional version.

Let k be singular strong limit, t=cf(k)>omega, L=k⁺. Let g:[t]^2→omega have no nonzero monochromatic triangle and no t-sized zero set, and put g(a,a)=0. For x<y<z and arbitrary pair labels d:[L]^2→t write a=d(x,y), b=d(y,z), e=d(x,z). The two-ended lift tests g(a,e) and g(e,b). A collection of countably many additional Boolean gate predicates Q_n(a,b,e) is combined with these tests using disjoint positive tags, returning the first applicable tag or zero. A Boolean gate is universally safe if there are no six labels p,q,r,s,v,u (repetitions allowed) satisfying all four predicates Q(p,q,s), Q(p,v,u), Q(s,r,u), Q(q,r,v). Assume each Q_n is universally safe.

In this note assume eventual middle stability: for every a,e<t and n<omega, there is a threshold b_n(a,e)<t above which Q_n(a,b,e) is constant as a function of b. Define R_n(a,e) to be this eventual truth value. No monotonicity, uniform threshold, or small inverse-slice assumption is imposed.

## 1. Limiting pair relations

**Lemma (ZFC).** There is a common ordinal tail T⊆t on which every R_n has no directed transitive triple, allowing repetitions. In particular R_n is irreflexive there.

Proof for a single n: suppose R(p,s), R(p,u), R(s,u) all hold. If R has an edge (q,v) with both endpoints above max(b_n(p,s),b_n(p,u)), choose r above max(b_n(s,u),b_n(q,v)). The four predicates Q(p,q,s), Q(p,v,u), Q(s,r,u), Q(q,r,v) all hold, contradicting safety. Hence R has no edge with both endpoints above that first bound. If R never has such a transitive triple there is nothing to remove. In either case choose a tail on which no transitive triple occurs. Intersect the countably many tails using regular uncountable t. A loop is a transitive triple with all three labels equal, so loops are excluded. QED.

This uses only eventual truth in positive slices; full eventual stability (also in negative slices) is needed for the absorption theorem.

## 2. Diagonal projections and general reduction to a single auxiliary pair witness

For each Q_n define D_n(a,b)=Q_n(a,b,b). Universal safety implies D_n(a,a) is false for every a, by setting all six labels equal. Moreover D_n contains no directed transitive triple: D_n(p,q),D_n(p,r),D_n(q,r) would realize a quadruple with s=q, v=r, u=r. These statements require no eventual stability. Likewise the projection Q_n(a,b,a) has no directed transitive triple (use s=p, v=q, u=p), though the latter is not needed below.

Define g*:[t]^2→omega on a<e by the first applicable separately tagged positive test in the following countable collection: g(a,e)>0 (retain its positive color as part of the tag), R_n(a,e), R_n(e,a) restricted to T×T, D_n(a,e), D_n(e,a). Return zero if none applies. Extend by g*(a,a)=0. Every positive tag excludes a monochromatic triangle: for an R or D tag, a triangle in sorted order is a directed transitive triple in the indicated orientation. The R tests are applied only on T. The g tag has the original safety. Since g* zero implies g zero, g* has no t-sized zero set.

**Theorem A (ZFC reduction).** If the augmented lift using g and the eventually stable Q_n works for EVERY local-injection rank labeling (respectively every uniformly locally small labeling), then the ordinary two-ended lift using g* works for EVERY such labeling. In particular, the existence of a uniformly successful eventually stable augmentation would already imply the existence of a uniformly successful single auxiliary pair witness. The conclusion does not identify the original g as sufficient, and does not apply to success for a specially selected d.

Proof by contrapositive. If g* admits a bad separated zero-transversal system, thin away all domains below T. The rows S_i are bounded and g*-zero; every proper initial segment admits a g*-zero transversal. For each chosen row S, the supremum of b_n(a,e) for a,e∈S and n<omega is below t by regularity (each S has cardinality <t). Recursively thin to t rows such that every later domain lies above all such thresholds from earlier selected rows. The initial-transversal property survives: the first beta selected rows, beta<t, lie inside some proper initial segment of the original sequence. Choose a g*-zero transversal of the first j+1 retained rows for every j<t.

Use the reverse matrix construction in EXACT_TWO_ENDED_MATRIX_CRITERION.md: choose successive blocks B_i of size k_(min S_i) with sizes cofinal in k, v_i from the i-th transversal at row i, and u_ij from the j-th transversal at row i. Internal labels are v_i and cross labels u_ij; row and column labels are g*-zero. Choose the rank scale with k_i>sup_{h<i}k_h and k_0≥t. The standard local injections realize these labels on the ordinal k, and extend arbitrarily to L. This is uniformly locally small, hence weakly locally small.

All endpoint g-tests vanish. If the first two triple vertices are in the same block, b=e and Q_n(a,b,b)=D_n(a,b) is false because a,b lie in the same g*-zero row (also when equal). If the first vertex is in an earlier block i than the second vertex's block j, then a,e belong to S_i and b belongs to S_j. The thinning puts b above every relevant threshold, and Q_n(a,b,e)=R_n(a,e)=false, including a=e by irreflexivity on T. Thus all augmented tests vanish on k.

For uniformly locally small or local-injection labelings, the exact matrix criterion identifies failure of the ordinary g* lift with existence of the bad system. We make no claim for merely weak local smallness, where the bound may depend on the terminal vertex. QED.

The proof removes the diagonal hypothesis from the prior sparse-slice theorem by encoding all diagonal exceptions in a new pair witness. It does not show that g* itself has a bad system or that g* has the properties of the earlier stick witness. In particular, the new auxiliary witness may be genuinely nonhierarchical. It shows that the eventual-stability class is not an independent route around the uniform pair problem.

## 3. Exact mixed criterion with diagonal restriction

For the remainder of this section assume additionally that Q_n(a,b,b)=false whenever g(a,b)=0. Define g_out on pairs by the first nonzero test among g(a,e), R_n(a,e), R_n(e,a) (the latter two restricted to T×T), and g_in=g. Both pair colorings exclude nonzero monochromatic triangles and t-sized zero sets. A mixed bad system is a separated sequence of t nonempty bounded domains S_i⊆T, each g_out-zero, such that every proper initial segment admits a g_in-zero transversal. The rows and columns are intentionally tested by different graphs.

**Theorem B (ZFC exact criterion).** Uniform success of the augmented lift over local-injection (equivalently uniformly locally small) rank labels is equivalent to nonexistence of a mixed bad system.

Sufficiency of a mixed bad system for hostile labeling follows by the same threshold-thinning and reverse matrix construction as section 2. The diagonal restriction now handles b=e, because all rows are g-zero. For distinct first two blocks, row g_out-zero and the threshold thinning handle every Q_n. Columns need only be g-zero.

Conversely suppose an augmented lift for a uniformly locally small d has a k-sized zero set H. Apply pair block canonization on H. Obtain successive blocks of cofinally increasing infinite sizes with constant internal labels and cross labels u_ij. The ordinary two-ended zero test yields g-zero row domains S'_i={u_ij:j>i} and g-zero columns. Every S'_i is nonempty and bounded since g has no t-zero set. Uniform local smallness implies that for any b<t the minimum of S'_i is eventually >b, since a later vertex with cross label ≤b would have the entire earlier block among its predecessors of rank ≤b, contradicting its uniform bound. Thin to a sequence indexed by J of size t whose row domains are separated and above T's cutoff (as in the exact matrix criterion). Keep only column indices in J. For each retained row i, define P_i to be the subset of its labels appearing on an unbounded set of later columns j∈J. P_i is nonempty, since there are <t labels in the row and t is regular. All sufficiently late columns of J use values from P_i, since the union of the bounded exceptional fibers is bounded.

For any a,e∈P_i and n, suppose R_n(a,e) holds. Pick j∈J after i with u_ij=a, and so late that min S'_j exceeds b_n(a,e). Then choose ell∈J above j with u_iell=e. For vertices from blocks i,j,ell the three labels are (a,u_jell,e), with u_jell above the threshold, so Q_n holds, contradiction. Therefore both orientations of R_n vanish on P_i; g vanishes there as well. Thus P_i is g_out-zero. The P_i remain separated and bounded. Any proper initial segment of selected rows has a late column in J beyond their indices and all their exceptional-fiber cutoffs; its entries give a g_in-zero transversal. Hence the P_i give a mixed bad system. QED.

The exact criterion is asymmetric, unlike replacing g by g_out on both endpoints. In general a mixed bad system need not have g_out-zero initial transversals. The finite fixture in the checker illustrates this distinction; it is not an infinite separation of the two notions.

## 4. A dense universally safe example, and the remaining target

Take disjoint label classes A,B, both of cardinality t, and let R=A×B. Define Q(a,b,e) iff a∈A, e∈B, b≠e. Its inverse slices can have size t. It is universally safe: if all four Q tests held, R(p,s), R(p,u), R(s,u) would be a directed transitive triple in R, impossible. Its limiting relation is R and its diagonal projection is empty. More generally any directed relation with no directed transitive triple (allowing repetitions) gives such a dense gate, possibly with sparse exceptions in its middle slices. These gates can detect a g-zero pair a,e but are covered by Theorem A.

Thus a uniform augmented solution with a hostile auxiliary graph that genuinely goes beyond absorption into a new pair witness would need nonstabilizing middle slices, or additional information beyond a fixed pair-label template. For any Boolean slice, failure of eventual stability means BOTH its true set and false set are unbounded in t. This is a precise next design target, not a sufficient condition. The result also motivates choosing different row and column pair witnesses, with an explicit mixed criterion rather than relying on uniform compatibility of both endpoints.

## 5. Reproducibility and scope

Actual local Python execution of check_eventual_middle_gates.py: 512 directed relations on three labels (39 safe); 6,912 threshold witness cases; 8 admissible mixed matrices and 160 zero-triple checks; 256 binary-label Boolean gates (34 safe), 272 diagonal-projection checks. All assertions passed. The initial mixed fixture had zero admissible matrices; it was corrected to a triangle-free adjacent-row graph and rerun with explicit nonvacuity assertions. These are finite mechanism tests, not verification of the infinite-cardinal proofs.

No independent review, Lean verification, or historical novelty assessment. Corrected 1218 assumes GCH, and the stronger ZFC target still entails the open cofinality pair problem 1168 in the strong-limit case: https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; https://arxiv.org/abs/2502.16625 . Upstream PR #8492 and Postprint v0.2 unchanged.
