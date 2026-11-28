# Quotient-equality gates: hereditary non-domination and transitive matrices

2026-11-28. Written ZFC proof candidates, pending independent review, novelty assessment and Lean verification. Continues ACTIVATION_AND_APPROXIMATE_BASES.md and FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md. Neither corrected Erdős 1218 nor its strengthened ZFC version is solved.

## 0. Goal and dependencies

Let k be singular strong limit, t=cf(k), L=k⁺. The target is L ↛ (k,(4)_omega)^3. For the intended instance t=mu⁺, mu=aleph_omega. Sections 2–4 assume cf(mu)=omega and c=2^aleph_0<mu, which follows from the original GCH hypothesis but not from k being strong limit. No SCH assumption 2^mu=mu⁺ is needed. The necessary auxiliary pair relation in ZFC is a separate open obligation. Use the full-matrix criterion in FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md.

## 1. Reassessment: activation gates admit a stronger absorption

<1>1. Let Q(a,b,e) iff a≠e, pi(a)=pi(e), and R(pi(a),pi(b)), with R containing no directed transitive triangle (repetitions allowed). Define H(x,y) for x<y to be 1 if R(pi(x),pi(y)), otherwise 2 if R(pi(y),pi(x)), otherwise 0. Its diagonal is zero.

<1>2. Each positive color of H excludes a monochromatic triangle: on x<y<z, color 1 implies a transitive triple in the given order, color 2 in reverse order. R is irreflexive, so Q implies b≠e and H(b,e)>0 (H extended symmetrically).

<1>3. For countably many such gates combine their incoming H tests with g_in using distinct countable positive tags and first-applicable priority. Call this stronger graph h_in. It excludes nonzero monochromatic triangles. Every h_in-zero column is g_in-zero and makes every activation gate false.

<1>4. Therefore if the activation-augmented construction succeeds uniformly, the ordinary two-ended lift using g_out and h_in also succeeds uniformly. In fact this implication holds for any fixed labeling d, by pointwise containment of zero triples. One may combine both pair graphs into one stronger graph for symmetric two-ended lifting.

<1>5. QED.

The earlier dense OUTER support result remains valid, but incoming support suffices for absorption. This holds without regularity or cardinal arithmetic. More generally any countable safe gate family dominated by triangle-safe positive pair tests on (a,e) and (b,e) admits the same absorption. Domination by (a,b) alone is not automatically absorbed, since those labels need not occur in a common row or column. Below we establish failure of domination even with all three pair positions available.

## 2. Construct dense quotient-equality gates in ZFC

Assume cf(mu)=omega, c=2^aleph_0<mu, t=mu⁺. Choose increasing infinite cardinals lambda_n<mu cofinal in mu with lambda_n⁺<mu. By König's theorem, |prod_n lambda_n⁺|>sum_n lambda_n=mu. Choose an injection f:t→prod_n lambda_n⁺ and put pi_n(x)=f(x)(n). No exact product cardinality is required. Define

Q_n(a,b,e) iff pi_n(a)=pi_n(b) and pi_n(a)≠pi_n(e).

THEOREM 1 (safety).

<1>1. Suppose Q_n(p,q,s), Q_n(p,v,u), Q_n(s,r,u), Q_n(q,r,v).
<1>2. The first two predicates give pi_n(p)=pi_n(q)=pi_n(v).
<1>3. The fourth predicate requires pi_n(q)≠pi_n(v). Contradiction.
<1>4. QED.

Distinct tags preserve safety for countably many gates. This is quotient equality, not equality of actual labels.

THEOREM 2 (large fibers in every large restriction). For every X⊆t of size t some coordinate n has more than c distinct fibers each meeting X in t points.

<1>1. For each n delete from X all fibers of pi_n meeting X in fewer than t points. There are at most lambda_n⁺<mu such fibers, each of size at most mu. Over all n at most mu points are deleted.
<1>2. The remainder Y has size t. Every fiber meeting Y meets X in t points.
<1>3. If every pi_n[Y] had size at most c, injectivity would give |Y|≤c^aleph_0=c, contradiction.
<1>4. QED.

For stationary X the same proof deletes nonstationary fibers: there are at most mu<t across all n, so their union is nonstationary by t-completeness of the nonstationary ideal. The remainder is stationary, and hence some coordinate has more than c stationary fibers relative to X.

COROLLARY. On every t-sized restriction X some gate has endpoints a,e∈X whose true and false middle slices both have size t in X; on every stationary restriction X both sides can be stationary relative to X. Choose a,e from two distinct large (stationary) fibers. The true slice is the fiber of a; the false slice contains the fiber of e. Thus no large restriction makes all slices sparse or eventually stable, and no stationary restriction has the relative stationary dichotomy of OSCILLATING_SLICE_REDUCTION.md.

## 3. Hereditary resistance to countably many triangle-safe pair tests

THEOREM 3 (ZFC). For the same fixed gates (Q_n), for every X⊆t of size t and every countable family h_m:[X]^2→omega excluding nonzero monochromatic triangles, there are three DISTINCT labels e<a<b in X and n such that Q_n(a,b,e) holds and all three pairs among a,b,e have color zero in every h_m.

This rules out pointwise domination on any t-sized label restriction by countably many triangle-safe pair tests, even allowing all three pair positions. The condition b>max(a,e) is compatible with separated row geometry. Directed tests with no transitive triangle are included by encoding their two orientations as in section 1.

Proof.

<1>1. Combine h_m into one h by first-applicable positive tagged color. h-zero is simultaneous zero and h excludes nonzero monochromatic triangles.
<1>2. By Theorem 2 choose n and c⁺ distinct fibers U_alpha of pi_n restricted to X, each of size t. Assume the asserted configuration does not exist.
<1>3. For every x∈U_alpha and beta≠alpha, the set Z(x,beta)={y∈U_beta:y>x and h(x,y)=0} has size at most c.
  <2>1. Otherwise apply the classical Erdős–Rado relation (2^aleph_0)⁺→(aleph_1)^2_aleph_0 on a subset of size c⁺.
  <2>2. Its homogeneous set must have color zero by triangle exclusion. Choose two distinct members a<b and put e=x.
  <2>3. Now e<a<b, all pairs are h-zero and pi_n(a)=pi_n(b)≠pi_n(e). Contradiction. QED <1>3.
<1>4. Recursively select increasing x_alpha∈U_alpha for alpha<c⁺ such that every pair is h-positive.
  <2>1. At stage alpha the supremum of earlier choices is below t by regularity.
  <2>2. The union of Z(x_gamma,alpha) over gamma<alpha has size at most c*c=c.
  <2>3. U_alpha has t points above the earlier choices; select outside the union.
  <2>4. This ensures h(x_gamma,x_alpha)>0 for every gamma<alpha. QED <1>4.
<1>5. Apply Erdős–Rado again to the c⁺ selected points. Their homogeneous triangle must be nonzero, impossible.
<1>6. QED.

This is a direct cardinal argument, not an inference from finite experiments. It strengthens earlier non-domination examples by surviving every t-sized restriction, covering all pair positions, and supplying distinct labels in the required order. It does NOT prove that every bad matrix realizes a detected triple; individually available labels need not occur together in that matrix.

## 4. Exact full-matrix interpretation: coordinatewise transitivity

Assume the endpoint pair witnesses and full-matrix hypotheses of earlier notes. Define c_n(i,j)=pi_n(m_ij) for i<j<t. For each n and value v let E_(n,v) be the increasing-index relation defined by c_n(i,j)=v.

THEOREM 4 (ZFC). M3 of the full-matrix criterion for this family is equivalent to transitivity of every E_(n,v).

<1>1. For i<j<l, Q_n(m_ij,m_jl,m_il) is false iff c_n(i,j)=c_n(j,l) implies c_n(i,l)=c_n(i,j).
<1>2. This is exactly transitivity. The equal-index cases i=j or j=l are automatic (b=e or a=e).
<1>3. QED.

Equivalently put N_(n,v)(i)={j>i:c_n(i,j)=v}. These sets partition the later indices for each i,n, and

j∈N_(n,v)(i) implies N_(n,v)(j)⊆N_(n,v)(i).

The outstanding uniform detection problem is now concrete: construct endpoint pair graphs such that no t separated bounded row domains, with outgoing-zero rows and incoming-zero columns, admit a triangular matrix whose coordinate edge colorings are all transitive in each color class. Diagonal entries are genuine variables. Theorem 3 gives local expressive power, not global detection.

Under EB of ACTIVATION_AND_APPROXIMATE_BASES.md it would suffice to prove that each endpoint-compatible transitive matrix admits a bounded set J of mu rows and reference column j above J such that unboundedly many later columns l agree with j on ALL coordinates simultaneously for all but fewer than mu rows in J. Joint injectivity gives actual approximate agreement, contradicting EB. Exact agreement on a fixed mu-sized subset across unboundedly many columns would also suffice. Neither condition is established. Stabilization coordinate by coordinate on different unbounded sets is insufficient: countable intersections of unbounded sets can be empty.

## 5. Evidence and next obligations

Executed check_quotient_gates.py locally in this turn: 46,656 six-label assignments for safety; all 729 three-class edge colorings of four indices (285 transitive cases) checked for equivalence with the gate and nested-neighborhood formulation; 39 safe activation relations, 780 projection triangle checks, and 360 activation-to-pair implications. All assertions passed. SHA-256 of exact script: 16589dc0f99570738ecd8ea3f0f97017fbf42bfe960f68447764d98c7e2acbc6. Finite checks verify mechanisms, not infinite existence or novelty.

Next: derive a small extension basis from transitive coordinate matrices with separated bounded rows, or identify a hostile matrix satisfying transitivity to refine the construction. Do not infer global detection from non-domination. Corrected problem assumes GCH (https://erdosproblems.ai/wiki/problems/set_theory/E1218). Classical Erdős–Rado relation stated in Hrbacek and Jech, Introduction to Set Theory, section 2.3, https://u.cs.biu.ac.il/~tsaban/Pdf/HJ_backup.pdf . The separate reported Lean non-strong-limit proof at 0779d7b8a65dbdb3d722cc6f67d68dc03171b226 is unchanged. No Lean execution this turn. Upstream PR and Postprint unchanged.
