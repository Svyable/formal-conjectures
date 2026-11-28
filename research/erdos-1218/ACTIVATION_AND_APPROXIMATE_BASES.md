# Activation gates and approximate extension bases

2026-11-28. Written ZFC proof candidates, pending independent review, historical novelty assessment and Lean verification. Continues FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md at d28ecfe8e5329101fa9bb8fc37bfd9f5dbd291df. No resolution of corrected Erdős 1218 or its stronger ZFC form. We distinguish the original GCH problem from the stronger goal throughout.

## 0. Assumptions and dependencies

Let k be singular strong limit, t=cf(k)=mu⁺, where mu is infinite singular (the target has mu=aleph_omega), and L=k⁺. No assumption that mu is strong limit is needed for the new lemmas. Use the full gate matrix equivalence of FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md: a bad matrix (m_ij:i≤j<t) has nonempty bounded separated rows R_i, outgoing-zero rows for g_out, incoming-zero columns for g_in, and Q(m_ij,m_jl,m_il)=false for every added gate and i≤j≤l. Both pair graphs exclude nonzero monochromatic triangles, and g_out excludes t-sized zero sets. Extra gates use disjoint countable tags. The existing non-strong-limit Lean contribution is unchanged. No Lean execution this turn.

## 1. A first-principles construction: class-activation gates

Let pi:D→I be a surjection, and assume every fiber has at least three elements. Let R be an arbitrary directed relation on I (loops initially permitted). Define

Q(a,b,e) iff a≠e and pi(a)=pi(e) and R(pi(a),pi(b)).

THEOREM 1 (ZFC). Q is universally quadruple-safe iff there are no i,j,k∈I (repetition allowed) with R(i,j), R(i,k), R(j,k).

Proof.
<1>1. Assume all four predicates Q(p,q,s), Q(p,v,u), Q(s,r,u), Q(q,r,v) hold.
  <2>1. The class equalities imply pi(p)=pi(s)=pi(u)=i and pi(q)=pi(v)=j. Put pi(r)=k.
  <2>2. The four activation conditions imply R(i,j), R(i,k), R(j,k). Contradiction if R has no such triple.
<1>2. Conversely, given such a triple choose p,s,u as three distinct representatives in fiber i, q,v as two distinct representatives in fiber j, and r in fiber k. These choices may overlap across the two groups if i=j; no constraint forbids that. All four predicates hold.
<1>3. QED.

The sufficient direction does not require minimum fiber sizes. In particular R must be irreflexive in the stated equivalence. We can use countably many such gates by disjoint tagging.

A concrete dense, oscillatory example: partition t into A,B of cardinality t, and let R be the single directed cut A→B on the two class indices. Then Q(a,b,e) holds iff a,e∈A, a≠e, b∈B. For each distinct a,e in A the middle slice is B (size t and complement size t). The directed outer support contains all distinct ordered pairs within A. This is not dominated by countably many transitive-triangle-free directed outer relations if t>2^aleph_0. Indeed if such a cover existed, for each ordered a<e from A choose the first relation containing (a,e). Erdős–Rado (2^aleph_0)⁺→(aleph_1)^2_aleph_0 yields a monochromatic three-element set and hence a transitive triangle in that relation. This rules out a cover by countably many such outer pair tests, not every possible representation or reduction to pair colorings. The example itself vanishes on either large class and does not detect all large sets.

## 2. Activation has an exact meaning in the full matrix

THEOREM 2 (ZFC). In a bad full matrix for the gate Q above, for every i≤j≤l<t,

pi(m_ij)=pi(m_il) and R(pi(m_il),pi(m_jl)) imply m_ij=m_il.

Proof: otherwise the three values satisfy Q in exactly the pattern forbidden by M3. QED.

Conversely these implications for every class-activation gate and every index triple are precisely M3 for that collection of gates. Thus this is an exact reformulation, not merely a sufficient condition for M3. It covers i=j and j=l as well as three distinct indices.

This gives a concrete mechanism for forcing agreements between columns without imposing a triangle-free outer support on individual labels. The remaining problem is how to activate sufficiently many rows in each of sufficiently many columns.

## 3. Strengthened stabilization lemma using eventual blocking

Assume additionally that g_in has (EB): every g_in-zero T⊆t of size mu has an ordinal bound b_T<t above which no vertex is g_in-zero adjacent to all of T. The earlier small-domain stick adaptation supplies EB under local SCH, not unconditionally. The statements below are ZFC implications from EB.

THEOREM 3 (approximate agreement elimination). In a bad full matrix, for ANY set J of mu row indices, and ANY reference function p:J→t, for all sufficiently late columns l,

|{i∈J:m_il≠p(i)}|=mu.

Proof.
<1>1. J is bounded in t by regularity. Partition J into mu disjoint sets J_a, each of size mu (using mu*mu=mu).
<1>2. Suppose t many columns l>sup J differ from p on fewer than mu coordinates. Each disagreement set meets fewer than mu of the J_a, so there is some a(l) with m_il=p(i) for every i∈J_(a(l)).
<1>3. There are mu possible indices a(l). By regularity of t, one fixed a is chosen on t many columns.
<1>4. For each of these columns, the labels p(i), i∈J_a, lie in their respective separated row ranges and are distinct. They form one fixed g_in-zero set T of size mu, since they occur together in a g_in-zero column. This works even though p was not assumed to be a zero transversal or even to take values in the correct rows.
<1>5. The diagonal labels m_ll for those columns are distinct and unbounded by separation; all are g_in-zero adjacent to every member of T. This contradicts EB.
<1>6. Therefore the set of late columns having fewer than mu disagreements has size <t, hence is bounded. All other columns have exactly mu disagreements. QED.

COROLLARY 3.1 (packing). Fix any family of at most mu sets J of mu rows, and an unbounded set of column indices. There is an increasing sequence (l_a:a<t) from that set, beyond the supremum of all chosen rows, such that for any a<b<t and every prescribed J,

|{i∈J:m_i,l_a≠m_i,l_b}|=mu.

Proof: recursively choose the next column above the exceptional bounds of Theorem 3 with the earlier columns as reference functions on each J. Fewer than t bounds are involved because |a|≤mu and there are at most mu prescribed J. Regularity provides a later column from the given unbounded set. QED.

This strengthens exact trace proliferation and per-vertex disagreement suprema in the prior notes: it rules out approximate agreement with a fixed reference even when the exceptional rows vary freely with the column. It does not assert that any two columns must have small agreement, or that all the preceding rows disagree simultaneously.

## 4. A strictly more flexible sufficient hypothesis than exact extension bases

Define an approximate extension basis on a family J of mu separated bounded g_out-zero row domains S_i as a collection B of at most mu reference functions p:J→t. We do not require references to be actual zero transversals, or even take values in S_i. For every extendable trace N(z) from the earlier extension-basis definition, require that it contain SOME g_in-zero transversal h of those rows with |{i:h(i)≠p(i)}|<mu for some p∈B.

THEOREM 4 (ZFC implication). If g_in satisfies EB, and every separated t-row system of bounded g_out-zero domains admits some mu rows with an approximate extension basis, then the ordinary two-ended lift succeeds uniformly. The same is true with additional safe gates.

Proof.
<1>1. Assume a bad matrix and take J,B from the hypothesis.
<1>2. For each p∈B and each member J_a of a partition of J into mu sets of size mu, retain T_(p,a)={p(i):i∈J_a} if it has size mu and is g_in-zero. There are at most mu retained sets. For each choose an EB bound.
<1>3. Every extendable trace containing a transversal h within fewer than mu disagreements of p must contain one retained T_(p,a): pick a piece disjoint from the disagreements. Its values lie in distinct rows and form a zero subset of h.
<1>4. The supremum of all EB bounds is below t. A late diagonal m_ll beyond it nevertheless has an extendable trace, by the incoming-zero column condition. Contradiction. QED.

Exact extension bases imply this approximate version by using their transversals as references. The proof reduces approximate bases to a small family of *partial* transversals (each on mu rows), not necessarily to the earlier exact full-transversal basis. No strict separation of the two sufficient conditions in infinite models is claimed.

COROLLARY 4.1 (activation criterion). Suppose for every matrix satisfying M1 and M2 there are a column j, a set J⊆j of mu rows, and an unbounded set of later columns l such that, for all but fewer than mu i∈J, there exists some class-activation gate (pi_n,R_n) satisfying
pi_n(m_ij)=pi_n(m_il) and R_n(pi_n(m_il),pi_n(m_jl)).
Then, assuming EB, the augmented lift succeeds uniformly.

Proof. If the matrix also satisfies M3, Theorem 2 forces m_ij=m_il at all those activated rows. For unboundedly many l, fewer than mu disagreements with the fixed reference column j remain, contradicting Theorem 3. QED.

This criterion uses only endpoint-compatible candidate matrices for its hypothesis, not the gate-free condition it aims to disprove. It supplies an explicit construction obligation. It is NOT established for any choice of the countable activation family at the target cardinal.

## 5. A limitation: finite partition ensembles can be avoided

LEMMA (ZFC). For regular t, any finite collection of partitions of t has a t-sized subset X on which each partition is either constant or injective (its class map restricted to X).

Proof: recursively thin the current t-sized set for one partition. If it has a class of size t, retain that class. Otherwise each class meets it in <t points; regularity implies at least t distinct classes meet it, so take one representative per class. Previous constant/injective conditions survive thinning. QED.

A class-activation gate with irreflexive R vanishes identically on X³ if its partition is constant, since R(i,i) is false; if injective, pi(a)=pi(e) forces a=e. Therefore every finite activation ensemble vanishes on a common t-sized label subset. Countable collections of partitions whose fibers all have size <t also have a simultaneous injective restriction: at each step exclude the union of the fibers through every earlier chosen point, in all countably many partitions, a union of fewer than t sets of size <t by uncountable regularity. Countable partitions whose joint profile space has size <t have a simultaneous constant restriction by pigeonhole. Neither reasoning covers arbitrary countable mixed partitions.

If the endpoint graphs admit a bad separated zero-transversal system on every t-sized label subset (as happens for the same hereditary prefix-local witness in the earlier notes), these restrictions yield a hostile matrix for the corresponding activation ensemble. No assertion is made that all endpoint graph pairs have this hereditary property; in particular EB excludes the prefix-local class used there.

This leaves a genuine construction frontier: countably many coordinated partitions, not reducible to common constant or injective behavior, whose activations synchronize columns on mu rows modulo fewer than mu exceptions. The number of gates alone does not guarantee this.

## 6. Evidence and next obligations

Executed check_activation_gates.py locally in this session. It enumerated all 512 directed relations on three classes, 39 safe, checking both the classification and a concrete witness for every unsafe relation. For a dense cut gate on nine labels it checked all 531,441 six-label assignments, with no forbidden quadruple. It also checked 299 finite disagreement patterns for the partition argument in Theorem 3. All assertions passed. SHA-256 of the executed script: 579e9ddbd451ad1a01ce03189cd2b2ccd9fde8cefd392c3b38b8e6b60adc323e. Finite checks do not certify infinite-cardinal arguments.

Proof obligations: (1) establish the activation criterion or approximate extension bases using specially selected endpoint graphs; (2) for the stronger ZFC target, independently obtain the necessary pair relation at t without SCH; (3) independently review and formalize these written proofs. The original GCH case remains open, as does the stronger target. No claim of historical novelty. Postprint and upstream PR #8492 unchanged.

References: FULL_GATE_MATRIX_AND_EXTENSION_BASIS.md; SMALL_DOMAIN_STICK_TRANSFER.md; PREFIX_CONE_TRANSVERSAL_OBSTRUCTION.md; corrected problem https://erdosproblems.ai/wiki/problems/set_theory/E1218 ; Garti–Hayut–Shelah, arXiv:2502.16625, https://arxiv.org/abs/2502.16625 . Classical Erdős–Rado used only for the dense-support non-domination statement.
