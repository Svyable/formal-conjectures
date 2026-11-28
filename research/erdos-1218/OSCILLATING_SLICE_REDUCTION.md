# Oscillating gates, large restrictions, and splitting obstructions

2026-11-28. Written proof candidates; no independent review, novelty determination or Lean verification. Extends EVENTUAL_MIDDLE_GATE_REDUCTION.md at 46a6577. Main reduction is ZFC; the final example is conditional on local SCH and an auxiliary negative pair witness. No solution to corrected Erdős 1218 or its strengthened ZFC form.

Let k be singular strong limit, t=cf(k)>omega, L=k⁺. Let g:[t]^2→omega exclude nonzero monochromatic triangles and t-sized zero sets, with g(a,a)=0. For a countable family of Boolean gates Q_n(a,b,e) on t^3, define the middle slice

S_n(a,e)={b<t:Q_n(a,b,e)}.

The augmented triple lift on a pair label map d:[L]^2→t uses the two-ended g tests and the Q_n as separately tagged positive tests, with first-applicable priority. For each Q_n assume universal safety: there are no p,q,r,s,v,u (not necessarily distinct) with Q_n(p,q,s), Q_n(p,v,u), Q_n(s,r,u), Q_n(q,r,v) all true.

## 1. Exact intersection formulation for arbitrary gates

For one gate Q (omit n), universal safety is equivalent to

S(s,u) ∩ S(q,v)=empty

for every p,s,u and every q∈S(p,s), v∈S(p,u).

Indeed a member r of the intersection is precisely the missing common middle label in the forbidden four equations. This is an exact condition without stability, sparsity, ordinal order or distinctness assumptions.

In particular, if the directed support R(a,e) iff S(a,e) is nonempty has no directed transitive triangle (including repetitions), any arbitrary restriction of its middle slices is safe. The support need not be small; this immediately allows large oscillating slices. Thus density or oscillation by itself does not measure independent detection power.

## 2. ZFC restriction theorem: relative eventual stability

Suppose X⊆t has size t, and for every a,e∈X and n<omega, one of S_n(a,e)∩X or X\S_n(a,e) has size <t. Then uniform success of the augmented lift over all uniformly locally small rank maps (equivalently over all local-injection rank maps for this implication) implies existence of a single negative pair witness on t whose ordinary two-ended lift succeeds uniformly.

Proof: X has order type t by regularity. Restrict all gates and g to X, and define R_n(a,e) by eventual positive truth along X. The hypothesis and regularity make the restriction eventually stable. The proof of EVENTUAL_MIDDLE_GATE_REDUCTION.md applies on this ordered label space. More explicitly a directed transitive triple in R_n prohibits any R_n edge with both endpoints sufficiently late in X, by the slice intersection formulation. Thus after deleting a bounded initial segment of X, all countably many R_n are irreflexive and transitive-triple-free.

Define D_n(a,e)=Q_n(a,e,e), which is irreflexive and transitive-triple-free by the four-equation safety criterion, without any stability requirement. On the remaining X combine g and both ordinal orientations of R_n and D_n into a single tagged pair graph g*. Each tag forbids a monochromatic triangle; any g*-zero set is g-zero. Identify X with t by its increasing bijection.

If g* fails uniform two-ended lifting, the exact matrix criterion supplies a separated bad zero-transversal system in X. Thin its rows so that all labels in each later row exceed the stabilization thresholds along X for all ordered pairs in each earlier row and all n. This is possible by regularity: each row has cardinality <t and there are <t previous rows. The first-beta-transversal property survives any such thinning. The reverse matrix construction in EXACT_TWO_ENDED_MATRIX_CRITERION.md, using the ACTUAL ordinal ranks in X, now supplies a local-injection rank labeling on L with a zero k-set for the augmented lift: endpoint tests vanish; with first two vertices in one block, b=e and the D_n vanish; with first two vertices in distinct blocks, a,e lie in the earlier row and b is later, so Q_n equals R_n(a,e)=false. Equal labels cause no issue because both projections are irreflexive. Contradiction. This proves the implication. We do not assert equivalence for the original gates on labels outside X, nor success for any specific rank map.

Consequently an augmentation escaping this reduction must have the following internal splitting property: for every X∈[t]^t, there exist a,e∈X and n with both S_n(a,e)∩X and X\S_n(a,e) of size t. In particular its global slice family must split every t-sized subset. The internal condition is stronger than global splitting. A splitting family is a family of subsets with this two-sided size property for some member on each t-sized X. See Raghavan–Shelah, Two results on cardinal invariants at uncountable cardinals, https://dilip-raghavan.github.io/Papers/abrd.pdf (background terminology). The proof here does not depend on external splitting-number results.

If t=mu⁺ with mu singular strong limit, fewer than mu DISTINCT middle slices cannot meet this necessary internal splitting condition: their joint membership profiles have cardinality at most 2^sigma<mu for an infinite sigma<mu (finite sigma is immediate), so some profile fiber X has size t. All gates are constant in the middle on X. This applies even if all individual slices are large and co-large, and even when their number of occurrences is t. It is a lower bound on distinct slices for escaping this reduction, not a sufficient cardinality condition for independent detection.

## 3. ZFC stationary restriction theorem (genuinely cofinal oscillation)

Let S⊆t be stationary. Suppose for every a,e<t and n, the set S∩S_n(a,e) or S\S_n(a,e) is nonstationary. There is a club C⊆t such that for every b∈S∩C and a,e<b,

Q_n(a,b,e)=R_n(a,e),

where R_n(a,e) is true iff S\S_n(a,e) is nonstationary. Since S is stationary, exactly one of the two sides is nonstationary. Choose a club C_(n,a,e) avoiding that side. For each alpha<t intersect all these clubs for a,e≤alpha and n<omega (fewer than t clubs); take the diagonal intersection of the resulting t clubs. This is a club C, and it has the claimed property.

Put X=S∩C. If R_n contains a directed transitive triple (p,s,u) in X, then there cannot be an R_n edge (q,v) in X with q,v>max(p,s,u). Otherwise choose r∈X above all five labels, use the diagonal club identity four times and contradict safety. Thus all R_n are transitive-triple-free and irreflexive on a common tail of X. Add D_n and g as in section 2, obtaining g*. Any separated bad system for g* on this tail gives an actual hostile labeling by the reverse matrix construction, since every later middle label b automatically exceeds its earlier a,e and lies in X. Hence uniform success again implies existence of a uniformly successful ordinary two-ended pair witness.

Unlike section 2, this reduction applies to slices and complements which are both unbounded along X before the club restriction, or which are stationary in t but have one nonstationary side relative to S. For example, arbitrary changes on nonstationary middle sets can be removed by diagonal club restriction (provided the diagonal projections are included in g*). No simultaneous global tail stability is assumed. If the reduction is to fail for every stationary restriction, the middle slices must stationarily split every stationary S (at least one slice has both sides stationary relative to S). This is again only a necessary condition to escape this route; no general ability to find such an S of relative dichotomy is asserted.

## 4. Maximal oscillation can still be completely redundant (conditional example)

Assume mu is an infinite singular strong-limit cardinal, t=mu⁺, 2^mu=t, and g is a negative pair witness as above. We give countably many universally safe gates Q_n such that EVERY t-sized X has an internally splitting slice, yet the added gates never change which triples are zero. This shows the next target cannot be merely to manufacture a splitting family of slices.

### 4a. A robust splitting family

Construct distinct functions f_alpha:mu→{0,1} (alpha<t) such that for every I⊆mu of size mu and p:I→{0,1}, at most mu of the functions extend p. There are at most 3^mu=2^mu=t such partial assignments. Enumerate them (p_alpha:alpha<t). At stage alpha, avoid all p_beta for beta≤alpha and all previously chosen full functions. There are at most mu forbidden partial assignments, each with domain of size mu. List them in order type at most mu. For each assignment choose a fresh coordinate in its domain and prescribe the opposite bit; fewer than mu coordinates have been used at any step. Fill the remaining coordinates arbitrarily. This constructs a new total function, distinct from all earlier ones, avoiding every previously listed partial assignment. A fixed p is therefore extended only by functions chosen before its enumeration stage, a set of size at most mu.

For i<mu put B_i={alpha<t:f_alpha(i)=1}. For EVERY X of size t, fewer than mu indices i fail to split X. Otherwise choose mu nonsplitting indices I and their majority bits p. Each exceptional set in X has size <t, hence at most mu; their union over I has size at most mu. Removing it leaves t functions all extending p, contradiction. Thus the family of splitting indices for X is co-small in mu, in the sense that its complement has cardinality <mu. This construction uses local SCH to enumerate all partial assignments in t steps; it is not claimed unconditionally.

### 4b. Every large subset has a vertex with mu incoming positive neighbors

For any X∈[t]^t, all but fewer than t vertices e∈X have mu earlier nonzero g-neighbors in X. If t many vertices had fewer, thin them to t vertices with a uniform cardinal bound chi<mu on these degrees, by pigeonhole over at most mu possible bounds. Greedy coloring in increasing order with chi⁺ colors (take chi infinite) gives a proper coloring of their nonzero-edge graph: each vertex has at most chi earlier neighbors. Since mu is a limit cardinal, chi⁺<mu<t. One color class has size t by regularity, yielding a g-zero set, contradiction. Each e<t has at most mu predecessors, so the high degree is exactly mu.

### 4c. Safe gates with unavoidable internal splitting

For each e<t choose an injection h_e:e→mu. For n>0 define

Q_n(a,b,e) iff a<e, g(a,e)=n, and b∈B_(h_e(a)).

The directed support is contained in the ordinal-forward color-n graph of g, which has no transitive triangle by the negative pair witness hypothesis. Section 1 implies universal safety. The gate is entirely redundant for the two-ended lift: its truth always implies g(a,e)>0, so adding it cannot alter the zero sets, whatever the pair labeling d is.

For any X of size t choose e∈X with mu earlier positive neighbors a∈X. Their indices h_e(a) form a set of size mu; fewer than mu indices fail to split X. Choose one a with a splitting index, and set n=g(a,e)>0. Then S_n(a,e)=B_(h_e(a)) splits X. This is an internal slice, with both endpoints in X. Thus the whole countable family has no large restriction to which section 2 applies, despite being completely redundant. The same example also defeats stationary dichotomy on every stationary S: if mu coordinates failed to stationarily split S, remove the union of their nonstationary minority sets (a union of mu<t nonstationary sets is nonstationary). The remaining stationary set of t functions would extend one partial assignment on mu coordinates. Hence fewer than mu coordinates fail stationary splitting, and section 4b provides an internal endpoint pair hitting one of the splitting coordinates.

Under 2^mu=t for mu=aleph_omega the required g exists by the classical Erdős–Hajnal–Rado pair theorem (as restated by Garti–Hayut–Shelah, https://arxiv.org/abs/2502.16625). The conditional example is NOT a proof of that auxiliary relation in ZFC, nor a successful lift. Its purpose is to separate oscillation from additional detection power.

## 5. Verification and next research target

Actual local Python execution of check_oscillating_gates.py: all 256 binary-label slice profiles classified with agreement between the intersection and six-label safety tests (34 safe); all 20,465 arbitrary middle refinements of 39 transitive-triangle-free directed relations on three labels passed; 8,000 finite cylinder-avoidance constraints passed. These test finite mechanisms, not cardinal compactness or infinite proof correctness.

The next target must use slice interaction genuinely beyond a countable collection of triangle-free pair supports. The exact intersection constraint in section 1 supplies a design requirement: if three outer directed supports form a transitive triangle, the corresponding fourth positive slice must be disjoint from the third slice whenever its endpoints can be chosen from the first two. This is a specific cross-slice constraint not captured by density, splitting or eventual stability alone. A proof that these constraints allow or forbid uniform large-set detection is still missing. A specially chosen nonuniform label map remains another open route.

Corrected source statement assumes GCH (https://erdosproblems.ai/wiki/problems/set_theory/E1218); the stronger ZFC target still entails the open cofinality pair relation in its strong-limit case. No independent review, novelty assessment or Lean verification. Upstream PR #8492 and Postprint v0.2 unchanged.
