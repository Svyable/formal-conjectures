# LB-001: adjunction countermodels and cutting planes

**Status:** author-side exact finite evidence; geometric interpretation and independent review pending. No conjecture is solved. This is a research branch of the public fork, not a change to the upstream Formal Conjectures benchmark. No claim of priority or kernel verification.

## Reproduce

From the repository root:
```sh
cd Research/Topology4D
python3 polygon_direct.py
python3 finite_countermodel.py
```
Python 3.10+, standard library, do not use -O. The checker recomputes the 16 x 16 oriented linking block, reconstructs induced-nerve chain coordinates, verifies the integral evaluation witness, and checks four new adjunction cuts. The local original scripts and data were executed; the reorganized branch checker has not been run end to end in this environment. From the repo root, `lake env lean Research/Topology4D/PairingCertificate.lean` is the intended check on the repository's Lean/mathlib pin. Lean is unavailable locally. The module contains two elementary arithmetic declarations, no sorry or added axioms. It is deliberately outside the conjecture benchmark.

## Finite countermodel

The rational degree-two color model has 1188 dimensions in 118 character blocks. Its 790 selected polygon witnesses span them via 59 complementary character pairs. The 53 and 58 blocks each have dimension 16. The ambient orientation character is 15; these are complementary. Put all evaluation coordinates outside these two blocks equal to zero. The ordered basis evaluations are

u = [4,-4,4,4,-4,-4,4,-4,-4,-4,8,8,8,8,8,-8]
v = [-4,4,-4,2,-4,4,4,-4,-4,4,-4,8,8,8,8,-8].

For each ordered basis let U_i be its facet-color subgroup, and a_i=4u_i/|U_i|, b_j=4v_j/|U_j|. The integer vector z in PairingCertificate.lean satisfies Lz=a for the computed linking block L and b dot z=136. With the conditional intersection normalization M_ij=|U_i||U_j|L_ij/128, the square is 16 b dot z = 2176.

All selected polygon orbit evaluations are even integers and satisfy |K.S| <= 2g(S)-2. Only 36 of the 790 selected polygons have a compatible character (18 in each block); each has at most one of the two, so every translate has the same absolute evaluation. The remaining 754 have evaluation zero. The checks use the full coordinates in the two character blocks, not just the basis directions. When expressing a projected polygon as a combination of projected basis cycles the raw nerve coordinates must be scaled by |U_P|/|U_basis|.

This **refutes the proposed sufficiency of the selected finite inequalities and their parity tests** in the rational pairing model, not LeBrun's conjecture. The candidate functional need not be an integral characteristic cohomology class on the full manifold. No SW nonvanishing is established.

## Separating hexagons

Four other polygons of character 58 have rank 4, length 6 and crossing-free link projections. The smooth full-orbit genus bound is 5, hence the adjunction limit is 8. Their evaluations are:

| Polygon | evaluation | limit |
|---|---:|---:|
|22,32,116,67,107,118| -40 | 8 |
|24,34,118,69,109,110| -36 | 8 |
|26,36,110,61,101,112| -12 | 8 |
|28,38,112,63,103,114| -52 | 8 |

The checker verifies the exact values. In each of the two active character nerves there are 25 induced 5/6-cycles. All 50 were checked against the witness; four violations, no odd evaluations. After adding all 50 constraints with computed Seifert genus bounds, a bounded 15-start integer search did not find another square-2176 witness in these two blocks. This is not exhaustive, not a proof of infeasibility, and not used in the certificate.

## Fourier budget reduction

Write x_i=K.A_c(P)/(2g(P)-2). For every chosen polygon with positive denominator, Parseval on the orbit of its class yields sum_c x_(P,c)^2 <= 1. For a pair of coordinates, 2w|xy| <= w(t x² + y²/t), t>0. Assign the two terms to their respective polygon budgets; each budget is bounded by its largest accumulated coefficient. Using all 59 previously computed blocks, the unit-weight bound is 166752 (previous independent-coordinate bound 242320). Positive rational diagonal scaling chosen heuristically and evaluated exactly gives ceiling 154491. Neither comes close to 2176. The optimization run is not a proof of optimality. The full-block scaling experiment is exploratory; the committed compact checker addresses the decisive countermodel in one pair.

## Next attacks

* Add low-genus constraints to defeat explicit countermodels rather than select a basis solely by independence. Seek an exact certificate for the full constrained quadratic upper bound; if a witness persists, compute the integral characteristic coset and test it.
* Generalize to all 59 complementary pairs; exploit inverse Fourier coupling across pairs.
* Explore the metric-dependent LeBrun curvature bound in combination with the deck action and harmonic decomposition. It gives a constraint on the self-dual component, not automatically a bound excluding 2chi.
* Separately, audit ribbon-preserving cable concordances and compare enriched Khovanov modules for the (3,4)-cable of the certified-slice candidate 18_nh00000601. No module computation yet.

## Geometric bridge and references

The finite model uses the color gluing of the right-angled 120-cell. In a character c the dual two-cycle is represented by a polygon in the induced nerve. Projecting a full-orbit surface gives a coefficient |U_P|/128 at the reference tile; complementary-character supports are disjoint, and local intersections of Seifert fillings in tile balls are linking numbers of their boundaries. Sum over 128 tiles with the orientation twist. This is a proof candidate requiring an independent audit of the signed cell chain identification, smoothing, intersection normalization and choice of global orientation. The square-zero argument uses the orientation reversal preserving each surface class up to sign. The SW adjunction inequality and Taubes nonvanishing are classical ingredients, not formalized here.

Sources: Lin–Martelli https://arxiv.org/abs/2610.15698 ; https://arxiv.org/abs/2503.08536 ; Agol–Lin https://arxiv.org/abs/1812.06536 ; LeBrun https://arxiv.org/abs/math/0611450 ; Oliveira-Smith https://arxiv.org/abs/2603.23717 ; Sano https://arxiv.org/abs/2612.02249 .

## Follow-up: a second witness survives all short cuts

The initial failed 15-start search was not decisive. A later alternating LP search reached square 3200 with the expanded constraints. Fixing that first block and solving the exact-target integer problem produced the vectors in refinement.py: square 2176, even evaluations, all 790 selected orbit inequalities and all 50 induced pentagon/hexagon constraints in the two active characters pass. The first witness remains a regression control.

The length-seven through ten search gives 1135 polygons per active nerve. The second witness violates 440 in character 53 and 194 in character 58; the offending links were checked with exact Seifert diagrams. All 2270 evaluations are even integers. These 634 cuts defeat this witness, not the entire feasible region. Example: (0,10,78,68,87,18,29) has an unknot link and evaluation -48 against limit 24. Run python3 refinement.py after generating the basis. The original local data and scripts passed; the reorganized branch replay is not yet verified end to end.

Method: alternate exact countermodel verification and geometric separator search. Optimizers generate witnesses, not proofs of infeasibility. Global characteristicity and geometric pairing/adjunction identifications remain unresolved.
