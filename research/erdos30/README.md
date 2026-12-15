# Erdős #30 — endpoint ownership / weighted defect

**Scope:** research-only supporting lemmas. No new asymptotic bound, solution,
Palomar submission, or source-statement change. The finite endpoint lemmas now passed a warning-as-error replay and
axiom audit on the standalone pinned research toolchain. See
ARITHMETIC-RECTANGLES.md and endpoint-check.log for the continuation.

## Specification and frontier

Source: https://www.erdosproblems.com/30 ; upstream statement
`FormalConjectures/ErdosProblems/30.lean` at
`e0f4f52c8ca8f5464fceb8a6f3974c707c1e92ce`.
The full problem asks whether the maximum Sidon cardinality is
sqrt(N) + O_epsilon(N^epsilon) for every positive epsilon (two-sided).

The Cook's narrower target is:
there exists a real epsilon > 0 and N0 such that for all N >= N0 and
all Sidon A in [1,N], |A| <= sqrt(N) + (2 sqrt(2)/3 - epsilon) N^(1/4).
This does not imply the full problem. The coefficient is a frontier of the
smoothing approach; see https://teorth.github.io/optimizationproblems/constants/5a.html
and the cited Umaru registration PALOMAR-2026-12-05-000029.

Translation: shift [1,N] to [0,N-1] (v=N). The standalone UniqueSums
predicate uses the same unordered-sum condition as IsSidon in
FormalConjecturesForMathlib/Combinatorics/Basic.lean, with reordered binders;
the formal import bridge and shift-invariance bridge remain untested.

## Finite layer

* Positive differences are injective on ordered increasing pairs.
* At every H, the weighted occupied differences plus the weighted missing
  differences equal the total triangular weight. H=0 and H=1 are allowed.
* At 2s <= v, each left/right cross pair gives a distinct reflected
  distance v-(b-a) in [1,2s). The reflected distances split into missing
  and occupied short differences. Thus L R <= missing + occupied reflected.
  The occupied class is not assumed small; both classes use the same set A.

## Backwards gap ledger

1. Uniform epsilon follows only from a uniform normalized defect gap plus
   an inverse-completeness statement covering every near-extremizer.
2. Endpoint ownership must be combined with the actual window moments,
   interior distribution and multiscale constraints. The present finite
   layer alone does not bound occupied reflected distances, establish a
   positive normalized defect, or exclude a sequence tending to zero.
3. Next highest-leverage target: prove a uniform lower bound on the
   combined weighted missing-distance, overlap/ownership, and bulk variance
   budget for all near-extremizers. Explicitly retain the same difference
   set at all scales. A pointwise strict inequality or a finite-grid gap
   cannot establish this. No inverse-completeness theorem is assumed.
4. Then prove the exact asymptotic transfer and audit the full dependency
   closure. The lower bound and full Erdős #30 remain separate open work.

## Replay

Standalone target: Lean 4.35.0-rc2 / Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55` (cached toolchain on the
research machine, different from the repository main's 4.33.1).
Run from the corresponding mathlib project:
`lake env lean -DwarningAsError=true /absolute/path/EndpointOwnership.lean`.
Inspect both printed axiom lists; require exit 0 and no sorryAx or
nonstandard axioms. No claim of compatibility with main's toolchain,
independent kernel replay or full reduction certification is made.

`python3 regression.py` was run independently in the session:
1,369 Sidon sets; 18,106 window-width checks; 8,096 endpoint-strip checks.
Finite checks are not theorems.
