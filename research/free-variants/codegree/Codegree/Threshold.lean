/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Codegree.Upper
import Codegree.Nine

/-!
# Exact universal cutoff at pair-codegree two

The upper bound applies to arbitrary finite incidence families, including
empty vertex types and repeated edge contents. The nine-edge grid family
shows that every smaller cutoff fails. We state the precise universal
property directly, without assuming an externally defined Helly number.
-/

namespace Erdos644.Codegree

/-- Every finite incidence family of pair-codegree at most two is globally
2-pierceable whenever all subfamilies of at most r edges are 2-pierceable.
The edge and vertex types need not be finite or nonempty. -/
def CodegreeTwoCutoff (r : ℕ) : Prop :=
  ∀ (E V : Type) [DecidableEq E] [DecidableEq V]
    (R : E → V → Prop) [DecidableRel R] (H : Finset E),
    PairCodegreeLE R H 2 → LocallyTwoPierceable R H r → TwoPierceable R H

namespace Nine

/-- The explicit nine-edge family satisfies exactly the local cutoffs below nine. -/
theorem local_iff (r : ℕ) : LocallyTwoPierceable incident edges r ↔ r ≤ 8 := by
  constructor
  · intro hlocal
    by_contra hr
    have hcard : edges.card = 9 := by simp [edges]
    exact not_twoPierceable (hlocal edges (fun _ h => h) (by omega))
  · intro hr F hFH hcard
    exact locally_eight F hFH (hcard.trans hr)

end Nine

/-- Nine is the exact universal local cutoff for pair-codegree at most two. -/
theorem codegreeTwoCutoff_iff (r : ℕ) : CodegreeTwoCutoff r ↔ 9 ≤ r := by
  constructor
  · intro h
    by_contra hr
    have hr8 : r ≤ 8 := by omega
    exact Nine.not_twoPierceable
      (h Nine.Edge Nine.Vertex Nine.incident Nine.edges Nine.pairCodegree_two
        ((Nine.local_iff r).mpr hr8))
  · intro hr E V _ _ R _ H hcodeg hlocal
    apply twoPierceable_of_codegree_two hcodeg
    intro F hFH hcard
    exact hlocal F hFH (hcard.trans hr)

end Erdos644.Codegree
