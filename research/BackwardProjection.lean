import Mathlib

/-!
Research-only candidate: backward reduction from missing cyclic classes to
a signed weighted projection deficit. No asymptotic or HZ premise is assumed.
-/
namespace BackwardProjection

/-- A signed deficit is bounded above by its positive part. -/
theorem signed_deficit_le_missing {α : Type*} (S : Finset α)
    (c w : α → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) :
    (∑ j ∈ S, w j * (1 - c j)) ≤
      ∑ j ∈ S, w j * max (1 - c j) 0 := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw j hj)

/-- Backwards target: a deficit in projected weighted pair mass forces
missing-class mass, even if excess classes are present. -/
theorem missing_of_pair_mass_gap {α : Type*} (S : Finset α)
    (c w : α → ℝ) (δ : ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j)
    (hgap : (∑ j ∈ S, w j * c j) + δ ≤ ∑ j ∈ S, w j) :
    δ ≤ ∑ j ∈ S, w j * max (1 - c j) 0 := by
  have h := signed_deficit_le_missing S c w hw
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith

#print axioms signed_deficit_le_missing
#print axioms missing_of_pair_mass_gap

end BackwardProjection
