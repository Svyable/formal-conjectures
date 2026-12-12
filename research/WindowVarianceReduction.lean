import Mathlib

/-! Research candidate. The circular window double-counting identity is
an explicit premise, not a certified geometric theorem in this file. -/
namespace WindowVarianceReduction

theorem variance_gap_eq_twice_deficit
    (baseline actual capacity occupied common : ℝ)
    (hb : baseline = common + 2 * capacity)
    (ha : actual = common + 2 * occupied) :
    baseline - actual = 2 * (capacity - occupied) := by
  linarith

theorem variance_gap_forces_missing
    {α : Type*} (S : Finset α) (w c : α → ℝ)
    (baseline actual common δ : ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j)
    (hb : baseline = common + 2 * ∑ j ∈ S, w j)
    (ha : actual = common + 2 * ∑ j ∈ S, w j * c j)
    (hgap : 2 * δ ≤ baseline - actual) :
    δ ≤ ∑ j ∈ S, w j * max (1 - c j) 0 := by
  have h : (∑ j ∈ S, w j * (1 - c j)) ≤
      ∑ j ∈ S, w j * max (1 - c j) 0 := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw j hj)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith

/-- A variance excess has the opposite sign: it cannot itself establish
a positive signed missing-class deficit. -/
theorem excess_obstructs_signed_deficit
    (baseline actual capacity occupied common : ℝ)
    (hb : baseline = common + 2 * capacity)
    (ha : actual = common + 2 * occupied)
    (hexcess : baseline ≤ actual) :
    capacity - occupied ≤ 0 := by
  linarith

#print axioms variance_gap_eq_twice_deficit
#print axioms variance_gap_forces_missing
#print axioms excess_obstructs_signed_deficit
end WindowVarianceReduction
