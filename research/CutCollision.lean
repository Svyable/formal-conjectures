import Mathlib

/-! Research candidate: a positive local excess forces global missing
mass at matched size. Cross-cut and direct pairs are represented by
binary occupancy functions; their geometric realization remains a premise. -/
namespace CutCollision

theorem binary_collision (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    a + b - 1 = a * b := by
  interval_cases a <;> interval_cases b <;> decide

theorem binary_hole (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (a + b) = (1 - a) * (1 - b) := by
  interval_cases a <;> interval_cases b <;> decide

theorem collision_hole_balance {α : Type*} (S : Finset α)
    (a b : α → ℝ)
    (hm : ∑ j ∈ S, (a j + b j) = ∑ _j ∈ S, (1 : ℝ)) :
    (∑ j ∈ S, a j * b j) =
      ∑ j ∈ S, (1 - a j) * (1 - b j) := by
  have h : (∑ j ∈ S, (1 - a j) * (1 - b j)) =
      ∑ j ∈ S, (1 - (a j + b j) + a j * b j) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hm]
  simp

theorem local_collision_forces_global_holes {α : Type*}
    (T S : Finset α) (a b : α → ℝ) (δ : ℝ)
    (hsub : T ⊆ S)
    (hn : ∀ j ∈ S, 0 ≤ a j * b j)
    (hm : ∑ j ∈ S, (a j + b j) = ∑ _j ∈ S, (1 : ℝ))
    (hlocal : δ ≤ ∑ j ∈ T, a j * b j) :
    δ ≤ ∑ j ∈ S, (1 - a j) * (1 - b j) := by
  rw [← collision_hole_balance S a b hm]
  exact hlocal.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => hn j hj))

#print axioms binary_collision
#print axioms binary_hole
#print axioms collision_hole_balance
#print axioms local_collision_forces_global_holes
end CutCollision
