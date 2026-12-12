import Mathlib

/-!
# Algebraic core of the A255916 binary-norm obstruction
Research candidate, not an upstream status change. The polynomial equations use doubled
polygonal values on integer indices. CRT construction and prime anisotropy are
proved in the companion written note, not assumed to have been formalized here.
-/

namespace PolygonalNormObstruction

theorem pent_tri_identity (z x s : ℤ)
    (h : 3 * z ^ 2 - z + x ^ 2 + x = 2 * s) :
    (6 * z - 1) ^ 2 + 3 * (2 * x + 1) ^ 2 = 24 * s + 4 := by
  linear_combination 12 * h

theorem hept_tri_identity (z x s : ℤ)
    (h : 5 * z ^ 2 - 3 * z + x ^ 2 + x = 2 * s) :
    (10 * z - 3) ^ 2 + 5 * (2 * x + 1) ^ 2 = 40 * s + 14 := by
  linear_combination 20 * h

theorem hept_square_identity (z x s : ℤ)
    (h : 5 * z ^ 2 - 3 * z + 2 * x ^ 2 = 2 * s) :
    (10 * z - 3) ^ 2 + 40 * x ^ 2 = 40 * s + 9 := by
  linear_combination 20 * h

/-- An anisotropic prime dividing a binary norm must divide it twice. -/
theorem valuation_one_blocks (d p N : ℤ) (hp : p ∣ N) (hps : ¬ p ^ 2 ∣ N)
    (ha : ∀ u v : ℤ, p ∣ u ^ 2 + d * v ^ 2 → p ∣ u ∧ p ∣ v) :
    ¬ ∃ u v : ℤ, u ^ 2 + d * v ^ 2 = N := by
  rintro ⟨u, v, huv⟩
  have hdiv : p ∣ u ^ 2 + d * v ^ 2 := by rw [huv]; exact hp
  obtain ⟨⟨a, hua⟩, ⟨b, hvb⟩⟩ := ha u v hdiv
  apply hps
  refine ⟨a ^ 2 + d * b ^ 2, ?_⟩
  rw [← huv, hua, hvb]
  ring

/-- An obstruction for each of a finite menu of shifts excludes the entire menu. -/
theorem finite_shift_obstruction (P : ℕ → ℤ) (A C D n : ℤ) (B : ℕ)
    (h : ∀ r ≤ B, ∃ p : ℤ, p ∣ A * (n - P r) + C ∧
      (¬ p ^ 2 ∣ A * (n - P r) + C) ∧
      (∀ u v : ℤ, p ∣ u ^ 2 + D * v ^ 2 → p ∣ u ∧ p ∣ v)) :
    ¬ ∃ r ≤ B, ∃ u v : ℤ, u ^ 2 + D * v ^ 2 = A * (n - P r) + C := by
  rintro ⟨r, hr, u, v, he⟩
  obtain ⟨p, hp, hps, ha⟩ := h r hr
  exact valuation_one_blocks D p (A * (n - P r) + C) hp hps ha ⟨u, v, he⟩

end PolygonalNormObstruction

#print axioms PolygonalNormObstruction.valuation_one_blocks
#print axioms PolygonalNormObstruction.finite_shift_obstruction
