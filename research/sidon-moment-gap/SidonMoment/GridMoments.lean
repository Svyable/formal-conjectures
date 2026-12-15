/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SidonMoment.SignedMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Exact moments of the centered uniform grid

The grid consists of the N points (i - (N - 1) / 2) / N, for 0 ≤ i < N.
The moment formulas are elementary identities. Their purpose here is to discharge
the target-distribution hypotheses of the finite signed-triple TV obstruction.

This file proves the finite identities, including the N ≥ 10 variance threshold.
It makes no asymptotic assertion or novelty claim about these classical formulas.
-/

noncomputable section

open scoped BigOperators

namespace SidonMoment

/-- The uniformly spaced N-point grid centered at zero and scaled by N. -/
def grid (N : ℕ) (i : Fin N) : ℝ :=
  ((i.val : ℝ) - ((N : ℝ) - 1) / 2) / (N : ℝ)

/-- First raw power sum, in a characteristic-zero field. -/
theorem grid_sum_first (N : ℕ) :
    (∑ i ∈ Finset.range N, (i : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_sum_second (N : ℕ) :
    (∑ i ∈ Finset.range N, (i : ℝ) ^ 2) =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_sum_third (N : ℕ) :
    (∑ i ∈ Finset.range N, (i : ℝ) ^ 3) =
      (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2 / 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_sum_fourth (N : ℕ) :
    (∑ i ∈ Finset.range N, (i : ℝ) ^ 4) =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) *
        (3 * (N : ℝ) ^ 2 - 3 * (N : ℝ) - 1) / 30 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring

theorem grid_sum_centered_first (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) - ((N : ℝ) - 1) / 2)) = 0 := by
  rw [Finset.sum_sub_distrib, grid_sum_first]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem grid_sum_centered_second (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) =
      (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  have hexpand (i : ℕ) :
      ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 =
        (i : ℝ) ^ 2 - (2 * (((N : ℝ) - 1) / 2)) * (i : ℝ) +
          (((N : ℝ) - 1) / 2) ^ 2 := by ring
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [grid_sum_second, grid_sum_first]
  ring

theorem grid_sum_centered_third (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 3) = 0 := by
  have hexpand (i : ℕ) :
      ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 3 =
        (i : ℝ) ^ 3 - (3 * (((N : ℝ) - 1) / 2)) * (i : ℝ) ^ 2 +
          (3 * (((N : ℝ) - 1) / 2) ^ 2) * (i : ℝ) -
          (((N : ℝ) - 1) / 2) ^ 3 := by ring
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [grid_sum_third, grid_sum_second, grid_sum_first]
  ring

theorem grid_sum_centered_fourth (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 4) =
      (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) ^ 2 - 7) / 240 := by
  have hexpand (i : ℕ) :
      ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 4 =
        (i : ℝ) ^ 4 - (4 * (((N : ℝ) - 1) / 2)) * (i : ℝ) ^ 3 +
          (6 * (((N : ℝ) - 1) / 2) ^ 2) * (i : ℝ) ^ 2 -
          (4 * (((N : ℝ) - 1) / 2) ^ 3) * (i : ℝ) +
          (((N : ℝ) - 1) / 2) ^ 4 := by ring
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [grid_sum_fourth, grid_sum_third, grid_sum_second, grid_sum_first]
  ring

/-- Scaling a centered sum and dividing by the cardinality gives the grid moment. -/
theorem grid_avg_pow (N k : ℕ) :
    avg (fun i : Fin N ↦ grid N i ^ k) =
      (∑ i ∈ Finset.range N, ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ k) /
        (N : ℝ) ^ (k + 1) := by
  rw [avg_eq_sum_div_card]
  simp only [Fintype.card_fin, grid, div_pow]
  rw [← Finset.sum_div]
  rw [← Finset.sum_range (n := N)
    (fun i : ℕ ↦ ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ k)]
  rw [div_div, pow_succ]

theorem grid_avg (N : ℕ) : avg (grid N) = 0 := by
  have h := grid_avg_pow N 1
  simpa only [pow_one, grid_sum_centered_first, zero_div] using h

theorem grid_avg_cube (N : ℕ) :
    avg (fun i : Fin N ↦ grid N i ^ 3) = 0 := by
  rw [grid_avg_pow, grid_sum_centered_third, zero_div]

/-- Exact second moment of the normalized uniform grid. -/
theorem grid_avg_sq (N : ℕ) (hN : 0 < N) :
    avg (fun i : Fin N ↦ grid N i ^ 2) =
      ((N : ℝ) ^ 2 - 1) / (12 * (N : ℝ) ^ 2) := by
  rw [grid_avg_pow, grid_sum_centered_second]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  field_simp [hN0] <;> ring

/-- Exact fourth moment of the normalized uniform grid. -/
theorem grid_avg_fourth (N : ℕ) (hN : 0 < N) :
    avg (fun i : Fin N ↦ grid N i ^ 4) =
      ((N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) ^ 2 - 7) /
        (240 * (N : ℝ) ^ 4) := by
  rw [grid_avg_pow, grid_sum_centered_fourth]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  field_simp [hN0] <;> ring

/-- The ten-point threshold used by the total-variation barrier. -/
theorem grid_avg_sq_lower (N : ℕ) (hN : 10 ≤ N) :
    (33 / 400 : ℝ) ≤ avg (fun i : Fin N ↦ grid N i ^ 2) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 10) hN
  have hn : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hn2 : (100 : ℝ) ≤ (N : ℝ) ^ 2 := by
    nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 10) hn]
  rw [grid_avg_sq N hNpos]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 12)
    (pow_pos hnpos 2))).2
  nlinarith only [hn2]

theorem grid_avg_sq_upper (N : ℕ) (hN : 0 < N) :
    avg (fun i : Fin N ↦ grid N i ^ 2) ≤ (1 / 12 : ℝ) := by
  have hnpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [grid_avg_sq N hN]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 12)
    (pow_pos hnpos 2))).2
  nlinarith

theorem grid_avg_fourth_le (N : ℕ) (hN : 0 < N) :
    avg (fun i : Fin N ↦ grid N i ^ 4) ≤ (1 / 80 : ℝ) := by
  have hnpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hN)
  have hn2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hn]
  rw [grid_avg_fourth N hN]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 240)
    (pow_pos hnpos 4))).2
  nlinarith only [hn2]

/-- Every normalized grid point lies in the centered unit interval. -/
theorem grid_bounds (N : ℕ) (hN : 0 < N) (i : Fin N) :
    -(1 / 2 : ℝ) ≤ grid N i ∧ grid N i ≤ 1 / 2 := by
  have hnpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hiN : (i.val : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  unfold grid
  constructor
  · apply (le_div_iff₀ hnpos).2
    nlinarith
  · apply (div_le_iff₀ hnpos).2
    nlinarith

/-- Coordinate identity for the embedding i ↦ i + N into the common 3N-point support. -/
theorem grid_coordinate_identity (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (2 * ((i.val : ℝ) + (N : ℝ)) - 3 * (N : ℝ) + 1) /
      (2 * (N : ℝ)) = grid N i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold grid
  field_simp [hN0] <;> ring

/-- The five exact target-distribution hypotheses needed in the TV barrier. -/
theorem grid_moment_profile (N : ℕ) (hN : 10 ≤ N) :
    avg (grid N) = 0 ∧
    avg (fun i : Fin N ↦ grid N i ^ 3) = 0 ∧
    (33 / 400 : ℝ) ≤ avg (fun i : Fin N ↦ grid N i ^ 2) ∧
    avg (fun i : Fin N ↦ grid N i ^ 2) ≤ (1 / 12 : ℝ) ∧
    avg (fun i : Fin N ↦ grid N i ^ 4) ≤ (1 / 80 : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 10) hN
  exact ⟨grid_avg N, grid_avg_cube N, grid_avg_sq_lower N hN,
    grid_avg_sq_upper N hNpos, grid_avg_fourth_le N hNpos⟩

/-- Exact finite regression: N = 10 attains the variance threshold. -/
theorem grid_ten_second_exact :
    avg (fun i : Fin 10 ↦ grid 10 i ^ 2) = (33 / 400 : ℝ) := by
  rw [grid_avg_sq 10 (by norm_num)]
  norm_num

/-- Exact finite regression: the fourth moment at the threshold is below 1 / 80. -/
theorem grid_ten_fourth_exact :
    avg (fun i : Fin 10 ↦ grid 10 i ^ 4) = (9669 / 800000 : ℝ) := by
  rw [grid_avg_fourth 10 (by norm_num)]
  norm_num

/-- Falsifier for extending the stated variance threshold to N = 9. -/
theorem grid_nine_below_profile :
    avg (fun i : Fin 9 ↦ grid 9 i ^ 2) < (33 / 400 : ℝ) := by
  rw [grid_avg_sq 9 (by norm_num)]
  norm_num

end SidonMoment
