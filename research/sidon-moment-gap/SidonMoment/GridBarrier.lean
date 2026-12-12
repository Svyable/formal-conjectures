/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SidonMoment.SignedMoments
import SidonMoment.TotalVariation
import SidonMoment.GridMoments
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# A finite grid obstruction for independent signed triples

The source is the exact law of X + Y - Z, where X, Y, Z are independent
uniform samples from any nonempty finite list of points of an N-point grid.
Repetitions in that list are allowed. The target is the uniform law on the
whole N-point grid.

Both laws live on Fin (3 * N), so mass outside the target interval is included.
For N >= 10 their probability-convention total variation exceeds 1 / 2000.
No Sidon or maximality assumption enters this statement.
-/

noncomputable section

open scoped BigOperators

namespace SidonMoment

/-- A coordinate on a common ambient grid containing the signed sums. -/
def ambientGrid (N : ℕ) (r : Fin (3 * N)) : ℝ :=
  (2 * (r.val : ℝ) - 3 * (N : ℝ) + 1) / (2 * (N : ℝ))

/-- The target grid occupies the middle N points of the ambient grid. -/
def gridEmbedding (N : ℕ) (i : Fin N) : Fin (3 * N) :=
  ⟨i.val + N, by
    have hi := i.isLt
    omega⟩

/-- The exact ambient index for a signed triple. The subtraction is in ℕ,
and its subtrahend is strictly smaller than N. -/
def signedGridIndex {ι : Type*} (N : ℕ) (seed : ι → Fin N)
    (p : ι × (ι × ι)) : Fin (3 * N) :=
  ⟨(seed p.1).val + (seed p.2.1).val + (N - (seed p.2.2).val), by
    have h₁ := (seed p.1).isLt
    have h₂ := (seed p.2.1).isLt
    have h₃ := Nat.sub_le N (seed p.2.2).val
    omega⟩

theorem gridEmbedding_injective (N : ℕ) :
    Function.Injective (gridEmbedding N) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [gridEmbedding] at hv
  omega

/-- The two descriptions of each target grid point agree exactly. -/
theorem ambientGrid_gridEmbedding (N : ℕ) (hN : 0 < N) (i : Fin N) :
    ambientGrid N (gridEmbedding N i) = grid N i := by
  simpa only [ambientGrid, gridEmbedding, Nat.cast_add] using
    grid_coordinate_identity N hN i

/-- The index map represents the signed sum without truncation or modular
reduction. -/
theorem ambientGrid_signedGridIndex {ι : Type*} (N : ℕ) (hN : 0 < N)
    (seed : ι → Fin N) (p : ι × (ι × ι)) :
    ambientGrid N (signedGridIndex N seed p) =
      triple (fun i ↦ grid N (seed i)) p := by
  have hc : (seed p.2.2).val ≤ N := Nat.le_of_lt (seed p.2.2).isLt
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [ambientGrid, signedGridIndex, triple, grid, Nat.cast_add, Nat.cast_sub hc]
  field_simp [hn] <;> ring

/-- Every ambient coordinate is in the support interval used by the
quantitative moment obstruction. -/
theorem ambientGrid_bounds (N : ℕ) (hN : 0 < N) (r : Fin (3 * N)) :
    -(3 / 2 : ℝ) ≤ ambientGrid N r ∧ ambientGrid N r ≤ 3 / 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : (0 : ℝ) < 2 * (N : ℝ) := mul_pos (by norm_num) hn
  have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
  have hr1 : (r.val : ℝ) + 1 ≤ 3 * (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt r.isLt
  constructor
  · unfold ambientGrid
    apply (le_div_iff₀ hden).2
    linarith only [hr0]
  · unfold ambientGrid
    apply (div_le_iff₀ hden).2
    linarith only [hr1]

/-- The exact source law, sampled with replacement from the supplied finite
list of grid points. -/
def signedGridLaw {ι : Type*} [Fintype ι] (N : ℕ) (seed : ι → Fin N) :
    Fin (3 * N) → ℝ :=
  fiberMass (signedGridIndex N seed)

/-- The uniform law on the middle N grid points, extended by zero to the
ambient grid. -/
def uniformGridLaw (N : ℕ) : Fin (3 * N) → ℝ :=
  fiberMass (gridEmbedding N)

theorem signedGridLaw_nonneg {ι : Type*} [Fintype ι] (N : ℕ)
    (seed : ι → Fin N) (r : Fin (3 * N)) :
    0 ≤ signedGridLaw N seed r :=
  fiberMass_nonneg (signedGridIndex N seed) r

theorem uniformGridLaw_nonneg (N : ℕ) (r : Fin (3 * N)) :
    0 ≤ uniformGridLaw N r :=
  fiberMass_nonneg (gridEmbedding N) r

theorem signedGridLaw_sum {ι : Type*} [Fintype ι] [Nonempty ι] (N : ℕ)
    (seed : ι → Fin N) : (∑ r, signedGridLaw N seed r) = 1 :=
  sum_fiberMass (signedGridIndex N seed)

theorem uniformGridLaw_sum (N : ℕ) (hN : 0 < N) :
    (∑ r, uniformGridLaw N r) = 1 := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact sum_fiberMass (gridEmbedding N)

/-- Target tests are exactly the finite uniform averages on the original
grid, including all moments used below. -/
theorem uniformGridLaw_wavg (N : ℕ) (hN : 0 < N) (F : ℝ → ℝ) :
    wavg (uniformGridLaw N) (fun r ↦ F (ambientGrid N r)) =
      avg (fun i : Fin N ↦ F (grid N i)) := by
  change (∑ r, fiberMass (gridEmbedding N) r * F (ambientGrid N r)) = _
  rw [sum_fiberMass_mul]
  apply avg_congr
  intro i
  rw [ambientGrid_gridEmbedding N hN i]

/-- An unconditional finite obstruction: an independent signed triple from
any finite nonempty list in an N-point interval grid is more than 1/2000
away from the uniform grid law in probability-convention total variation. -/
theorem signed_grid_tv_gap {ι : Type*} [Fintype ι] [Nonempty ι]
    (N : ℕ) (hN : 10 ≤ N) (seed : ι → Fin N) :
    (1 / 2000 : ℝ) < overlapTV (signedGridLaw N seed) (uniformGridLaw N) := by
  have hNpos : 0 < N := by omega
  apply moment_tv_barrier (signedGridLaw N seed) (uniformGridLaw N) (ambientGrid N)
  · exact signedGridLaw_sum N seed
  · exact uniformGridLaw_sum N hNpos
  · exact ambientGrid_bounds N hNpos
  · rw [uniformGridLaw_wavg N hNpos (fun x ↦ x)]
    exact grid_avg N
  · rw [uniformGridLaw_wavg N hNpos (fun x ↦ x ^ 3)]
    exact grid_avg_cube N
  · rw [uniformGridLaw_wavg N hNpos (fun x ↦ x ^ 2)]
    exact grid_avg_sq_lower N hN
  · rw [uniformGridLaw_wavg N hNpos (fun x ↦ x ^ 2)]
    exact grid_avg_sq_upper N hNpos
  · rw [uniformGridLaw_wavg N hNpos (fun x ↦ x ^ 4)]
    exact grid_avg_fourth_le N hNpos
  · simpa only [signedGridLaw, wavg] using
      fiberMass_centered_triple_fourth_ge
        (fun i ↦ grid N (seed i)) (signedGridIndex N seed) (ambientGrid N)
        (ambientGrid_signedGridIndex N hNpos seed)

/-- The same obstruction in the unhalved L1 convention. -/
theorem signed_grid_l1_gap {ι : Type*} [Fintype ι] [Nonempty ι]
    (N : ℕ) (hN : 10 ≤ N) (seed : ι → Fin N) :
    (1 / 1000 : ℝ) <
      ∑ r, |signedGridLaw N seed r - uniformGridLaw N r| := by
  have h := signed_grid_tv_gap N hN seed
  rw [overlapTV_eq_half_l1 _ _ (signedGridLaw_sum N seed)
    (uniformGridLaw_sum N (by omega))] at h
  linarith only [h]

end SidonMoment
