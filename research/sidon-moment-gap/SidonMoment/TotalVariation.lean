/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A finite moment obstruction to nearly uniform coverage

The distance used here is the probability convention: half the L1 distance,
equivalently one minus common mass. Mathlib's measure tvDist uses the unhalved
convention. All expectations below are finite weighted sums.

The principal theorem separates a law with signed-triple kurtosis from any
target with the first four moments of a sufficiently fine uniform interval
grid. The signed-triple and Sidon transports are separate declarations.
-/

open scoped BigOperators

namespace SidonMoment

variable {Ω : Type*} [Fintype Ω]

/-- A finite weighted expectation. -/
noncomputable def wavg (p f : Ω → ℝ) : ℝ := ∑ i, p i * f i

/-- One minus common mass; for probability weights, this is half the L1 distance. -/
noncomputable def overlapTV (p q : Ω → ℝ) : ℝ :=
  1 - ∑ i, min (p i) (q i)

theorem overlapTV_symm (p q : Ω → ℝ) : overlapTV p q = overlapTV q p := by
  simp only [overlapTV, min_comm]

theorem overlapTV_nonneg (p q : Ω → ℝ) (hp : ∑ i, p i = 1) :
    0 ≤ overlapTV p q := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ min_le_left (p i) (q i))
  unfold overlapTV
  linarith

theorem overlapTV_eq_half_l1 (p q : Ω → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    overlapTV p q = (∑ i, |p i - q i|) / 2 := by
  have hterm (i : Ω) : |p i - q i| = p i + q i - 2 * min (p i) (q i) := by
    rcases le_total (p i) (q i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
  unfold overlapTV
  ring

/-- A bounded nonnegative test has discrepancy at most its range times the
common-mass deficit. The proof also works for normalized signed weights. -/
theorem wavg_sub_le_overlapTV (p q f : Ω → ℝ) (C : ℝ)
    (hp : ∑ i, p i = 1) (hf0 : ∀ i, 0 ≤ f i) (hfC : ∀ i, f i ≤ C) :
    wavg p f - wavg q f ≤ C * overlapTV p q := by
  calc
    wavg p f - wavg q f = ∑ i, (p i - q i) * f i := by
      simp only [wavg, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ i, (p i - min (p i) (q i)) * C := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (p i - q i) * f i ≤ (p i - min (p i) (q i)) * f i :=
          mul_le_mul_of_nonneg_right
            (sub_le_sub_left (min_le_right (p i) (q i)) (p i)) (hf0 i)
        _ ≤ (p i - min (p i) (q i)) * C :=
          mul_le_mul_of_nonneg_left (hfC i) (sub_nonneg.mpr (min_le_left _ _))
    _ = C * overlapTV p q := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp]
      simp only [overlapTV, mul_comm]

theorem wavg_add_const (p f : Ω → ℝ) (c : ℝ) (hp : ∑ i, p i = 1) :
    wavg p (fun i ↦ f i + c) = wavg p f + c := by
  simp only [wavg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

theorem wavg_center_sq (p f : Ω → ℝ) (m : ℝ) (hp : ∑ i, p i = 1) :
    wavg p (fun i ↦ (f i - m) ^ 2) =
      wavg p (fun i ↦ f i ^ 2) - 2 * m * wavg p f + m ^ 2 := by
  calc
    _ = ∑ i, (p i * f i ^ 2 - 2 * m * (p i * f i) + m ^ 2 * p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp, mul_one, wavg]

theorem wavg_center_fourth (p f : Ω → ℝ) (m : ℝ) (hp : ∑ i, p i = 1) :
    wavg p (fun i ↦ (f i - m) ^ 4) =
      wavg p (fun i ↦ f i ^ 4) - 4 * m * wavg p (fun i ↦ f i ^ 3) +
      6 * m ^ 2 * wavg p (fun i ↦ f i ^ 2) - 4 * m ^ 3 * wavg p f + m ^ 4 := by
  calc
    _ = ∑ i, (p i * f i ^ 4 - 4 * m * (p i * f i ^ 3) +
        6 * m ^ 2 * (p i * f i ^ 2) - 4 * m ^ 3 * (p i * f i) + m ^ 4 * p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp, mul_one, wavg]

/-- A fourth-moment obstruction separated from its arithmetic applications.
The target profile includes every centered uniform N-point interval grid
with N ≥ 10; the source profile includes an independent signed triple.
The constant is deliberately rational so the separation is kernel replayable. -/
theorem moment_tv_barrier (p q v : Ω → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hv : ∀ i, -(3 / 2 : ℝ) ≤ v i ∧ v i ≤ 3 / 2)
    (hqmean : wavg q v = 0)
    (hqthird : wavg q (fun i ↦ v i ^ 3) = 0)
    (hqlow : (33 / 400 : ℝ) ≤ wavg q (fun i ↦ v i ^ 2))
    (hqupper : wavg q (fun i ↦ v i ^ 2) ≤ (1 / 12 : ℝ))
    (hqfourth : wavg q (fun i ↦ v i ^ 4) ≤ (1 / 80 : ℝ))
    (hkurt : 7 * (wavg p (fun i ↦ (v i - wavg p v) ^ 2)) ^ 2 ≤
      3 * wavg p (fun i ↦ (v i - wavg p v) ^ 4)) :
    (1 / 2000 : ℝ) < overlapTV p q := by
  by_contra h
  have ht : overlapTV p q ≤ (1 / 2000 : ℝ) := le_of_not_gt h
  let m := wavg p v
  have htest0 (i : Ω) : 0 ≤ v i + (3 / 2 : ℝ) := by
    linarith only [(hv i).1]
  have htest3 (i : Ω) : v i + (3 / 2 : ℝ) ≤ 3 := by
    linarith only [(hv i).2]
  have hmeanhi := wavg_sub_le_overlapTV p q (fun i ↦ v i + 3 / 2) 3 hp htest0 htest3
  have hmeanlo := wavg_sub_le_overlapTV q p (fun i ↦ v i + 3 / 2) 3 hq htest0 htest3
  rw [wavg_add_const p v _ hp, wavg_add_const q v _ hq, hqmean] at hmeanhi
  rw [wavg_add_const q v _ hq, wavg_add_const p v _ hp, hqmean,
    overlapTV_symm q p] at hmeanlo
  have hmlo : -(3 / 2000 : ℝ) ≤ m := by
    dsimp [m]
    linarith only [hmeanlo, ht]
  have hmhi : m ≤ (3 / 2000 : ℝ) := by
    dsimp [m]
    linarith only [hmeanhi, ht]
  have hcenter (i : Ω) : -(151 / 100 : ℝ) ≤ v i - m ∧ v i - m ≤ 151 / 100 := by
    constructor <;> linarith only [(hv i).1, (hv i).2, hmlo, hmhi]
  have hbound2 (i : Ω) : (v i - m) ^ 2 ≤ (151 / 100 : ℝ) ^ 2 := by
    have ha : 0 ≤ (151 / 100 : ℝ) - (v i - m) := by linarith only [(hcenter i).2]
    have hb : 0 ≤ (151 / 100 : ℝ) + (v i - m) := by linarith only [(hcenter i).1]
    nlinarith only [mul_nonneg ha hb]
  have hbound4 (i : Ω) : (v i - m) ^ 4 ≤ (151 / 100 : ℝ) ^ 4 := by
    have ha : 0 ≤ (151 / 100 : ℝ) ^ 2 - (v i - m) ^ 2 := sub_nonneg.mpr (hbound2 i)
    have hb : 0 ≤ (151 / 100 : ℝ) ^ 2 + (v i - m) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith only [mul_nonneg ha hb]
  have hq2 : wavg q (fun i ↦ (v i - m) ^ 2) =
      wavg q (fun i ↦ v i ^ 2) + m ^ 2 := by
    rw [wavg_center_sq q v m hq, hqmean]
    ring
  have hq4 : wavg q (fun i ↦ (v i - m) ^ 4) =
      wavg q (fun i ↦ v i ^ 4) + 6 * m ^ 2 * wavg q (fun i ↦ v i ^ 2) + m ^ 4 := by
    rw [wavg_center_fourth q v m hq, hqmean, hqthird]
    ring
  have hsecond := wavg_sub_le_overlapTV q p (fun i ↦ (v i - m) ^ 2)
    ((151 / 100 : ℝ) ^ 2) hq (fun i ↦ sq_nonneg _) hbound2
  rw [hq2, overlapTV_symm q p] at hsecond
  have htv2 := mul_le_mul_of_nonneg_left ht (sq_nonneg (151 / 100 : ℝ))
  have hlower : (33 / 400 : ℝ) - (151 / 100 : ℝ) ^ 2 * (1 / 2000) ≤
      wavg p (fun i ↦ (v i - m) ^ 2) := by
    nlinarith only [hsecond, htv2, hqlow, sq_nonneg m]
  have hfourth := wavg_sub_le_overlapTV p q (fun i ↦ (v i - m) ^ 4)
    ((151 / 100 : ℝ) ^ 4) hp
    (fun i ↦ by nlinarith only [sq_nonneg ((v i - m) ^ 2)]) hbound4
  rw [hq4] at hfourth
  have htv4 := mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (151 / 100 : ℝ) ^ 4)
  have hmsq : m ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := by
    have ha : 0 ≤ (3 / 2000 : ℝ) - m := by linarith only [hmhi]
    have hb : 0 ≤ (3 / 2000 : ℝ) + m := by linarith only [hmlo]
    nlinarith only [mul_nonneg ha hb]
  have hmfourth : m ^ 4 ≤ (3 / 2000 : ℝ) ^ 4 := by
    have ha : 0 ≤ (3 / 2000 : ℝ) ^ 2 - m ^ 2 := sub_nonneg.mpr hmsq
    have hb : 0 ≤ (3 / 2000 : ℝ) ^ 2 + m ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith only [mul_nonneg ha hb]
  have hscaled := mul_le_mul_of_nonneg_left hqupper
    (by nlinarith only [sq_nonneg m] : 0 ≤ 6 * m ^ 2)
  have hupper : wavg p (fun i ↦ (v i - m) ^ 4) ≤
      (1 / 80 : ℝ) + (1 / 2) * (3 / 2000) ^ 2 + (3 / 2000) ^ 4 +
      (151 / 100 : ℝ) ^ 4 * (1 / 2000) := by
    nlinarith only [hfourth, htv4, hscaled, hqfourth, hmsq, hmfourth]
  have hsquare := mul_self_le_mul_self
    (by norm_num : (0 : ℝ) ≤ 33 / 400 - (151 / 100 : ℝ) ^ 2 * (1 / 2000)) hlower
  change 7 * (wavg p (fun i ↦ (v i - m) ^ 2)) ^ 2 ≤
    3 * wavg p (fun i ↦ (v i - m) ^ 4) at hkurt
  nlinarith only [hkurt, hsquare, hupper]

end SidonMoment
