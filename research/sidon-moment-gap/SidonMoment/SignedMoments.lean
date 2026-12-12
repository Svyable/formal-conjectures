/- 
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite signed-triple moments

For three independent samples from the same finite distribution, the centered
fourth moment of X + Y - Z is at least 7 / 3 times its variance squared.
All expectations are finite averages. The proof uses exact polynomial moment
identities and the finite Cauchy--Schwarz inequality.
-/

noncomputable section

open scoped BigOperators

namespace SidonMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform expectation on a finite sample space, using Mathlib's finite-average API. -/
def avg (f : ι → ℝ) : ℝ := 𝔼 i, f i

theorem avg_eq_sum_div_card (f : ι → ℝ) :
    avg f = (∑ i, f i) / Fintype.card ι :=
  Fintype.expect_eq_sum_div_card f

theorem avg_congr {f g : ι → ℝ} (h : ∀ i, f i = g i) : avg f = avg g :=
  Finset.expect_congr rfl (fun i _ ↦ h i)

theorem avg_add (f g : ι → ℝ) :
    avg (fun i ↦ f i + g i) = avg f + avg g :=
  Finset.expect_add_distrib _ _ _

theorem avg_sub (f g : ι → ℝ) :
    avg (fun i ↦ f i - g i) = avg f - avg g :=
  Finset.expect_sub_distrib _ _ _

theorem avg_neg (f : ι → ℝ) : avg (fun i ↦ -f i) = -avg f :=
  Finset.expect_neg_distrib _ _

theorem avg_const_mul (a : ℝ) (f : ι → ℝ) :
    avg (fun i ↦ a * f i) = a * avg f :=
  (Finset.mul_expect _ _ _).symm

theorem avg_mul_const (f : ι → ℝ) (a : ℝ) :
    avg (fun i ↦ f i * a) = avg f * a :=
  (Finset.expect_mul _ _ _).symm

theorem avg_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  Finset.expect_nonneg (fun i _ ↦ h i)

theorem avg_prod (f : ι × κ → ℝ) :
    avg f = avg (fun i ↦ avg (fun j ↦ f (i, j))) :=
  Finset.expect_product _ _ _

theorem avg_const [Nonempty ι] (a : ℝ) : avg (fun _ : ι ↦ a) = a :=
  Fintype.expect_const a

section Nonempty

variable [Nonempty ι] [Nonempty κ]

/-- The mean of a sum of two independently sampled finite variables. -/
theorem avg_independent_add (x : ι → ℝ) (y : κ → ℝ) :
    avg (fun p : ι × κ ↦ x p.1 + y p.2) = avg x + avg y := by
  rw [avg_prod]
  simp only [avg_add, avg_const]

/-- The second moment of a sum of centered independent finite variables. -/
theorem avg_independent_add_sq (x : ι → ℝ) (y : κ → ℝ)
    (hx : avg x = 0) (hy : avg y = 0) :
    avg (fun p : ι × κ ↦ (x p.1 + y p.2) ^ 2) =
      avg (fun i ↦ x i ^ 2) + avg (fun j ↦ y j ^ 2) := by
  rw [avg_prod]
  simp only [add_sq, avg_add, avg_mul_const, avg_const_mul, avg_const,
    hx, hy, mul_zero, zero_mul, add_zero, zero_add]

/-- The fourth moment of a sum of centered independent finite variables. -/
theorem avg_independent_add_fourth (x : ι → ℝ) (y : κ → ℝ)
    (hx : avg x = 0) (hy : avg y = 0) :
    avg (fun p : ι × κ ↦ (x p.1 + y p.2) ^ 4) =
      avg (fun i ↦ x i ^ 4) +
        6 * avg (fun i ↦ x i ^ 2) * avg (fun j ↦ y j ^ 2) +
        avg (fun j ↦ y j ^ 4) := by
  have expand (a b : ℝ) :
      (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 +
        4 * a * b ^ 3 + b ^ 4 := by ring
  rw [avg_prod]
  simp only [expand, avg_add, avg_mul_const, avg_const_mul, avg_const,
    hx, hy, mul_zero, zero_mul, add_zero, zero_add]

end Nonempty

/-- Three independent copies of a finite variable, with the third subtracted. -/
def triple (x : ι → ℝ) (p : ι × (ι × ι)) : ℝ :=
  x p.1 + (x p.2.1 - x p.2.2)

section Nonempty

variable [Nonempty ι]

/-- The signed triple has the same mean as its input variable. -/
theorem avg_triple (x : ι → ℝ) : avg (triple x) = avg x := by
  unfold triple
  simp only [sub_eq_add_neg, avg_independent_add, avg_neg]
  ring

/-- Exact centered second-moment identity for three identical finite variables. -/
theorem avg_triple_sq (x : ι → ℝ) (hx : avg x = 0) :
    avg (fun p ↦ triple x p ^ 2) = 3 * avg (fun i ↦ x i ^ 2) := by
  have hn : avg (fun i ↦ -x i) = 0 := by rw [avg_neg, hx, neg_zero]
  have hp : avg (fun p : ι × ι ↦ x p.1 + -x p.2) = 0 := by
    rw [avg_independent_add, hx, hn, add_zero]
  simp only [triple, sub_eq_add_neg]
  rw [avg_independent_add_sq x _ hx hp,
    avg_independent_add_sq x _ hx hn]
  simp only [neg_sq]
  ring

/-- Exact centered fourth-moment identity for three identical finite variables. -/
theorem avg_triple_fourth (x : ι → ℝ) (hx : avg x = 0) :
    avg (fun p ↦ triple x p ^ 4) =
      3 * avg (fun i ↦ x i ^ 4) + 18 * avg (fun i ↦ x i ^ 2) ^ 2 := by
  have hn : avg (fun i ↦ -x i) = 0 := by rw [avg_neg, hx, neg_zero]
  have hp : avg (fun p : ι × ι ↦ x p.1 + -x p.2) = 0 := by
    rw [avg_independent_add, hx, hn, add_zero]
  simp only [triple, sub_eq_add_neg]
  rw [avg_independent_add_fourth x _ hx hp,
    avg_independent_add_sq x _ hx hn,
    avg_independent_add_fourth x _ hx hn]
  simp only [neg_sq, show ∀ a : ℝ, (-a) ^ 4 = a ^ 4 from fun a ↦ by ring]
  ring

/-- Finite Cauchy--Schwarz: the fourth moment dominates the square of the second. -/
theorem avg_sq_sq_le_fourth (x : ι → ℝ) :
    avg (fun i ↦ x i ^ 2) ^ 2 ≤ avg (fun i ↦ x i ^ 4) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ x i ^ 2) (fun _ : ι ↦ (1 : ℝ))
  simpa only [mul_one, one_pow, Fintype.expect_const, ← pow_mul, avg] using h

/-- The centered signed-triple kurtosis is at least 7 / 3, without division. -/
theorem triple_fourth_ge (x : ι → ℝ) (hx : avg x = 0) :
    7 * avg (fun p ↦ triple x p ^ 2) ^ 2 ≤
      3 * avg (fun p ↦ triple x p ^ 4) := by
  rw [avg_triple_sq x hx, avg_triple_fourth x hx]
  nlinarith [avg_sq_sq_le_fourth x]

theorem avg_center (x : ι → ℝ) : avg (fun i ↦ x i - avg x) = 0 := by
  rw [avg_sub, avg_const, sub_self]

theorem triple_center (x : ι → ℝ) (p : ι × (ι × ι)) :
    triple (fun i ↦ x i - avg x) p = triple x p - avg x := by
  unfold triple
  ring

/-- Exact variance of a signed triple from an arbitrary finite distribution. -/
theorem avg_centered_triple_sq (x : ι → ℝ) :
    avg (fun p ↦ (triple x p - avg x) ^ 2) =
      3 * avg (fun i ↦ (x i - avg x) ^ 2) := by
  simpa only [triple_center] using avg_triple_sq (fun i ↦ x i - avg x) (avg_center x)

/-- Exact centered fourth moment of an arbitrary finite signed triple. -/
theorem avg_centered_triple_fourth (x : ι → ℝ) :
    avg (fun p ↦ (triple x p - avg x) ^ 4) =
      3 * avg (fun i ↦ (x i - avg x) ^ 4) +
        18 * avg (fun i ↦ (x i - avg x) ^ 2) ^ 2 := by
  simpa only [triple_center] using avg_triple_fourth (fun i ↦ x i - avg x) (avg_center x)

/-- Uniform fourth-moment obstruction, centered at the actual signed-triple mean. -/
theorem centered_triple_fourth_ge (x : ι → ℝ) :
    7 * avg (fun p ↦ (triple x p - avg (triple x)) ^ 2) ^ 2 ≤
      3 * avg (fun p ↦ (triple x p - avg (triple x)) ^ 4) := by
  rw [avg_triple]
  simpa only [triple_center] using triple_fourth_ge (fun i ↦ x i - avg x) (avg_center x)

end Nonempty

/-- Finite expectation commutes with a finite sum. -/
theorem avg_sum (f : ι → κ → ℝ) :
    avg (fun i ↦ ∑ j, f i j) = ∑ j, avg (fun i ↦ f i j) :=
  Finset.expect_sum_comm _ _ _

/-- Exact pushforward mass of a map from a uniform finite sample space. -/
def fiberMass [DecidableEq κ] (f : ι → κ) (j : κ) : ℝ :=
  avg (fun i ↦ if f i = j then 1 else 0)

/-- Every pushforward mass is nonnegative. -/
theorem fiberMass_nonneg [DecidableEq κ] (f : ι → κ) (j : κ) :
    0 ≤ fiberMass f j := by
  apply avg_nonneg
  intro i
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Exact transport of a finite average to its pushforward masses. -/
theorem sum_fiberMass_mul [DecidableEq κ] (f : ι → κ) (g : κ → ℝ) :
    (∑ j, fiberMass f j * g j) = avg (fun i ↦ g (f i)) := by
  simp_rw [fiberMass, ← avg_mul_const]
  rw [← avg_sum]
  apply avg_congr
  intro i
  simp [ite_mul]

/-- A nonempty uniform sample space pushes forward to total mass one. -/
theorem sum_fiberMass [Nonempty ι] [DecidableEq κ] (f : ι → κ) :
    (∑ j, fiberMass f j) = 1 := by
  simpa only [mul_one, avg_const] using sum_fiberMass_mul f (fun _ ↦ (1 : ℝ))

/-- The signed-triple moment bound survives every exact finite pushforward. -/
theorem fiberMass_centered_triple_fourth_ge [Nonempty ι] [DecidableEq κ]
    (x : ι → ℝ) (f : ι × (ι × ι) → κ) (v : κ → ℝ)
    (hf : ∀ p, v (f p) = triple x p) :
    7 * (∑ j, fiberMass f j * (v j - ∑ k, fiberMass f k * v k) ^ 2) ^ 2 ≤
      3 * ∑ j, fiberMass f j * (v j - ∑ k, fiberMass f k * v k) ^ 4 := by
  simp only [sum_fiberMass_mul]
  simpa only [hf] using centered_triple_fourth_ge x

end SidonMoment
