/- 
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Switching rigidity from zero signed energy

A finite complete signed incidence pattern with a nonzero kernel vector
admits a switching that makes every off-diagonal sign positive. This is
an algebraic step toward conference extraction in the adjacent written
specification; the incidence-to-matrix bridge is separate.
-/

open scoped BigOperators

namespace Erdos644.Codegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Directed off-diagonal energy; each unordered pair is counted twice. -/
def signedEnergy (σ : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (x i - σ i j * x j) ^ 2

/-- One row of the complete signed Laplacian applied to a vector. -/
def signedLaplacianRow (σ : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (x i - σ i j * x j)

private theorem offDiagonal_sum_swap (f : ι → ι → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, f j i := by
  have he (i : ι) : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
    ext j
    simp
  simp_rw [he, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

/-- Zero total energy forces each signed difference to vanish. -/
theorem difference_eq_zero_of_signedEnergy_eq_zero
    (σ : ι → ι → ℝ) (x : ι → ℝ) (hzero : signedEnergy σ x = 0) :
    ∀ i j, i ≠ j → x i = σ i j * x j := by
  have hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, (x i - σ i j * x j) ^ 2) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg (x k - σ k j * x j)))).mp hzero i
      (Finset.mem_univ i)
  intro i j hij
  have hentry : (x i - σ i j * x j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      sq_nonneg (x i - σ i k * x k))).mp (hrow i) j
      (by simp [Ne.symm hij])
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hentry)

/-- A nonzero zero-energy vector certifies vertex-sign switching.
Symmetry follows from the conclusion; diagonal signs are irrelevant. -/
theorem switching_of_signedEnergy_eq_zero
    (σ : ι → ι → ℝ) (x : ι → ℝ)
    (hsign : ∀ i j, i ≠ j → σ i j ^ 2 = 1)
    (hx : ∃ a, x a ≠ 0) (hzero : signedEnergy σ x = 0) :
    ∃ s : ι → ℝ, (∀ i, s i ^ 2 = 1) ∧
      (∀ i j, i ≠ j → σ i j = s i * s j) := by
  obtain ⟨a, ha⟩ := hx
  have hrel := difference_eq_zero_of_signedEnergy_eq_zero σ x hzero
  let s : ι → ℝ := fun i => x i / x a
  have hs : ∀ i, s i ^ 2 = 1 := by
    intro i
    by_cases hia : i = a
    · subst i
      simp [s, ha]
    · have he : s i = σ i a := by
        apply (div_eq_iff ha).mpr
        exact hrel i a hia
      rw [he]
      exact hsign i a hia
  refine ⟨s, hs, ?_⟩
  intro i j hij
  have he : s i = σ i j * s j := by
    dsimp [s]
    rw [hrel i j hij]
    ring
  calc
    σ i j = σ i j * (s j * s j) := by rw [← pow_two, hs j, mul_one]
    _ = (σ i j * s j) * s j := by ring
    _ = s i * s j := by rw [← he]

/-- The directed energy is twice the signed-Laplacian quadratic form.
Unit off-diagonal signs suffice; symmetry is not required. -/
theorem signedEnergy_eq_twice_quadratic
    (σ : ι → ι → ℝ) (x : ι → ℝ)
    (hsign : ∀ i j, i ≠ j → σ i j ^ 2 = 1) :
    signedEnergy σ x = 2 * ∑ i, x i * signedLaplacianRow σ x i := by
  have hentry {i j : ι} (hij : i ≠ j) :
      (x i - σ i j * x j) ^ 2 =
        2 * (x i * (x i - σ i j * x j)) + (x j ^ 2 - x i ^ 2) := by
    calc
      (x i - σ i j * x j) ^ 2 =
          2 * (x i * (x i - σ i j * x j)) +
            (σ i j ^ 2 * x j ^ 2 - x i ^ 2) := by ring
      _ = _ := by rw [hsign i j hij, one_mul]
  have hswap : (∑ i, ∑ j ∈ Finset.univ.erase i, x j ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, x i ^ 2 :=
    offDiagonal_sum_swap (fun _ j => x j ^ 2)
  unfold signedEnergy signedLaplacianRow
  calc
    (∑ i, ∑ j ∈ Finset.univ.erase i, (x i - σ i j * x j) ^ 2) =
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          (2 * (x i * (x i - σ i j * x j)) + (x j ^ 2 - x i ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      exact hentry (Ne.symm (Finset.mem_erase.mp hj).1)
    _ = 2 * (∑ i, x i * (∑ j ∈ Finset.univ.erase i, (x i - σ i j * x j))) +
        ((∑ i, ∑ j ∈ Finset.univ.erase i, x j ^ 2) -
          (∑ i, ∑ j ∈ Finset.univ.erase i, x i ^ 2)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    _ = _ := by rw [hswap, sub_self, add_zero]

/-- A kernel vector has zero signed energy. -/
theorem signedEnergy_eq_zero_of_kernel
    (σ : ι → ι → ℝ) (x : ι → ℝ)
    (hsign : ∀ i j, i ≠ j → σ i j ^ 2 = 1)
    (hkernel : ∀ i, signedLaplacianRow σ x i = 0) : signedEnergy σ x = 0 := by
  rw [signedEnergy_eq_twice_quadratic σ x hsign]
  simp [hkernel]

/-- A nonzero complete signed-Laplacian kernel vector yields a balanced switching. -/
theorem switching_of_signedLaplacian_kernel
    (σ : ι → ι → ℝ) (x : ι → ℝ)
    (hsign : ∀ i j, i ≠ j → σ i j ^ 2 = 1)
    (hx : ∃ a, x a ≠ 0) (hkernel : ∀ i, signedLaplacianRow σ x i = 0) :
    ∃ s : ι → ℝ, (∀ i, s i ^ 2 = 1) ∧
      (∀ i j, i ≠ j → σ i j = s i * s j) :=
  switching_of_signedEnergy_eq_zero σ x hsign hx
    (signedEnergy_eq_zero_of_kernel σ x hsign hkernel)

/-- Nonzero kernel and balanced switching are equivalent on a nonempty finite index type. -/
theorem exists_nonzero_signedLaplacian_kernel_iff [Nonempty ι]
    (σ : ι → ι → ℝ) (hsign : ∀ i j, i ≠ j → σ i j ^ 2 = 1) :
    (∃ x : ι → ℝ, (∃ a, x a ≠ 0) ∧ ∀ i, signedLaplacianRow σ x i = 0) ↔
      ∃ s : ι → ℝ, (∀ i, s i ^ 2 = 1) ∧
        (∀ i j, i ≠ j → σ i j = s i * s j) := by
  constructor
  · rintro ⟨x, hx, hk⟩
    exact switching_of_signedLaplacian_kernel σ x hsign hx hk
  · rintro ⟨s, hs, hp⟩
    refine ⟨s, ?_, ?_⟩
    · obtain ⟨a⟩ := ‹Nonempty ι›
      refine ⟨a, ?_⟩
      intro hz
      have h := hs a
      simp [hz] at h
    · intro i
      unfold signedLaplacianRow
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      rw [hp i j hij]
      calc
        s i - (s i * s j) * s j = s i * (1 - s j ^ 2) := by ring
        _ = 0 := by rw [hs j, sub_self, mul_zero]

end Erdos644.Codegree
