import Mathlib

/-! Research candidate: finite mixtures of prefix kernels cannot create
a signed deficit unless some prefix already has a positive deficit.
The geometric existence of such a prefix remains open. -/
namespace PrefixKernel

theorem mixture_nonpos {α : Type*} (S : Finset α)
    (a deficit : α → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j)
    (hd : ∀ j ∈ S, deficit j ≤ 0) :
    (∑ j ∈ S, a j * deficit j) ≤ 0 := by
  exact Finset.sum_nonpos (fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (ha j hj) (hd j hj))

theorem positive_mixture_has_positive_prefix {α : Type*} (S : Finset α)
    (a deficit : α → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j)
    (h : 0 < ∑ j ∈ S, a j * deficit j) :
    ∃ j ∈ S, 0 < deficit j := by
  by_contra hn
  push_neg at hn
  exact (not_lt_of_ge (mixture_nonpos S a deficit ha hn)) h

/-- Finite layer-cake expansion for an explicitly supplied mixture of
prefix indicators. No monotone-kernel representation is assumed. -/
theorem prefix_mixture_identity (S T : Finset ℕ) (a f : ℕ → ℝ) :
    (∑ j ∈ S, (∑ t ∈ T, if j ≤ t then a t else 0) * f j) =
      ∑ t ∈ T, a t * (∑ j ∈ S, if j ≤ t then f j else 0) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro j hj
  split <;> simp_all

#print axioms mixture_nonpos
#print axioms positive_mixture_has_positive_prefix
#print axioms prefix_mixture_identity
end PrefixKernel
