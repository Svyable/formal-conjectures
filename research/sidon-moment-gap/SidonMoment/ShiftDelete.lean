/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic

/-!
# Translation averaging for Sidon extension collisions

The mixed-versus-new collision after translating a donor set by `t` is
`a + (b + t) = (u + t) + (v + t)`. Each quadruple determines exactly one
translation. Integer interval bounds confine `b` to the upper part of the
donor and `u, v` to its lower part. Averaging the actual collision fibers
therefore gives a translation with a controlled deletion budget.

The conclusion eliminates this collision class only. Sidon conditions,
mixed-difference collisions, and the asymptotic construction of large
donor sets are separate requirements for an extension theorem.

Source problem: https://www.erdosproblems.com/44 .
-/

open scoped BigOperators

namespace SidonMoment.ShiftDelete

/-- The old element, the donor element in the mixed sum, and the two donor
elements in the new-new sum. -/
abbrev Quadruple := ℤ × ℤ × ℤ × ℤ

/-- All ordered quadruples relevant to a mixed-versus-new collision. -/
def quadruples (A B : Finset ℤ) : Finset Quadruple :=
  A ×ˢ (B ×ˢ (B ×ˢ B))

/-- The unique translation at which the quadruple gives a collision. -/
def collisionShift (q : Quadruple) : ℤ :=
  q.1 + q.2.1 - q.2.2.1 - q.2.2.2

/-- Actual ordered collisions at the translation `t`. -/
def collisions (A B : Finset ℤ) (t : ℤ) : Finset Quadruple :=
  (quadruples A B).filter (fun q => collisionShift q = t)

/-- Donor elements at or above a threshold. -/
def upperPart (B : Finset ℤ) (c : ℤ) : Finset ℤ :=
  B.filter (fun b => c ≤ b)

/-- Donor elements at or below a threshold. -/
def lowerPart (B : Finset ℤ) (c : ℤ) : Finset ℤ :=
  B.filter (fun b => b ≤ c)

theorem collisionShift_eq_iff (a b u v t : ℤ) :
    collisionShift (a, b, u, v) = t ↔
      a + (b + t) = (u + t) + (v + t) := by
  simp only [collisionShift]
  omega

/-- Counting collision fibers over translations loses no multiplicity. -/
theorem sum_card_collisions (A B T : Finset ℤ) :
    (∑ t ∈ T, (collisions A B t).card) =
      ((quadruples A B).filter (fun q => collisionShift q ∈ T)).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter (quadruples A B) T collisionShift

/-- The integer boundary margins are explicit: two positive new summands
force a gap of two at the high end and one at the low end. -/
theorem collision_clipping {a b u v N L t₀ t : ℤ}
    (ha : a ≤ N) (hb : b ≤ L) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : t₀ ≤ t) (h : a + (b + t) = (u + t) + (v + t)) :
    t₀ - N + 2 ≤ b ∧ u ≤ L + N - t₀ - 1 ∧ v ≤ L + N - t₀ - 1 := by
  omega

theorem supported_collisions_subset (A B T : Finset ℤ) (N L t₀ : ℤ)
    (hA : ∀ a ∈ A, a ≤ N)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ L)
    (hT : ∀ t ∈ T, t₀ ≤ t) :
    (quadruples A B).filter (fun q => collisionShift q ∈ T) ⊆
      A ×ˢ (upperPart B (t₀ - N + 2) ×ˢ
        (lowerPart B (L + N - t₀ - 1) ×ˢ lowerPart B (L + N - t₀ - 1))) := by
  intro q hq
  rcases q with ⟨a, b, u, v⟩
  rcases Finset.mem_filter.mp hq with ⟨hm, ht⟩
  simp only [quadruples, Finset.mem_product] at hm
  rcases hm with ⟨ha, hb, hu, hv⟩
  have hclip := collision_clipping (hA a ha) (hB b hb).2 (hB u hu).1
    (hB v hv).1 (hT _ ht) ((collisionShift_eq_iff a b u v _).mp rfl)
  simp only [Finset.mem_product, upperPart, lowerPart, Finset.mem_filter]
  exact ⟨ha, ⟨hb, hclip.1⟩, ⟨hu, hclip.2.1⟩, ⟨hv, hclip.2.2⟩⟩

/-- A geometric bound for the sum of all translation fibers. -/
theorem sum_card_collisions_le (A B T : Finset ℤ) (N L t₀ : ℤ)
    (hA : ∀ a ∈ A, a ≤ N)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ L)
    (hT : ∀ t ∈ T, t₀ ≤ t) :
    (∑ t ∈ T, (collisions A B t).card) ≤
      A.card * (upperPart B (t₀ - N + 2)).card *
        (lowerPart B (L + N - t₀ - 1)).card ^ 2 := by
  rw [sum_card_collisions]
  calc
    _ ≤ (A ×ˢ (upperPart B (t₀ - N + 2) ×ˢ
        (lowerPart B (L + N - t₀ - 1) ×ˢ
          lowerPart B (L + N - t₀ - 1)))).card :=
      Finset.card_le_card (supported_collisions_subset A B T N L t₀ hA hB hT)
    _ = _ := by simp [Finset.card_product, pow_two, Nat.mul_assoc]

/-- Some translation has at most the average collision budget; the
denominator is cleared so that no divisibility or rounding is hidden. -/
theorem exists_shift_with_collision_budget (A B T : Finset ℤ) (N L t₀ : ℤ)
    (hne : T.Nonempty)
    (hA : ∀ a ∈ A, a ≤ N)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ L)
    (hT : ∀ t ∈ T, t₀ ≤ t) :
    ∃ t ∈ T, T.card * (collisions A B t).card ≤
      A.card * (upperPart B (t₀ - N + 2)).card *
        (lowerPart B (L + N - t₀ - 1)).card ^ 2 := by
  obtain ⟨t, ht, hmin⟩ := T.exists_min_image (fun t => (collisions A B t).card) hne
  refine ⟨t, ht, ?_⟩
  calc
    T.card * (collisions A B t).card = ∑ _ ∈ T, (collisions A B t).card := by simp
    _ ≤ ∑ s ∈ T, (collisions A B s).card := Finset.sum_le_sum hmin
    _ ≤ _ := sum_card_collisions_le A B T N L t₀ hA hB hT

/-- Delete the mixed-side donor element from every collision. Repeated
certificates can delete the same element only once. -/
def cleanedDonor (A B : Finset ℤ) (t : ℤ) : Finset ℤ :=
  B \ (collisions A B t).image (fun q => q.2.1)

theorem cleanedDonor_subset (A B : Finset ℤ) (t : ℤ) :
    cleanedDonor A B t ⊆ B := Finset.sdiff_subset

theorem cleanedDonor_card_loss_le (A B : Finset ℤ) (t : ℤ) :
    B.card - (cleanedDonor A B t).card ≤ (collisions A B t).card := by
  have hsub : B ⊆ cleanedDonor A B t ∪ (collisions A B t).image (fun q => q.2.1) := by
    intro b hb
    by_cases h : b ∈ (collisions A B t).image (fun q => q.2.1)
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, h⟩)
  have hsize := (Finset.card_le_card hsub).trans Finset.card_union_le
  have himage := Finset.card_image_le (s := collisions A B t) (f := fun q => q.2.1)
  omega

/-- Every mixed-versus-new collision is eliminated, including diagonal
new-new sums `u = v`. -/
theorem cleanedDonor_collision_free (A B : Finset ℤ) (t : ℤ)
    {a b u v : ℤ} (ha : a ∈ A) (hb : b ∈ cleanedDonor A B t)
    (hu : u ∈ cleanedDonor A B t) (hv : v ∈ cleanedDonor A B t) :
    a + (b + t) ≠ (u + t) + (v + t) := by
  intro he
  have hb' := Finset.mem_sdiff.mp hb
  have hu' := Finset.mem_sdiff.mp hu
  have hv' := Finset.mem_sdiff.mp hv
  have hq : (a, b, u, v) ∈ collisions A B t := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, (collisionShift_eq_iff a b u v t).mpr he⟩
    exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr
      ⟨hb'.1, Finset.mem_product.mpr ⟨hu'.1, hv'.1⟩⟩⟩
  exact hb'.2 (Finset.mem_image.mpr ⟨(a, b, u, v), hq, rfl⟩)

/-- A translation and a donor subset with a certified deletion cost and
no mixed-versus-new sum collisions. This is a finite bridge for #44. -/
theorem exists_cleaned_shift (A B T : Finset ℤ) (N L t₀ : ℤ)
    (hne : T.Nonempty)
    (hA : ∀ a ∈ A, a ≤ N)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ L)
    (hT : ∀ t ∈ T, t₀ ≤ t) :
    ∃ t ∈ T, ∃ C : Finset ℤ, C ⊆ B ∧
      T.card * (B.card - C.card) ≤
        A.card * (upperPart B (t₀ - N + 2)).card *
          (lowerPart B (L + N - t₀ - 1)).card ^ 2 ∧
      ∀ a ∈ A, ∀ b ∈ C, ∀ u ∈ C, ∀ v ∈ C,
        a + (b + t) ≠ (u + t) + (v + t) := by
  obtain ⟨t, ht, hbudget⟩ :=
    exists_shift_with_collision_budget A B T N L t₀ hne hA hB hT
  refine ⟨t, ht, cleanedDonor A B t, cleanedDonor_subset A B t, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left T.card (cleanedDonor_card_loss_le A B t)).trans hbudget
  · intro a ha b hb u hu v hv
    exact cleanedDonor_collision_free A B t ha hb hu hv

/-- Sharp finite example: the only collision is `1 + 3 = 2 + 2`.
The one-point seed has no positive differences, so difference-only
cleanup cannot detect this obstruction. -/
theorem sharp_collision_example :
    collisions {1} {1, 2} 1 = {(1, 2, 1, 1)} := by
  decide

theorem sharp_deletion_example :
    cleanedDonor {1} {1, 2} 1 = {1} := by
  decide

end SidonMoment.ShiftDelete
