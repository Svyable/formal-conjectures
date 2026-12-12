/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

The second part removes positive seed-difference collisions at a cost of
at most the number of ordered seed pairs and proves an exact finite Sidon
union theorem. The asymptotic construction and distribution of large donor
sets remain separate requirements.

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
  have hsize := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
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


/-- The usual Sidon condition for a finite integer set: equal pair sums have
the same two summands, with their order allowed to change. -/
def IsSidon (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem sidon_subset {A B : Finset ℤ} (hB : IsSidon B) (hAB : A ⊆ B) :
    IsSidon A := by
  intro a ha b hb c hc d hd h
  exact hB a (hAB ha) b (hAB hb) c (hAB hc) d (hAB hd) h

/-- Translation of the surviving donor into the extension interval. -/
def translated (B : Finset ℤ) (t : ℤ) : Finset ℤ :=
  B.image (fun b => b + t)

theorem sidon_translated (B : Finset ℤ) (t : ℤ) (hB : IsSidon B) :
    IsSidon (translated B t) := by
  intro a ha b hb c hc d hd he
  rcases Finset.mem_image.mp ha with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c, hc, rfl⟩
  rcases Finset.mem_image.mp hd with ⟨d, hd, rfl⟩
  have hsum : a + b = c + d := by omega
  rcases hB a ha b hb c hc d hd hsum with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- A positive seed difference coinciding with a positive donor difference.
The third coordinate is the donor endpoint to remove. -/
def differenceWitnesses (A B : Finset ℤ) : Finset Quadruple :=
  (A ×ˢ (A ×ˢ (B ×ˢ B))).filter
    (fun q => q.1 < q.2.1 ∧ q.2.2.2 < q.2.2.1 ∧
      q.2.2.1 - q.2.2.2 = q.2.1 - q.1)

/-- A Sidon donor has at most one ordered pair for each positive difference,
so all difference witnesses inject into the strictly ordered seed pairs. -/
theorem card_differenceWitnesses_le (A B : Finset ℤ) (hB : IsSidon B) :
    (differenceWitnesses A B).card ≤ A.card.choose 2 := by
  calc
    (differenceWitnesses A B).card ≤
        ((A ×ˢ A).filter (fun p => p.1 < p.2)).card := by
      apply Finset.card_le_card_of_injOn
        (fun q : Quadruple => (q.1, q.2.1))
      · intro q hq
        rcases q with ⟨a, a', b, c⟩
        simp only [differenceWitnesses, Finset.mem_filter, Finset.mem_product] at hq
        rcases hq with ⟨⟨ha, ha', hb, hc⟩, haa', hcb, hdiff⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha'⟩, haa'⟩
      · intro q hq r hr he
        rcases q with ⟨a, a', b, c⟩
        rcases r with ⟨x, x', u, v⟩
        simp only [differenceWitnesses, Finset.mem_filter, Finset.mem_product] at hq hr
        rcases hq with ⟨⟨ha, ha', hb, hc⟩, haa', hcb, hdiff⟩
        rcases hr with ⟨⟨hx, hx', hu, hv⟩, hxx', hvu, hdiff'⟩
        have hax : a = x := congrArg Prod.fst he
        have hax' : a' = x' := congrArg Prod.snd he
        have hsum : b + v = u + c := by omega
        rcases hB b hb v hv u hu c hc hsum with ⟨hbu, hvc⟩ | ⟨hbc, hvu'⟩
        · exact Prod.ext hax (Prod.ext hax' (Prod.ext hbu hvc.symm))
        · omega
    _ = A.card.choose 2 := Finset.card_product_filter_lt

/-- Remove the upper donor endpoint of each seed-difference collision. -/
def differenceCleanedDonor (A B : Finset ℤ) : Finset ℤ :=
  B \ (differenceWitnesses A B).image (fun q => q.2.2.1)

theorem differenceCleanedDonor_subset (A B : Finset ℤ) :
    differenceCleanedDonor A B ⊆ B := Finset.sdiff_subset

theorem differenceCleanedDonor_card_loss_le (A B : Finset ℤ) (hB : IsSidon B) :
    B.card - (differenceCleanedDonor A B).card ≤ A.card.choose 2 := by
  have hsize := Finset.card_le_card_sdiff_add_card
    (s := B) (t := (differenceWitnesses A B).image (fun q => q.2.2.1))
  have himage := Finset.card_image_le
    (s := differenceWitnesses A B) (f := fun q => q.2.2.1)
  have hwitness := card_differenceWitnesses_le A B hB
  change B.card -
    (B \ (differenceWitnesses A B).image (fun q => q.2.2.1)).card ≤ A.card.choose 2
  omega

/-- Difference cleanup makes every old-new sum representation unique,
independently of the translation. -/
theorem differenceCleanedDonor_mixed_unique (A B : Finset ℤ) (t : ℤ)
    {a b c d : ℤ} (ha : a ∈ A) (hb : b ∈ differenceCleanedDonor A B)
    (hc : c ∈ A) (hd : d ∈ differenceCleanedDonor A B)
    (he : a + (b + t) = c + (d + t)) :
    a = c ∧ b = d := by
  have hb' := Finset.mem_sdiff.mp hb
  have hd' := Finset.mem_sdiff.mp hd
  by_cases hac : a = c
  · exact ⟨hac, by omega⟩
  rcases lt_or_gt_of_ne hac with hac' | hca'
  · have hq : (a, c, b, d) ∈ differenceWitnesses A B := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, hac', ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr
          ⟨hc, Finset.mem_product.mpr ⟨hb'.1, hd'.1⟩⟩⟩
      · omega
      · omega
    exact (hb'.2 (Finset.mem_image.mpr ⟨(a, c, b, d), hq, rfl⟩)).elim
  · have hq : (c, a, d, b) ∈ differenceWitnesses A B := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, hca', ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hc, Finset.mem_product.mpr
          ⟨ha, Finset.mem_product.mpr ⟨hd'.1, hb'.1⟩⟩⟩
      · omega
      · omega
    exact (hd'.2 (Finset.mem_image.mpr ⟨(c, a, d, b), hq, rfl⟩)).elim

/-- The donor after both mixed-versus-new and seed-difference cleanup. -/
def extensionDonor (A B : Finset ℤ) (t : ℤ) : Finset ℤ :=
  cleanedDonor A B t \ (differenceWitnesses A B).image (fun q => q.2.2.1)

theorem extensionDonor_subset_cleaned (A B : Finset ℤ) (t : ℤ) :
    extensionDonor A B t ⊆ cleanedDonor A B t := Finset.sdiff_subset

theorem extensionDonor_subset (A B : Finset ℤ) (t : ℤ) :
    extensionDonor A B t ⊆ B :=
  fun _ hb => cleanedDonor_subset A B t (extensionDonor_subset_cleaned A B t hb)

theorem extensionDonor_subset_difference (A B : Finset ℤ) (t : ℤ) :
    extensionDonor A B t ⊆ differenceCleanedDonor A B := by
  intro b hb
  have hb' := Finset.mem_sdiff.mp hb
  exact Finset.mem_sdiff.mpr ⟨cleanedDonor_subset A B t hb'.1, hb'.2⟩

/-- The two cleanup costs add; repeated deleted elements are counted once. -/
theorem extensionDonor_card_loss_le (A B : Finset ℤ) (t : ℤ) (hB : IsSidon B) :
    B.card - (extensionDonor A B t).card ≤
      (collisions A B t).card + A.card.choose 2 := by
  have hfirst := cleanedDonor_card_loss_le A B t
  have hfirst_subset := Finset.card_le_card (cleanedDonor_subset A B t)
  have hsecond := Finset.card_le_card_sdiff_add_card
    (s := cleanedDonor A B t)
    (t := (differenceWitnesses A B).image (fun q => q.2.2.1))
  have himage := Finset.card_image_le
    (s := differenceWitnesses A B) (f := fun q => q.2.2.1)
  have hwitness := card_differenceWitnesses_le A B hB
  change B.card -
    (cleanedDonor A B t \ (differenceWitnesses A B).image
      (fun q => q.2.2.1)).card ≤ (collisions A B t).card + A.card.choose 2
  omega

/-- A union is Sidon once each of its two parts is Sidon and the four
possible cross-part collision classes have been excluded. -/
theorem sidon_union_of_collision_free (A D : Finset ℤ)
    (hA : IsSidon A) (hD : IsSidon D)
    (hOldMixed : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ D,
      a + b ≠ c + d)
    (hOldNew : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ D, ∀ d ∈ D,
      a + b ≠ c + d)
    (hMixed : ∀ a ∈ A, ∀ b ∈ D, ∀ c ∈ A, ∀ d ∈ D,
      a + b = c + d → a = c ∧ b = d)
    (hMixedNew : ∀ a ∈ A, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a + b ≠ c + d) :
    IsSidon (A ∪ D) := by
  intro a ha b hb c hc d hd he
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hb with hb | hb <;>
    rcases Finset.mem_union.mp hc with hc | hc <;>
    rcases Finset.mem_union.mp hd with hd | hd
  · exact hA a ha b hb c hc d hd he
  · exact (hOldMixed a ha b hb c hc d hd he).elim
  · exact (hOldMixed a ha b hb d hd c hc (by omega)).elim
  · exact (hOldNew a ha b hb c hc d hd he).elim
  · exact (hOldMixed c hc d hd a ha b hb he.symm).elim
  · exact Or.inl (hMixed a ha b hb c hc d hd he)
  · exact Or.inr (hMixed a ha b hb d hd c hc (by omega))
  · exact (hMixedNew a ha b hb c hc d hd he).elim
  · exact (hOldMixed c hc d hd b hb a ha (by omega)).elim
  · have hm := hMixed b hb a ha c hc d hd (by omega)
    exact Or.inr ⟨hm.2, hm.1⟩
  · have hm := hMixed b hb a ha d hd c hc (by omega)
    exact Or.inl ⟨hm.2, hm.1⟩
  · exact (hMixedNew b hb a ha c hc d hd (by omega)).elim
  · exact (hOldNew c hc d hd a ha b hb he.symm).elim
  · exact (hMixedNew c hc d hd a ha b hb he.symm).elim
  · exact (hMixedNew d hd c hc a ha b hb (by omega)).elim
  · exact hD a ha b hb c hc d hd he

/-- At translations at least twice the old interval endpoint, old-old sums
are separated from mixed and new-new sums. The two remaining collision
conditions therefore suffice for a Sidon extension. -/
theorem sidon_union_translated (A C : Finset ℤ) (N t : ℤ)
    (hA : IsSidon A) (hC : IsSidon C)
    (hAI : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hCI : ∀ b ∈ C, 1 ≤ b)
    (ht : 2 * N ≤ t)
    (hMixed : ∀ a ∈ A, ∀ b ∈ C, ∀ c ∈ A, ∀ d ∈ C,
      a + (b + t) = c + (d + t) → a = c ∧ b = d)
    (hMixedNew : ∀ a ∈ A, ∀ b ∈ C, ∀ u ∈ C, ∀ v ∈ C,
      a + (b + t) ≠ (u + t) + (v + t)) :
    IsSidon (A ∪ translated C t) := by
  apply sidon_union_of_collision_free A (translated C t) hA (sidon_translated C t hC)
  · intro a ha b hb c hc d hd he
    rcases Finset.mem_image.mp hd with ⟨d, hd, rfl⟩
    have haN := (hAI a ha).2
    have hbN := (hAI b hb).2
    have hc1 := (hAI c hc).1
    have hd1 := hCI d hd
    omega
  · intro a ha b hb c hc d hd he
    rcases Finset.mem_image.mp hc with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨d, hd, rfl⟩
    have ha1 := (hAI a ha).1
    have haN := (hAI a ha).2
    have hbN := (hAI b hb).2
    have hc1 := hCI c hc
    have hd1 := hCI d hd
    omega
  · intro a ha b hb c hc d hd he
    rcases Finset.mem_image.mp hb with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨d, hd, rfl⟩
    have hm := hMixed a ha b hb c hc d hd he
    exact ⟨hm.1, congrArg (fun z : ℤ => z + t) hm.2⟩
  · intro a ha b hb c hc d hd he
    rcases Finset.mem_image.mp hb with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨d, hd, rfl⟩
    exact hMixedNew a ha b hb c hc d hd he

/-- Exact finite shift-and-delete Sidon extension. The first term is the
geometrically clipped translation budget; the second is the exact uniform
seed-difference deletion allowance. -/
theorem exists_sidon_extension (A B T : Finset ℤ) (N L t₀ : ℤ)
    (hne : T.Nonempty) (hA : IsSidon A) (hB : IsSidon B)
    (hAI : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hBI : ∀ b ∈ B, 1 ≤ b ∧ b ≤ L)
    (hT : ∀ t ∈ T, t₀ ≤ t) (hseparate : 2 * N ≤ t₀) :
    ∃ t ∈ T, ∃ C : Finset ℤ, C ⊆ B ∧
      T.card * (B.card - C.card) ≤
        A.card * (upperPart B (t₀ - N + 2)).card *
          (lowerPart B (L + N - t₀ - 1)).card ^ 2 +
            T.card * A.card.choose 2 ∧
      IsSidon (A ∪ translated C t) := by
  obtain ⟨t, ht, hbudget⟩ :=
    exists_shift_with_collision_budget A B T N L t₀ hne
      (fun a ha => (hAI a ha).2) hBI hT
  let C := extensionDonor A B t
  have hCB : C ⊆ B := extensionDonor_subset A B t
  refine ⟨t, ht, C, hCB, ?_, ?_⟩
  · calc
      T.card * (B.card - C.card) ≤
          T.card * ((collisions A B t).card + A.card.choose 2) :=
        Nat.mul_le_mul_left T.card (extensionDonor_card_loss_le A B t hB)
      _ = T.card * (collisions A B t).card + T.card * A.card.choose 2 :=
        Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add_right hbudget _
  · apply sidon_union_translated A C N t hA (sidon_subset hB hCB) hAI
      (fun b hb => (hBI b (hCB hb)).1) (hseparate.trans (hT t ht))
    · intro a ha b hb c hc d hd he
      exact differenceCleanedDonor_mixed_unique A B t ha
        (extensionDonor_subset_difference A B t hb) hc
        (extensionDonor_subset_difference A B t hd) he
    · intro a ha b hb u hu v hv
      exact cleanedDonor_collision_free A B t ha
        (extensionDonor_subset_cleaned A B t hb)
        (extensionDonor_subset_cleaned A B t hu)
        (extensionDonor_subset_cleaned A B t hv)

/-- Difference cleanup also removes collisions missed by the mixed/new
cleanup alone: with this seed and donor, translating by ten gives
1 + 13 = 3 + 11. -/
theorem sharp_difference_example :
    differenceWitnesses {1, 3} {1, 3} = {(1, 3, 3, 1)} := by
  decide

theorem sharp_difference_deletion_example :
    differenceCleanedDonor {1, 3} {1, 3} = {1} := by
  decide

end SidonMoment.ShiftDelete
