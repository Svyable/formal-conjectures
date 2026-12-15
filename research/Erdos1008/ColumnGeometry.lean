/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Column geometry for pair-capacity repair

Columns are finite neighborhoods. Two-element columns encode pair slots.
The distance is the number of changed incidences on the same labels.
-/

open scoped BigOperators symmDiff

namespace Erdos1008Repair

variable {α β : Type*}

/-- Keep two incidences from a large column and retain a small column. -/
noncomputable def trimColumn (S : Finset α) : Finset α :=
  if h : 2 ≤ S.card then Classical.choose (Finset.exists_subset_card_eq h) else S

lemma trimColumn_subset (S : Finset α) : trimColumn S ⊆ S := by
  unfold trimColumn
  split_ifs with h
  · exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
  · exact Finset.Subset.refl S

lemma trimColumn_card (S : Finset α) : (trimColumn S).card = min S.card 2 := by
  unfold trimColumn
  split_ifs with h
  · rw [(Classical.choose_spec (Finset.exists_subset_card_eq h)).2, min_eq_right h]
  · rw [min_eq_left (by omega)]

lemma trimColumn_card_le (S : Finset α) : (trimColumn S).card ≤ 2 := by
  rw [trimColumn_card]
  exact min_le_right _ _

lemma trimColumn_eq_empty_iff (S : Finset α) : trimColumn S = ∅ ↔ S = ∅ := by
  rw [← Finset.card_eq_zero, trimColumn_card, ← Finset.card_eq_zero]
  omega

variable [DecidableEq α]

lemma column_distance_le (S T : Finset α) : (S ∆ T).card ≤ S.card + T.card := by
  exact (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)

lemma column_distance_triangle (S T U : Finset α) :
    (S ∆ U).card ≤ (S ∆ T).card + (T ∆ U).card := by
  exact (Finset.card_le_card (symmDiff_triangle S T U)).trans (Finset.card_union_le _ _)

lemma trimColumn_distance (S : Finset α) : (S ∆ trimColumn S).card = S.card - 2 := by
  have hs := trimColumn_subset S
  rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hs,
    Finset.union_empty, Finset.card_sdiff_of_subset hs, trimColumn_card]
  omega

/-- The finite type of unordered pairs on the left vertex set. -/
abbrev ColumnPair (α : Type*) [DecidableEq α] [Fintype α] :=
  ↥((Finset.univ : Finset α).powersetCard 2)

variable [Fintype α]

lemma columnPair_card (P : ColumnPair α) : P.val.card = 2 :=
  (Finset.mem_powersetCard.mp P.property).2

lemma columnPair_type_card : Fintype.card (ColumnPair α) = (Fintype.card α).choose 2 := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Encode exactly the columns of size two; small columns remain free slots. -/
def pairCode (S : Finset α) : Option (ColumnPair α) :=
  if h : S.card = 2 then some ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩⟩
  else none

lemma pairCode_eq_some_iff (S : Finset α) (P : ColumnPair α) :
    pairCode S = some P ↔ S = P.val := by
  unfold pairCode
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  · simp only [false_iff]
    intro he
    exact h (he ▸ columnPair_card P)

lemma pairCode_eq_none_iff (S : Finset α) : pairCode S = none ↔ S.card ≠ 2 := by
  simp [pairCode]

lemma pair_subset_iff_code (S : Finset α) (hS : S.card ≤ 2) (P : ColumnPair α) :
    P.val ⊆ S ↔ pairCode S = some P := by
  rw [pairCode_eq_some_iff]
  constructor
  · intro h
    exact (Finset.eq_of_subset_of_card_le h (by rw [columnPair_card]; exact hS)).symm
  · rintro rfl
    exact Finset.Subset.refl _

variable [Fintype β]

/-- Count changed edges, keeping both vertex sets labelled. -/
def edgeDistance (C R : β → Finset α) : ℕ := ∑ b, (C b ∆ R b).card

omit [Fintype α] in
lemma edgeDistance_triangle (C T R : β → Finset α) :
    edgeDistance C R ≤ edgeDistance C T + edgeDistance T R := by
  unfold edgeDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun b _ => column_distance_triangle (C b) (T b) (R b))

end Erdos1008Repair
