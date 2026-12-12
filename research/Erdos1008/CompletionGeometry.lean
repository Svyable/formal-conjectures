/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import research.Erdos1008.ColumnGeometry

/-!
# Realizing a completed pair assignment as a graph

A missing pair is placed in a free column. Each newly occupied column costs
at most three edge edits; each remaining empty column costs one.
-/

open scoped BigOperators symmDiff

namespace Erdos1008Repair

variable {α β : Type*} [DecidableEq α] [Fintype α]

/-- Realize pair labels, retaining unused nonempty columns and filling empty ones. -/
def realizeCompletion (T : β → Finset α) (v : α) (g : β → Option (ColumnPair α))
    (b : β) : Finset α :=
  match g b with
  | some P => P.val
  | none => if T b = ∅ then {v} else T b

lemma free_column_card_le_one (T : β → Finset α) (g : β → Option (ColumnPair α))
    (hT : ∀ b, (T b).card ≤ 2)
    (hkeep : ∀ b P, pairCode (T b) = some P → g b = some P)
    (b : β) (hb : g b = none) : (T b).card ≤ 1 := by
  have hne : (T b).card ≠ 2 := by
    intro he
    let P : ColumnPair α := ⟨T b, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩⟩
    have hp : pairCode (T b) = some P := (pairCode_eq_some_iff _ _).mpr rfl
    have := hkeep b P hp
    rw [hb] at this
    contradiction
  have := hT b
  omega

lemma realizeCompletion_card (T : β → Finset α) (v : α)
    (g : β → Option (ColumnPair α)) (hT : ∀ b, (T b).card ≤ 2)
    (hkeep : ∀ b P, pairCode (T b) = some P → g b = some P) (b : β) :
    (realizeCompletion T v g b).card = if (g b).isSome then 2 else 1 := by
  cases hg : g b with
  | some P => simp [realizeCompletion, hg, columnPair_card]
  | none =>
      have hc := free_column_card_le_one T g hT hkeep b hg
      by_cases he : T b = ∅
      · simp [realizeCompletion, hg, he]
      · have hn : 0 < (T b).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        have hcard : (T b).card = 1 := by omega
        simp [realizeCompletion, hg, he, hcard]

lemma realizeCompletion_code (T : β → Finset α) (v : α)
    (g : β → Option (ColumnPair α)) (hT : ∀ b, (T b).card ≤ 2)
    (hkeep : ∀ b P, pairCode (T b) = some P → g b = some P) (b : β) :
    pairCode (realizeCompletion T v g b) = g b := by
  cases hg : g b with
  | some P =>
      apply (pairCode_eq_some_iff _ _).mpr
      simp [realizeCompletion, hg]
  | none =>
      apply (pairCode_eq_none_iff _).mpr
      have hc := realizeCompletion_card T v g hT hkeep b
      simp [hg] at hc
      omega

lemma realizeCompletion_distance (T : β → Finset α) (v : α)
    (g : β → Option (ColumnPair α)) (hT : ∀ b, (T b).card ≤ 2)
    (hkeep : ∀ b P, pairCode (T b) = some P → g b = some P) (b : β) :
    (T b ∆ realizeCompletion T v g b).card ≤
      3 * (if g b ≠ pairCode (T b) then 1 else 0) + (if T b = ∅ then 1 else 0) := by
  cases hg : g b with
  | none =>
      by_cases he : T b = ∅
      · simp [realizeCompletion, hg, he, pairCode, Finset.symmDiff_def]
      · simp [realizeCompletion, hg, he]
  | some P =>
      by_cases hs : pairCode (T b) = some P
      · have he : T b = P.val := (pairCode_eq_some_iff _ _).mp hs
        simp [realizeCompletion, hg, he]
      · have hc : (T b).card ≤ 1 := by
          have hne : (T b).card ≠ 2 := by
            intro he
            let Q : ColumnPair α := ⟨T b, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩⟩
            have hq : pairCode (T b) = some Q := (pairCode_eq_some_iff _ _).mpr rfl
            have hk := hkeep b Q hq
            rw [hg] at hk
            have hpq : P = Q := Option.some.inj hk
            exact hs (hq.trans (congrArg some hpq.symm))
          have := hT b
          omega
        have hdist := column_distance_le (T b) P.val
        have hp := columnPair_card P
        have hne : some P ≠ pairCode (T b) := Ne.symm hs
        simp only [realizeCompletion, hg]
        change (T b ∆ P.val).card ≤ 3 * (if some P ≠ pairCode (T b) then 1 else 0) +
          (if T b = ∅ then 1 else 0)
        rw [if_pos hne, Nat.mul_one]
        omega

end Erdos1008Repair
