/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Completion of a finite assignment with capacities

A partial assignment that respects each target capacity can be completed to
fill every capacity when the total capacity does not exceed the number of
slots. Only previously empty slots change. This is the capacity allocation
step in the incidence-family repair argument in `research/Erdos1008/README.md`.
-/

open scoped BigOperators

namespace Erdos1008Repair

variable {α β : Type*} [Fintype β] [DecidableEq α]

/-- Number of slots currently assigned to one target. -/
def optionFiber (f : β → Option α) (a : α) : ℕ :=
  (Finset.univ.filter fun b => f b = some a).card

/-- Number of currently assigned slots. -/
def occupied (f : β → Option α) : ℕ :=
  (Finset.univ.filter fun b => f b ≠ none).card

/-- The target fibers partition the occupied slots. -/
theorem sum_optionFiber [Fintype α] (f : β → Option α) :
    ∑ a, optionFiber f a = occupied f := by
  simp only [optionFiber, occupied, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  cases h : f b with
  | none => simp
  | some a =>
    simp only [Option.some.injEq]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

/-- Assigning one empty slot changes only the corresponding target load. -/
theorem optionFiber_assign [DecidableEq β] (f : β → Option α) (b : β) (a t : α)
    (hb : f b = none) :
    optionFiber (fun x => if x = b then some a else f x) t =
      optionFiber f t + if t = a then 1 else 0 := by
  by_cases ht : t = a
  · subst t
    have hset :
        (Finset.univ.filter fun x => (if x = b then some a else f x) = some a) =
          insert b (Finset.univ.filter fun x => f x = some a) := by
      ext x
      by_cases hx : x = b
      · subst x
        simp [hb]
      · simp [hx]
    unfold optionFiber
    rw [hset]
    simp [hb]
  · have hset :
        (Finset.univ.filter fun x => (if x = b then some a else f x) = some t) =
          (Finset.univ.filter fun x => f x = some t) := by
      ext x
      by_cases hx : x = b
      · subst x
        simp [hb, Ne.symm ht]
      · simp [hx]
    unfold optionFiber
    rw [hset]
    simp [ht]

omit [DecidableEq α] in
/-- Assigning one empty slot increases the occupied count by one. -/
theorem occupied_assign [DecidableEq β] (f : β → Option α) (b : β) (a : α)
    (hb : f b = none) :
    occupied (fun x => if x = b then some a else f x) = occupied f + 1 := by
  have hset :
      (Finset.univ.filter fun x => (if x = b then some a else f x) ≠ none) =
        insert b (Finset.univ.filter fun x => f x ≠ none) := by
    ext x
    by_cases hx : x = b
    · subst x
      simp [hb]
    · simp [hx]
  simp [occupied, hset, hb]

/-- Every feasible finite partial assignment extends to an assignment that
fills all target capacities. -/
theorem exists_capacity_completion_core [Fintype α] (f : β → Option α) (cap : α → ℕ)
    (hcap : ∀ a, optionFiber f a ≤ cap a)
    (hslots : ∑ a, cap a ≤ Fintype.card β) :
    ∃ g : β → Option α,
      (∀ b a, f b = some a → g b = some a) ∧
      (∀ a, optionFiber g a = cap a) := by
  classical
  suffices ∀ k (f : β → Option α), Fintype.card β - occupied f = k →
      (∀ a, optionFiber f a ≤ cap a) →
      ∃ g : β → Option α,
        (∀ b a, f b = some a → g b = some a) ∧
        (∀ a, optionFiber g a = cap a) from
    this _ f rfl hcap
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hfk hf
    by_cases hfull : ∀ a, optionFiber f a = cap a
    · exact ⟨f, fun _ _ h => h, hfull⟩
    · obtain ⟨a, ha⟩ := Classical.not_forall.mp hfull
      have ha_lt : optionFiber f a < cap a := by
        have := hf a
        omega
      have hoccupied : occupied f < Fintype.card β := by
        rw [← sum_optionFiber]
        exact lt_of_lt_of_le (Finset.sum_lt_sum (fun a _ => hf a)
          ⟨a, Finset.mem_univ a, ha_lt⟩) hslots
      have hnone : ∃ b, f b = none := by
        by_contra h
        have heq : occupied f = Fintype.card β := by
          unfold occupied
          have hfilter : (Finset.univ.filter fun b => f b ≠ none) = Finset.univ := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (fun hb => h ⟨b, hb⟩)
          rw [hfilter, Finset.card_univ]
        omega
      obtain ⟨b, hb⟩ := hnone
      let f' : β → Option α := fun x => if x = b then some a else f x
      have hf' : ∀ t, optionFiber f' t ≤ cap t := by
        intro t
        dsimp [f']
        rw [optionFiber_assign f b a t hb]
        by_cases ht : t = a
        · subst t
          simp only [ite_true]
          omega
        · simp only [ht, ite_false, Nat.add_zero]
          exact hf t
      have hsmaller : Fintype.card β - occupied f' < k := by
        have hocc : occupied f' = occupied f + 1 := occupied_assign f b a hb
        omega
      obtain ⟨g, hfg, hg⟩ := ih _ hsmaller f' rfl hf'
      refine ⟨g, ?_, hg⟩
      intro x t hx
      apply hfg x t
      have hxb : x ≠ b := by
        intro heq
        subst x
        simp [hb] at hx
      simp [f', hxb, hx]

/-- Target capacities can all be filled by an extension exactly when they
bound the current loads and fit into the available number of slots. -/
theorem capacity_completion_iff [Fintype α] (f : β → Option α) (cap : α → ℕ) :
    (∃ g : β → Option α,
      (∀ b a, f b = some a → g b = some a) ∧
      (∀ a, optionFiber g a = cap a)) ↔
      (∀ a, optionFiber f a ≤ cap a) ∧ (∑ a, cap a ≤ Fintype.card β) := by
  constructor
  · rintro ⟨g, hext, hfull⟩
    constructor
    · intro a
      rw [← hfull a]
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hext b a hb
    · have hsum : (∑ a, cap a) = occupied g := by
        rw [← sum_optionFiber]
        exact Finset.sum_congr rfl (fun a _ => (hfull a).symm)
      rw [hsum]
      exact Finset.card_filter_le _ _
  · rintro ⟨hcap, hslots⟩
    exact exists_capacity_completion_core f cap hcap hslots

omit [Fintype β] [DecidableEq α] in
/-- An extension changes exactly the slots that were empty and become occupied. -/
theorem changed_iff_empty_filled (f g : β → Option α)
    (hext : ∀ b a, f b = some a → g b = some a) (b : β) :
    f b ≠ g b ↔ f b = none ∧ g b ≠ none := by
  cases hf : f b with
  | none => cases g b <;> simp
  | some a => simp [hext b a hf]

/-- For an extension, the extra occupied slots are precisely its changed slots. -/
theorem occupied_eq_add_changed (f g : β → Option α)
    (hext : ∀ b a, f b = some a → g b = some a) :
    occupied g = occupied f + (Finset.univ.filter fun b => f b ≠ g b).card := by
  simp only [occupied, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases hf : f b with
  | none => cases g b <;> simp
  | some a => simp [hext b a hf]

/-- Completion fills every target exactly, preserves each assigned slot,
and changes exactly the total capacity minus the initially occupied slots. -/
theorem exists_capacity_completion [Fintype α]
    (f : β → Option α) (cap : α → ℕ)
    (hcap : ∀ a, optionFiber f a ≤ cap a)
    (hslots : ∑ a, cap a ≤ Fintype.card β) :
    ∃ g : β → Option α,
      (∀ b a, f b = some a → g b = some a) ∧
      (∀ a, optionFiber g a = cap a) ∧
      (Finset.univ.filter fun b => f b ≠ g b).card =
        (∑ a, cap a) - occupied f := by
  obtain ⟨g, hext, hfull⟩ := exists_capacity_completion_core f cap hcap hslots
  refine ⟨g, hext, hfull, ?_⟩
  have hoc : occupied g = ∑ a, cap a := by
    rw [← sum_optionFiber]
    exact Finset.sum_congr rfl (fun a _ => hfull a)
  have hc := occupied_eq_add_changed f g hext
  omega

end Erdos1008Repair
