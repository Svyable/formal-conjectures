/- 
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Data.Finset.Card

/-!
# Finite incidence families with bounded pair-codegree

Research variant of Erdős problem 644. Edges are labels in a finite set;
vertices need not form a finite or nonempty type. Transversals have at most
two vertices, so the empty family has the empty witness. Repeated edge
contents are allowed. Source: https://www.erdosproblems.com/644 and the
adjacent written specification 644-codegree-conference.md.
-/

namespace Erdos644.Codegree

variable {E V : Type*}

/-- A set of vertices meets every edge in the indexed family. -/
def Covers (R : E → V → Prop) (H : Finset E) (T : Finset V) : Prop :=
  ∀ e ∈ H, ∃ v ∈ T, R e v

/-- A transversal with at most two vertices, including the empty case. -/
def TwoPierceable (R : E → V → Prop) (H : Finset E) : Prop :=
  ∃ T : Finset V, T.card ≤ 2 ∧ Covers R H T

/-- Two specified vertices cover all edges; they may coincide. -/
def CoversPair (R : E → V → Prop) (H : Finset E) (u v : V) : Prop :=
  ∀ e ∈ H, R e u ∨ R e v

/-- Every subfamily up to the cutoff has a transversal of size at most two. -/
def LocallyTwoPierceable (R : E → V → Prop) (H : Finset E) (r : ℕ) : Prop :=
  ∀ F ⊆ H, F.card ≤ r → TwoPierceable R F

/-- At most d edge labels contain any two distinct vertices. -/
def PairCodegreeLE (R : E → V → Prop) [DecidableRel R] (H : Finset E) (d : ℕ) : Prop :=
  ∀ u v, u ≠ v → (H.filter fun e => R e u ∧ R e v).card ≤ d

/-- The labels of the edges incident with one vertex. -/
def star (R : E → V → Prop) [DecidableRel R] (H : Finset E) (v : V) : Finset E :=
  H.filter fun e => R e v

theorem twoPierceable_empty (R : E → V → Prop) : TwoPierceable R ∅ := by
  exact ⟨∅, by simp, by simp [Covers]⟩

theorem TwoPierceable.mono {R : E → V → Prop} {F H : Finset E}
    (h : TwoPierceable R H) (hFH : F ⊆ H) : TwoPierceable R F := by
  obtain ⟨T, hT, hcover⟩ := h
  exact ⟨T, hT, fun e he => hcover e (hFH he)⟩

theorem coversPair_twoPierceable [DecidableEq V] {R : E → V → Prop}
    {H : Finset E} {u v : V} (h : CoversPair R H u v) : TwoPierceable R H := by
  refine ⟨{u, v}, Finset.card_le_two, ?_⟩
  intro e he
  rcases h e he with hu | hv
  · exact ⟨u, by simp, hu⟩
  · exact ⟨v, by simp, hv⟩

theorem twoPierceable_iff_pair [DecidableEq V] [Nonempty V]
    (R : E → V → Prop) (H : Finset E) :
    TwoPierceable R H ↔ ∃ u v, CoversPair R H u v := by
  constructor
  · rintro ⟨T, hT, hcover⟩
    by_cases ht : T.card ≤ 1
    · obtain ⟨u, hu⟩ := Finset.card_le_one_iff_subset_singleton.mp ht
      refine ⟨u, u, ?_⟩
      intro e he
      obtain ⟨v, hv, hRv⟩ := hcover e he
      have hvu : v = u := Finset.mem_singleton.mp (hu hv)
      subst v
      exact Or.inl hRv
    · have ht2 : T.card = 2 := by omega
      obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp ht2
      refine ⟨u, v, ?_⟩
      intro e he
      obtain ⟨w, hw, hRw⟩ := hcover e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Or.inl hRw
      · exact Or.inr hRw
  · rintro ⟨u, v, h⟩
    exact coversPair_twoPierceable h

end Erdos644.Codegree
