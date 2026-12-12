/- 
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Codegree.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# A sharp nine-edge obstruction at pair-codegree two

The nine edge labels form a three-by-three grid. There are two vertices
at each label. One meets the other labels in its row or column; the other
meets the four remaining labels. The centered pair covers exactly the
other eight edges. Kernel reduction verifies degree and codegree. The
transversal obstruction then follows by finite-set cardinality.
-/

namespace Erdos644.Codegree.Nine

abbrev Edge := Fin 9
abbrev Vertex := Edge × Bool

/-- Labels share a row or column. -/
def aligned (e i : Edge) : Prop := e.val / 3 = i.val / 3 ∨ e.val % 3 = i.val % 3

instance : DecidableRel aligned := fun e i => inferInstanceAs
  (Decidable (e.val / 3 = i.val / 3 ∨ e.val % 3 = i.val % 3))

/-- The two vertices at i partition all edge labels other than i. -/
def incident (e : Edge) (v : Vertex) : Prop :=
  e ≠ v.1 ∧ if v.2 then aligned e v.1 else ¬ aligned e v.1

instance : DecidableRel incident := fun e v => inferInstanceAs
  (Decidable (e ≠ v.1 ∧ if v.2 then aligned e v.1 else ¬ aligned e v.1))

def edges : Finset Edge := Finset.univ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Every one of the eighteen vertices has degree four. -/
theorem degree_four : ∀ v : Vertex, (star incident edges v).card = 4 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Any two distinct vertices lie together on at most two edges. -/
theorem pairCodegree_two : PairCodegreeLE incident edges 2 := by
  unfold PairCodegreeLE
  decide

/-- This incidence family attains codegree two. -/
theorem codegree_two_attained :
    (edges.filter fun e => incident e (0, true) ∧ incident e (4, true)).card = 2 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Every edge has eight vertices, in particular is nonempty. -/
theorem edge_size_eight :
    ∀ e : Edge, ((Finset.univ : Finset Vertex).filter (incident e)).card = 8 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Distinct labels give distinct edge contents. -/
theorem edge_separation :
    ∀ e f : Edge, e ≠ f → ∃ v : Vertex, incident e v ∧ ¬ incident f v := by
  decide

/-- The centered pair covers any subfamily omitting its center. -/
theorem pair_at_missing (F : Finset Edge) (i : Edge) (hi : i ∉ F) :
    CoversPair incident F (i, true) (i, false) := by
  intro e he
  have hne : e ≠ i := by
    intro h
    subst e
    exact hi he
  by_cases h : aligned e i
  · exact Or.inl ⟨hne, h⟩
  · exact Or.inr ⟨hne, h⟩

/-- Every subfamily of at most eight edges has a transversal of size at most two. -/
theorem locally_eight : LocallyTwoPierceable incident edges 8 := by
  intro F _ hF
  have hmiss : ∃ i : Edge, i ∉ F := by
    by_contra h
    have hsub : (Finset.univ : Finset Edge) ⊆ F := by
      intro i _
      by_contra hi
      exact h ⟨i, hi⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i, hi⟩ := hmiss
  exact coversPair_twoPierceable (pair_at_missing F i hi)

/-- Two degree-four vertices cannot cover nine edges. -/
theorem not_twoPierceable : ¬ TwoPierceable incident edges := by
  intro h
  obtain ⟨u, v, huv⟩ := (twoPierceable_iff_pair incident edges).mp h
  have hsub : edges ⊆ star incident edges u ∪ star incident edges v := by
    intro e he
    rcases huv e he with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hv⟩)
  have hc := (Finset.card_le_card hsub).trans
    (Finset.card_union_le (star incident edges u) (star incident edges v))
  rw [degree_four u, degree_four v] at hc
  simp [edges] at hc

/-- An explicit codegree-two family separates local eight from global two. -/
theorem sharp_obstruction :
    PairCodegreeLE incident edges 2 ∧
      LocallyTwoPierceable incident edges 8 ∧ ¬ TwoPierceable incident edges :=
  ⟨pairCodegree_two, locally_eight, not_twoPierceable⟩

end Erdos644.Codegree.Nine
