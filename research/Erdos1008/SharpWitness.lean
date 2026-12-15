/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import research.Erdos1008.Defect
import research.Erdos1008.ColumnGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A sharp labelled six-column witness

The incidence family from README.md has eleven edges and pair capacity one.
Every extremizer on the same four left and six right labels is at distance at
least seven. The lower bound uses a row-degree obstruction, not enumeration of
all target families. An explicit target realizes equality.
-/

open scoped BigOperators symmDiff

namespace Erdos1008Repair

variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]

/-- The number of original incidences deleted when changing a labelled family. -/
def edgeDeletionCount (C R : β → Finset α) : ℕ := ∑ b, (C b \ R b).card

/-- The degree of one left vertex, counted across labelled columns. -/
def vertexDegree (C : β → Finset α) (v : α) : ℕ :=
  (Finset.univ.filter fun b => v ∈ C b).card

omit [Fintype α] in
lemma vertexDegree_eq_sum (C : β → Finset α) (v : α) :
    vertexDegree C v = ∑ b, if v ∈ C b then 1 else 0 := by
  simp [vertexDegree, Finset.card_eq_sum_ones, Finset.sum_filter]

omit [Fintype α] in
/-- Exact conservation of edge count, deletions, and symmetric difference. -/
theorem edge_deletion_conservation (C R : β → Finset α) :
    edgeDistance C R + edgeCount C = edgeCount R + 2 * edgeDeletionCount C R := by
  have hlocal (b : β) :
      (C b ∆ R b).card + (C b).card = (R b).card + 2 * (C b \ R b).card := by
    have hd : Disjoint (C b \ R b) (R b \ C b) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hv).1
    have hc := Finset.card_sdiff_add_card_inter (C b) (R b)
    have hr := Finset.card_sdiff_add_card_inter (R b) (C b)
    rw [Finset.inter_comm (R b) (C b)] at hr
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
    omega
  have h :
      (∑ b, (C b ∆ R b).card + (C b).card) =
        ∑ b, (R b).card + 2 * (C b \ R b).card :=
    Finset.sum_congr rfl (fun b _ => hlocal b)
  simpa [edgeDistance, edgeCount, edgeDeletionCount, Finset.sum_add_distrib,
    ← Finset.mul_sum] using h

/-- Six columns with one triple, three incident pairs, and two repeated singletons. -/
def sharpWitness (b : Fin 6) : Finset (Fin 4) :=
  if b = 0 then {0, 1, 2} else
  if b = 1 then {0, 3} else
  if b = 2 then {1, 3} else
  if b = 3 then {2, 3} else {3}

/-- A nearest extremizer for the sharp witness. -/
def sharpExtremizer (b : Fin 6) : Finset (Fin 4) :=
  if b = 0 then {0, 1} else
  if b = 1 then {0, 3} else
  if b = 2 then {1, 3} else
  if b = 3 then {2, 3} else
  if b = 4 then {0, 2} else {1, 2}

theorem sharp_witness_feasible :
    ∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, pairLoad sharpWitness P ≤ 1 := by
  decide

theorem sharp_witness_edges : edgeCount sharpWitness = 11 := by decide

theorem sharp_witness_deficit : deficit sharpWitness 1 = 1 := by decide

lemma sharp_witness_zero_card : (sharpWitness 0).card = 3 := by decide

lemma sharp_witness_three_mem (b : Fin 6) (hb : b ≠ 0) :
    (3 : Fin 4) ∈ sharpWitness b := by
  fin_cases b <;> simp_all [sharpWitness]

private lemma sum_fin_six (f : Fin 6 → ℕ) :
    (∑ b, f b) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hu]
  norm_num [Nat.add_assoc]

/-- In a feasible family of pairs on four left vertices, one row has degree at most three. -/
theorem pair_family_three_degree_le (R : Fin 6 → Finset (Fin 4))
    (hpairs : ∀ b, (R b).card = 2)
    (hcap : ∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, pairLoad R P ≤ 1) :
    vertexDegree R 3 ≤ 3 := by
  let A : Finset (Fin 6) := Finset.univ.filter fun b => ({0, 3} : Finset (Fin 4)) ⊆ R b
  let B : Finset (Fin 6) := Finset.univ.filter fun b => ({1, 3} : Finset (Fin 4)) ⊆ R b
  let D : Finset (Fin 6) := Finset.univ.filter fun b => ({2, 3} : Finset (Fin 4)) ⊆ R b
  have hA : A.card ≤ 1 := hcap {0, 3} (by decide)
  have hB : B.card ≤ 1 := hcap {1, 3} (by decide)
  have hD : D.card ≤ 1 := hcap {2, 3} (by decide)
  have hcover : (Finset.univ.filter fun b => (3 : Fin 4) ∈ R b) ⊆ A ∪ (B ∪ D) := by
    intro b hb
    have h3 : (3 : Fin 4) ∈ R b := (Finset.mem_filter.mp hb).2
    have hother : (0 : Fin 4) ∈ R b ∨ (1 : Fin 4) ∈ R b ∨ (2 : Fin 4) ∈ R b := by
      by_contra h
      have h0 : (0 : Fin 4) ∉ R b := fun h0 => h (Or.inl h0)
      have h1 : (1 : Fin 4) ∉ R b := fun h1 => h (Or.inr (Or.inl h1))
      have h2 : (2 : Fin 4) ∉ R b := fun h2 => h (Or.inr (Or.inr h2))
      have hs : R b ⊆ {3} := by
        intro v hv
        fin_cases v <;> simp_all
      have hc := Finset.card_le_card hs
      rw [hpairs b] at hc
      norm_num at hc
    rcases hother with h0 | h1 | h2
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simp [h0, h3]⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simp [h1, h3]⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simp [h2, h3]⟩
  have hcard := Finset.card_le_card hcover
  have hab := Finset.card_union_le A (B ∪ D)
  have hbd := Finset.card_union_le B D
  unfold vertexDegree
  omega

/-- The triple forces one deletion, and the overloaded fourth row forces two more. -/
theorem sharp_witness_deletions (R : Fin 6 → Finset (Fin 4))
    (hzero : (R 0).card ≤ 2) (hrow : vertexDegree R 3 ≤ 3) :
    3 ≤ edgeDeletionCount sharpWitness R := by
  have h0 : 1 ≤ (sharpWitness 0 \ R 0).card := by
    have h := Finset.card_le_card_sdiff_add_card (s := sharpWitness 0) (t := R 0)
    rw [sharp_witness_zero_card] at h
    omega
  have hrest (b : Fin 6) (hb : b ≠ 0) :
      1 ≤ (sharpWitness b \ R b).card + if (3 : Fin 4) ∈ R b then 1 else 0 := by
    by_cases h : (3 : Fin 4) ∈ R b
    · simp [h]
    · have hm : (3 : Fin 4) ∈ sharpWitness b \ R b :=
        Finset.mem_sdiff.mpr ⟨sharp_witness_three_mem b hb, h⟩
      have hc : 0 < (sharpWitness b \ R b).card := Finset.card_pos.mpr ⟨3, hm⟩
      simp only [h, if_false, Nat.add_zero]
      omega
  have h1 := hrest 1 (by decide)
  have h2 := hrest 2 (by decide)
  have h3 := hrest 3 (by decide)
  have h4 := hrest 4 (by decide)
  have h5 := hrest 5 (by decide)
  rw [vertexDegree_eq_sum, sum_fin_six] at hrow
  unfold edgeDeletionCount
  rw [sum_fin_six]
  omega

/-- Every feasible twelve-edge target is at least seven edits from the witness. -/
theorem sharp_witness_lower_bound (R : Fin 6 → Finset (Fin 4))
    (hcap : ∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, pairLoad R P ≤ 1)
    (hext : edgeCount R = 12) :
    7 ≤ edgeDistance sharpWitness R := by
  have hext' : edgeCount R = Fintype.card (Fin 6) + pairCapacity (Fin 4) 1 := by
    simpa [pairCapacity] using hext
  have hpairs : ∀ b, (R b).card = 2 :=
    extremizer_card_eq_two R 1 hcap hext' (by decide)
  have hrow := pair_family_three_degree_le R hpairs hcap
  have hdelete := sharp_witness_deletions R (by rw [hpairs 0]) hrow
  have hconserve := edge_deletion_conservation sharpWitness R
  rw [sharp_witness_edges, hext] at hconserve
  omega

/-- The lower bound is attained by the six pair columns. -/
theorem sharp_witness_attained :
    (∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      pairLoad sharpExtremizer P ≤ 1) ∧
    edgeCount sharpExtremizer = 12 ∧ edgeDistance sharpWitness sharpExtremizer = 7 := by
  decide

/-- The minimum labelled edit distance of this deficit-one witness is exactly seven. -/
theorem sharp_witness_exact :
    (∃ R : Fin 6 → Finset (Fin 4),
      (∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, pairLoad R P ≤ 1) ∧
      edgeCount R = 12 ∧ edgeDistance sharpWitness R = 7) ∧
    (∀ R : Fin 6 → Finset (Fin 4),
      (∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, pairLoad R P ≤ 1) →
      edgeCount R = 12 → 7 ≤ edgeDistance sharpWitness R) :=
  ⟨⟨sharpExtremizer, sharp_witness_attained⟩, sharp_witness_lower_bound⟩

/-- Six edits cannot repair every deficit-one family to an extremizer. -/
theorem sharp_witness_no_six :
    ¬ ∃ R : Fin 6 → Finset (Fin 4),
      (∀ P ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, pairLoad R P ≤ 1) ∧
      edgeCount R = 12 ∧ edgeDistance sharpWitness R ≤ 6 := by
  rintro ⟨R, hcap, hext, hdist⟩
  have h := sharp_witness_lower_bound R hcap hext
  omega


end Erdos1008Repair
