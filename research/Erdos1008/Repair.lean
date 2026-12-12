/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import research.Erdos1008.Defect
import research.Erdos1008.CapacityCompletion
import research.Erdos1008.CompletionGeometry

/-!
# Seven-edit stability for oriented bipartite pair capacity

Every feasible labeled family of sufficiently many columns can be repaired
to an extremizer. The number of changed incidences is at most seven times
the deficit. The sharper componentwise bound charges the three defects
separately. See README.md for the mathematical statement and provenance.
-/

open scoped BigOperators symmDiff

namespace Erdos1008Repair

variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]

lemma code_fiber_eq_pairLoad (T : β → Finset α)
    (hT : ∀ b, (T b).card ≤ 2) (P : ColumnPair α) :
    optionFiber (fun b => pairCode (T b)) P = pairLoad T P.val := by
  unfold optionFiber pairLoad
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (pair_subset_iff_code (T b) (hT b) P).symm

lemma occupied_code_eq_pairIncidence (T : β → Finset α)
    (hT : ∀ b, (T b).card ≤ 2) :
    occupied (fun b => pairCode (T b)) = pairIncidence T := by
  classical
  unfold occupied pairIncidence
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  have hb := hT b
  have hc : (T b).card = 0 ∨ (T b).card = 1 ∨ (T b).card = 2 := by omega
  rcases hc with hc | hc | hc <;> simp [pairCode, hc]

omit [DecidableEq α] [Fintype α] in
lemma trimmed_pair_identity (C : β → Finset α) :
    pairIncidence (fun b => trimColumn (C b)) + curvature C + trimCost C =
      pairIncidence C := by
  unfold pairIncidence curvature trimCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [trimColumn_card]
  have hd := degree_defect_identity (C b).card
  by_cases h : 2 ≤ (C b).card
  · rw [min_eq_right h]
    have hz : (C b).card ≠ 0 := by omega
    simp only [hz, if_false, Nat.add_zero] at hd
    simp only [Nat.choose_self]
    omega
  · have hc : (C b).card = 0 ∨ (C b).card = 1 := by omega
    rcases hc with hc | hc <;> simp [hc]

omit [Fintype α] in
lemma trimmed_emptyCount (C : β → Finset α) :
    emptyCount (fun b => trimColumn (C b)) = emptyCount C := by
  classical
  unfold emptyCount
  simp only [trimColumn_eq_empty_iff]

lemma realizeCompletion_edgeCount (T : β → Finset α) (v : α)
    (g : β → Option (ColumnPair α)) (hT : ∀ b, (T b).card ≤ 2)
    (hkeep : ∀ b P, pairCode (T b) = some P → g b = some P) :
    edgeCount (realizeCompletion T v g) = Fintype.card β + occupied g := by
  classical
  have hoc : occupied g = ∑ b, if g b ≠ none then 1 else 0 := by
    unfold occupied
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hoc]
  unfold edgeCount
  have hc : ∀ b, (realizeCompletion T v g b).card =
      1 + if g b ≠ none then 1 else 0 := by
    intro b
    rw [realizeCompletion_card T v g hT hkeep]
    cases g b <;> simp
  simp_rw [hc]
  rw [Finset.sum_add_distrib]
  simp

lemma realizeCompletion_edgeDistance (T : β → Finset α) (v : α)
    (g : β → Option (ColumnPair α)) (hT : ∀ b, (T b).card ≤ 2)
    (hkeep : ∀ b P, pairCode (T b) = some P → g b = some P) :
    edgeDistance T (realizeCompletion T v g) ≤
      3 * (Finset.univ.filter fun b => pairCode (T b) ≠ g b).card + emptyCount T := by
  classical
  have hchanges :
      (Finset.univ.filter fun b => pairCode (T b) ≠ g b).card =
        ∑ b, if pairCode (T b) ≠ g b then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hzero : emptyCount T = ∑ b, if T b = ∅ then 1 else 0 := by
    unfold emptyCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hchanges, hzero]
  unfold edgeDistance
  calc
    (∑ b, (T b ∆ realizeCompletion T v g b).card) ≤
        ∑ b, (3 * (if pairCode (T b) ≠ g b then 1 else 0) +
          (if T b = ∅ then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro b _
      simpa only [ne_comm] using realizeCompletion_distance T v g hT hkeep b
    _ = _ := by
      have hthree (n : ℕ) : 3 * n = n + n + n := by omega
      simp_rw [hthree, Finset.sum_add_distrib]

/-- An oriented pair-capacity family in the unbalanced range has an
extremal repair with the componentwise edit bound Z + 3 U + 7 T. -/
theorem exists_componentwise_repair (C : β → Finset α) (v : α) (lam : ℕ)
    (hcap : ∀ P ∈ (Finset.univ : Finset α).powersetCard 2, pairLoad C P ≤ lam)
    (hslots : pairCapacity α lam ≤ Fintype.card β) :
    ∃ R : β → Finset α,
      (∀ P ∈ (Finset.univ : Finset α).powersetCard 2, pairLoad R P = lam) ∧
      (∀ b, (R b).card = 1 ∨ (R b).card = 2) ∧
      edgeCount R = Fintype.card β + pairCapacity α lam ∧
      edgeDistance C R ≤ emptyCount C + 3 * capacityDefect C lam + 7 * curvature C := by
  classical
  let T : β → Finset α := fun b => trimColumn (C b)
  let f : β → Option (ColumnPair α) := fun b => pairCode (T b)
  have hT : ∀ b, (T b).card ≤ 2 := fun b => trimColumn_card_le (C b)
  have hf : ∀ P, optionFiber f P ≤ lam := by
    intro P
    change optionFiber (fun b => pairCode (T b)) P ≤ lam
    rw [code_fiber_eq_pairLoad T hT P]
    apply le_trans _ (hcap P.val P.property)
    unfold pairLoad
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.trans (trimColumn_subset (C b))
  have hsum : (∑ _P : ColumnPair α, lam) = pairCapacity α lam := by
    simp [pairCapacity, Nat.mul_comm]
  have hroom : (∑ _P : ColumnPair α, lam) ≤ Fintype.card β := by
    rw [hsum]
    exact hslots
  obtain ⟨g, hkeep, hfull, hchanged⟩ :=
    exists_capacity_completion f (fun _ => lam) hf hroom
  let R := realizeCompletion T v g
  have hkeep' : ∀ b P, pairCode (T b) = some P → g b = some P := hkeep
  have hRcard : ∀ b, (R b).card = 1 ∨ (R b).card = 2 := by
    intro b
    have hc := realizeCompletion_card T v g hT hkeep' b
    dsimp [R]
    rw [hc]
    split <;> simp
  have hRcap : ∀ P ∈ (Finset.univ : Finset α).powersetCard 2, pairLoad R P = lam := by
    intro P hP
    let p : ColumnPair α := ⟨P, hP⟩
    have hc : ∀ b, (R b).card ≤ 2 := fun b => by rcases hRcard b with h | h <;> omega
    have hcode : (fun b => pairCode (R b)) = g := by
      funext b
      exact realizeCompletion_code T v g hT hkeep' b
    have hh := code_fiber_eq_pairLoad R hc p
    rw [hcode] at hh
    exact hh.symm.trans (hfull p)
  have hRedges : edgeCount R = Fintype.card β + pairCapacity α lam := by
    rw [realizeCompletion_edgeCount T v g hT hkeep', ← sum_optionFiber]
    simp_rw [hfull]
    rw [hsum]
  refine ⟨R, hRcap, hRcard, hRedges, ?_⟩
  have hcapTotal := pair_incidence_le_capacity C lam hcap
  have htrim := trimmed_pair_identity C
  have hocc : occupied f = pairIncidence T := occupied_code_eq_pairIncidence T hT
  have hmissing : (∑ _P : ColumnPair α, lam) - occupied f =
      capacityDefect C lam + curvature C + trimCost C := by
    rw [hsum, hocc]
    unfold capacityDefect
    dsimp [T]
    omega
  have hTR := realizeCompletion_edgeDistance T v g hT hkeep'
  change edgeDistance T R ≤
    3 * (Finset.univ.filter fun b => f b ≠ g b).card + emptyCount T at hTR
  rw [hchanged, hmissing] at hTR
  have hCT : edgeDistance C T = trimCost C := by
    unfold edgeDistance trimCost
    exact Finset.sum_congr rfl fun b _ => trimColumn_distance (C b)
  have hZ : emptyCount T = emptyCount C := trimmed_emptyCount C
  have hD := trim_deletions_le_curvature C
  have hdist := edgeDistance_triangle C T R
  omega

/-- Seven edits per missing edge suffice, with no unproved mathematical inputs. -/
theorem exists_seven_edit_repair (C : β → Finset α) (v : α) (lam : ℕ)
    (hcap : ∀ P ∈ (Finset.univ : Finset α).powersetCard 2, pairLoad C P ≤ lam)
    (hslots : pairCapacity α lam ≤ Fintype.card β) :
    ∃ R : β → Finset α,
      (∀ P ∈ (Finset.univ : Finset α).powersetCard 2, pairLoad R P = lam) ∧
      (∀ b, (R b).card = 1 ∨ (R b).card = 2) ∧
      edgeCount R = Fintype.card β + pairCapacity α lam ∧
      edgeDistance C R ≤ 7 * deficit C lam := by
  obtain ⟨R, hcapR, hcardR, he, hd⟩ := exists_componentwise_repair C v lam hcap hslots
  refine ⟨R, hcapR, hcardR, he, ?_⟩
  have hdef := defect_decomposition C lam hcap
  omega

end Erdos1008Repair
