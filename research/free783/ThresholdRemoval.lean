import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted repair for finite product-threshold families

An unconditional finite mechanism motivated by Erdos problem 783.
The edge energy below counts each unordered edge twice.
The sharp coefficient relative to unordered edge energy is therefore 2.
The finite argument works over any linearly ordered field; completeness is unused.
This module makes no assertion about an asymptotic extremal value.
-/

open scoped BigOperators

namespace Erdos783.ThresholdRemoval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

noncomputable def mass (A : Finset ℕ) (w : ℕ → R) : R := ∑ a ∈ A, w a

noncomputable def edgeWeight (N : ℕ) (w : ℕ → R) (a b : ℕ) : R :=
  if a ≠ b ∧ a * b ≤ N then w a * w b else 0

noncomputable def orderedEnergy (N : ℕ) (A : Finset ℕ) (w : ℕ → R) : R :=
  ∑ a ∈ A, ∑ b ∈ A, edgeWeight N w a b

def IsCover (N : ℕ) (A C : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a * b ≤ N → a ∈ C ∨ b ∈ C

lemma mass_nonneg (A : Finset ℕ) (w : ℕ → R)
    (hw : ∀ a ∈ A, 0 ≤ w a) : 0 ≤ mass A w :=
  Finset.sum_nonneg hw

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma edgeWeight_self (N : ℕ) (w : ℕ → R) (a : ℕ) :
    edgeWeight N w a a = 0 := by simp [edgeWeight]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma edgeWeight_symm (N : ℕ) (w : ℕ → R) (a b : ℕ) :
    edgeWeight N w a b = edgeWeight N w b a := by
  simp only [edgeWeight, ne_comm, mul_comm]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma orderedEnergy_insert (N : ℕ) (w : ℕ → R)
    (A : Finset ℕ) (a : ℕ) (ha : a ∉ A) :
    orderedEnergy N (insert a A) w =
      orderedEnergy N A w + 2 * ∑ b ∈ A, edgeWeight N w a b := by
  unfold orderedEnergy
  simp only [Finset.sum_insert ha, Finset.sum_add_distrib, edgeWeight_self, zero_add]
  have hs : (∑ b ∈ A, edgeWeight N w b a) =
      ∑ b ∈ A, edgeWeight N w a b := by
    apply Finset.sum_congr rfl
    intro b _
    exact edgeWeight_symm N w b a
  rw [hs]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma orderedEnergy_insert_universal (N : ℕ) (w : ℕ → R)
    (A : Finset ℕ) (a : ℕ) (ha : a ∉ A)
    (hall : ∀ b ∈ A, a * b ≤ N) :
    orderedEnergy N (insert a A) w =
      orderedEnergy N A w + 2 * w a * mass A w := by
  rw [orderedEnergy_insert N w A a ha]
  have hs : (∑ b ∈ A, edgeWeight N w a b) = w a * mass A w := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hab : a ≠ b := by
      intro h
      exact ha (h ▸ hb)
    simp [edgeWeight, hab, hall b hb]
  rw [hs]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma orderedEnergy_insert_isolated (N : ℕ) (w : ℕ → R)
    (A : Finset ℕ) (a : ℕ) (ha : a ∉ A)
    (hall : ∀ b ∈ A, N < a * b) :
    orderedEnergy N (insert a A) w = orderedEnergy N A w := by
  rw [orderedEnergy_insert N w A a ha]
  have hs : (∑ b ∈ A, edgeWeight N w a b) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    simp [edgeWeight, Nat.not_le.mpr (hall b hb)]
  rw [hs]
  ring

/-- The scalar step choosing between deleting the universal vertex and its neighbors. -/
lemma quadratic_choice (w W t e : R) (hw : 0 ≤ w) (hW : 0 ≤ W)
    (ht : t ^ 2 ≤ e) :
    W ^ 2 ≤ e + 2 * w * W ∨ (w + t) ^ 2 ≤ e + 2 * w * W := by
  by_cases h : W ≤ w + t
  · left
    have hp : 0 ≤ W * (w + t - W) :=
      mul_nonneg hW (sub_nonneg.mpr h)
    nlinarith [sq_nonneg (W - t)]
  · right
    have hp : 0 ≤ w * (W - (w + t)) :=
      mul_nonneg hw (sub_nonneg.mpr (le_of_not_ge h))
    nlinarith [sq_nonneg w]

lemma erase_isCover (N : ℕ) (A : Finset ℕ) (a : ℕ) :
    IsCover N A (A.erase a) := by
  intro x hx y hy hxy _
  by_cases hxa : x = a
  · right
    apply Finset.mem_erase.mpr
    refine ⟨?_, hy⟩
    intro hya
    exact hxy (hxa.trans hya.symm)
  · exact Or.inl (Finset.mem_erase.mpr ⟨hxa, hx⟩)

lemma cover_insert (N : ℕ) (A C : Finset ℕ) (a : ℕ)
    (hc : IsCover N A C) : IsCover N (insert a A) (insert a C) := by
  intro x hx y hy hxy hprod
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl (Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Or.inr (Finset.mem_insert_self _ _)
  exact (hc x hx y hy hxy hprod).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)

lemma cover_insert_isolated (N : ℕ) (A C : Finset ℕ) (a : ℕ)
    (hc : IsCover N A C) (hiso : ∀ b ∈ A, N < a * b) :
    IsCover N (insert a A) C := by
  intro x hx y hy hxy hprod
  rcases Finset.mem_insert.mp hx with hxa | hxA
  · rcases Finset.mem_insert.mp hy with hya | hyA
    · exact (hxy (hxa.trans hya.symm)).elim
    · exact (Nat.not_le.mpr (hiso y hyA) (by simpa only [hxa] using hprod)).elim
  · rcases Finset.mem_insert.mp hy with hya | hyA
    · exact (Nat.not_le.mpr (hiso x hxA)
        (by simpa only [hya, Nat.mul_comm] using hprod)).elim
    · exact hc x hxA y hyA hxy hprod

/-- Every finite natural product-threshold family has a cover of squared cost at most
the ordered edge energy, for arbitrary nonnegative vertex weights. -/
theorem exists_cover_sq_le_orderedEnergy (N : ℕ) (A : Finset ℕ) (w : ℕ → R)
    (hw : ∀ a ∈ A, 0 ≤ w a) :
    ∃ C : Finset ℕ, C ⊆ A ∧ IsCover N A C ∧
      (mass C w) ^ 2 ≤ orderedEnergy N A w := by
  classical
  revert hw
  refine Finset.strongInductionOn A ?_
  intro s ih hw
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := s.min'_mem hs
    have hb : b ∈ s := s.max'_mem hs
    by_cases hab : a * b ≤ N
    · have hua : ∀ x ∈ s.erase a, a * x ≤ N := by
        intro x hx
        exact (Nat.mul_le_mul_left a (s.le_max' x (Finset.mem_of_mem_erase hx))).trans hab
      have hwa : ∀ x ∈ s.erase a, 0 ≤ w x :=
        fun x hx => hw x (Finset.mem_of_mem_erase hx)
      obtain ⟨C, hCs, hcover, hbound⟩ := ih (s.erase a) (Finset.erase_ssubset ha) hwa
      have henergy : orderedEnergy N s w =
          orderedEnergy N (s.erase a) w + 2 * w a * mass (s.erase a) w := by
        simpa only [Finset.insert_erase ha] using
          orderedEnergy_insert_universal N w (s.erase a) a
            (by simp) hua
      rcases quadratic_choice (w a) (mass (s.erase a) w) (mass C w)
          (orderedEnergy N (s.erase a) w) (hw a ha)
          (mass_nonneg _ _ hwa) hbound with hdelete | hkeep
      · refine ⟨s.erase a, Finset.erase_subset _ _, erase_isCover N s a, ?_⟩
        simpa only [henergy] using hdelete
      · have haC : a ∉ C := by
          intro hac
          exact (Finset.mem_erase.mp (hCs hac)).1 rfl
        refine ⟨insert a C, ?_, ?_, ?_⟩
        · exact Finset.insert_subset ha (hCs.trans (Finset.erase_subset _ _))
        · simpa only [Finset.insert_erase ha] using cover_insert N (s.erase a) C a hcover
        · simpa only [mass, Finset.sum_insert haC, henergy] using hkeep
    · have hib : ∀ x ∈ s.erase b, N < b * x := by
        intro x hx
        have hax : a ≤ x := s.min'_le x (Finset.mem_of_mem_erase hx)
        have h := (Nat.lt_of_not_ge hab).trans_le (Nat.mul_le_mul_right b hax)
        simpa only [Nat.mul_comm] using h
      have hwb : ∀ x ∈ s.erase b, 0 ≤ w x :=
        fun x hx => hw x (Finset.mem_of_mem_erase hx)
      obtain ⟨C, hCs, hcover, hbound⟩ := ih (s.erase b) (Finset.erase_ssubset hb) hwb
      have henergy : orderedEnergy N s w = orderedEnergy N (s.erase b) w := by
        simpa only [Finset.insert_erase hb] using
          orderedEnergy_insert_isolated N w (s.erase b) b (by simp) hib
      refine ⟨C, hCs.trans (Finset.erase_subset _ _), ?_, ?_⟩
      · simpa only [Finset.insert_erase hb] using
          cover_insert_isolated N (s.erase b) C b hcover hib
      · simpa only [henergy] using hbound
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨∅, Finset.Subset.refl _, by simp [IsCover], by simp [mass, orderedEnergy]⟩

/-- A surviving subset has no pair with product at most the threshold. -/
theorem exists_repair_sq_le_orderedEnergy (N : ℕ) (A : Finset ℕ) (w : ℕ → R)
    (hw : ∀ a ∈ A, 0 ≤ w a) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → N < a * b) ∧
      (mass (A \ B) w) ^ 2 ≤ orderedEnergy N A w := by
  classical
  obtain ⟨C, hCA, hcover, hcost⟩ := exists_cover_sq_le_orderedEnergy N A w hw
  refine ⟨A \ C, Finset.sdiff_subset, ?_, ?_⟩
  · intro a ha b hb hab
    apply Nat.lt_of_not_ge
    intro hp
    rcases hcover a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab hp with h | h
    · exact (Finset.mem_sdiff.mp ha).2 h
    · exact (Finset.mem_sdiff.mp hb).2 h
  · have he : A \ (A \ C) = C := by
      ext x
      constructor
      · intro hx
        have hxA := (Finset.mem_sdiff.mp hx).1
        by_contra hxc
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨hxA, hxc⟩)
      · intro hxc
        apply Finset.mem_sdiff.mpr
        exact ⟨hCA hxc, fun hx => (Finset.mem_sdiff.mp hx).2 hxc⟩
    simpa only [he] using hcost

/-- The reciprocal-weight specialization uses no coprimality assumption. -/
theorem exists_harmonic_repair (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (N : ℕ) (A : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → N < a * b) ∧
      (∑ a ∈ A \ B, (1 : R) / a) ^ 2 ≤
        orderedEnergy N A (fun a => 1 / (a : R)) := by
  exact exists_repair_sq_le_orderedEnergy N A (fun a => 1 / (a : R))
    (fun a _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))

end Erdos783.ThresholdRemoval

#print axioms Erdos783.ThresholdRemoval.quadratic_choice
#print axioms Erdos783.ThresholdRemoval.exists_cover_sq_le_orderedEnergy
#print axioms Erdos783.ThresholdRemoval.exists_repair_sq_le_orderedEnergy
#print axioms Erdos783.ThresholdRemoval.exists_harmonic_repair

