import research.free783.ThresholdRemoval
import research.free783.OverlapMoments

/-!
# Connecting threshold repair to actual divisor overlap

The graph and arithmetic modules are joined under their actual definitions.
Coprimality is introduced only when the arithmetic moment estimate is used.
-/

open scoped BigOperators

namespace Erdos783

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma orderedEnergy_eq_two_overlapEnergy (N : ℕ) (A : Finset ℕ) :
    ThresholdRemoval.orderedEnergy N A (fun a => 1 / (a : R)) =
      2 * overlapEnergy N A := by
  have hp (a b : ℕ) :
      ThresholdRemoval.edgeWeight N (fun a => 1 / (a : R)) a b =
        (if a < b ∧ a * b ≤ N then 1 / ((a : R) * b) else 0) +
        (if b < a ∧ b * a ≤ N then 1 / ((b : R) * a) else 0) := by
    by_cases hprod : a * b ≤ N
    · rcases lt_trichotomy a b with hab | rfl | hba
      · simp [ThresholdRemoval.edgeWeight, hprod, hab, ne_of_lt hab,
          not_lt_of_ge hab.le, one_div, mul_inv_rev, mul_comm]
      · simp [ThresholdRemoval.edgeWeight]
      · simp [ThresholdRemoval.edgeWeight, hprod, hba, Ne.symm (ne_of_lt hba),
          not_lt_of_ge hba.le, one_div, mul_inv_rev, mul_comm]
    · simp [ThresholdRemoval.edgeWeight, hprod, Nat.mul_comm]
  unfold ThresholdRemoval.orderedEnergy overlapEnergy
  simp_rw [hp, Finset.sum_add_distrib, Finset.sum_filter]
  have hs : (∑ a ∈ A, ∑ b ∈ A,
      if b < a ∧ b * a ≤ N then (1 : R) / ((b : R) * a) else 0) =
      ∑ a ∈ A, ∑ b ∈ A,
        if a < b ∧ a * b ≤ N then (1 : R) / ((a : R) * b) else 0 := by
    rw [Finset.sum_comm]
  rw [hs]
  ring

/-- Sharp finite repair in the unordered reciprocal-energy convention. -/
theorem exists_harmonic_repair_sq_le_two_energy (N : ℕ) (A : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → N < a * b) ∧
      (∑ a ∈ A \ B, (1 : R) / a) ^ 2 ≤ 2 * overlapEnergy N A := by
  simpa only [orderedEnergy_eq_two_overlapEnergy] using
    ThresholdRemoval.exists_harmonic_repair (R := R) N A

/-- A quantitative unconditional repair theorem for actual pairwise-coprime divisibility. -/
theorem exists_harmonic_repair_sq_le_defect
    (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → N < a * b) ∧
      (∑ a ∈ A \ B, (1 : R) / a) ^ 2 ≤
        2 * (2 + reciprocalMass A) * overlapDefect N A := by
  obtain ⟨B, hBA, hsep, hcost⟩ := exists_harmonic_repair_sq_le_two_energy (R := R) N A
  refine ⟨B, hBA, hsep, hcost.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (overlapDefect_energy_bounds (R := R) N A hN hcop).2
    (show (0 : R) ≤ 2 by norm_num)
  simpa only [mul_assoc] using h

/-- The concrete rational certificate for the finite integer data. -/
theorem rational_defect_repair
    (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → N < a * b) ∧
      (∑ a ∈ A \ B, (1 : ℚ) / a) ^ 2 ≤
        2 * (2 + reciprocalMass (R := ℚ) A) * overlapDefect (R := ℚ) N A := by
  exact exists_harmonic_repair_sq_le_defect (R := ℚ) N A hN hcop

end Erdos783

#print axioms Erdos783.orderedEnergy_eq_two_overlapEnergy
#print axioms Erdos783.exists_harmonic_repair_sq_le_two_energy
#print axioms Erdos783.exists_harmonic_repair_sq_le_defect
#print axioms Erdos783.rational_defect_repair
