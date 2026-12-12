import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite overlap moments for pairwise coprime divisibility families

All definitions use actual divisibility on 1, ..., N.
No analytic estimate or unproved moment input is assumed.
Source problem: https://www.erdosproblems.com/783 .
-/

open scoped BigOperators

namespace Erdos783

noncomputable def reciprocalMass (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, 1 / (a : ℝ)

noncomputable def overlapEnergy (N : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A with a < b ∧ a * b ≤ N, 1 / ((a : ℝ) * b)

def multiplicity (A : Finset ℕ) (n : ℕ) : ℕ :=
  (A.filter fun a => a ∣ n).card

noncomputable def overlapDefect (N : ℕ) (A : Finset ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc 0 N, ((multiplicity A n - 1 : ℕ) : ℝ)) / N

def pairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

noncomputable def pairIntersections (N : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ p ∈ pairs A, ((N / (p.1 * p.2) : ℕ) : ℝ)

lemma count_multiples (N m : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, if m ∣ n then (1 : ℝ) else 0) =
      ((N / m : ℕ) : ℝ) := by
  rw [Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

lemma multiplicity_eq_sum (A : Finset ℕ) (n : ℕ) :
    (multiplicity A n : ℝ) =
      ∑ c ∈ A, if c ∣ n then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  rfl

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  simpa only [Nat.choose_one_right, Nat.add_comm, Nat.mul_comm] using
    Nat.choose_succ_right_eq k 1

lemma excess_le_choose_two (k : ℕ) : k - 1 ≤ k.choose 2 := by
  have hid := two_mul_choose_two k
  by_cases hk : k ≤ 1
  · omega
  · have hk2 : 2 ≤ k := by omega
    have hm := Nat.mul_le_mul_right (k - 1) hk2
    omega

lemma two_choose_two_cast (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  exact_mod_cast two_mul_choose_two k

lemma mul_dvd_iff (m c n : ℕ) (hcop : Nat.Coprime m c) :
    m ∣ n ∧ c ∣ n ↔ m * c ∣ n := by
  constructor
  · intro h
    exact hcop.mul_dvd_of_dvd_of_dvd h.1 h.2
  · intro h
    exact ⟨dvd_trans (show m ∣ m * c from ⟨c, rfl⟩) h,
      dvd_trans (show c ∣ m * c from ⟨m, Nat.mul_comm _ _⟩) h⟩

/-- Coprime intersections obey the exact finite divisor-count budget. -/
theorem coprime_joint_count_le (N m c : ℕ) (hcop : Nat.Coprime m c) :
    (∑ n ∈ Finset.Ioc 0 N,
      if m ∣ n ∧ c ∣ n then (1 : ℝ) else 0) ≤
      ((N / m : ℕ) : ℝ) / c := by
  simp_rw [mul_dvd_iff m c _ hcop]
  rw [count_multiples, ← Nat.div_div_eq_div_mul]
  exact Nat.cast_div_le

lemma joint_count_le (N m c : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      if m ∣ n ∧ c ∣ n then (1 : ℝ) else 0) ≤
      ((N / m : ℕ) : ℝ) := by
  rw [← count_multiples]
  apply Finset.sum_le_sum
  intro n _
  by_cases hm : m ∣ n <;> by_cases hc : c ∣ n <;> simp [hm, hc]

/-- Actual multiplicity viewed from one intersecting pair has budget 2 + μ. -/
theorem pair_multiplicity_budget
    (N : ℕ) (A : Finset ℕ)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) :
    (∑ n ∈ Finset.Ioc 0 N,
      (multiplicity A n : ℝ) * (if a * b ∣ n then 1 else 0)) ≤
      (2 + reciprocalMass A) * ((N / (a * b) : ℕ) : ℝ) := by
  let Q : ℝ := ((N / (a * b) : ℕ) : ℝ)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hterm (c : ℕ) (hc : c ∈ A) :
      (∑ n ∈ Finset.Ioc 0 N,
        if a * b ∣ n ∧ c ∣ n then (1 : ℝ) else 0) ≤
        (1 / (c : ℝ)) * Q + (if c = a then Q else 0) +
          (if c = b then Q else 0) := by
    have hbasic := joint_count_le N (a * b) c
    change _ ≤ Q at hbasic
    have hr : 0 ≤ (1 / (c : ℝ)) * Q := by positivity
    by_cases hca : c = a
    · rw [if_pos hca]
      have hx : 0 ≤ (if c = b then Q else 0) := by
        split_ifs <;> positivity
      linarith
    · rw [if_neg hca]
      by_cases hcb : c = b
      · rw [if_pos hcb]
        linarith
      · rw [if_neg hcb]
        simp only [add_zero]
        have hmc : Nat.Coprime (a * b) c :=
          (hcop a ha c hc (Ne.symm hca)).mul_left
            (hcop b hb c hc (Ne.symm hcb))
        simpa only [Q, div_eq_mul_inv, one_mul, mul_comm] using
          coprime_joint_count_le N (a * b) c hmc
  calc
    _ = ∑ c ∈ A, ∑ n ∈ Finset.Ioc 0 N,
          if a * b ∣ n ∧ c ∣ n then (1 : ℝ) else 0 := by
      simp_rw [multiplicity_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro n _
      by_cases hc : c ∣ n <;> by_cases hm : a * b ∣ n <;> simp [hc, hm]
    _ ≤ ∑ c ∈ A, ((1 / (c : ℝ)) * Q + (if c = a then Q else 0) +
          (if c = b then Q else 0)) := Finset.sum_le_sum hterm
    _ = (2 + reciprocalMass A) * Q := by
      simp only [Finset.sum_add_distrib]
      rw [← Finset.sum_mul]
      simp only [Finset.sum_ite_eq', ha, hb, if_true]
      unfold reciprocalMass
      ring

lemma mem_pairs {A : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairs A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]

lemma pair_hit_sum (A : Finset ℕ) (n : ℕ) :
    (∑ p ∈ pairs A,
      if p.1 ∣ n ∧ p.2 ∣ n then (1 : ℝ) else 0) =
      ((multiplicity A n).choose 2 : ℝ) := by
  rw [Finset.sum_boole]
  have hset :
      (pairs A).filter (fun p => p.1 ∣ n ∧ p.2 ∣ n) =
        pairs (A.filter fun a => a ∣ n) := by
    ext p
    simp only [Finset.mem_filter, mem_pairs]
    simp only [and_assoc, and_left_comm, and_comm]
  rw [hset]
  congr 1
  exact Finset.card_product_filter_lt

/-- Exact finite double counting of unordered divisibility intersections. -/
theorem pairIntersections_eq_sum_choose
    (N : ℕ) (A : Finset ℕ)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    pairIntersections N A =
      ∑ n ∈ Finset.Ioc 0 N, ((multiplicity A n).choose 2 : ℝ) := by
  unfold pairIntersections
  calc
    _ = ∑ p ∈ pairs A, ∑ n ∈ Finset.Ioc 0 N,
        if p.1 ∣ n ∧ p.2 ∣ n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨ha, hb, hab⟩ := mem_pairs.mp hp
      simp_rw [mul_dvd_iff p.1 p.2 _ (hcop _ ha _ hb (ne_of_lt hab))]
      exact (count_multiples N (p.1 * p.2)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      exact pair_hit_sum A n

/-- The second factorial moment bounds all excess multiplicity. -/
theorem excess_le_pairIntersections
    (N : ℕ) (A : Finset ℕ)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    (∑ n ∈ Finset.Ioc 0 N, ((multiplicity A n - 1 : ℕ) : ℝ)) ≤
      pairIntersections N A := by
  rw [pairIntersections_eq_sum_choose N A hcop]
  apply Finset.sum_le_sum
  intro n _
  exact_mod_cast excess_le_choose_two (multiplicity A n)

/-- Arithmetic third-moment control without introducing triple sets. -/
theorem multiplicity_choose_moment_le
    (N : ℕ) (A : Finset ℕ)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    (∑ n ∈ Finset.Ioc 0 N,
      (multiplicity A n : ℝ) * ((multiplicity A n).choose 2 : ℝ)) ≤
      (2 + reciprocalMass A) * pairIntersections N A := by
  calc
    _ = ∑ p ∈ pairs A, ∑ n ∈ Finset.Ioc 0 N,
        (multiplicity A n : ℝ) * (if p.1 * p.2 ∣ n then 1 else 0) := by
      simp_rw [← pair_hit_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨ha, hb, hab⟩ := mem_pairs.mp hp
      simp_rw [mul_dvd_iff p.1 p.2 _ (hcop _ ha _ hb (ne_of_lt hab))]
    _ ≤ ∑ p ∈ pairs A,
        (2 + reciprocalMass A) * ((N / (p.1 * p.2) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ha, hb, _⟩ := mem_pairs.mp hp
      exact pair_multiplicity_budget N A hcop p.1 p.2 ha hb
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- Weighted Cauchy converts the arithmetic moment budget into defect control. -/
theorem two_pairIntersections_le_excess
    (N : ℕ) (A : Finset ℕ)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    2 * pairIntersections N A ≤
      (2 + reciprocalMass A) *
        (∑ n ∈ Finset.Ioc 0 N, ((multiplicity A n - 1 : ℕ) : ℝ)) := by
  let d : ℕ → ℝ := fun n => ((multiplicity A n - 1 : ℕ) : ℝ)
  let y : ℕ → ℝ := fun n => (multiplicity A n : ℝ)
  have hd (n : ℕ) : 0 ≤ d n := Nat.cast_nonneg _
  have hsum : (∑ n ∈ Finset.Ioc 0 N, y n * d n) =
      2 * pairIntersections N A := by
    rw [pairIntersections_eq_sum_choose N A hcop, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact (two_choose_two_cast (multiplicity A n)).symm
  have hweighted :
      (∑ n ∈ Finset.Ioc 0 N, (y n)^2 * d n) ≤
        (2 + reciprocalMass A) * (2 * pairIntersections N A) := by
    calc
      _ = 2 * (∑ n ∈ Finset.Ioc 0 N,
          (multiplicity A n : ℝ) * ((multiplicity A n).choose 2 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        have h := two_choose_two_cast (multiplicity A n)
        change 2 * ((multiplicity A n).choose 2 : ℝ) = y n * d n at h
        change (y n)^2 * d n = 2 * (y n * ((multiplicity A n).choose 2 : ℝ))
        calc
          _ = y n * (y n * d n) := by ring
          _ = y n * (2 * ((multiplicity A n).choose 2 : ℝ)) := by rw [h]
          _ = _ := by ring
      _ ≤ 2 * ((2 + reciprocalMass A) * pairIntersections N A) :=
        mul_le_mul_of_nonneg_left (multiplicity_choose_moment_le N A hcop) (by norm_num)
      _ = _ := by ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.Ioc 0 N)
      (r := fun n => y n * d n)
      (f := d) (g := fun n => (y n)^2 * d n)
      (fun n _ => hd n)
      (fun n _ => mul_nonneg (sq_nonneg _) (hd n))
      (fun n _ => (show (y n * d n)^2 ≤ d n * ((y n)^2 * d n) by
        apply le_of_eq; ring))
  rw [hsum] at hcs
  have hD : 0 ≤ ∑ n ∈ Finset.Ioc 0 N, d n :=
    Finset.sum_nonneg (fun n _ => hd n)
  have hQ : 0 ≤ pairIntersections N A := by
    apply Finset.sum_nonneg
    intro p _
    exact Nat.cast_nonneg _
  by_cases hzero : pairIntersections N A = 0
  · rw [hzero, mul_zero]
    have hmu : 0 ≤ reciprocalMass A := by
      apply Finset.sum_nonneg
      intro a _
      positivity
    exact mul_nonneg (by linarith) hD
  · have hpos : 0 < 2 * pairIntersections N A :=
      mul_pos (by norm_num) (lt_of_le_of_ne hQ (Ne.symm hzero))
    apply (mul_le_mul_right hpos).mp
    calc
      _ = (2 * pairIntersections N A)^2 := by ring
      _ ≤ _ := hcs
      _ ≤ (∑ n ∈ Finset.Ioc 0 N, d n) *
          ((2 + reciprocalMass A) * (2 * pairIntersections N A)) :=
        mul_le_mul_of_nonneg_left hweighted hD
      _ = _ := by dsimp [d]; ring

lemma floor_reciprocal_bounds (N m : ℕ) :
    ((N / m : ℕ) : ℝ) ≤
        (N : ℝ) * (if m ≤ N then 1 / (m : ℝ) else 0) ∧
      (N : ℝ) * (if m ≤ N then 1 / (m : ℝ) else 0) ≤
        2 * ((N / m : ℕ) : ℝ) := by
  by_cases hm : m ≤ N
  · rw [if_pos hm]
    constructor
    · simpa only [one_div, div_eq_mul_inv] using
        (Nat.cast_div_le (m := N) (n := m) :
          ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m)
    · by_cases hm0 : m = 0
      · simp [hm0]
      · have hmp : 0 < m := Nat.pos_of_ne_zero hm0
        have hq : 1 ≤ N / m := (Nat.one_le_div_iff hmp).2 hm
        have hlt := Nat.lt_mul_div_succ N hmp
        have hstep : N / m + 1 ≤ 2 * (N / m) := by omega
        have hnat : N ≤ 2 * (N / m) * m := by
          calc
            N ≤ m * (N / m + 1) := hlt.le
            _ ≤ m * (2 * (N / m)) := Nat.mul_le_mul_left m hstep
            _ = _ := by ring
        have hreal : (N : ℝ) ≤ 2 * ((N / m : ℕ) : ℝ) * (m : ℝ) := by
          exact_mod_cast hnat
        have hmpreal : (0 : ℝ) < m := by exact_mod_cast hmp
        simpa only [one_div, div_eq_mul_inv] using
          ((div_le_iff₀ hmpreal).2 hreal)
  · have hlt : N < m := Nat.lt_of_not_ge hm
    simp [hm, Nat.div_eq_of_lt hlt]

lemma overlapEnergy_eq_pairs (N : ℕ) (A : Finset ℕ) :
    overlapEnergy N A =
      ∑ p ∈ pairs A, if p.1 * p.2 ≤ N then
        1 / ((p.1 * p.2 : ℕ) : ℝ) else 0 := by
  unfold overlapEnergy pairs
  simp only [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a < b <;> by_cases hm : a * b ≤ N <;>
    simp [hab, hm, Nat.cast_mul]

lemma pairIntersections_le_mul_energy (N : ℕ) (A : Finset ℕ) :
    pairIntersections N A ≤ (N : ℝ) * overlapEnergy N A := by
  unfold pairIntersections
  rw [overlapEnergy_eq_pairs, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (floor_reciprocal_bounds N (p.1 * p.2)).1

lemma mul_energy_le_two_pairIntersections (N : ℕ) (A : Finset ℕ) :
    (N : ℝ) * overlapEnergy N A ≤ 2 * pairIntersections N A := by
  unfold pairIntersections
  rw [overlapEnergy_eq_pairs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (floor_reciprocal_bounds N (p.1 * p.2)).2

/-- Unconditional finite defect-energy comparison for actual coprime divisibility. -/
theorem overlapDefect_energy_bounds
    (N : ℕ) (A : Finset ℕ) (hN : 0 < N)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) :
    overlapDefect N A ≤ overlapEnergy N A ∧
      overlapEnergy N A ≤ (2 + reciprocalMass A) * overlapDefect N A := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · unfold overlapDefect
    apply (div_le_iff₀ hNr).2
    simpa only [mul_comm] using
      (excess_le_pairIntersections N A hcop).trans
        (pairIntersections_le_mul_energy N A)
  · unfold overlapDefect
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hNr).2
    simpa only [mul_comm] using
      (mul_energy_le_two_pairIntersections N A).trans
        (two_pairIntersections_le_excess N A hcop)

end Erdos783

#print axioms Erdos783.coprime_joint_count_le
#print axioms Erdos783.pair_multiplicity_budget
#print axioms Erdos783.pairIntersections_eq_sum_choose
#print axioms Erdos783.excess_le_pairIntersections
#print axioms Erdos783.multiplicity_choose_moment_le
#print axioms Erdos783.two_pairIntersections_le_excess
#print axioms Erdos783.overlapDefect_energy_bounds
