import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Finite gcd collision budgets for a restricted Erdős 25 sieve

These are finite unconditional arithmetic and quadratic-form results. No
claim about arbitrary delayed congruences or existence of logarithmic density
is made here. Bounded prime incidence is a structural hypothesis on the actual
moduli, not a hypothesized variance estimate. The number-theoretic input is
Euler's classical divisor identity for the totient. The finite algebra works
in every linearly ordered field. This file is a finite
donor for future counting arguments, with no mathematical novelty claim.
-/

open scoped BigOperators

namespace Erdos25.CollisionBudget

variable {ι : Type*}

/-- Every prime divides at most r of the indexed moduli. Repeated moduli
are counted with their index multiplicity. -/
def PrimeIncidenceAtMost (s : Finset ι) (m : ι → ℕ) (r : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (s.filter fun i ↦ p ∣ m i).card ≤ r

/-- The totient decomposition removes the trivial common divisor 1. -/
theorem gcd_sub_one_eq_divisor_sum (a b : ℕ) (ha : 0 < a) :
    a.gcd b - 1 = ∑ d ∈ a.divisors.erase 1,
      if d ∣ b then d.totient else 0 := by
  have hag : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have hset : (a.gcd b).divisors.erase 1 =
      (a.divisors.erase 1).filter fun d ↦ d ∣ b := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdne, hdg⟩ := Finset.mem_erase.mp hd
      obtain ⟨hda, hdb⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hdg).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hdne, Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩⟩, hdb⟩
    · intro hd
      obtain ⟨hda, hdb⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdne, hda⟩ := Finset.mem_erase.mp hda
      exact Finset.mem_erase.mpr
        ⟨hdne, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hda).1 hdb, hag⟩⟩
  rw [← Finset.sum_filter, ← hset]
  have heq := Finset.sum_erase_add (s := (a.gcd b).divisors)
    (f := Nat.totient) (Nat.one_mem_divisors.mpr hag)
  rw [Nat.totient_one, Nat.sum_totient] at heq
  omega

/-- Nontrivial divisor incidence is controlled by prime incidence, including
composite divisors and prime powers. -/
theorem divisor_incidence_le (s : Finset ι) (m : ι → ℕ) (r d : ℕ)
    (hinc : PrimeIncidenceAtMost s m r) (hd : d ≠ 1) :
    (s.filter fun i ↦ d ∣ m i).card ≤ r := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  apply (Finset.card_le_card ?_).trans (hinc p hp)
  intro i hi
  obtain ⟨his, hdi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨his, hpd.trans hdi⟩

/-- Exact finite arithmetic row budget. No coprimality of the moduli is
assumed; shared primes are charged at their actual incidence. -/
theorem gcd_row_le (s : Finset ι) (m : ι → ℕ) (r a : ℕ)
    (hinc : PrimeIncidenceAtMost s m r) (ha : 0 < a) :
    ∑ i ∈ s, (a.gcd (m i) - 1) ≤ r * (a - 1) := by
  simp_rw [gcd_sub_one_eq_divisor_sum a _ ha]
  rw [Finset.sum_comm]
  have hrow : ∀ d ∈ a.divisors.erase 1,
      (∑ i ∈ s, if d ∣ m i then d.totient else 0) ≤ r * d.totient := by
    intro d hd
    have hc := divisor_incidence_le s m r d hinc (Finset.mem_erase.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  calc
    _ ≤ ∑ d ∈ a.divisors.erase 1, r * d.totient := Finset.sum_le_sum hrow
    _ = r * (∑ d ∈ a.divisors.erase 1, d.totient) := (Finset.mul_sum ..).symm
    _ = r * (a - 1) := by
      congr 1
      have heq := Finset.sum_erase_add (s := a.divisors) (f := Nat.totient)
        (Nat.one_mem_divisors.mpr ha.ne')
      rw [Nat.totient_one, Nat.sum_totient] at heq
      omega

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonnegative symmetric matrix is bounded above, as a quadratic form,
by its row-sum diagonal. This is the finite weighted graph Laplacian identity. -/
theorem quadratic_le_row_budget (s : Finset ι) (K : ι → ι → R)
    (u : ι → R)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * u i * u j) ≤
      ∑ i ∈ s, (u i)^2 * ∑ j ∈ s, K i j := by
  have hleft : (∑ i ∈ s, ∑ j ∈ s, K i j * (u i)^2) =
      ∑ i ∈ s, (u i)^2 * ∑ j ∈ s, K i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    ring
  have hright : (∑ i ∈ s, ∑ j ∈ s, K i j * (u j)^2) =
      ∑ i ∈ s, (u i)^2 * ∑ j ∈ s, K i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ∑ j ∈ s, K i j * (u i)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hsym j hj i hi]
      _ = _ := by rw [← Finset.sum_mul]; ring
  have htwo :
      2 * (∑ i ∈ s, ∑ j ∈ s, K i j * u i * u j) ≤
      2 * (∑ i ∈ s, (u i)^2 * ∑ j ∈ s, K i j) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, 2 * (K i j * u i * u j) := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (K i j * (u i)^2 + K i j * (u j)^2) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        nlinarith [mul_nonneg (hK i hi j hj) (sq_nonneg (u i - u j))]
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [hleft, hright]
        ring
  linarith

/-- Prime-incidence spectral bound for the gcd kernel, with actual integer
moduli and arbitrary test vector over a linearly ordered field. The coefficient r is sharp for r
repeated equal moduli. -/
theorem gcd_quadratic_le (s : Finset ι) (m : ι → ℕ) (r : ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hinc : PrimeIncidenceAtMost s m r)
    (u : ι → R) :
    (∑ i ∈ s, ∑ j ∈ s, ((m i).gcd (m j) - 1 : ℕ) * u i * u j) ≤
      r * (∑ i ∈ s, (u i)^2 * ((m i - 1 : ℕ) : R)) := by
  calc
    _ ≤ ∑ i ∈ s, (u i)^2 * ∑ j ∈ s, (((m i).gcd (m j) - 1 : ℕ) : R) :=
      quadratic_le_row_budget s (fun i j ↦ (((m i).gcd (m j) - 1 : ℕ) : R)) u
        (fun _ _ _ _ ↦ Nat.cast_nonneg _)
        (fun _ _ _ _ ↦ by rw [Nat.gcd_comm])
    _ ≤ ∑ i ∈ s, (u i)^2 * ((r : R) * (m i - 1 : ℕ)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact_mod_cast gcd_row_le s m r (m i) hinc (hm i hi)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Reciprocal normalization of the spectral bound. The diagonal is retained:
it is the individual Bernoulli variance after an independent CRT count. -/
theorem reciprocal_gcd_budget (s : Finset ι) (m : ι → ℕ) (r : ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hinc : PrimeIncidenceAtMost s m r) :
    (∑ i ∈ s, ∑ j ∈ s,
      (((m i).gcd (m j) - 1 : ℕ) : R) / ((m i : R) * (m j : R))) ≤
      r * (∑ i ∈ s, ((m i - 1 : ℕ) : R) / (m i : R)^2) := by
  convert gcd_quadratic_le s m r hm hinc (fun i ↦ 1 / (m i : R)) using 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv, inv_pow, one_mul]
    ring

end Erdos25.CollisionBudget

#print axioms Erdos25.CollisionBudget.gcd_sub_one_eq_divisor_sum
#print axioms Erdos25.CollisionBudget.divisor_incidence_le
#print axioms Erdos25.CollisionBudget.gcd_row_le
#print axioms Erdos25.CollisionBudget.quadratic_le_row_budget
#print axioms Erdos25.CollisionBudget.gcd_quadratic_le
#print axioms Erdos25.CollisionBudget.reciprocal_gcd_budget


/-! Exact rational boundary checks: sharpness and necessity of positive moduli. -/

namespace Erdos25.CollisionBudget.Checks

example (m : ℕ → ℕ) : PrimeIncidenceAtMost (Finset.range 2) m 2 := by
  intro p _hp
  calc
    ((Finset.range 2).filter fun i ↦ p ∣ m i).card ≤ (Finset.range 2).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 := Finset.card_range _

example :
    (∑ _i ∈ Finset.range 2, ∑ _j ∈ Finset.range 2,
      (((2 : ℕ).gcd 2 - 1 : ℕ) : ℚ) * (1 : ℚ) * 1) =
    (2 : ℚ) * (∑ _i ∈ Finset.range 2, (1 : ℚ)^2 * ((2 - 1 : ℕ) : ℚ)) := by
  norm_num

example :
    (∑ _i ∈ Finset.range 2, ∑ _j ∈ Finset.range 2,
      (((2 : ℕ).gcd 2 - 1 : ℕ) : ℚ) * (1 : ℚ) * 1) >
    (1 : ℚ) * (∑ _i ∈ Finset.range 2, (1 : ℚ)^2 * ((2 - 1 : ℕ) : ℚ)) := by
  norm_num

example :
    let m : ℕ → ℕ := fun i ↦ if i = 0 then 0 else 2
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      (((m i).gcd (m j) - 1 : ℕ) : ℚ) * (1 : ℚ) * 1) >
    (2 : ℚ) * (∑ i ∈ Finset.range 2, (1 : ℚ)^2 * ((m i - 1 : ℕ) : ℚ)) := by
  norm_num [Finset.sum_range_succ]

end Erdos25.CollisionBudget.Checks

