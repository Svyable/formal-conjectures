/-
An independent elementary modular certificate for the odd-prime amendment
of Erdos problem 649. The greatest-prime-factor definition is imported
from the existing Formal Conjectures API, not reconstructed.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac

set_option warningAsError true
set_option autoImplicit false

namespace Erdos649Odd

/-- Multiplicative congruence for all positive integers with bounded prime factors. -/
theorem smooth_pow_mod (P e m : ℕ) (hm : 1 < m)
    (hs : ∀ p : ℕ, p.Prime → p ≤ P → p ^ e % m = 1)
    (n : ℕ) : n ≠ 0 → n.maxPrimeFac ≤ P → n ^ e % m = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hnP
    by_cases h1 : n = 1
    · subst n
      rw [one_pow, Nat.mod_eq_of_lt hm]
    let p := n.maxPrimeFac
    have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
    have hpP : p ≤ P := hnP
    obtain ⟨k, hEq⟩ := (show p ∣ n from Nat.maxPrimeFac_dvd)
    have hk : k ≠ 0 := by
      intro hzero
      apply hn
      rw [hEq, hzero, Nat.mul_zero]
    have hkn : k < n := by
      have hx := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
      rw [Nat.one_mul, ← hEq] at hx
      exact hx
    have hkP : k.maxPrimeFac ≤ P := by
      rw [hEq, Nat.maxPrimeFac_mul hp.ne_zero hk] at hnP
      exact (le_max_right _ _).trans hnP
    have hpk := hs p hp hpP
    have hkk := ih k hkn hk hkP
    calc
      n ^ e % m = (p ^ e * k ^ e) % m := by rw [hEq, mul_pow]
      _ = ((p ^ e % m) * (k ^ e % m)) % m := Nat.mul_mod _ _ _
      _ = 1 := by
        rw [hpk, hkk, Nat.one_mul, Nat.mod_eq_of_lt hm]

/-- A modular certificate excludes all positive P-smooth predecessors of multiples of q. -/
theorem no_predecessor_of_certificate (P e q : ℕ) (hq : 1 < q)
    (hs : ∀ p : ℕ, p.Prime → p ≤ P → p ^ e % q = 1)
    (hbad : (q - 1) ^ e % q ≠ 1) :
    ¬ ∃ n : ℕ, n ≠ 0 ∧ n.maxPrimeFac ≤ P ∧ q ∣ n + 1 := by
  rintro ⟨n, hn, hP, hd⟩
  have hpow := smooth_pow_mod P e q hq hs n hn hP
  have ha := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hq] at ha
  have hr : n % q = q - 1 := by
    have hlt := Nat.mod_lt n (by omega : 0 < q)
    by_contra hne
    have hlt' : n % q + 1 < q := by omega
    rw [Nat.mod_eq_of_lt hlt'] at ha
    omega
  apply hbad
  calc
    (q - 1) ^ e % q = (n % q) ^ e % q := by rw [hr]
    _ = n ^ e % q := (Nat.pow_mod n e q).symm
    _ = 1 := hpow

/-- The pair (3,23) fails even if the second greatest prime factor is
replaced by the weaker condition that 23 divides the successor. -/
theorem no_three_twentyThree_dvd :
    ¬ ∃ n : ℕ, n.maxPrimeFac = 3 ∧ 23 ∣ n + 1 := by
  have h := no_predecessor_of_certificate 3 11 23 (by decide) (by
    intro p hp hpP
    have hp2 := hp.two_le
    have hcases : p = 2 ∨ p = 3 := by omega
    rcases hcases with rfl | rfl <;> decide) (by decide)
  rintro ⟨n, hn, hd⟩
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    simp at hn
  exact h ⟨n, hn0, hn.le, hd⟩

theorem no_three_twentyThree :
    ¬ ∃ n : ℕ, n.maxPrimeFac = 3 ∧ (n + 1).maxPrimeFac = 23 := by
  rintro ⟨n, hn, hs⟩
  have hd : 23 ∣ n + 1 := hs ▸ Nat.maxPrimeFac_dvd
  exact no_three_twentyThree_dvd ⟨n, hn, hd⟩

/-- Full odd-prime amendment of the distinct-prime question in Erdős 649. -/
theorem odd_prime_amendment :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  intro h
  exact no_three_twentyThree
    (h 3 23 (by decide) (by decide) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide))

/-- Exact current Formal Conjectures statement, with distinct primes. -/
theorem erdos_649 :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  intro h
  exact no_three_twentyThree (h 3 23 (by decide) (by decide) (by decide))

/-- The obstruction is directional: reversing the pair is possible at 23. -/
theorem reverse_pair_control :
    (23 : ℕ).maxPrimeFac = 23 ∧ (24 : ℕ).maxPrimeFac = 3 := by
  decide +kernel

#print axioms smooth_pow_mod
#print axioms no_predecessor_of_certificate
#print axioms no_three_twentyThree_dvd
#print axioms no_three_twentyThree
#print axioms odd_prime_amendment
#print axioms erdos_649
#print axioms reverse_pair_control
end Erdos649Odd
