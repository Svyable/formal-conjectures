/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 930

*Reference:* [erdosproblems.com/930](https://www.erdosproblems.com/930)
-/

@[expose] public section

open Finset

namespace Erdos930

/--
$n$ is a perfect power if there exist natural numbers $m$ and $l$
such that $1 < l$ and $m^l = n$.
-/
def IsPower (n : ℕ) : Prop :=
  ∃ m l, 1 < l ∧ m^l = n

/--
Is it true that, for every $r$, there is a $k$ such that
if $I_1,\ldots,I_r$ are disjoint intervals of consecutive integers,
all of length at least $k$, then
$$
  \prod_{1\leq i\leq r}\prod_{m\in I_i}m
$$
is not a perfect power?
-/
@[category research open, question, AMS 11]
theorem erdos_930 :
    ∀ r > 0, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
      (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
        (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
          ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) := by
  sorry

/--
Returns the least prime satisfying $k \le p$
-/
def nextPrime (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes k)

/--
Let $k$, $l$, $n$ be integers such that $k \ge 3$, $l \ge 2$ and $n + k \ge p^{(k)}$,
where $p^{(k)}$ is the least prime satisfying $p^{(k)} \ge k$.
Then there is a prime $p \ge k$ for which $l$ does not divide
the multiplicity of the prime factor $p$ in $(n + 1) \ldots (n + k)$.

Theorem 2 from [ErSe75].

[ErSe75] Erdős, P. and Selfridge, J. L., The product of consecutive integers is never a power. Illinois J. Math. (1975), 292-301.
-/
@[category research solved, AMS 11]
theorem erdos_930.variants.consecutive_strong :
    ∀ k l n, 3 ≤ k → 2 ≤ l → nextPrime k ≤ n + k →
      ∃ p, k ≤ p ∧ p.Prime ∧
        ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p) := by
  sorry

/--
Erdos and Selfridge [ErSe75] proved that the product of
consecutive integers is never a power (establishing the case $r=1$).

Theorem 1 from [ErSe75].

It is implied from `erdos_930.variants.consecutive_strong`.

[ErSe75] Erdős, P. and Selfridge, J. L., The product of consecutive integers is never a power. Illinois J. Math. (1975), 292-301.
-/
@[category research solved, AMS 11]
theorem erdos_930.variants.consecutive_integers :
    ∀ n k, 0 ≤ n → 2 ≤ k →
      ¬ IsPower (∏ m ∈ Icc (n + 1) (n + k), m) := by
  sorry

/-- A perfect power is already a power with prime exponent. The base may change. -/
@[category test, AMS 11]
theorem isPower_iff_prime_exponent (n : ℕ) :
    IsPower n ↔ ∃ q : ℕ, q.Prime ∧ ∃ m : ℕ, m ^ q = n := by
  constructor
  · rintro ⟨m, l, hl, hm⟩
    obtain ⟨q, hq, d, hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
    refine ⟨q, hq, m ^ d, ?_⟩
    calc
      (m ^ d) ^ q = m ^ (d * q) := (pow_mul m d q).symm
      _ = m ^ l := by rw [hd, Nat.mul_comm d q]
      _ = n := hm
  · rintro ⟨q, hq, m, hm⟩
    exact ⟨m, q, hq.one_lt, hm⟩

/-- Every prime valuation of a power is divisible by its exponent. -/
@[category test, AMS 11]
theorem exponent_dvd_factorization {n m q : ℕ} (hm : m ^ q = n) (p : ℕ) :
    q ∣ n.factorization p := by
  refine ⟨m.factorization p, ?_⟩
  rw [← hm, Nat.factorization_pow]
  simp [Finsupp.smul_apply, nsmul_eq_mul]

/-- It suffices to obstruct each prime exponent, with a possibly different prime valuation. -/
@[category test, AMS 11]
theorem not_isPower_of_prime_valuation_obstruction {n : ℕ}
    (h : ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ ¬ q ∣ n.factorization p) :
    ¬ IsPower n := by
  intro hn
  obtain ⟨q, hq, m, hm⟩ := (isPower_iff_prime_exponent n).mp hn
  obtain ⟨p, _, hp⟩ := h q hq
  exact hp (exponent_dvd_factorization hm p)

/-- Reduction of the original interval-product question to prime-valuation obstructions.
The threshold must be uniform in the prime exponent; a threshold depending on it does not
suffice. No assertion about existence of the required obstructions is made here. -/
@[category test, AMS 11]
theorem interval_power_free_of_valuation_obstructions
    (h : ∀ r > 0, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
      (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
      ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧
        ¬ q ∣ Nat.factorization (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) p) :
    ∀ r > 0, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
      (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
        ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) := by
  intro r hr
  obtain ⟨k, hk⟩ := h r hr
  refine ⟨k, ?_⟩
  intro I₁ I₂ hlen hdisj
  exact not_isPower_of_prime_valuation_obstruction (hk I₁ I₂ hlen hdisj)

end Erdos930
