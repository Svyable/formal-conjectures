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

/-- Converse to the valuation obstruction for a nonzero integer:
if every prime valuation is divisible by q, the integer is a q-th power.
The base is constructed from the same prime factors with divided exponents. -/
@[category test, AMS 11]
theorem exists_pow_of_factorization_dvd {n q : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → q ∣ n.factorization p) :
    ∃ m : ℕ, m ^ q = n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / q), ?_⟩
  rw [← Finset.prod_pow]
  calc
    (∏ p ∈ n.primeFactors, (p ^ (n.factorization p / q)) ^ q) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_mul, Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- Exact arithmetic characterization of perfect powers, not just a sufficient test.
Zero is excluded here because its factorization is empty by convention. -/
@[category test, AMS 11]
theorem isPower_iff_prime_valuation_dvd {n : ℕ} (hn : n ≠ 0) :
    IsPower n ↔ ∃ q : ℕ, q.Prime ∧
      ∀ p : ℕ, p.Prime → q ∣ n.factorization p := by
  constructor
  · intro h
    obtain ⟨q, hq, m, hm⟩ := (isPower_iff_prime_exponent n).mp h
    exact ⟨q, hq, fun p _ => exponent_dvd_factorization hm p⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨m, hm⟩ := exists_pow_of_factorization_dvd hn h
    exact ⟨m, q, hq.one_lt, hm⟩

/-- The valuation of an interval product is a sum over all its factors.
Only positivity of left endpoints is needed, not disjointness or length. -/
@[category test, AMS 11]
theorem interval_product_factorization_sum {r : ℕ} (I₁ I₂ : Fin r → ℕ)
    (hpos : ∀ i, 0 < I₁ i) (p : ℕ) :
    (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p =
      ∑ i : Fin r, ∑ m ∈ Icc (I₁ i) (I₂ i), m.factorization p := by
  have hne (i : Fin r) (m : ℕ) (hm : m ∈ Icc (I₁ i) (I₂ i)) : m ≠ 0 :=
    (lt_of_lt_of_le (hpos i) (mem_Icc.mp hm).1).ne'
  rw [Nat.factorization_prod_apply (fun i _ => Finset.prod_ne_zero_iff.mpr (hne i))]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.factorization_prod_apply (hne i)

/-- A prime occurring in just one factor of a finite nonzero product retains exactly
its original valuation. This isolates a sufficient condition preventing cancellation. -/
@[category test, AMS 11]
theorem factorization_prod_eq_single_of_not_dvd {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℕ) (i : ι) (p : ℕ)
    (ha : ∀ j, a j ≠ 0) (h : ∀ j, j ≠ i → ¬ p ∣ a j) :
    (∏ j, a j).factorization p = (a i).factorization p := by
  rw [Nat.factorization_prod_apply (fun j _ => ha j)]
  apply Finset.sum_eq_single i
  · intro j _ hji
    exact Nat.factorization_eq_zero_of_not_dvd (h j hji)
  · simp

/-- A single positive valuation bounds the prime exponent of any perfect-power
representation. Thus only finitely many prime exponents need to be obstructed
for a fixed product. This does not supply a uniform interval length threshold. -/
@[category test, AMS 11]
theorem not_isPower_of_bounded_prime_valuation_obstructions {n p₀ : ℕ}
    (hv : 0 < n.factorization p₀)
    (h : ∀ q : ℕ, q.Prime → q ≤ n.factorization p₀ →
      ∃ p : ℕ, p.Prime ∧ ¬ q ∣ n.factorization p) :
    ¬ IsPower n := by
  intro hn
  obtain ⟨q, hq, m, hm⟩ := (isPower_iff_prime_exponent n).mp hn
  have hle := Nat.le_of_dvd hv (exponent_dvd_factorization hm p₀)
  obtain ⟨p, _, hp⟩ := h q hq hle
  exact hp (exponent_dvd_factorization hm p)

/-- Explicit square from two disjoint intervals, each of length four.
This arithmetic identity is checked by kernel reduction, not native_decide. -/
@[category test, AMS 11]
theorem two_intervals_length_four_square :
    (3361826160 : ℕ) ^ 2 =
      ∏ i : Fin 2, ∏ m ∈ Icc ((![33, 1680] : Fin 2 → ℕ) i)
        ((![36, 1683] : Fin 2 → ℕ) i), m := by
  decide

/-- Any valid threshold for the two-interval case must be at least five.
The witness is [33,36] and [1680,1683], whose combined product is a square.
This lower bound makes no claim that five suffices or that a threshold exists. -/
@[category test, AMS 11]
theorem two_interval_threshold_ge_five (k : ℕ)
    (h : ∀ I₁ I₂ : Fin 2 → ℕ,
      (∀ i : Fin 2, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin 2, i < j → I₂ i < I₁ j) →
      ¬ IsPower (∏ i : Fin 2, ∏ m ∈ Icc (I₁ i) (I₂ i), m)) :
    5 ≤ k := by
  by_contra hk
  have hk4 : k ≤ 4 := by omega
  let I₁ : Fin 2 → ℕ := ![33, 1680]
  let I₂ : Fin 2 → ℕ := ![36, 1683]
  have hlen4 : ∀ i : Fin 2, 0 < I₁ i ∧ I₁ i + 4 ≤ I₂ i + 1 := by decide
  have hlen : ∀ i : Fin 2, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1 := by
    intro i
    exact ⟨(hlen4 i).1, (Nat.add_le_add_left hk4 _).trans (hlen4 i).2⟩
  have hdisj : ∀ i j : Fin 2, i < j → I₂ i < I₁ j := by decide
  exact h I₁ I₂ hlen hdisj ⟨3361826160, 2, by decide, two_intervals_length_four_square⟩

/-- An explicit perfect-power witness with all intervals of length at least L
rules out every threshold k ≤ L for that number of intervals. -/
@[category test, AMS 11]
theorem threshold_gt_of_power_witness {r k L : ℕ}
    (I₁ I₂ : Fin r → ℕ)
    (hlen : ∀ i : Fin r, 0 < I₁ i ∧ I₁ i + L ≤ I₂ i + 1)
    (hdisj : ∀ i j : Fin r, i < j → I₂ i < I₁ j)
    (hpower : IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m))
    (h : ∀ A B : Fin r → ℕ,
      (∀ i : Fin r, 0 < A i ∧ A i + k ≤ B i + 1) →
      (∀ i j : Fin r, i < j → B i < A j) →
      ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (A i) (B i), m)) :
    L < k := by
  by_contra hk
  have hle : k ≤ L := by omega
  exact h I₁ I₂ (fun i => ⟨(hlen i).1,
    (Nat.add_le_add_left hle _).trans (hlen i).2⟩) hdisj hpower

/-- Three disjoint intervals of length five whose product is a square. -/
@[category test, AMS 11]
theorem three_intervals_length_five_square :
    (1247500800 : ℕ) ^ 2 =
      ∏ i : Fin 3, ∏ m ∈ Icc ((![4, 13, 48] : Fin 3 → ℕ) i)
        ((![8, 17, 52] : Fin 3 → ℕ) i), m := by
  decide

/-- Any valid threshold for three intervals is at least six. -/
@[category test, AMS 11]
theorem three_interval_threshold_ge_six (k : ℕ)
    (h : ∀ I₁ I₂ : Fin 3 → ℕ,
      (∀ i : Fin 3, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin 3, i < j → I₂ i < I₁ j) →
      ¬ IsPower (∏ i : Fin 3, ∏ m ∈ Icc (I₁ i) (I₂ i), m)) :
    6 ≤ k := by
  exact threshold_gt_of_power_witness (L := 5) ![4, 13, 48] ![8, 17, 52]
    (by decide) (by decide)
    ⟨1247500800, 2, by decide, three_intervals_length_five_square⟩ h

/-- Four disjoint intervals of length seven whose product is a square. -/
@[category test, AMS 11]
theorem four_intervals_length_seven_square :
    (32911310000172764160000 : ℕ) ^ 2 =
      ∏ i : Fin 4, ∏ m ∈ Icc ((![14, 21, 54, 115] : Fin 4 → ℕ) i)
        ((![20, 27, 60, 121] : Fin 4 → ℕ) i), m := by
  decide

/-- Any valid threshold for four intervals is at least eight. -/
@[category test, AMS 11]
theorem four_interval_threshold_ge_eight (k : ℕ)
    (h : ∀ I₁ I₂ : Fin 4 → ℕ,
      (∀ i : Fin 4, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin 4, i < j → I₂ i < I₁ j) →
      ¬ IsPower (∏ i : Fin 4, ∏ m ∈ Icc (I₁ i) (I₂ i), m)) :
    8 ≤ k := by
  exact threshold_gt_of_power_witness (L := 7) ![14, 21, 54, 115] ![20, 27, 60, 121]
    (by decide) (by decide)
    ⟨32911310000172764160000, 2, by decide, four_intervals_length_seven_square⟩ h

/-- Five disjoint intervals of length nine whose product is a square. -/
@[category test, AMS 11]
theorem five_intervals_length_nine_square :
    (48560714539386304000136967767921393664000000 : ℕ) ^ 2 =
      ∏ i : Fin 5, ∏ m ∈ Icc ((![9, 65, 95, 200, 284] : Fin 5 → ℕ) i)
        ((![17, 73, 103, 208, 292] : Fin 5 → ℕ) i), m := by
  decide

/-- Any valid threshold for five intervals is at least ten. -/
@[category test, AMS 11]
theorem five_interval_threshold_ge_ten (k : ℕ)
    (h : ∀ I₁ I₂ : Fin 5 → ℕ,
      (∀ i : Fin 5, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin 5, i < j → I₂ i < I₁ j) →
      ¬ IsPower (∏ i : Fin 5, ∏ m ∈ Icc (I₁ i) (I₂ i), m)) :
    10 ≤ k := by
  exact threshold_gt_of_power_witness (L := 9) ![9, 65, 95, 200, 284]
    ![17, 73, 103, 208, 292] (by decide) (by decide)
    ⟨48560714539386304000136967767921393664000000, 2, by decide, five_intervals_length_nine_square⟩ h

/-- Six disjoint intervals of length eleven whose product is a square. -/
@[category test, AMS 11]
theorem six_intervals_length_eleven_square :
    (3471797196336489372330202420047058314705715170399957811200000000 : ℕ) ^ 2 =
      ∏ i : Fin 6, ∏ m ∈ Icc ((![23, 36, 63, 99, 200, 212] : Fin 6 → ℕ) i)
        ((![33, 46, 73, 109, 210, 222] : Fin 6 → ℕ) i), m := by
  decide

/-- Any valid threshold for six intervals is at least twelve. -/
@[category test, AMS 11]
theorem six_interval_threshold_ge_twelve (k : ℕ)
    (h : ∀ I₁ I₂ : Fin 6 → ℕ,
      (∀ i : Fin 6, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin 6, i < j → I₂ i < I₁ j) →
      ¬ IsPower (∏ i : Fin 6, ∏ m ∈ Icc (I₁ i) (I₂ i), m)) :
    12 ≤ k := by
  exact threshold_gt_of_power_witness (L := 11) ![23, 36, 63, 99, 200, 212]
    ![33, 46, 73, 109, 210, 222] (by decide) (by decide)
    ⟨3471797196336489372330202420047058314705715170399957811200000000, 2, by decide, six_intervals_length_eleven_square⟩ h

end Erdos930
