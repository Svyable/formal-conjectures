import Mathlib

open scoped Nat -- activates the `n !` factorial notation used below

/-!
# Two-block reduction for Erdős 930 — COMPILED, CERTIFIED

**Status: CERTIFIED 2026-12-10.** Full `import Mathlib` compile with Lean
v4.33.1 / Mathlib v4.33.1: exit 0, zero `sorry`/`admit`, zero warnings, and
`#print axioms` for all ten lemmas L1–L10 reports only the standard axioms
`[propext, Classical.choice, Quot.sound]`. (Targeted-import compile also exit
0 with the same axiom lists.) Do NOT present this as a solved conjecture or a
Palomar submission: it is a reduction, not a solution of Erdős 930.

## What this is

A REDUCTION, not a solution of Erdős 930. It certifies the chain L1–L10:

* L1–L6: prime-factorization infrastructure for blocks of consecutive integers
  (large-prime exponents, k-th-power exponent criteria, block products as
  prefix-factorization differences).
* L7: a two-block product is a k-th power iff the corresponding prefix
  congruence holds.
* L8: a two-block product is a square iff the two blocks have equal squarefree
  kernels (a *parity collision*).
* L9: the regression witness `[8,14] × [63,66]`: both block products equal
  `17297280`, total product `17297280²`. The blocks have lengths 7 and 4.
* L10: a two-block square counterexample (two disjoint blocks, each of length
  at least 5, with square product) exists iff a *restricted collision* exists
  (two disjoint length-≥5 blocks with equal squarefree kernels).

## What the bounded search establishes (and does not)

The coordinator's exact parity search (`parity_search.py`, to be copied into the
repo as the documented reproducer) enumerates every interval `[a,b]` with
`1 ≤ a ≤ b ≤ 2000` and length `≥ 5` — 1,993,006 intervals, 1,899,101 distinct
squarefree kernels — and finds **0 disjoint square collisions**. Power check:
90,326 kernel groups have ≥ 2 intervals, 98,647 same-kernel pairs — ALL
overlapping, largest group size 7. So the zero is not vacuous.

What it establishes: no two disjoint length-≥5 blocks with both endpoints
≤ 2000 have square product. What it does NOT establish: anything beyond
endpoint 2000. It is a bounded check, not a proof. The L9 witness does not
contradict it: its second block `[63,66]` has length 4, outside the searched
class (both lengths ≥ 5). In fact the witness shows the length-5 threshold is
sharp in the sense that length-4 collisions do occur.

## Relation to the three-block note

This reduction is independent of `research/erdos930/three-five-blocks/` (the
three disjoint five-element blocks with square product, minimal endpoint 52).
It does not solve Erdős 930 and proves no infinitude result.

## Next frontier (pinned, NOT attacked here)

Large-prime rigidity. Exact statement of the next target:

```
theorem twoBlock_rigidity {a₁ b₁ a₂ b₂ : ℕ} (hdisj : b₁ < a₂)
    (hlen₁ : a₁ + 4 ≤ b₁) (hlen₂ : a₂ + 4 ≤ b₂)
    (hcoll : sqKer (blockProd a₁ b₁) = sqKer (blockProd a₂ b₂))
    {p : ℕ} (hp : p.Prime) (h1 : b₁ / 2 < p) (h2 : p ≤ b₁) (h3 : a₁ ≤ p) :
    2 * p ≤ b₂
```

i.e. in a kernel collision with `b₁ < a₂`, every large prime of the first
block forces the second block to stretch past `2p`. The program goal is
`¬ TwoBlockSquare` (no disjoint length-≥5 square pair at all). The competing
direction — an unbounded fixed-length construction, i.e. infinitely many
disjoint pairs of length-`ℓ` blocks with equal kernel for some fixed `ℓ ≥ 5` —
has no parametric family in hand, and the bounded zero points at rigidity.

## Names to verify at first compile

The following Mathlib lemma names are used from memory and must be confirmed
when the file is first compiled (fix the name, keep the statement):
`Prime.dvd_finsetProd_iff`, `Nat.Prime.dvd_iff_one_le_factorization`,
`Nat.prime_dvd_prime_iff_eq`, `Nat.factorization_eq_zero_of_not_prime`
(corrected Dec 10 from the draft's `..._of_non_prime`, which does not exist),
`Nat.factorization_eq_zero_of_not_dvd`, `Finsupp.finsetSum_apply`
(corrected Dec 10 from the deprecated `finset_sum_apply`),
`Finsupp.smul_single`, `Finset.smul_sum`
(corrected Dec 10 from the draft's `Finsupp.smul_sum`, which does not exist),
`Finset.sum_Icc_succ_top`, `Nat.factorization_prod`, `Nat.factorial_ne_zero`,
`Nat.not_odd_iff_even`. The `n !` factorial notation needs `open scoped Nat`
(added Dec 10 — the notation is `scoped` in `Mathlib.Data.Nat.Factorial.Basic`).
-/

namespace TwoBlockReduction

/-- Product of the consecutive integers in the block `[a, b]`. -/
def blockProd (a b : ℕ) : ℕ := ∏ i ∈ Finset.Icc a b, i

/-- Squarefree kernel of `n`: the product of the primes occurring to odd
exponent in `n`. Two positive integers have the same kernel iff their product
is a square (see `twoBlock_square_iff_parityCollision`). -/
def sqKer (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p

/-- A block product over `[a, b]` with `1 ≤ a` is positive. -/
theorem blockProd_pos {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) : 0 < blockProd a b := by
  show 0 < ∏ i ∈ Finset.Icc a b, i
  apply Finset.prod_pos
  intro i hi
  have hai : a ≤ i := (Finset.mem_Icc.mp hi).1
  omega

/-- The factorization of a block product is the sum of the factorizations of
its factors. -/
private theorem blockProd_factorization (a b : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) :
    (blockProd a b).factorization = ∑ i ∈ Finset.Icc a b, (i.factorization) := by
  unfold blockProd
  rw [Nat.factorization_prod]
  intro i hi
  have hai : a ≤ i := (Finset.mem_Icc.mp hi).1
  omega

/-- A finitely supported function is the sum of its singletons over its
support. -/
private theorem finsupp_sum_single_self (f : ℕ →₀ ℕ) :
    ∑ p ∈ f.support, Finsupp.single p (f p) = f := by
  apply Finsupp.ext
  intro q
  rw [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ f.support
  · rw [Finset.sum_eq_single q]
    · simp
    · intro p hp hpq
      exact Finsupp.single_eq_of_ne hpq.symm
    · intro hc
      exact absurd hq hc
  · have hfq : f q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [Finset.sum_eq_zero]
    · simp [hfq]
    · intro p hp
      apply Finsupp.single_eq_of_ne
      intro hqp
      subst hqp
      exact hq hp

/-- If the product of two nonzero numbers has all prime exponents even, then
the parity of the exponent of any prime is the same in both factors. -/
private theorem parity_match {P₁ P₂ : ℕ} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hev : ∀ p, 2 ∣ (P₁ * P₂).factorization p) (p : ℕ) :
    Odd (P₁.factorization p) ↔ Odd (P₂.factorization p) := by
  have hsum := hev p
  rw [Nat.factorization_mul hP₁ hP₂, Finsupp.add_apply] at hsum
  constructor
  · intro h1
    rcases hsum with ⟨c, hc⟩
    rcases h1 with ⟨d, hd⟩
    exact ⟨c - d - 1, by omega⟩
  · intro h2
    rcases hsum with ⟨c, hc⟩
    rcases h2 with ⟨d, hd⟩
    exact ⟨c - d - 1, by omega⟩

/-- A prime occurring to odd exponent in a nonzero number divides it. -/
private theorem dvd_of_odd_factorization {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hodd : Odd (n.factorization p)) : p ∣ n := by
  have hpos : 0 < n.factorization p := by
    rcases hodd with ⟨k, hk⟩
    omega
  exact (Nat.Prime.dvd_iff_one_le_factorization hp hn).mpr hpos

/-- Membership in the odd-exponent prime set of `n`. -/
private theorem mem_oddPrimeFactors {n p : ℕ} :
    p ∈ n.primeFactors.filter (fun q => Odd (n.factorization q)) ↔
      p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ Odd (n.factorization p) := by
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- A prime divides the squarefree kernel of `n` iff it occurs to odd
exponent in `n`. -/
private theorem prime_dvd_sqKer {n p : ℕ} (hp : p.Prime) :
    p ∣ sqKer n ↔ p ∈ n.primeFactors.filter (fun q => Odd (n.factorization q)) := by
  unfold sqKer
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hdvd⟩
    have hqprime : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hdvd
    subst hpq
    exact hq
  · intro h
    exact ⟨p, h, dvd_refl p⟩

/-- Equal squarefree kernels have equal odd-exponent prime sets. -/
private theorem oddPrimeFactors_eq_of_sqKer_eq {m n : ℕ} (h : sqKer m = sqKer n) :
    m.primeFactors.filter (fun q => Odd (m.factorization q)) =
      n.primeFactors.filter (fun q => Odd (n.factorization q)) := by
  ext p
  by_cases hp : p.Prime
  · rw [← prime_dvd_sqKer hp (n := m), ← prime_dvd_sqKer hp (n := n), h]
  · simp [Finset.mem_filter, Nat.mem_primeFactors, hp]

/-! ## L1–L6: factorization infrastructure -/

/-- L1. A large prime `p ∈ (b/2, b]` occurs in a block product to exponent
exactly equal to its count of multiples in the block — which is `1` if `p`
lies in the block and `0` otherwise. (The count is stated as the cardinality
of the filtered set, so the statement is unconditional on `a ≤ p`.) -/
theorem largePrime_factorization_eq_count {a b p : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hp : p.Prime) (h1 : b / 2 < p) (_h2 : p ≤ b) :
    (blockProd a b).factorization p =
      ((Finset.Icc a b).filter (fun i => p ∣ i)).card := by
  have hterm : ∀ i ∈ Finset.Icc a b,
      (i.factorization) p = if i = p then 1 else 0 := by
    intro i hi
    have hiab := Finset.mem_Icc.mp hi
    by_cases hip : i = p
    · rw [if_pos hip, hip, hp.factorization, Finsupp.single_eq_same]
    · rw [if_neg hip]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      by_cases hc0 : c = 0
      · subst hc0
        simp at hc
        omega
      · by_cases hc1 : c = 1
        · subst hc1
          simp at hc
          exact absurd hc hip
        · have hc2 : 2 ≤ c := by omega
          have hle : 2 * p ≤ p * c := by
            calc 2 * p = p * 2 := by ring
            _ ≤ p * c := Nat.mul_le_mul le_rfl hc2
          omega
  rw [blockProd_factorization a b ha hab, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl hterm, Finset.sum_boole]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have hiab := Finset.mem_Icc.mp hi
  constructor
  · intro h
    rw [h]
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    by_cases hc0 : c = 0
    · subst hc0
      simp at hc
      omega
    · by_cases hc1 : c = 1
      · subst hc1
        simpa using hc
      · have hc2 : 2 ≤ c := by omega
        have hle : 2 * p ≤ p * c := by
          calc 2 * p = p * 2 := by ring
          _ ≤ p * c := Nat.mul_le_mul le_rfl hc2
        omega

/-- L2. If `N` is a `k`-th power, then every prime exponent of `N` is
divisible by `k`. (Pinned as the equality case: the "divisibility condition"
on exponents is exactly this.) -/
theorem perfectPower_dvd_factorization {N m k : ℕ} (h : N = m ^ k) :
    ∀ p, k ∣ N.factorization p := by
  intro p
  rw [h, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right k _

/-- L3. From divisibility of every prime exponent by `k`, the witnessing
`k`-th root exists. The witness is the product of `p ^ (v_p(N) / k)` over the
prime factors of `N`. -/
theorem exists_pow_eq_of_factorization_dvd {N k : ℕ} (hN : N ≠ 0) (_hk : 1 ≤ k)
    (h : ∀ p, k ∣ N.factorization p) : ∃ m, N = m ^ k := by
  classical
  refine ⟨∏ p ∈ N.factorization.support, p ^ (N.factorization p / k), ?_⟩
  apply Nat.eq_of_factorization_eq hN
  · apply pow_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    apply pow_ne_zero
    have hprime : p.Prime := by
      rw [Nat.support_factorization] at hp
      exact (Nat.mem_primeFactors.mp hp).1
    exact hprime.ne_zero
  · rw [Nat.factorization_pow]
    have hfac : (∏ p ∈ N.factorization.support, p ^ (N.factorization p / k)).factorization =
        ∑ p ∈ N.factorization.support, Finsupp.single p (N.factorization p / k) := by
      rw [Nat.factorization_prod]
      · apply Finset.sum_congr rfl
        intro p hp
        have hprime : p.Prime := by
          rw [Nat.support_factorization] at hp
          exact (Nat.mem_primeFactors.mp hp).1
        rw [Nat.factorization_pow, hprime.factorization, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      · intro p hp
        apply pow_ne_zero
        have hprime : p.Prime := by
          rw [Nat.support_factorization] at hp
          exact (Nat.mem_primeFactors.mp hp).1
        exact hprime.ne_zero
    rw [hfac, Finset.smul_sum]
    have hterm : ∀ p ∈ N.factorization.support,
        k • Finsupp.single p (N.factorization p / k) =
          Finsupp.single p (N.factorization p) := by
      intro p hp
      rw [Finsupp.smul_single, smul_eq_mul, Nat.mul_div_cancel' (h p)]
    rw [Finset.sum_congr rfl hterm]
    intro p
    rw [finsupp_sum_single_self N.factorization]

/-- L4. A nonzero number is a `k`-th power iff every prime exponent is
divisible by `k`. -/
theorem isPower_iff_primeExponent {N k : ℕ} (hN : N ≠ 0) (hk : 1 ≤ k) :
    (∃ m, N = m ^ k) ↔ ∀ p, k ∣ N.factorization p := by
  constructor
  · rintro ⟨m, rfl⟩
    exact perfectPower_dvd_factorization rfl
  · intro h
    exact exists_pow_eq_of_factorization_dvd hN hk h

/-- L5. The product over the union of two disjoint blocks is the product of
the two block products. -/
theorem twoBlock_prod_union {a₁ b₁ a₂ b₂ : ℕ}
    (h : Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂)) :
    ∏ i ∈ Finset.Icc a₁ b₁ ∪ Finset.Icc a₂ b₂, i =
      (∏ i ∈ Finset.Icc a₁ b₁, i) * ∏ i ∈ Finset.Icc a₂ b₂, i :=
  Finset.prod_union h

/-- The factorization of `n !` is the sum of the factorizations of `1, …, n`. -/
private theorem factorial_factorization (n : ℕ) :
    (n !).factorization = ∑ i ∈ Finset.Icc 1 n, (i.factorization) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega : n + 1 ≠ 0) (Nat.factorial_ne_zero n), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    exact add_comm _ _

/-- L6. The factorization of a block product is the difference of the prefix
factorizations: `v_p(∏_{i=a}^b i) = v_p(b!) - v_p((a-1)!)`. -/
theorem blockProduct_factorization_eq_prefix_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (blockProd a b).factorization = (b !).factorization - ((a - 1)!).factorization := by
  rw [factorial_factorization b, factorial_factorization (a - 1),
    blockProd_factorization a b ha hab]
  have hunion : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
    ext i
    simp [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ext q
  simp

/-! ## L7–L10: the reduction -/

/-- L7. A two-block product is a `k`-th power iff the corresponding prefix
congruence holds: for every prime `p`, `k` divides the sum of the two
prefix-factorization differences. -/
theorem twoBlock_power_iff_prefixCongruence {a₁ b₁ a₂ b₂ k : ℕ}
    (ha₁ : 1 ≤ a₁) (h₁ : a₁ ≤ b₁) (ha₂ : 1 ≤ a₂) (h₂ : a₂ ≤ b₂) (hk : 1 ≤ k) :
    (∃ m, blockProd a₁ b₁ * blockProd a₂ b₂ = m ^ k) ↔
      ∀ p, k ∣ ((b₁ !).factorization p - ((a₁ - 1)!).factorization p) +
              ((b₂ !).factorization p - ((a₂ - 1)!).factorization p) := by
  have hP₁ : blockProd a₁ b₁ ≠ 0 := ne_of_gt (blockProd_pos ha₁ h₁)
  have hP₂ : blockProd a₂ b₂ ≠ 0 := ne_of_gt (blockProd_pos ha₂ h₂)
  rw [isPower_iff_primeExponent (mul_ne_zero hP₁ hP₂) hk]
  constructor
  · intro h p
    have h2p := h p
    rw [Nat.factorization_mul hP₁ hP₂, Finsupp.add_apply,
      blockProduct_factorization_eq_prefix_sub ha₁ h₁,
      blockProduct_factorization_eq_prefix_sub ha₂ h₂] at h2p
    simpa [Finsupp.sub_apply] using h2p
  · intro h p
    rw [Nat.factorization_mul hP₁ hP₂, Finsupp.add_apply,
      blockProduct_factorization_eq_prefix_sub ha₁ h₁,
      blockProduct_factorization_eq_prefix_sub ha₂ h₂]
    simpa [Finsupp.sub_apply] using h p

/-- L8. A two-block product is a square iff the two blocks have equal
squarefree kernels — a *parity collision*. This is the heart of the reduction:
the square problem for two blocks is exactly the kernel-collision problem. -/
theorem twoBlock_square_iff_parityCollision {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (h₁ : a₁ ≤ b₁) (ha₂ : 1 ≤ a₂) (h₂ : a₂ ≤ b₂) :
    (∃ m, blockProd a₁ b₁ * blockProd a₂ b₂ = m ^ 2) ↔
      sqKer (blockProd a₁ b₁) = sqKer (blockProd a₂ b₂) := by
  have hP₁ : blockProd a₁ b₁ ≠ 0 := ne_of_gt (blockProd_pos ha₁ h₁)
  have hP₂ : blockProd a₂ b₂ ≠ 0 := ne_of_gt (blockProd_pos ha₂ h₂)
  have hP : blockProd a₁ b₁ * blockProd a₂ b₂ ≠ 0 := mul_ne_zero hP₁ hP₂
  constructor
  · intro h
    have hev := (isPower_iff_primeExponent hP (by norm_num : 1 ≤ 2)).mp h
    have hset : (blockProd a₁ b₁).primeFactors.filter
          (fun q => Odd ((blockProd a₁ b₁).factorization q)) =
        (blockProd a₂ b₂).primeFactors.filter
          (fun q => Odd ((blockProd a₂ b₂).factorization q)) := by
      ext p
      rw [mem_oddPrimeFactors, mem_oddPrimeFactors]
      by_cases hp : p.Prime
      · constructor
        · rintro ⟨-, -, -, hodd₁⟩
          have hodd₂ := (parity_match hP₁ hP₂ hev p).mp hodd₁
          exact ⟨hp, dvd_of_odd_factorization hp hP₂ hodd₂, hP₂, hodd₂⟩
        · rintro ⟨-, -, -, hodd₂⟩
          have hodd₁ := (parity_match hP₁ hP₂ hev p).mpr hodd₂
          exact ⟨hp, dvd_of_odd_factorization hp hP₁ hodd₁, hP₁, hodd₁⟩
      · simp [hp]
    unfold sqKer
    rw [hset]
  · intro h
    have hset := oddPrimeFactors_eq_of_sqKer_eq h
    apply (isPower_iff_primeExponent hP (by norm_num : 1 ≤ 2)).mpr
    intro p
    rw [Nat.factorization_mul hP₁ hP₂, Finsupp.add_apply]
    by_cases hp : p.Prime
    · have hpar : Odd ((blockProd a₁ b₁).factorization p) ↔
          Odd ((blockProd a₂ b₂).factorization p) := by
        have hmem : p ∈ (blockProd a₁ b₁).primeFactors.filter
              (fun q => Odd ((blockProd a₁ b₁).factorization q)) ↔
            p ∈ (blockProd a₂ b₂).primeFactors.filter
              (fun q => Odd ((blockProd a₂ b₂).factorization q)) := by
          rw [hset]
        rw [mem_oddPrimeFactors, mem_oddPrimeFactors] at hmem
        constructor
        · intro hodd₁
          have hdvd₁ : p ∣ blockProd a₁ b₁ := dvd_of_odd_factorization hp hP₁ hodd₁
          exact (hmem.mp ⟨hp, hdvd₁, hP₁, hodd₁⟩).2.2.2
        · intro hodd₂
          have hdvd₂ : p ∣ blockProd a₂ b₂ := dvd_of_odd_factorization hp hP₂ hodd₂
          exact (hmem.mpr ⟨hp, hdvd₂, hP₂, hodd₂⟩).2.2.2
      by_cases hodd : Odd ((blockProd a₁ b₁).factorization p)
      · have hodd₂ := hpar.mp hodd
        rcases hodd with ⟨a, ha⟩
        rcases hodd₂ with ⟨b, hb⟩
        exact ⟨a + b + 1, by omega⟩
      · have hodd₂ : ¬ Odd ((blockProd a₂ b₂).factorization p) :=
          fun h2 => hodd (hpar.mpr h2)
        rcases Nat.not_odd_iff_even.mp hodd with ⟨a, ha⟩
        rcases Nat.not_odd_iff_even.mp hodd₂ with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
          Nat.factorization_eq_zero_of_not_prime _ hp]
      simp

/-- L9. The regression witness: both block products equal `17297280`, so their
product is `17297280²`. -/
theorem twoBlock_square_witness :
    blockProd 8 14 = 17297280 ∧ blockProd 63 66 = 17297280 ∧
      blockProd 8 14 * blockProd 63 66 = 17297280 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The witness blocks have lengths 7 and 4: the second block is outside the
length-≥5 class covered by the bounded search, so the witness does not
contradict the search's zero. -/
theorem twoBlock_square_witness_lengths :
    (Finset.Icc 8 14).card = 7 ∧ (Finset.Icc 63 66).card = 4 := by
  decide

/-- A *restricted collision*: two disjoint blocks, each of length at least 5,
with equal squarefree kernels. -/
def RestrictedCollision : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℕ, 1 ≤ a₁ ∧ a₁ ≤ b₁ ∧ 1 ≤ a₂ ∧ a₂ ≤ b₂ ∧
    a₁ + 4 ≤ b₁ ∧ a₂ + 4 ≤ b₂ ∧
    Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) ∧
    sqKer (blockProd a₁ b₁) = sqKer (blockProd a₂ b₂)

/-- A *two-block square counterexample*: two disjoint blocks, each of length
at least 5, whose product is a square. -/
def TwoBlockSquare : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℕ, 1 ≤ a₁ ∧ a₁ ≤ b₁ ∧ 1 ≤ a₂ ∧ a₂ ≤ b₂ ∧
    a₁ + 4 ≤ b₁ ∧ a₂ + 4 ≤ b₂ ∧
    Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) ∧
    ∃ m, blockProd a₁ b₁ * blockProd a₂ b₂ = m ^ 2

/-- L10. The reduction's endpoint: a two-block square counterexample exists
iff a restricted collision exists. Combined with the bounded search (no
restricted collision with endpoints ≤ 2000), this gives: no two-block square
counterexample with endpoints ≤ 2000. It says nothing beyond endpoint 2000. -/
theorem twoBlock_counterexample_iff_restrictedCollision :
    TwoBlockSquare ↔ RestrictedCollision := by
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, ha₁, h₁, ha₂, h₂, hlen₁, hlen₂, hdisj, hsq⟩
    exact ⟨a₁, b₁, a₂, b₂, ha₁, h₁, ha₂, h₂, hlen₁, hlen₂, hdisj,
      (twoBlock_square_iff_parityCollision ha₁ h₁ ha₂ h₂).mp hsq⟩
  · rintro ⟨a₁, b₁, a₂, b₂, ha₁, h₁, ha₂, h₂, hlen₁, hlen₂, hdisj, hcol⟩
    exact ⟨a₁, b₁, a₂, b₂, ha₁, h₁, ha₂, h₂, hlen₁, hlen₂, hdisj,
      (twoBlock_square_iff_parityCollision ha₁ h₁ ha₂ h₂).mpr hcol⟩

#print axioms largePrime_factorization_eq_count
#print axioms perfectPower_dvd_factorization
#print axioms exists_pow_eq_of_factorization_dvd
#print axioms isPower_iff_primeExponent
#print axioms twoBlock_prod_union
#print axioms blockProduct_factorization_eq_prefix_sub
#print axioms twoBlock_power_iff_prefixCongruence
#print axioms twoBlock_square_iff_parityCollision
#print axioms twoBlock_square_witness
#print axioms twoBlock_counterexample_iff_restrictedCollision

end TwoBlockReduction
