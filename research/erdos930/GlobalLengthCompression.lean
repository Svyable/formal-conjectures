/-
Copyright 2026 The Formal Conjectures Authors.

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

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Global length compression for Erdős 930 — REDUCTION, NOT A SOLUTION

**Status: Lean candidate, NOT replayed.** Batch 4 extends the previously
reported Lean-certified Batch 3 (commit 721917ecacdfb137e3b6f38eb3c5574e4a4dec2c) to
products with no prime of valuation one. Every positive perfect power meets
that premise, including odd powers. The analytic assumptions and compression
constant are unchanged. No claim of unconditional resolution or certification.

## The argument

A configuration is `r` disjoint blocks of consecutive integers, in increasing
order, whose total product has no prime of valuation one. A prime `p` in the upper half of a
block, `p ∈ (b/2, b]`, occurs to the first power in exactly one integer of
its block (since `2p > b`), so for the total product to have no valuation-one prime it must
be absorbed by a later block (L1). Counting the absorption capacity with
Brun–Titchmarsh on scaled intervals (L4, padding step) and the dyadic
reciprocal-sum lemma (L3, sum `≤ 2`), against a quantitative short-interval
prime lower bound (L7), gives a one-step compression (L8); reverse induction
gives the global bound (L9): every block length is at most
`max (X0, D ^ θ) * K ^ r` with `K = 2 + 8 * B * r / (c * (2 * θ - 1))`.

## Pinned definitions (definition choices are flagged, never silently guessed)

* `r : ℕ` — the number of blocks in the configuration (`1 ≤ r`).
* `D : ℝ` — the configuration diameter: an upper bound on all block ends
  (`b i ≤ D` for every block). The sharp choice is `D = max_i b i`, the last
  block's end. `D` is a parameter with `1 < D`.
* `B : ℝ` — the Brun–Titchmarsh constant in `UpperPrimeBound`, where the
  bound is `2 * B * L / log L`. The literature value is `B = 1` (the
  classical Brun–Titchmarsh constant `2`); `B` is kept as a parameter with
  `0 < B` so the reduction is explicit about what it consumes.
* `c : ℝ` — the short-interval lower-bound constant in `LowerPrimeBound`
  (parameter, `0 < c`). Its explicit literature value depends on the explicit
  BHP-type result used; it is NOT pinned here.
* `θ : ℝ` — the short-interval exponent (`1 / 2 < θ < 1`, parameter). The
  literature value is `θ = 0.525` (Baker–Harman–Pintz), recorded as a
  literature value, NOT proved here.
* `X0 : ℝ` — the explicit threshold above which `LowerPrimeBound` applies
  (parameter). Its numerical value belongs to the external analytic package.
* `H : ℝ` — a bound on the lengths of the later blocks, used inside L2/L5/L8.
* `M := max X0 (D ^ θ)` and `K := 2 + 8 * B * r / (c * (2 * θ - 1))`.

## Numbering

Batch 3's L1–L9 are a NEW numbering for the compression lemmas. They do not
coincide with Batch 1's L1–L10 (two-block reduction). Batch 1's definitions
`blockProd` and its large-prime lemma are reused verbatim below (with
attribution) so the batches share one vocabulary; `sqKer` is not needed here.

## Next target (pinned, NOT attacked here)

Shared large-prime rigidity inside compressed short blocks: pin the exact
target statement after this compression lands. Full E930 remains unresolved.
-/

namespace Erdos930Compression

/-! ## Batch 1 reuse: block products and the large-prime lemma -/

/-- Product of the consecutive integers in the block `[a, b]`.
(Copied from Batch 1's `TwoBlockReduction.lean.DRAFT`; definitions reused
verbatim so the batches share one vocabulary.) -/
def blockProd (a b : ℕ) : ℕ := ∏ i ∈ Finset.Icc a b, i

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

/-- L1 (Batch 1). A large prime `p ∈ (b/2, b]` occurs in a block product to
exponent exactly equal to its count of multiples in the block — which is `1`
if `p` lies in the block and `0` otherwise. (Copied from Batch 1's draft.) -/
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
            _ ≤ p * c := mul_le_mul_of_nonneg_left hc2 (Nat.zero_le p)
          omega
  have hfilter : (Finset.Icc a b).filter (fun x => x = p) =
      (Finset.Icc a b).filter (fun i => p ∣ i) := by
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
            _ ≤ p * c := mul_le_mul_of_nonneg_left hc2 (Nat.zero_le p)
          omega
  rw [blockProd_factorization a b ha hab, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl hterm, Finset.sum_boole, hfilter]
  simp only [Nat.cast_id]

/-! ## Counting device and the two analytic Props -/

/-- Number of primes in the half-open real interval `(x, x + L]`. This is the
counting device for the whole compression argument: both analytic Props are
stated in terms of it, so the reduction never leaves this vocabulary. -/
noncomputable def primeCount (x L : ℝ) : ℕ :=
  ((Finset.Icc 0 ⌊x + L⌋₊).filter
    (fun p : ℕ => p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + L)).card

/-- Membership in the finset underlying `primeCount`: the `Icc 0 ⌊x + L⌋₊`
bound is automatic from `p ≤ x + L`. -/
theorem mem_primeCountFinset {x L : ℝ} {p : ℕ} :
    p ∈ (Finset.Icc 0 ⌊x + L⌋₊).filter
        (fun q : ℕ => q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ x + L) ↔
      p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + L := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, ?_⟩, h⟩
    have hple : (p : ℝ) < ⌊x + L⌋₊ + 1 :=
      lt_of_le_of_lt h.2.2 (Nat.lt_floor_add_one _)
    have hp1 : p < ⌊x + L⌋₊ + 1 := by exact_mod_cast hple
    omega

/-- Monotonicity of `primeCount` in the interval: a subinterval contains no
more primes. -/
theorem primeCount_mono {x L y M : ℝ} (hyx : y ≤ x) (hLM : x + L ≤ y + M) :
    primeCount x L ≤ primeCount y M := by
  unfold primeCount
  apply Finset.card_le_card
  intro p hp
  rw [mem_primeCountFinset] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt hyx hp.2.1, le_trans hp.2.2 hLM⟩

/-- **UpperPrimeBound (Brun–Titchmarsh).** The explicit analytic upper-bound
input: the number of primes in any real interval `(x, x + L]` of length
`L > 1` is at most `2 * B * L / log L`. The literature value is `B = 1`
(the classical Brun–Titchmarsh constant `2`); `B` is kept as a parameter so
the reduction is explicit about what it consumes. This Prop is an
ASSUMPTION, not a proved fact: the compression theorem is conditional on it. -/
def UpperPrimeBound (B : ℝ) : Prop :=
  ∀ x L : ℝ, 1 < L → (primeCount x L : ℝ) ≤ 2 * B * L / Real.log L

/-- **LowerPrimeBound (quantitative short-interval primes).** The explicit
analytic lower-bound input: any interval `(x, x + y]` with `X0 ≤ x`,
`x ^ θ ≤ y ≤ x` contains at least `c * y / log (x + y)` primes. This is the
Baker–Harman–Pintz shape (`θ = 0.525` in the literature, recorded as a
literature value, NOT proved here); `c`, `θ`, `X0` are parameters. This Prop
is an ASSUMPTION: the compression theorem is conditional on it. -/
def LowerPrimeBound (c θ X0 : ℝ) : Prop :=
  ∀ x y : ℝ, X0 ≤ x → x ^ θ ≤ y → y ≤ x →
    c * y / Real.log (x + y) ≤ (primeCount x y : ℝ)

/-! ## L3: the dyadic reciprocal-sum lemma (Sven's refinement) -/

/-- L3 (dyadic reciprocal-sum lemma). On any interval `(t, 2t]` the
reciprocal sum is at most `1`, uniformly in `t`: there are at most
`⌊t⌋ + 1` integers in `(t, 2t]` (the counting bound
`⌊2t⌋ - ⌊t⌋ ≤ ⌊t⌋ + 1`), and each reciprocal is at most `1 / (⌊t⌋ + 1)`
since an integer `n > t` satisfies `n ≥ ⌊t⌋ + 1`. The edge cases `t < 1`
are covered uniformly: for `t < 1/2` the interval is empty, for
`1/2 ≤ t < 1` it is the singleton `{1}`, and the same counting bound
applies. -/
theorem recip_sum_Ioc_le_one {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊, (1 / (m : ℝ)) ≤ 1 := by
  have hcard : (Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊).card ≤ ⌊t⌋₊ + 1 := by
    rw [Nat.card_Ioc]
    have h2 : ⌊2 * t⌋₊ < 2 * ⌊t⌋₊ + 2 := by
      rw [Nat.floor_lt (show (0:ℝ) ≤ 2 * t by positivity)]
      have h1 : (t : ℝ) < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      push_cast
      linarith
    omega
  have hterm : ∀ m ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊,
      (1 : ℝ) / (m : ℝ) ≤ 1 / ((⌊t⌋₊ : ℝ) + 1) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm1 : (⌊t⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
      have h : ⌊t⌋₊ + 1 ≤ m := hm.1
      exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) hm1
  calc ∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊, (1 / (m : ℝ))
      ≤ (Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊).card • (1 / ((⌊t⌋₊ : ℝ) + 1)) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊).card : ℝ) * (1 / ((⌊t⌋₊ : ℝ) + 1)) :=
        nsmul_eq_mul _ _
    _ ≤ ((⌊t⌋₊ : ℝ) + 1) * (1 / ((⌊t⌋₊ : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard
    _ = 1 := mul_one_div_cancel (by positivity)

/-- L3'. Over both dyadic halves `(t, 2t]` and `(2t, 4t]` the reciprocal sum
is at most `2`, uniformly in `t`. This is the exact bookkeeping behind the
`4B` constant in the absorption capacity: the prime bound contributes `2B`
and the multiplier sum contributes `2`. -/
theorem recip_sum_Ioc_four_le_two {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊4 * t⌋₊, (1 / (m : ℝ)) ≤ 2 := by
  have h1 : ⌊t⌋₊ ≤ ⌊2 * t⌋₊ := Nat.floor_mono (by linarith)
  have h2 : ⌊2 * t⌋₊ ≤ ⌊4 * t⌋₊ := Nat.floor_mono (by linarith)
  have hdisj : Disjoint (Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊)
      (Finset.Ioc ⌊2 * t⌋₊ ⌊4 * t⌋₊) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Ioc] at hm1 hm2
    omega
  have hsplit : Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊ ∪ Finset.Ioc ⌊2 * t⌋₊ ⌊4 * t⌋₊ =
      Finset.Ioc ⌊t⌋₊ ⌊4 * t⌋₊ :=
    Finset.Ioc_union_Ioc_eq_Ioc h1 h2
  have hA := recip_sum_Ioc_le_one ht
  have hB : ∑ m ∈ Finset.Ioc ⌊2 * t⌋₊ ⌊4 * t⌋₊, (1 / (m : ℝ)) ≤ 1 := by
    have h := recip_sum_Ioc_le_one (t := 2 * t) (by linarith)
    rwa [show (2:ℝ) * (2 * t) = 4 * t by ring] at h
  rw [← hsplit, Finset.sum_union hdisj]
  linarith

/-! ## L6: the uniform log denominator -/

/-- L6 (uniform log denominator). For `H ≥ D ^ θ` and `b ≥ 2H` (with
`1 < D` and `1 / 2 < θ`), the scaled quantity `H * b / (2 * D)` exceeds `1`
and its logarithm is at least `(2 * θ - 1) * log D`. The computation is
`H * b / (2 * D) ≥ H * 2H / (2 * D) = H ^ 2 / D ≥ D ^ (2θ) / D = D ^ (2θ - 1)`.
This is the step the brief asks to check: `Hb / (2D) ≥ H² / D ≥ D ^ (2θ - 1)`. -/
theorem log_denominator_lower {D H b θ : ℝ} (hD : 1 < D) (hθ : 1 / 2 < θ)
    (hH : D ^ θ ≤ H) (hb : 2 * H ≤ b) :
    1 < H * b / (2 * D) ∧ (2 * θ - 1) * Real.log D ≤ Real.log (H * b / (2 * D)) := by
  have hD0 : (0:ℝ) < D := by linarith
  have hH0 : (0:ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hD0 θ) hH
  have hθ0 : (0:ℝ) < 2 * θ - 1 := by linarith
  have hsq : (D ^ θ) ^ 2 = D ^ (2 * θ) := by
    have h : (D ^ θ) ^ ((2 : ℕ) : ℝ) = D ^ (θ * 2) :=
      (Real.rpow_mul (le_of_lt hD0) θ 2).symm
    rw [Real.rpow_natCast] at h
    rw [show θ * (2:ℝ) = 2 * θ by ring] at h
    exact h
  have hsplit : D ^ (2 * θ) = D ^ (2 * θ - 1) * D := by
    have h := Real.rpow_add hD0 (2 * θ - 1) (1 : ℝ)
    rw [Real.rpow_one] at h
    rw [show (2 * θ - 1) + 1 = 2 * θ by ring] at h
    exact h
  have hkey : D ^ (2 * θ - 1) ≤ H * b / (2 * D) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * D)]
    have h1 : D ^ (2 * θ - 1) * (2 * D) = 2 * D ^ (2 * θ) := by
      have h1' : D ^ (2 * θ - 1) * (2 * D) = 2 * (D ^ (2 * θ - 1) * D) := by ring
      rw [h1', hsplit]
    rw [h1]
    have h2 : (2:ℝ) * D ^ (2 * θ) ≤ 2 * H ^ 2 := by
      rw [← hsq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos hD0 θ)) hH 2) (by norm_num)
    have h3 : (2:ℝ) * H ^ 2 ≤ H * b := by
      calc (2:ℝ) * H ^ 2 = H * (2 * H) := by ring
        _ ≤ H * b := mul_le_mul_of_nonneg_left hb (le_of_lt hH0)
    linarith
  constructor
  · exact lt_of_lt_of_le (Real.one_lt_rpow hD hθ0) hkey
  · have hlog : Real.log (D ^ (2 * θ - 1)) = (2 * θ - 1) * Real.log D :=
      Real.log_rpow hD0 _
    rw [← hlog]
    exact Real.log_le_log (Real.rpow_pos_of_pos hD0 _) hkey

/-! ## L7: the prime lower count -/

/-- L7 (prime lower count). The primes in `(t, b]` number at least
`c * (b - t) / log b` when the interval is long enough for the short-interval
lower bound to apply. This is a direct application of `LowerPrimeBound`. -/
theorem lower_prime_count {c θ X0 : ℝ} (hL : LowerPrimeBound c θ X0)
    {t b : ℝ} (ht : X0 ≤ t) (hyθ : t ^ θ ≤ b - t) (hy : b - t ≤ t) :
    c * (b - t) / Real.log b ≤ (primeCount t (b - t) : ℝ) := by
  have h := hL t (b - t) ht hyθ hy
  rwa [show t + (b - t) = b by ring] at h

/-! ## Infrastructure: block order and length casts -/

/-- If blocks are ordered (`b j < a (j+1)`) and well-formed (`a ≤ b`), then
the end of any earlier block is below the start of any later block. -/
theorem block_end_lt_start {a b : ℕ → ℕ} {r : ℕ}
    (hblk : ∀ j < r, a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    {i j : ℕ} (hij : i < j) (hj : j < r) : b i < a j := by
  have key : ∀ k, i < k → k < r → b i < a k := by
    intro k hk hkr
    induction k, hk using Nat.le_induction with
    | base =>
      exact hord i (by omega)
    | succ k _ ih =>
      have h2 : a k ≤ b k := hblk k (by omega)
      have h3 : b k < a (k + 1) := hord k (by omega)
      omega
  exact key j hij hj

/-- The real cast of a block length. -/
private theorem blockLen_cast {a b : ℕ → ℕ} {r j : ℕ}
    (h : ∀ k < r, a k ≤ b k) (hj : j < r) :
    ((b j - a j + 1 : ℕ) : ℝ) = (b j : ℝ) - (a j : ℝ) + 1 := by
  rw [Nat.cast_add, Nat.cast_sub (h j hj), Nat.cast_one]

/-- The factorization of a block product at a prime `p` larger than the block
end is zero (no multiple of `p` can lie in the block). -/
theorem blockProd_factorization_eq_zero_of_lt {a b p : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hp : b < p) : (blockProd a b).factorization p = 0 := by
  rw [blockProd_factorization a b ha hab, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro n hn
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hn1 : 1 ≤ n := by
    have h1 := (Finset.mem_Icc.mp hn).1
    omega
  have hn2 : n ≤ b := (Finset.mem_Icc.mp hn).2
  obtain ⟨c, hc⟩ := hdvd
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    simp at hc
    omega
  · have hle : p * 1 ≤ p * c := mul_le_mul_of_nonneg_left hcpos (Nat.zero_le p)
    omega

/-! ## L1: absorption -/

/-- Exact valuation decomposition at a prime in the upper half of a block. -/
theorem prime_valuation_eq_one_add_tail {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    {p : ℕ} (hp : p.Prime) (h1 : b i / 2 < p) (h2 : p ≤ b i) (h3 : a i ≤ p) :
    (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p =
      1 + ∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p := by
  classical
  have hPne : ∀ j < r, blockProd (a j) (b j) ≠ 0 :=
    fun j hj => ne_of_gt (blockProd_pos (hblk j hj).1 (hblk j hj).2)
  have hsum : (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p =
      ∑ j ∈ Finset.range r, (blockProd (a j) (b j)).factorization p := by
    rw [Nat.factorization_prod (fun j hj => hPne j (Finset.mem_range.mp hj)),
      Finsupp.finsetSum_apply]
  have hvi : (blockProd (a i) (b i)).factorization p = 1 := by
    rw [largePrime_factorization_eq_count (hblk i hi).1 (hblk i hi).2 hp h1 h2]
    have hset : (Finset.Icc (a i) (b i)).filter (fun n => p ∣ n) = {p} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h3, h2⟩, dvd_refl p⟩
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨han, hbn⟩, hdvd⟩ := hn
        obtain ⟨c, hc⟩ := hdvd
        by_cases hc0 : c = 0
        · subst hc0
          simp at hc
          have hai := (hblk i hi).1
          omega
        · by_cases hc1 : c = 1
          · subst hc1
            simpa using hc
          · have hc2 : 2 ≤ c := by omega
            have hle : 2 * p ≤ p * c := by
              calc 2 * p = p * 2 := by ring
              _ ≤ p * c := mul_le_mul_of_nonneg_left hc2 (Nat.zero_le p)
            omega
    rw [hset, Finset.card_singleton]
  have hv0 : ∀ j < r, j < i → (blockProd (a j) (b j)).factorization p = 0 := by
    intro j hj hji
    apply blockProd_factorization_eq_zero_of_lt (hblk j hj).1 (hblk j hj).2
    have hbj : b j < a i := block_end_lt_start (fun k hk => (hblk k hk).2) hord hji hi
    omega
  have hsplit : ∑ j ∈ Finset.range r, (blockProd (a j) (b j)).factorization p =
      1 + ∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p := by
    have h1 : ∑ j ∈ Finset.range (i + 1), (blockProd (a j) (b j)).factorization p = 1 := by
      rw [Finset.sum_range_succ]
      have h0 : ∑ j ∈ Finset.range i, (blockProd (a j) (b j)).factorization p = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact hv0 j (by have := Finset.mem_range.mp hj; omega) (Finset.mem_range.mp hj)
      rw [h0, hvi, zero_add]
    have h2 : ∑ j ∈ Finset.range r, (blockProd (a j) (b j)).factorization p =
        ∑ j ∈ Finset.range (i + 1), (blockProd (a j) (b j)).factorization p +
          ∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ r)]
    rw [h2, h1]
  exact hsum.trans hsplit

/-- L1 (absorption): if the total product has no prime of valuation one,
a prime in the upper half of a block must divide a later block. -/
theorem largePrime_absorbed {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hnoOne : ∀ p : ℕ, p.Prime →
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p ≠ 1)
    {p : ℕ} (hp : p.Prime) (h1 : b i / 2 < p) (h2 : p ≤ b i) (h3 : a i ≤ p) :
    ∃ j, i < j ∧ j < r ∧ p ∣ blockProd (a j) (b j) := by
  classical
  have hPne : ∀ j < r, blockProd (a j) (b j) ≠ 0 :=
    fun j hj => ne_of_gt (blockProd_pos (hblk j hj).1 (hblk j hj).2)
  have htail_ne :
      (∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p) ≠ 0 := by
    intro h0
    apply hnoOne p hp
    rw [prime_valuation_eq_one_add_tail hi hblk hord hp h1 h2 h3, h0, add_zero]
  have hex : ∃ j ∈ Finset.Ico (i + 1) r,
      (blockProd (a j) (b j)).factorization p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply htail_ne
    apply Finset.sum_eq_zero
    intro j hj
    exact hcon j hj
  obtain ⟨j, hj, hfj⟩ := hex
  rw [Finset.mem_Ico] at hj
  refine ⟨j, by omega, by omega, ?_⟩
  exact (Nat.Prime.dvd_iff_one_le_factorization hp (hPne j hj.2)).mpr (by omega)

/-- Exponent-sensitive absorption: an upper-half prime contributes one in
its own block, so a perfect q-th power requires at least q - 1 more
valuation units from the later blocks. -/
theorem prime_tail_demand {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    {m q : ℕ} (hq : 1 < q)
    (hpower : (∏ j ∈ Finset.range r, blockProd (a j) (b j)) = m ^ q)
    {p : ℕ} (hp : p.Prime) (h1 : b i / 2 < p) (h2 : p ≤ b i) (h3 : a i ≤ p) :
    q - 1 ≤ ∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p := by
  have hsplit := prime_valuation_eq_one_add_tail hi hblk hord hp h1 h2 h3
  have hd : q ∣ 1 + ∑ j ∈ Finset.Ico (i + 1) r,
      (blockProd (a j) (b j)).factorization p := by
    rw [← hsplit, hpower, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right q _
  have hl := Nat.le_of_dvd (by omega : 0 < 1 + ∑ j ∈ Finset.Ico (i + 1) r,
    (blockProd (a j) (b j)).factorization p) hd
  omega

/-- A short positive block below p² can supply at most one unit of
p-adic valuation when its length is at most p. -/
theorem short_block_valuation_le_one {a b p : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hp : p.Prime) (hlen : b - a + 1 ≤ p) (hb : b < p ^ 2) :
    (blockProd a b).factorization p ≤ 1 := by
  classical
  rw [blockProd_factorization a b ha hab, Finsupp.finsetSum_apply]
  by_cases h : ∃ n ∈ Finset.Icc a b, p ∣ n
  · obtain ⟨n, hn, hpn⟩ := h
    have hnab := Finset.mem_Icc.mp hn
    have hnpos : 0 < n := by omega
    have hnval : n.factorization p ≤ 1 := by
      by_contra hbad
      have hd := (hp.pow_dvd_iff_le_factorization hnpos.ne').mpr
        (show 2 ≤ n.factorization p by omega)
      have hl := Nat.le_of_dvd hnpos hd
      omega
    rw [Finset.sum_eq_single n]
    · exact hnval
    · intro x hx hxn
      have hxab := Finset.mem_Icc.mp hx
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpx
      rcases lt_or_gt_of_ne hxn with hlt | hgt
      · have hd : p ∣ n - x := Nat.dvd_sub hpn hpx
        have hl := Nat.le_of_dvd (by omega : 0 < n - x) hd
        omega
      · have hd : p ∣ x - n := Nat.dvd_sub hpx hpn
        have hl := Nat.le_of_dvd (by omega : 0 < x - n) hd
        omega
    · intro hnot
      exact False.elim (hnot hn)
  · have hz : ∑ n ∈ Finset.Icc a b, n.factorization p = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hd => h ⟨n, hn, hd⟩
    rw [hz]
    omega

/-- Suffix exclusion for arbitrary exponents: if every later block has
length at most p and ends below p², an upper-half prime can occur only
in a block with at least q - 1 later blocks. -/
theorem exponent_le_suffix_capacity {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    {m q : ℕ} (hq : 1 < q)
    (hpower : (∏ j ∈ Finset.range r, blockProd (a j) (b j)) = m ^ q)
    {p : ℕ} (hp : p.Prime) (h1 : b i / 2 < p) (h2 : p ≤ b i) (h3 : a i ≤ p)
    (hlen : ∀ j, i < j → j < r → b j - a j + 1 ≤ p)
    (hb : ∀ j, i < j → j < r → b j < p ^ 2) :
    q ≤ r - i := by
  have hd := prime_tail_demand hi hblk hord hq hpower hp h1 h2 h3
  have hcap : ∀ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p ≤ 1 := by
    intro j hj
    have hmem := Finset.mem_Ico.mp hj
    have hij : i < j := by omega
    exact short_block_valuation_le_one (hblk j hmem.2).1 (hblk j hmem.2).2 hp
      (hlen j hij hmem.2) (hb j hij hmem.2)
  have hsum : (∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p) ≤
      ∑ _j ∈ Finset.Ico (i + 1) r, (1 : ℕ) :=
    Finset.sum_le_sum hcap
  have hsum' : (∑ j ∈ Finset.Ico (i + 1) r, (blockProd (a j) (b j)).factorization p) ≤
      r - (i + 1) := by
    simpa [Nat.card_Ico] using hsum
  omega

/-! ## L2: the multiplier range -/

/-- L2 (multiplier range). If a large prime `p` of block `i` (end `b`) is
absorbed by a later block `(c, d]` (i.e. `p ∣ n` for some `n ∈ (c, d]`),
with multiplier `m = n / p`, then `c / b < m ≤ 4c / b` and `m ≤ 2D / b`,
provided the later block has length at most `H ≤ b / 2` (so `b ≥ 2H`,
`1 ≤ H`) and all block ends are at most `D`. Here `c = a j - 1`, so the
later block is `(c, d]` with `d = b j`. -/
theorem multiplier_range {a b : ℕ → ℕ} {r i j p n m : ℕ} {D H : ℝ}
    (hblk : ∀ k < r, 1 ≤ a k ∧ a k ≤ b k)
    (hord : ∀ k, k + 1 < r → b k < a (k + 1))
    (_hi : i < r) (hj : j < r) (hij : i < j)
    (hD : ∀ k < r, (b k : ℝ) ≤ D)
    (hH : (b j : ℝ) - (a j : ℝ) + 1 ≤ H)
    (hb2H : 2 * H ≤ (b i : ℝ)) (hH1 : 1 ≤ H)
    (hp : p.Prime) (h1 : b i / 2 < p) (h2 : p ≤ b i)
    (hn : a j ≤ n ∧ n ≤ b j) (hm : n = p * m) :
    ((a j : ℝ) - 1) / (b i : ℝ) < (m : ℝ) ∧
      (m : ℝ) ≤ 4 * ((a j : ℝ) - 1) / (b i : ℝ) ∧
      (m : ℝ) ≤ 2 * D / (b i : ℝ) ∧ 2 ≤ m := by
  have haj1 : 1 ≤ a j := (hblk j hj).1
  have hbpos : (0:ℝ) < (b i : ℝ) := by
    have h : (0:ℝ) < (H : ℝ) := by linarith
    have h2 : (H : ℝ) ≤ (b i : ℝ) := by linarith
    linarith
  have hppos : (0:ℝ) < (p : ℝ) := by
    have : (2:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hnp : p < n := by
    have h1 : b i < a j := block_end_lt_start (fun k hk => (hblk k hk).2) hord hij hj
    omega
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp at hm
      omega
    · by_cases h1m : m = 1
      · subst h1m
        rw [mul_one] at hm
        omega
      · omega
  have hmpos : (0:ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hcm : ((a j : ℝ) - 1) / (b i : ℝ) < (m : ℝ) := by
    rw [div_lt_iff₀ hbpos]
    have hle : (a j : ℝ) ≤ (m : ℝ) * (b i : ℝ) := by
      have h1 : (n : ℝ) ≤ (m : ℝ) * (b i : ℝ) := by
        have hpm : (p : ℝ) * (m : ℝ) ≤ (b i : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity)
        have h2 : ((p * m : ℕ) : ℝ) = (n : ℝ) := by rw [← hm]
        push_cast at h2
        calc (n : ℝ) = (p : ℝ) * (m : ℝ) := h2.symm
          _ ≤ (b i : ℝ) * (m : ℝ) := hpm
          _ = (m : ℝ) * (b i : ℝ) := mul_comm _ _
      have h3 : (a j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      linarith
    linarith
  have haj2 : H + 2 ≤ (a j : ℝ) := by
    have h1 : b i < a j := block_end_lt_start (fun k hk => (hblk k hk).2) hord hij hj
    have h2 : (b i : ℝ) + 1 ≤ (a j : ℝ) := by
      have h : b i + 1 ≤ a j := by omega
      exact_mod_cast h
    linarith
  have hbj2 : (b j : ℝ) ≤ 2 * ((a j : ℝ) - 1) := by
    linarith [hH, haj2]
  have hbi2 : (b i : ℝ) < 2 * (p : ℝ) := by
    have h : b i < 2 * p := by omega
    exact_mod_cast h
  have hmn : (m : ℝ) * (b i : ℝ) < 2 * ((p : ℝ) * (m : ℝ)) := by
    calc (m : ℝ) * (b i : ℝ) < (m : ℝ) * (2 * (p : ℝ)) :=
          mul_lt_mul_of_pos_left hbi2 hmpos
      _ = 2 * ((p : ℝ) * (m : ℝ)) := by ring
  have h2n : (2:ℝ) * ((p : ℝ) * (m : ℝ)) ≤ 2 * (b j : ℝ) := by
    have h1 : (p : ℝ) * (m : ℝ) ≤ (b j : ℝ) := by
      have h2 : ((p * m : ℕ) : ℝ) ≤ (b j : ℝ) := by
        rw [← hm]
        exact_mod_cast hn.2
      push_cast at h2
      exact h2
    linarith
  have hb4 : (m : ℝ) ≤ 4 * ((a j : ℝ) - 1) / (b i : ℝ) := by
    rw [le_div_iff₀ hbpos]
    have h1 : (m : ℝ) * (b i : ℝ) ≤ 4 * ((a j : ℝ) - 1) := by
      linarith [hmn, h2n, hbj2]
    exact h1
  have hm3 : (m : ℝ) ≤ 2 * D / (b i : ℝ) := by
    rw [le_div_iff₀ hbpos]
    have h1 : (m : ℝ) * (b i : ℝ) ≤ 2 * D := by
      have h2 : (2:ℝ) * (b j : ℝ) ≤ 2 * D := by
        have h3 := hD j hj
        linarith
      linarith [hmn, h2n, h2]
    exact h1
  exact ⟨hcm, hb4, hm3, hm2⟩

/-- If `m ≤ 2D/b` then the scaled interval length `H/m` is at least
`H*b/(2D)`: the log denominator is uniform in `m`. -/
private theorem scaled_interval_le {H b D m : ℝ} (hb : 0 < b) (hD : 0 < D)
    (hm0 : 0 < m) (hH : 0 < H) (hm : m ≤ 2 * D / b) :
    H * b / (2 * D) ≤ H / m := by
  rw [le_div_iff₀ hm0, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 2 * D)]
  have hm' : m * b ≤ 2 * D := (le_div_iff₀ hb).mp hm
  have h2 := mul_le_mul_of_nonneg_left hm' (le_of_lt hH)
  have h3 : H * b * m = H * (m * b) := by ring
  rw [h3]
  exact h2

/-! ## L4: the padding step (Sven's refinement) -/

/-- L4 (padding step). The primes absorbed by a later block `(c, d]` with
multiplier `m` lie in the short real interval `(c/m, d/m]`, of length
`(d - c)/m ≤ H/m`. The upper bound is applied NOT to that actual interval
but to the padded scaled interval `(c/m, c/m + H/m]` of length `H/m`, which
contains it. The padding keeps the log denominator uniform: since
`m ≤ 2D/b`, we have `H/m ≥ Hb/(2D)`, so `log (H/m) ≥ log (Hb/(2D))`, and
the bound comes out with the uniform denominator `log (Hb/(2D))`. -/
theorem padding_upper_bound {B c d m H b D : ℝ}
    (hU : UpperPrimeBound B) (hB : 0 < B)
    (hd : d - c ≤ H) (hHm : 1 < H / m) (hm : m ≤ 2 * D / b)
    (hHb : 1 < H * b / (2 * D)) (hb : 0 < b) (hD : 0 < D) (hm0 : 0 < m)
    (hH : 0 < H) :
    (primeCount (c / m) ((d - c) / m) : ℝ) ≤
      2 * B * (H / m) / Real.log (H * b / (2 * D)) := by
  have hmono : primeCount (c / m) ((d - c) / m) ≤ primeCount (c / m) (H / m) := by
    apply primeCount_mono le_rfl
    have hle : (d - c) / m ≤ H / m := (div_le_div_iff_of_pos_right hm0).mpr hd
    linarith
  have hUB := hU (c / m) (H / m) hHm
  have hle : H * b / (2 * D) ≤ H / m := scaled_interval_le hb hD hm0 hH hm
  have hlog : Real.log (H * b / (2 * D)) ≤ Real.log (H / m) :=
    Real.log_le_log (by linarith : (0:ℝ) < H * b / (2 * D)) hle
  have hnum : (0:ℝ) ≤ 2 * B * (H / m) := by
    apply mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hB))
      (le_of_lt (by linarith : (0:ℝ) < H / m))
  calc (primeCount (c / m) ((d - c) / m) : ℝ)
      ≤ (primeCount (c / m) (H / m) : ℝ) := by exact_mod_cast hmono
    _ ≤ 2 * B * (H / m) / Real.log (H / m) := hUB
    _ ≤ 2 * B * (H / m) / Real.log (H * b / (2 * D)) :=
        div_le_div_of_nonneg_left hnum (Real.log_pos hHb) hlog

/-! ## Multiplier sets and absorption cells -/

/-- The multiplier set for a later block `j` absorbing primes of block `i`:
the dyadic range `(c/b, 4c/b]` (with `c = a j - 1`), cut down to the
multipliers that can actually occur (`m ≤ 2D/b`). -/
private noncomputable def multSet (a b : ℕ → ℕ) (i j : ℕ) (D : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊((a j : ℝ) - 1) / (b i : ℝ)⌋₊ ⌊4 * ((a j : ℝ) - 1) / (b i : ℝ)⌋₊).filter
    (fun m => (m : ℝ) ≤ 2 * D / (b i : ℝ))

/-- The cell of primes absorbed by block `j` with multiplier `m`: the primes
in the scaled interval `((a j - 1)/m, (a j - 1)/m + (b j - (a j - 1))/m]`,
i.e. the primes `p` with `p * m` in the later block `(c, d]`. -/
private noncomputable def absorbCell (a b : ℕ → ℕ) (_i j m : ℕ) : Finset ℕ :=
  (Finset.Icc 0 ⌊((a j : ℝ) - 1) / (m : ℝ) +
      (((b j : ℝ) - ((a j : ℝ) - 1)) / (m : ℝ))⌋₊).filter
    (fun p => p.Prime ∧ ((a j : ℝ) - 1) / (m : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ ((a j : ℝ) - 1) / (m : ℝ) + (((b j : ℝ) - ((a j : ℝ) - 1)) / (m : ℝ)))

/-- Membership in a multiplier set, via the floor lemmas. -/
private theorem mem_multSet_iff {a b : ℕ → ℕ} {i j : ℕ} {D : ℝ} {m : ℕ}
    (ht0 : (0:ℝ) ≤ ((a j : ℝ) - 1) / (b i : ℝ))
    (h4t0 : (0:ℝ) ≤ 4 * ((a j : ℝ) - 1) / (b i : ℝ)) :
    m ∈ multSet a b i j D ↔
      ((a j : ℝ) - 1) / (b i : ℝ) < (m : ℝ) ∧
        (m : ℝ) ≤ 4 * ((a j : ℝ) - 1) / (b i : ℝ) ∧ (m : ℝ) ≤ 2 * D / (b i : ℝ) := by
  simp only [multSet, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, h3⟩
    · exact (Nat.floor_lt ht0).mp h1
    · exact (Nat.le_floor_iff h4t0).mp h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · exact (Nat.floor_lt ht0).mpr h1
    · exact (Nat.le_floor_iff h4t0).mpr h2

/-- Membership in an absorption cell. -/
private theorem mem_absorbCell {a b : ℕ → ℕ} {i j m : ℕ} {p : ℕ} :
    p ∈ absorbCell a b i j m ↔
      p.Prime ∧ ((a j : ℝ) - 1) / (m : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ ((a j : ℝ) - 1) / (m : ℝ) + (((b j : ℝ) - ((a j : ℝ) - 1)) / (m : ℝ)) := by
  unfold absorbCell
  exact mem_primeCountFinset

/-- The cardinality of an absorption cell is the corresponding `primeCount`. -/
private theorem absorbCell_card {a b : ℕ → ℕ} {i j m : ℕ} :
    (absorbCell a b i j m).card =
      primeCount (((a j : ℝ) - 1) / (m : ℝ))
        (((b j : ℝ) - ((a j : ℝ) - 1)) / (m : ℝ)) := rfl

/-! ## L5: absorption capacity -/

/-- A block after the first starts at `≥ 2`: the blocks are ordered and the
first block starts at `≥ 1`. -/
theorem two_le_a_of_succ {a b : ℕ → ℕ} {r : ℕ}
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    {j : ℕ} (hj : 0 < j) (hjr : j < r) : 2 ≤ a j := by
  have h1 : b 0 < a j := block_end_lt_start (fun k hk => (hblk k hk).2) hord hj hjr
  have h2 : 1 ≤ b 0 := le_trans (hblk 0 (by omega)).1 (hblk 0 (by omega)).2
  omega

/-- L5 (absorption capacity). The primes of block `i` absorbed by a single
later block `j` number at most `4 * B * H / log (H * bᵢ / (2 * D))`: each
multiplier `m` contributes at most `2 * B * (H / m) / log (...)` absorbed
primes (L4, padding step), and the multipliers range over a dyadic interval
whose reciprocal sum is at most `2` (L3'). -/
theorem absorption_capacity {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (_hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    {B D H θ : ℝ} (hU : UpperPrimeBound B) (hB : 0 < B)
    (_hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hθ : 1 / 2 < θ)
    (hHθ : D ^ θ ≤ H) (hHlen : ∀ j, i < j → j < r → (b j : ℝ) - (a j : ℝ) + 1 ≤ H)
    (hb2H : 2 * H ≤ (b i : ℝ)) (hH0 : 0 < H)
    {j : ℕ} (hij : i < j) (hj : j < r) :
    (((multSet a b i j D).biUnion (absorbCell a b i j)).card : ℝ) ≤
      4 * B * H / Real.log (H * (b i : ℝ) / (2 * D)) := by
  have hlog := log_denominator_lower hD1 hθ hHθ hb2H
  have hLpos : (0:ℝ) < Real.log (H * (b i : ℝ) / (2 * D)) := Real.log_pos hlog.1
  have hLne : Real.log (H * (b i : ℝ) / (2 * D)) ≠ 0 := ne_of_gt hLpos
  have hbi : (0:ℝ) < (b i : ℝ) := by linarith [hb2H, hH0]
  have hD0 : (0:ℝ) < D := by linarith
  have haj2 : 2 ≤ a j := two_le_a_of_succ hblk hord (by omega) hj
  have haj1 : (0:ℝ) ≤ (a j : ℝ) - 1 := by
    have h1 : (1:ℝ) ≤ (a j : ℝ) := by exact_mod_cast (hblk j hj).1
    linarith
  have haj2r : (2:ℝ) ≤ (a j : ℝ) := by exact_mod_cast haj2
  have ht0 : (0:ℝ) < ((a j : ℝ) - 1) / (b i : ℝ) :=
    div_pos (by linarith : (0:ℝ) < (a j : ℝ) - 1) hbi
  have h2BH : (0:ℝ) ≤ 2 * B * H / Real.log (H * (b i : ℝ) / (2 * D)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hB)) (le_of_lt hH0))
      (le_of_lt hLpos)
  have hmpos : ∀ m ∈ multSet a b i j D, (0:ℝ) < (m : ℝ) := by
    intro m hm
    have h1 : ⌊((a j : ℝ) - 1) / (b i : ℝ)⌋₊ < m :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    have h3 : (0:ℕ) < m := by omega
    exact_mod_cast h3
  have hcell : ∀ m ∈ multSet a b i j D,
      ((absorbCell a b i j m).card : ℝ) ≤ 2 * B * (H / (m : ℝ)) /
        Real.log (H * (b i : ℝ) / (2 * D)) := by
    intro m hm
    rw [absorbCell_card]
    have hmset := (mem_multSet_iff (div_nonneg haj1 (le_of_lt hbi))
      (div_nonneg (by linarith) (le_of_lt hbi))).mp hm
    have hm0 := hmpos m hm
    have hHm : (1:ℝ) < H / (m : ℝ) := by
      have hle : H * (b i : ℝ) / (2 * D) ≤ H / (m : ℝ) :=
        scaled_interval_le hbi hD0 hm0 hH0 hmset.2.2
      linarith [hlog.1]
    have hdc : (b j : ℝ) - ((a j : ℝ) - 1) ≤ H := by
      have h := hHlen j hij hj
      linarith
    exact padding_upper_bound (B := B) (c := (a j : ℝ) - 1) (d := (b j : ℝ))
      (m := (m : ℝ)) (H := H) (b := (b i : ℝ)) (D := D)
      hU hB hdc hHm hmset.2.2 hlog.1 hbi hD0 hm0 hH0
  calc (((multSet a b i j D).biUnion (absorbCell a b i j)).card : ℝ)
      ≤ ∑ m ∈ multSet a b i j D, ((absorbCell a b i j m).card : ℝ) := by
        have h := Finset.card_biUnion_le (s := multSet a b i j D)
          (t := absorbCell a b i j)
        exact_mod_cast h
    _ ≤ ∑ m ∈ multSet a b i j D, (2 * B * (H / (m : ℝ)) /
          Real.log (H * (b i : ℝ) / (2 * D))) :=
        Finset.sum_le_sum hcell
    _ = (2 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) *
          ∑ m ∈ multSet a b i j D, (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm0 : ((m : ℝ)) ≠ 0 := ne_of_gt (hmpos m hm)
        field_simp
    _ ≤ (2 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) * 2 := by
        apply mul_le_mul_of_nonneg_left _ h2BH
        have hsub : multSet a b i j D ⊆
            Finset.Ioc ⌊((a j : ℝ) - 1) / (b i : ℝ)⌋₊
              ⌊4 * ((a j : ℝ) - 1) / (b i : ℝ)⌋₊ :=
          Finset.filter_subset _ _
        calc ∑ m ∈ multSet a b i j D, (1 / (m : ℝ))
            ≤ ∑ m ∈ Finset.Ioc ⌊((a j : ℝ) - 1) / (b i : ℝ)⌋₊
                  ⌊4 * ((a j : ℝ) - 1) / (b i : ℝ)⌋₊, (1 / (m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun m _ _ => by positivity)
          _ ≤ 2 := by
            rw [mul_div_assoc]
            exact recip_sum_Ioc_four_le_two ht0
    _ = 4 * B * H / Real.log (H * (b i : ℝ) / (2 * D)) := by ring

/-! ## Placement: absorbed primes land in cells -/

/-- A large prime of block `i` that lies in the block is absorbed by some
later block `j`, and then it lies in one of the absorption cells of `j`
(the multiplier is the one from `multiplier_range`). -/
theorem absorbed_prime_in_cell {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hnoOne : ∀ p : ℕ, p.Prime →
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p ≠ 1)
    {D H : ℝ} (hD : ∀ k < r, (b k : ℝ) ≤ D)
    (hHlen : ∀ j, i < j → j < r → (b j : ℝ) - (a j : ℝ) + 1 ≤ H)
    (hb2H : 2 * H ≤ (b i : ℝ)) (hH1 : 1 ≤ H)
    {p : ℕ} (hp : p.Prime) (h1 : b i / 2 < p) (h2 : p ≤ b i) (h3 : a i ≤ p) :
    ∃ j ∈ Finset.Ico (i + 1) r, ∃ m ∈ multSet a b i j D, p ∈ absorbCell a b i j m := by
  obtain ⟨j, hij, hjr, hdvd⟩ := largePrime_absorbed hi hblk hord hnoOne hp h1 h2 h3
  unfold blockProd at hdvd
  obtain ⟨n, hn_mem, hpn⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  obtain ⟨m, hm⟩ := hpn
  have hn : a j ≤ n ∧ n ≤ b j := Finset.mem_Icc.mp hn_mem
  have hmrange := multiplier_range hblk hord hi hjr hij hD (hHlen j hij hjr) hb2H hH1
    hp h1 h2 hn hm
  have hm0 : (0:ℝ) < (m : ℝ) := by
    have h2m : (2:ℕ) ≤ m := hmrange.2.2.2
    have h2r : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
    linarith
  have hmem : m ∈ multSet a b i j D := by
    have hbi : (0:ℝ) < (b i : ℝ) := by
      have h1 : (1:ℝ) ≤ (b i : ℝ) := by
        exact_mod_cast le_trans (hblk i hi).1 (hblk i hi).2
      linarith
    have haj1 : (0:ℝ) ≤ (a j : ℝ) - 1 := by
      have h1 : (1:ℝ) ≤ (a j : ℝ) := by exact_mod_cast (hblk j hjr).1
      linarith
    exact (mem_multSet_iff (div_nonneg haj1 (le_of_lt hbi))
      (div_nonneg (by linarith) (le_of_lt hbi))).mpr
      ⟨hmrange.1, hmrange.2.1, hmrange.2.2.1⟩
  have hlt : ((a j : ℝ) - 1) / (m : ℝ) < (p : ℝ) := by
    rw [div_lt_iff₀ hm0]
    have h3 : (n : ℝ) = (p : ℝ) * (m : ℝ) := by rw [hm]; push_cast; ring
    have h4 : (a j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    linarith
  have hle : (p : ℝ) ≤ ((a j : ℝ) - 1) / (m : ℝ) +
      (((b j : ℝ) - ((a j : ℝ) - 1)) / (m : ℝ)) := by
    have h1 : ((a j : ℝ) - 1) / (m : ℝ) +
        (((b j : ℝ) - ((a j : ℝ) - 1)) / (m : ℝ)) = (b j : ℝ) / (m : ℝ) := by
      rw [← add_div, show (a j : ℝ) - 1 + ((b j : ℝ) - ((a j : ℝ) - 1)) = (b j : ℝ)
        by ring]
    rw [h1, le_div_iff₀ hm0]
    have h2 : ((p * m : ℕ) : ℝ) ≤ (b j : ℝ) := by rw [← hm]; exact_mod_cast hn.2
    push_cast at h2
    exact h2
  refine ⟨j, Finset.mem_Ico.mpr ⟨by omega, hjr⟩, m, hmem, ?_⟩
  rw [mem_absorbCell]
  exact ⟨hp, hlt, hle⟩

/-! ## L8: one-step compression -/

/-- Clear a uniform `log D` denominator: from
`A / log D ≤ (r * 4 * B * H) / ((2θ - 1) * log D)` deduce
`A * (2θ - 1) ≤ r * 4 * B * H`. -/
theorem clear_log_denominator {B θ D H : ℝ} {r : ℕ} {A : ℝ}
    (hθ : 1 / 2 < θ) (hD1 : 1 < D)
    (h : A / Real.log D ≤ (r : ℝ) * (4 * B * H) / ((2 * θ - 1) * Real.log D)) :
    A * (2 * θ - 1) ≤ (r : ℝ) * (4 * B * H) := by
  have h2θ1 : (0:ℝ) < 2 * θ - 1 := by linarith
  have hlogD : (0:ℝ) < Real.log D := Real.log_pos hD1
  have h6 := (div_le_div_iff₀ hlogD (mul_pos h2θ1 hlogD)).mp h
  have h6' : (A * (2 * θ - 1)) * Real.log D ≤
      ((r : ℝ) * (4 * B * H)) * Real.log D := by
    calc (A * (2 * θ - 1)) * Real.log D = A * ((2 * θ - 1) * Real.log D) := by ring
      _ ≤ ((r : ℝ) * (4 * B * H)) * Real.log D := h6
  exact le_of_mul_le_mul_right h6' hlogD

/-- Combine a prime-count lower bound `A / L1 ≤ P` (with `L1 ≤ log D`) and an
absorption-capacity upper bound `P ≤ r * (4 * B * H / L2)` (with
`(2θ - 1) * log D ≤ L2`) into a single inequality with the uniform
`log D` denominator. -/
theorem combine_bounds {A P : ℝ} {B H D θ L1 L2 : ℝ} {r : ℕ}
    (hA0 : 0 ≤ A) (hB : 0 < B) (hH : 0 < H) (hD1 : 1 < D) (hθ : 1 / 2 < θ)
    (hL1 : 0 < L1) (hL1le : L1 ≤ Real.log D)
    (hL2lo : (2 * θ - 1) * Real.log D ≤ L2)
    (hlow : A / L1 ≤ P)
    (hup : P ≤ (r : ℝ) * (4 * B * H / L2)) :
    A / Real.log D ≤ (r : ℝ) * (4 * B * H) / ((2 * θ - 1) * Real.log D) := by
  have hlogD : (0:ℝ) < Real.log D := Real.log_pos hD1
  have h2θ1 : (0:ℝ) < 2 * θ - 1 := by linarith
  have h2 : A / Real.log D ≤ A / L1 := div_le_div_of_nonneg_left hA0 hL1 hL1le
  have h3 : (r : ℝ) * (4 * B * H / L2) ≤
      (r : ℝ) * (4 * B * H / ((2 * θ - 1) * Real.log D)) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
    apply div_le_div_of_nonneg_left _ _ hL2lo
    · positivity
    · exact mul_pos h2θ1 hlogD
  have h4 : (r : ℝ) * (4 * B * H / ((2 * θ - 1) * Real.log D)) =
      (r : ℝ) * (4 * B * H) / ((2 * θ - 1) * Real.log D) := by ring
  linarith [hlow, hup, h2, h3, h4]

/-- The prime count in `(t, bᵢ]` is at most the total absorption capacity of
the later blocks: every counted prime is absorbed (placement lemma) and each
later block contributes at most `4 * B * H / log (H * bᵢ / (2 * D))` (L5). -/
theorem prime_count_le_capacity {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hnoOne : ∀ p : ℕ, p.Prime →
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p ≠ 1)
    {B D H θ : ℝ} (hU : UpperPrimeBound B) (hB : 0 < B)
    (hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hθ : 1 / 2 < θ)
    (hHθ : D ^ θ ≤ H) (hHlen : ∀ j, i < j → j < r → (b j : ℝ) - (a j : ℝ) + 1 ≤ H)
    (hb2H : 2 * H ≤ (b i : ℝ)) (hH0 : 0 < H)
    {t : ℝ} (ht : (b i : ℝ) / 2 ≤ t) (_htb : t ≤ (b i : ℝ)) (hat : (a i : ℝ) ≤ t) :
    (primeCount t ((b i : ℝ) - t) : ℝ) ≤
      (r : ℝ) * (4 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) := by
  have hH1 : 1 ≤ H := by
    have h1 := Real.one_lt_rpow hD1 (show (0:ℝ) < θ by linarith)
    linarith [hHθ]
  have hLpos : (0:ℝ) < Real.log (H * (b i : ℝ) / (2 * D)) :=
    Real.log_pos (log_denominator_lower hD1 hθ hHθ hb2H).1
  have h4BH : (0:ℝ) ≤ 4 * B * H / Real.log (H * (b i : ℝ) / (2 * D)) := by positivity
  unfold primeCount
  have hsub : (Finset.Icc 0 ⌊t + ((b i : ℝ) - t)⌋₊).filter
        (fun (p : ℕ) => p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) ≤ t + ((b i : ℝ) - t)) ⊆
      (Finset.Ico (i + 1) r).biUnion
        (fun j => (multSet a b i j D).biUnion (absorbCell a b i j)) := by
    intro p hp
    rw [mem_primeCountFinset] at hp
    obtain ⟨hpP, hpt, hpb⟩ := hp
    have hpb' : (p : ℝ) ≤ (b i : ℝ) := by
      have h4 : t + ((b i : ℝ) - t) = (b i : ℝ) := by ring
      rwa [h4] at hpb
    have h1 : b i / 2 < p := by
      have hbi2 : b i < 2 * p := by
        have h2 : (b i : ℝ) < 2 * (p : ℝ) := by linarith [hpt, ht]
        exact_mod_cast h2
      omega
    have h2 : p ≤ b i := by exact_mod_cast hpb'
    have h3 : a i ≤ p := by
      have h4 : (a i : ℝ) ≤ (p : ℝ) := by linarith [hat, hpt]
      exact_mod_cast h4
    obtain ⟨j, hj_mem, m, hm_mem, hp_cell⟩ :=
      absorbed_prime_in_cell hi hblk hord hnoOne hD hHlen hb2H hH1 hpP h1 h2 h3
    exact Finset.mem_biUnion.mpr ⟨j, hj_mem,
      Finset.mem_biUnion.mpr ⟨m, hm_mem, hp_cell⟩⟩
  calc (((Finset.Icc 0 ⌊t + ((b i : ℝ) - t)⌋₊).filter
          (fun (p : ℕ) => p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) ≤ t + ((b i : ℝ) - t))).card : ℝ)
      ≤ (((Finset.Ico (i + 1) r).biUnion
          (fun j => (multSet a b i j D).biUnion (absorbCell a b i j))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.Ico (i + 1) r,
          (((multSet a b i j D).biUnion (absorbCell a b i j)).card : ℝ) := by
        have h := Finset.card_biUnion_le (s := Finset.Ico (i + 1) r)
          (t := fun j => (multSet a b i j D).biUnion (absorbCell a b i j))
        exact_mod_cast h
    _ ≤ ∑ j ∈ Finset.Ico (i + 1) r,
          (4 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact absorption_capacity hi hblk hord hU hB hD hD1 hθ hHθ hHlen hb2H hH0
          hj.1 hj.2
    _ = ((Finset.Ico (i + 1) r).card : ℝ) *
          (4 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * (4 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) := by
        apply mul_le_mul_of_nonneg_right _ h4BH
        have hcard : (Finset.Ico (i + 1) r).card ≤ r := by
          rw [Nat.card_Ico]; omega
        exact_mod_cast hcard

/-- L8 (one-step compression). If every later block has length at most `H`
(where `H ≥ 2 * max X0 (D ^ θ)`), then block `i` has length at most `K * H`
with `K = 2 + 8 * B * r / (c * (2 * θ - 1))`. Case split: if `bᵢ < 2H` the
bound is trivial; otherwise count the large primes of the upper half of block
`i` from below (L7) and from above (placement + L5). -/
theorem one_step_compression {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hnoOne : ∀ p : ℕ, p.Prime →
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p ≠ 1)
    {B c θ X0 D H : ℝ} (hU : UpperPrimeBound B) (hB : 0 < B)
    (hL : LowerPrimeBound c θ X0) (hc : 0 < c)
    (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hHθ : D ^ θ ≤ H) (hH0 : 2 * max X0 (D ^ θ) ≤ H)
    (hHlen : ∀ j, i < j → j < r → (b j : ℝ) - (a j : ℝ) + 1 ≤ H) :
    ((b i - a i + 1 : ℕ) : ℝ) ≤
      (2 + 8 * B * (r : ℝ) / (c * (2 * θ - 1))) * H := by
  set K := 2 + 8 * B * (r : ℝ) / (c * (2 * θ - 1)) with hKdef
  set H₀ := max X0 (D ^ θ) with hH₀def
  have hDθ1 : (1:ℝ) < D ^ θ := Real.one_lt_rpow hD1 (by linarith)
  have hH₀1 : (1:ℝ) < H₀ := by
    have h1 : D ^ θ ≤ H₀ := le_max_right _ _
    linarith
  have hHpos : (0:ℝ) < H := by linarith [hH0, hH₀1]
  have hH1 : (1:ℝ) ≤ H := by linarith [hH0, hH₀1]
  have hH2 : (2:ℝ) ≤ H := by linarith [hH0, hH₀1]
  have h2θ1 : (0:ℝ) < 2 * θ - 1 := by linarith
  have hK2 : (2:ℝ) ≤ K := by
    have hnonneg : (0:ℝ) ≤ 8 * B * (r : ℝ) / (c * (2 * θ - 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hB)) (Nat.cast_nonneg r))
        (le_of_lt (mul_pos hc (by linarith [hθ])))
    rw [hKdef]; linarith
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hKexpand : K * H = 2 * H + 8 * B * (r : ℝ) * H / (c * (2 * θ - 1)) := by
    have hne : c * (2 * θ - 1) ≠ 0 := ne_of_gt (by positivity)
    rw [hKdef]
    field_simp
  have hab : (a i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast (hblk i hi).2
  have hlen_le : ((b i - a i + 1 : ℕ) : ℝ) ≤ (b i : ℝ) := by
    rw [blockLen_cast (fun k hk => (hblk k hk).2) hi]
    have h1 : (1:ℝ) ≤ (a i : ℝ) := by exact_mod_cast (hblk i hi).1
    linarith
  by_cases hb2H : 2 * H ≤ (b i : ℝ)
  · -- Counting case: `bᵢ ≥ 2H`, so L6 applies and the log denominator is
    -- bounded below by `(2θ - 1) * log D`.
    have hlog6 := log_denominator_lower hD1 hθ hHθ hb2H
    have hblog : (b i : ℝ) ≤ D := hD i hi
    have hbi1 : (1:ℝ) < (b i : ℝ) := by linarith [hb2H, hH2]
    have hlogb : Real.log (b i : ℝ) ≤ Real.log D :=
      Real.log_le_log (by linarith) hblog
    have hlogbpos : (0:ℝ) < Real.log (b i : ℝ) := Real.log_pos hbi1
    by_cases hA : (a i : ℝ) ≤ (b i : ℝ) / 2
    · -- Case A: the upper half `(bᵢ/2, bᵢ]` is counted.
      by_cases hX0 : X0 ≤ (b i : ℝ) / 2
      · by_cases hpow : ((b i : ℝ) / 2) ^ θ ≤ (b i : ℝ) / 2
        · -- Main counting subcase.
          have hpow' : ((b i : ℝ) / 2) ^ θ ≤ (b i : ℝ) - (b i : ℝ) / 2 := by
            have hsub : (b i : ℝ) - (b i : ℝ) / 2 = (b i : ℝ) / 2 := by ring
            rwa [hsub]
          have hlow : c * ((b i : ℝ) - (b i : ℝ) / 2) / Real.log (b i : ℝ) ≤
              (primeCount ((b i : ℝ) / 2) ((b i : ℝ) - (b i : ℝ) / 2) : ℝ) :=
            lower_prime_count hL hX0 hpow' (by linarith)
          have hup : (primeCount ((b i : ℝ) / 2) ((b i : ℝ) - (b i : ℝ) / 2) : ℝ) ≤
              (r : ℝ) * (4 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) :=
            prime_count_le_capacity hi hblk hord hnoOne hU hB hD hD1 hθ hHθ hHlen hb2H
              hHpos (le_refl _) (by linarith : (b i : ℝ) / 2 ≤ (b i : ℝ)) hA
          have hcomb : c * ((b i : ℝ) - (b i : ℝ) / 2) / Real.log D ≤
              (r : ℝ) * (4 * B * H) / ((2 * θ - 1) * Real.log D) :=
            combine_bounds (mul_nonneg (le_of_lt hc) (by linarith)) hB hHpos hD1 hθ
              hlogbpos hlogb hlog6.2 hlow hup
          have hstep2 := clear_log_denominator hθ hD1 hcomb
          have hbi_le : (b i : ℝ) ≤ 8 * B * (r : ℝ) * H / (c * (2 * θ - 1)) := by
            have hcne : (0:ℝ) < c * (2 * θ - 1) := by positivity
            rw [le_div_iff₀ hcne]
            have h8 : (b i : ℝ) * (c * (2 * θ - 1)) =
                2 * (c * ((b i : ℝ) - (b i : ℝ) / 2) * (2 * θ - 1)) := by ring
            rw [h8]
            linarith [hstep2]
          calc ((b i - a i + 1 : ℕ) : ℝ) ≤ (b i : ℝ) := hlen_le
            _ ≤ 8 * B * (r : ℝ) * H / (c * (2 * θ - 1)) := hbi_le
            _ ≤ K * H := by
                rw [hKexpand]
                linarith [hHpos]
        · -- `(bᵢ/2)^θ > bᵢ/2` forces `bᵢ < 2 ≤ H`.
          have hb1 : (b i : ℝ) < 2 := by
            by_contra hcon
            push Not at hcon
            have hle : ((b i : ℝ) / 2) ^ θ ≤ (b i : ℝ) / 2 := by
              have h1 : (1:ℝ) ≤ (b i : ℝ) / 2 := by linarith
              calc ((b i : ℝ) / 2) ^ θ ≤ ((b i : ℝ) / 2) ^ (1:ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
                _ = (b i : ℝ) / 2 := Real.rpow_one _
            exact hpow hle
          calc ((b i - a i + 1 : ℕ) : ℝ) ≤ (b i : ℝ) := hlen_le
            _ ≤ H := by linarith [hb1, hH2]
            _ ≤ K * H := le_mul_of_one_le_left (le_of_lt hHpos) hK1
      · -- `X0 > bᵢ/2`, so `bᵢ < 2X0 ≤ 2H₀ ≤ H`.
        calc ((b i - a i + 1 : ℕ) : ℝ) ≤ (b i : ℝ) := hlen_le
          _ ≤ H := by
              have h1 : X0 ≤ H₀ := le_max_left _ _
              linarith [hX0, hH0]
          _ ≤ K * H := le_mul_of_one_le_left (le_of_lt hHpos) hK1
    · -- Case B: `bᵢ/2 < aᵢ`, so the counted interval is `(aᵢ, bᵢ]`.
      have hBcase : (b i : ℝ) / 2 < (a i : ℝ) := by linarith
      by_cases hX0 : X0 ≤ (a i : ℝ)
      · by_cases hpow : (a i : ℝ) ^ θ ≤ (b i : ℝ) - (a i : ℝ)
        · by_cases hba0 : (b i : ℝ) - (a i : ℝ) ≤ 0
          · -- Degenerate: the block has length at most 1.
            calc ((b i - a i + 1 : ℕ) : ℝ) = (b i : ℝ) - (a i : ℝ) + 1 :=
                  blockLen_cast (fun k hk => (hblk k hk).2) hi
              _ ≤ 2 * H₀ := by linarith [hba0, hH₀1]
              _ ≤ H := hH0
              _ ≤ K * H := le_mul_of_one_le_left (le_of_lt hHpos) hK1
          · -- Main counting subcase.
            have hlow : c * ((b i : ℝ) - (a i : ℝ)) / Real.log (b i : ℝ) ≤
                (primeCount (a i : ℝ) ((b i : ℝ) - (a i : ℝ)) : ℝ) :=
              lower_prime_count hL hX0 hpow (by linarith)
            have hup : (primeCount (a i : ℝ) ((b i : ℝ) - (a i : ℝ)) : ℝ) ≤
                (r : ℝ) * (4 * B * H / Real.log (H * (b i : ℝ) / (2 * D))) :=
              prime_count_le_capacity hi hblk hord hnoOne hU hB hD hD1 hθ hHθ hHlen hb2H
                hHpos (le_of_lt hBcase) hab (le_refl _)
            have hcomb : c * ((b i : ℝ) - (a i : ℝ)) / Real.log D ≤
                (r : ℝ) * (4 * B * H) / ((2 * θ - 1) * Real.log D) :=
              combine_bounds (mul_nonneg (le_of_lt hc) (by linarith)) hB hHpos hD1 hθ
                hlogbpos hlogb hlog6.2 hlow hup
            have hstep2 := clear_log_denominator hθ hD1 hcomb
            have hlen_le2 : (b i : ℝ) - (a i : ℝ) ≤
                4 * B * (r : ℝ) * H / (c * (2 * θ - 1)) := by
              have hcne : (0:ℝ) < c * (2 * θ - 1) := by positivity
              rw [le_div_iff₀ hcne]
              have h8 : ((b i : ℝ) - (a i : ℝ)) * (c * (2 * θ - 1)) =
                  c * ((b i : ℝ) - (a i : ℝ)) * (2 * θ - 1) := by ring
              rw [h8]
              linarith [hstep2]
            calc ((b i - a i + 1 : ℕ) : ℝ) = (b i : ℝ) - (a i : ℝ) + 1 :=
                  blockLen_cast (fun k hk => (hblk k hk).2) hi
              _ ≤ 4 * B * (r : ℝ) * H / (c * (2 * θ - 1)) + 1 := by linarith [hlen_le2]
              _ ≤ K * H := by
                  rw [hKexpand]
                  have hX0' : (0:ℝ) ≤ 4 * B * (r : ℝ) * H / (c * (2 * θ - 1)) := by
                    positivity
                  have hX : 8 * B * (r : ℝ) * H / (c * (2 * θ - 1)) =
                      2 * (4 * B * (r : ℝ) * H / (c * (2 * θ - 1))) := by ring
                  linarith [hH1, hX0', hX]
        · -- `aᵢ^θ > bᵢ - aᵢ`, so the length is `< aᵢ^θ + 1 ≤ H₀ + 1 ≤ 2H₀ ≤ H`.
          have hle2 : (a i : ℝ) ^ θ ≤ D ^ θ := by
            apply Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ (a i : ℝ)) _ _
            · linarith [hD i hi]
            · linarith
          calc ((b i - a i + 1 : ℕ) : ℝ) = (b i : ℝ) - (a i : ℝ) + 1 :=
                blockLen_cast (fun k hk => (hblk k hk).2) hi
            _ ≤ H := by
                have h1 : D ^ θ ≤ H₀ := le_max_right _ _
                linarith [hpow, hle2, hH₀1, hH0]
            _ ≤ K * H := le_mul_of_one_le_left (le_of_lt hHpos) hK1
      · -- `X0 > aᵢ`, so `bᵢ < 2aᵢ < 2X0 ≤ 2H₀ ≤ H`.
        calc ((b i - a i + 1 : ℕ) : ℝ) ≤ (b i : ℝ) := hlen_le
          _ ≤ H := by
              have h1 : X0 ≤ H₀ := le_max_left _ _
              linarith [hX0, hBcase, hH0]
          _ ≤ K * H := le_mul_of_one_le_left (le_of_lt hHpos) hK1
  · -- Trivial case: `bᵢ < 2H`, so the length is `< 2H ≤ K * H`.
    have hKH : 2 * H ≤ K * H := mul_le_mul_of_nonneg_right hK2 (le_of_lt hHpos)
    linarith [hlen_le, hKH]

/-! ## L9: the final compression theorem -/

/-- The last block has no later block to absorb its large primes, so its
length is at most `2 * max X0 (D ^ θ)`: a large prime in its upper half would
have to exist (L7) and simultaneously could not exist (absorption needs a
later block). -/
theorem last_block_length_le {r : ℕ} {a b : ℕ → ℕ} {i : ℕ} (hi : i < r)
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hnoOne : ∀ p : ℕ, p.Prime →
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p ≠ 1)
    {c θ X0 D : ℝ} (hL : LowerPrimeBound c θ X0) (hc : 0 < c)
    (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hlast : i + 1 = r) :
    ((b i - a i + 1 : ℕ) : ℝ) ≤ 2 * max X0 (D ^ θ) := by
  set H₀ := max X0 (D ^ θ) with hH₀def
  have hDθ1 : (1:ℝ) < D ^ θ := Real.one_lt_rpow hD1 (by linarith)
  have hH₀1 : (1:ℝ) < H₀ := by
    have h1 : D ^ θ ≤ H₀ := le_max_right _ _
    linarith
  have hnop : ∀ p : ℕ, p.Prime → (b i : ℝ) / 2 < (p : ℝ) → (p : ℝ) ≤ (b i : ℝ) →
      (a i : ℝ) ≤ (p : ℝ) → False := by
    intro p hp h1 h2 h3
    have h1n : b i / 2 < p := by
      have h2n : b i < 2 * p := by
        have h4 : (b i : ℝ) < 2 * (p : ℝ) := by linarith
        exact_mod_cast h4
      omega
    have h2n : p ≤ b i := by exact_mod_cast h2
    have h3n : a i ≤ p := by exact_mod_cast h3
    obtain ⟨j, hij, hjr, -⟩ := largePrime_absorbed hi hblk hord hnoOne hp h1n h2n h3n
    omega
  by_cases hb : (b i : ℝ) < 2 * H₀
  · calc ((b i - a i + 1 : ℕ) : ℝ) = (b i : ℝ) - (a i : ℝ) + 1 :=
        blockLen_cast (fun k hk => (hblk k hk).2) hi
      _ ≤ (b i : ℝ) := by
        have h1 : (1:ℝ) ≤ (a i : ℝ) := by exact_mod_cast (hblk i hi).1
        linarith
      _ ≤ 2 * H₀ := le_of_lt hb
  · push Not at hb
    by_cases hA : (a i : ℝ) ≤ (b i : ℝ) / 2
    · by_cases hX0 : X0 ≤ (b i : ℝ) / 2
      · by_cases hpow : ((b i : ℝ) / 2) ^ θ ≤ (b i : ℝ) / 2
        · exfalso
          have hpow' : ((b i : ℝ) / 2) ^ θ ≤ (b i : ℝ) - (b i : ℝ) / 2 := by
            have hsub : (b i : ℝ) - (b i : ℝ) / 2 = (b i : ℝ) / 2 := by ring
            rwa [hsub]
          have h := lower_prime_count hL hX0 hpow' (by linarith)
          have hpos : (0:ℝ) <
              (primeCount ((b i : ℝ) / 2) ((b i : ℝ) - (b i : ℝ) / 2) : ℝ) := by
            have hbi1 : (1:ℝ) < (b i : ℝ) := by linarith [hb, hH₀1]
            have h1 : (0:ℝ) < c * ((b i : ℝ) - (b i : ℝ) / 2) / Real.log (b i : ℝ) := by
              apply div_pos (mul_pos hc (by linarith)) (Real.log_pos hbi1)
            linarith
          have hposN : 0 < primeCount ((b i : ℝ) / 2) ((b i : ℝ) - (b i : ℝ) / 2) := by
            exact_mod_cast hpos
          unfold primeCount at hposN
          rw [Finset.card_pos] at hposN
          obtain ⟨p, hp⟩ := hposN
          rw [mem_primeCountFinset] at hp
          obtain ⟨hpP, hpt, hpb⟩ := hp
          have hpb' : (p : ℝ) ≤ (b i : ℝ) := by
            have h4 : (b i : ℝ) / 2 + ((b i : ℝ) - (b i : ℝ) / 2) = (b i : ℝ) := by ring
            rwa [h4] at hpb
          have h3 : (a i : ℝ) ≤ (p : ℝ) := by linarith [hA, hpt]
          exact hnop p hpP hpt hpb' h3
        · -- `(bᵢ/2)^θ > bᵢ/2` forces `bᵢ < 2`, contradicting `bᵢ ≥ 2H₀ > 2`.
          have hb1 : (b i : ℝ) < 2 := by
            by_contra hcon
            push Not at hcon
            have hle : ((b i : ℝ) / 2) ^ θ ≤ (b i : ℝ) / 2 := by
              have h1 : (1:ℝ) ≤ (b i : ℝ) / 2 := by linarith
              calc ((b i : ℝ) / 2) ^ θ ≤ ((b i : ℝ) / 2) ^ (1:ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
                _ = (b i : ℝ) / 2 := Real.rpow_one _
            linarith [hpow]
          linarith [hb, hb1, hH₀1]
      · -- `X0 > bᵢ/2`, so `bᵢ < 2X0 ≤ 2H₀`, contradicting `hb`.
        have h1 : X0 ≤ H₀ := le_max_left _ _
        linarith
    · have hBcase : (b i : ℝ) / 2 < (a i : ℝ) := by linarith
      by_cases hX0 : X0 ≤ (a i : ℝ)
      · by_cases hpow : (a i : ℝ) ^ θ ≤ (b i : ℝ) - (a i : ℝ)
        · by_cases hba0 : (b i : ℝ) - (a i : ℝ) ≤ 0
          · calc ((b i - a i + 1 : ℕ) : ℝ) = (b i : ℝ) - (a i : ℝ) + 1 :=
                blockLen_cast (fun k hk => (hblk k hk).2) hi
              _ ≤ 2 * H₀ := by linarith [hba0, hH₀1]
          · exfalso
            have h := lower_prime_count hL hX0 hpow (by linarith)
            have hpos : (0:ℝ) <
                (primeCount (a i : ℝ) ((b i : ℝ) - (a i : ℝ)) : ℝ) := by
              have hbi1 : (1:ℝ) < (b i : ℝ) := by linarith [hb, hH₀1]
              have hba : (0:ℝ) < (b i : ℝ) - (a i : ℝ) := by linarith
              have h1 : (0:ℝ) < c * ((b i : ℝ) - (a i : ℝ)) / Real.log (b i : ℝ) := by
                apply div_pos (mul_pos hc hba) (Real.log_pos hbi1)
              linarith
            have hposN : 0 < primeCount (a i : ℝ) ((b i : ℝ) - (a i : ℝ)) := by
              exact_mod_cast hpos
            unfold primeCount at hposN
            rw [Finset.card_pos] at hposN
            obtain ⟨p, hp⟩ := hposN
            rw [mem_primeCountFinset] at hp
            obtain ⟨hpP, hpt, hpb⟩ := hp
            have hpb' : (p : ℝ) ≤ (b i : ℝ) := by
              have h4 : (a i : ℝ) + ((b i : ℝ) - (a i : ℝ)) = (b i : ℝ) := by ring
              rwa [h4] at hpb
            have h1 : (b i : ℝ) / 2 < (p : ℝ) := by linarith [hpt]
            have h3 : (a i : ℝ) ≤ (p : ℝ) := by linarith [hpt]
            exact hnop p hpP h1 hpb' h3
        · -- `aᵢ^θ > bᵢ - aᵢ`, so the length is `< aᵢ^θ + 1 ≤ H₀ + 1 ≤ 2H₀`.
          have hle2 : (a i : ℝ) ^ θ ≤ D ^ θ :=
            Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ (a i : ℝ))
              (by have h1 : (a i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast (hblk i hi).2
                  linarith [hD i hi])
              (by linarith : (0:ℝ) ≤ θ)
          calc ((b i - a i + 1 : ℕ) : ℝ) = (b i : ℝ) - (a i : ℝ) + 1 :=
                blockLen_cast (fun k hk => (hblk k hk).2) hi
            _ ≤ 2 * H₀ := by
                have h1 : D ^ θ ≤ H₀ := le_max_right _ _
                linarith [hpow, hle2, hH₀1]
      · -- `X0 > aᵢ`, so `bᵢ < 2aᵢ < 2X0 ≤ 2H₀`, contradicting `hb`.
        have h1 : X0 ≤ H₀ := le_max_left _ _
        linarith

/-- L9 (final compression theorem). In a configuration with no valuation-one prime of `r`
blocks, every block has length at most `max X0 (D ^ θ) * K ^ r` with
`K = 2 + 8 * B * r / (c * (2 * θ - 1))`, conditional on the two analytic
Props (`UpperPrimeBound B`, `LowerPrimeBound c θ X0`) and the endpoint bound
`D`. The proof is reverse induction: the last block is at most `2 * H₀`
(`last_block_length_le`), and each earlier block is at most `K` times the
bound for the blocks after it (`one_step_compression`). -/
theorem global_length_compression_no_singletons {r : ℕ} {a b : ℕ → ℕ}
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hnoOne : ∀ p : ℕ, p.Prime →
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)).factorization p ≠ 1)
    {B c θ X0 D : ℝ} (hU : UpperPrimeBound B) (hB : 0 < B)
    (hL : LowerPrimeBound c θ X0) (hc : 0 < c)
    (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hr : 1 ≤ r) :
    ∀ j < r, ((b j - a j + 1 : ℕ) : ℝ) ≤
      max X0 (D ^ θ) * (2 + 8 * B * (r : ℝ) / (c * (2 * θ - 1))) ^ r := by
  set K := 2 + 8 * B * (r : ℝ) / (c * (2 * θ - 1)) with hKdef
  set H₀ := max X0 (D ^ θ) with hH₀def
  have hDθ1 : (1:ℝ) < D ^ θ := Real.one_lt_rpow hD1 (by linarith)
  have hH₀1 : (1:ℝ) < H₀ := by
    have h1 : D ^ θ ≤ H₀ := le_max_right _ _
    linarith
  have hK2 : (2:ℝ) ≤ K := by
    have hnonneg : (0:ℝ) ≤ 8 * B * (r : ℝ) / (c * (2 * θ - 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hB)) (Nat.cast_nonneg r))
        (le_of_lt (mul_pos hc (by linarith [hθ])))
    rw [hKdef]; linarith
  have hK1 : (1:ℝ) ≤ K := by linarith
  -- Strong induction on `k = r - i`: the claim for blocks at distance `k`.
  have key : ∀ k, ∀ i, i + k = r → i < r →
      ((b i - a i + 1 : ℕ) : ℝ) ≤ 2 * H₀ * K ^ (k - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik hi
      by_cases hk1 : k = 1
      · subst hk1
        have hlast : i + 1 = r := hik
        have hbase := last_block_length_le hi hblk hord hnoOne hL hc hθ hθ1 hD hD1 hlast
        have hrw : (1 : ℕ) - 1 = 0 := rfl
        rw [hrw, pow_zero, mul_one]
        exact hbase
      · have hk2 : 2 ≤ k := by omega
        set H := 2 * H₀ * K ^ (k - 1 - 1) with hHdef
        have hHlen : ∀ j, i < j → j < r → (b j : ℝ) - (a j : ℝ) + 1 ≤ H := by
          intro j hij hjr
          have hk' : r - j < k := by omega
          have hih := ih (r - j) hk' j (by omega) hjr
          have hexp : r - j - 1 ≤ k - 1 - 1 := by omega
          have hpow : K ^ (r - j - 1) ≤ K ^ (k - 1 - 1) :=
            pow_le_pow_right₀ hK1 hexp
          have hlen : ((b j - a j + 1 : ℕ) : ℝ) = (b j : ℝ) - (a j : ℝ) + 1 :=
            blockLen_cast (fun k hk => (hblk k hk).2) hjr
          have hih' : (b j : ℝ) - (a j : ℝ) + 1 ≤ 2 * H₀ * K ^ (r - j - 1) := by
            rw [← hlen]
            exact hih
          calc (b j : ℝ) - (a j : ℝ) + 1 ≤ 2 * H₀ * K ^ (r - j - 1) := hih'
            _ ≤ 2 * H₀ * K ^ (k - 1 - 1) := by
                apply mul_le_mul_of_nonneg_left hpow (by linarith : (0:ℝ) ≤ 2 * H₀)
            _ = H := rfl
        have hHθ : D ^ θ ≤ H := by
          have h1 : D ^ θ ≤ H₀ := le_max_right _ _
          have h2 : (1:ℝ) ≤ K ^ (k - 1 - 1) := one_le_pow₀ hK1
          have h3 : (2:ℝ) * H₀ ≤ H := by
            rw [hHdef]
            calc (2:ℝ) * H₀ = 2 * H₀ * 1 := by ring
              _ ≤ 2 * H₀ * K ^ (k - 1 - 1) := by
                  apply mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 2 * H₀)
          linarith
        have hH0 : 2 * max X0 (D ^ θ) ≤ H := by
          have h2 : (1:ℝ) ≤ K ^ (k - 1 - 1) := one_le_pow₀ hK1
          rw [hHdef]
          calc (2:ℝ) * H₀ = 2 * H₀ * 1 := by ring
            _ ≤ 2 * H₀ * K ^ (k - 1 - 1) := by
                apply mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 2 * H₀)
        have hstep := one_step_compression hi hblk hord hnoOne hU hB hL hc hθ hθ1 hD hD1
          hHθ hH0 hHlen
        have hexp : k - 1 = (k - 1 - 1) + 1 := by omega
        rw [hexp, pow_succ]
        calc ((b i - a i + 1 : ℕ) : ℝ) ≤ K * H := hstep
          _ = 2 * H₀ * (K ^ (k - 1 - 1) * K) := by rw [hHdef]; ring
  intro j hj
  have hkey := key (r - j) j (by omega) hj
  have h1 : K ^ (r - j - 1) ≤ K ^ (r - 1) := pow_le_pow_right₀ hK1 (by omega)
  have h2 : (2:ℝ) * H₀ * K ^ (r - 1) ≤ H₀ * K ^ r := by
    have hrw : r = (r - 1) + 1 := by omega
    rw [hrw, pow_succ]
    have h3 : (0:ℝ) ≤ H₀ * K ^ (r - 1) :=
      mul_nonneg (by linarith : (0:ℝ) ≤ H₀)
        (pow_nonneg (by linarith : (0:ℝ) ≤ K) _)
    calc (2:ℝ) * H₀ * K ^ (r - 1) = (H₀ * K ^ (r - 1)) * 2 := by ring
      _ ≤ (H₀ * K ^ (r - 1)) * K := mul_le_mul_of_nonneg_left hK2 h3
      _ = H₀ * (K ^ (r - 1) * K) := by ring
  calc ((b j - a j + 1 : ℕ) : ℝ) ≤ 2 * H₀ * K ^ (r - j - 1) := hkey
    _ ≤ 2 * H₀ * K ^ (r - 1) := by
        apply mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * H₀)
    _ ≤ H₀ * K ^ r := h2

/-- Every natural perfect power of exponent greater than one has no
prime of valuation one. -/
theorem perfect_power_no_singleton {N : ℕ} (hpower : ∃ m q : ℕ, 1 < q ∧ N = m ^ q) :
    ∀ p : ℕ, p.Prime → N.factorization p ≠ 1 := by
  obtain ⟨m, q, hq, hm⟩ := hpower
  intro p _hp hOne
  have hdiv : q ∣ N.factorization p := by
    rw [hm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right q _
  rw [hOne] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hdiv
  omega

/-- Batch 4: the same compression applies to every perfect power,
uniformly over all exponents greater than one. -/
theorem global_length_compression_perfect_power {r : ℕ} {a b : ℕ → ℕ}
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hpower : ∃ m q : ℕ, 1 < q ∧
      (∏ j ∈ Finset.range r, blockProd (a j) (b j)) = m ^ q)
    {B c θ X0 D : ℝ} (hU : UpperPrimeBound B) (hB : 0 < B)
    (hL : LowerPrimeBound c θ X0) (hc : 0 < c)
    (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hr : 1 ≤ r) :
    ∀ j < r, ((b j - a j + 1 : ℕ) : ℝ) ≤
      max X0 (D ^ θ) * (2 + 8 * B * (r : ℝ) / (c * (2 * θ - 1))) ^ r := by
  exact global_length_compression_no_singletons hblk hord
    (perfect_power_no_singleton hpower) hU hB hL hc hθ hθ1 hD hD1 hr

/-- Compatibility with the original square-product compression theorem. -/
theorem global_length_compression {r : ℕ} {a b : ℕ → ℕ}
    (hblk : ∀ j < r, 1 ≤ a j ∧ a j ≤ b j)
    (hord : ∀ j, j + 1 < r → b j < a (j + 1))
    (hsq : ∃ m, (∏ j ∈ Finset.range r, blockProd (a j) (b j)) = m ^ 2)
    {B c θ X0 D : ℝ} (hU : UpperPrimeBound B) (hB : 0 < B)
    (hL : LowerPrimeBound c θ X0) (hc : 0 < c)
    (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hD : ∀ k < r, (b k : ℝ) ≤ D) (hD1 : 1 < D)
    (hr : 1 ≤ r) :
    ∀ j < r, ((b j - a j + 1 : ℕ) : ℝ) ≤
      max X0 (D ^ θ) * (2 + 8 * B * (r : ℝ) / (c * (2 * θ - 1))) ^ r := by
  obtain ⟨m, hm⟩ := hsq
  exact global_length_compression_perfect_power hblk hord
    ⟨m, 2, by decide, hm⟩ hU hB hL hc hθ hθ1 hD hD1 hr

#print axioms perfect_power_no_singleton
#print axioms global_length_compression_no_singletons
#print axioms global_length_compression_perfect_power
#print axioms global_length_compression

#print axioms prime_valuation_eq_one_add_tail
#print axioms prime_tail_demand
#print axioms short_block_valuation_le_one
#print axioms exponent_le_suffix_capacity

end Erdos930Compression
