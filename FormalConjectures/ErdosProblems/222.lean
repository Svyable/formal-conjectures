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
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 222: gaps between sums of two squares

Find good upper and lower bounds for the gaps between consecutive sums of two squares.
The sharp bounds remain open; the statements below record known partial results.

*References:*
- [Erdős Problem 222](https://www.erdosproblems.com/222)
- [BaCh47] R. P. Bambah and S. Chowla, *On numbers which can be expressed as a sum of two squares*.
  Proc. Nat. Inst. Sci. India (1947), 101–103.
- [Ri82] I. Richards, *On the gaps between numbers which are sums of two squares*.
  Adv. Math. 46 (1982), 1–2. [DOI](https://doi.org/10.1016/0001-8708(82)90051-2).
-/

@[expose] public section

namespace Erdos222

open Filter Asymptotics

/-- `n` is a sum of two squares of natural numbers (equivalently, of integers). -/
def IsSumTwoSq (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- The `k`-th sum of two squares, indexed from `0` (so `sumTwoSq 0 = 0`, `sumTwoSq 1 = 1`,
`sumTwoSq 2 = 2`, `sumTwoSq 3 = 4`, …). -/
noncomputable def sumTwoSq (k : ℕ) : ℕ := Nat.nth IsSumTwoSq k

/-- An explicit version of the Bambah–Chowla upper bound:
$n_{k+1} - n_k \le 2 + (64(n_k + 1))^{1/4}$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000256"]
theorem sumTwoSq_gap_le (k : ℕ) :
    ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k) ≤ 2 + (64 * ((sumTwoSq k : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
  sorry

/-- **Bambah–Chowla** (1947): $n_{k+1} - n_k \ll n_k^{1/4}$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000256"]
theorem sumTwoSq_gap_isBigO :
    (fun k => ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k)) =O[atTop]
      fun k => ((sumTwoSq k : ℝ)) ^ (1 / 4 : ℝ) := by
  sorry

/-- The gaps `n_{k+1} - n_k` between consecutive sums of two squares are unbounded. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000256"]
theorem sumTwoSq_gap_unbounded (L : ℕ) : ∃ k, L ≤ sumTwoSq (k + 1) - sumTwoSq k := by
  sorry

/-- Richards' logarithmic lower bound: for every real $c < 1/4$, there are arbitrarily large
indices $k$ at which the gap is at least $c \log n_k$. -/
@[category research solved, AMS 11]
theorem richards_lower_bound :
    ∀ c : ℝ, c < 1 / 4 →
      ∃ᶠ k in atTop, c * Real.log (sumTwoSq k) ≤ (sumTwoSq (k + 1) : ℝ) - sumTwoSq k := by
  sorry

/-- Two consecutive unit gaps occur arbitrarily late. Take an even number
$m = 2(t+1)(t+2)$, so that $2m+1=(2t+3)^2$ and
$m^2+2=(m-1)^2+(2t+3)^2$. -/
@[category textbook, AMS 11]
theorem sumTwoSq_consecutive_triples :
    ∃ᶠ k in atTop, sumTwoSq (k + 1) = sumTwoSq k + 1 ∧
      sumTwoSq (k + 2) = sumTwoSq k + 2 := by
  classical
  refine frequently_atTop.mpr fun K => ?_
  let m := 2 * (K + 1) * (K + 2)
  have h₀ : IsSumTwoSq (m ^ 2) := ⟨m, 0, by simp⟩
  have h₁ : IsSumTwoSq (m ^ 2 + 1) := ⟨m, 1, by simp⟩
  have h₂ : IsSumTwoSq (m ^ 2 + 2) := by
    refine ⟨2 * K ^ 2 + 6 * K + 3, 2 * K + 3, ?_⟩
    unfold m
    ring
  let k := Nat.count IsSumTwoSq (m ^ 2)
  have hk : sumTwoSq k = m ^ 2 := Nat.nth_count h₀
  have hs : StrictMono (fun j : ℕ => Nat.count IsSumTwoSq (j ^ 2)) := by
    intro i j hij
    exact Nat.count_strict_mono (show IsSumTwoSq (i ^ 2) from ⟨i, 0, by simp⟩)
      (by nlinarith : i ^ 2 < j ^ 2)
  refine ⟨k, (show K ≤ m by unfold m; nlinarith).trans (hs.id_le m), ?_, ?_⟩
  · rw [hk, show k + 1 = Nat.count IsSumTwoSq (m ^ 2 + 1) from
      (Nat.count_succ_eq_succ_count_iff.mpr h₀).symm]
    exact Nat.nth_count h₁
  · have he : Nat.count IsSumTwoSq (m ^ 2 + 2) = k + 2 := by
      rw [show m ^ 2 + 2 = m ^ 2 + 1 + 1 by omega,
        Nat.count_succ_eq_succ_count_iff.mpr h₁, Nat.count_succ_eq_succ_count_iff.mpr h₀]
    rw [hk, ← he]
    exact Nat.nth_count h₂

/-- The triples are longest possible, since no sum of two squares is $3$ modulo $4$. -/
@[category textbook, AMS 11]
theorem no_four_consecutive (n : ℕ) :
    ¬ (IsSumTwoSq n ∧ IsSumTwoSq (n + 1) ∧ IsSumTwoSq (n + 2) ∧ IsSumTwoSq (n + 3)) := by
  have sq (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have avoid (x : ℕ) (hx : IsSumTwoSq x) : x % 4 ≠ 3 := by
    obtain ⟨a, b, rfl⟩ := hx
    exact (by have ha := sq a; have hb := sq b; omega)
  rintro ⟨h₀, h₁, h₂, h₃⟩
  have := avoid _ h₀
  have h := avoid _ h₁
  have h' := avoid _ h₂
  exact (by have h'' := avoid _ h₃; omega)

end Erdos222
