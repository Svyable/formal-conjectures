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
# Erdős Problem 870

*References:*
- [erdosproblems.com/870](https://www.erdosproblems.com/870)
- [ErNa79] Erdős, P. and Nathanson, M. B. (1979).
- [Ha56] Härtter (1956).
- [Na74] Nathanson (1974).
-/

@[expose] public section

namespace Erdos870

open Filter

/-- The number of ways in which `n` can be written as a sum of at most `k` elements of `A`.
Representations are counted as multisets, so the order of the summands does not matter. -/
noncomputable def r (A : Set ℕ) (k n : ℕ) : ℕ :=
  {s : Multiset ℕ | Multiset.card s ≤ k ∧ (∀ a ∈ s, a ∈ A) ∧ s.sum = n}.ncard

/-- `4 = 2 + 2` is the only representation of `4` as a sum of at most `2` elements of `{2}`. -/
@[category test, AMS 5 11]
theorem r_singleton_two : r {2} 2 4 = 1 := by
  have : {s : Multiset ℕ | Multiset.card s ≤ 2 ∧ (∀ a ∈ s, a ∈ ({2} : Set ℕ)) ∧ s.sum = 4} =
      {({2, 2} : Multiset ℕ)} := by
    ext s
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hs, hsum⟩
      have hrep : s = Multiset.replicate (Multiset.card s) 2 := Multiset.eq_replicate.2 ⟨rfl, hs⟩
      rw [hrep] at hsum hc ⊢
      simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul] at hsum hc ⊢
      have : Multiset.card s = 2 := by omega
      simp [this]
    · rintro rfl
      simp
  rw [r, this]
  simp

/--
Let $k\geq 3$ and let $A$ be an additive basis of order $k$. Does there exist a constant
$c=c(k)>0$ such that, if $r(n)\geq c\log n$ for all large $n$, then $A$ must contain a minimal
basis of order $k$? Here $r(n)$ counts the representations of $n$ as a sum of at most $k$ elements
of $A$.
-/
@[category research open, question, AMS 5 11]
theorem erdos_870 :
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, A.IsAsymptoticAddBasisOfOrder k →
      (∀ᶠ n : ℕ in atTop, c * Real.log n ≤ r A k n) →
      ∃ B ⊆ A, B.IsAsymptoticAddBasisOfOrder k ∧
        ∀ b ∈ B, ¬ (B \ {b}).IsAsymptoticAddBasisOfOrder k := by
  sorry

end Erdos870
