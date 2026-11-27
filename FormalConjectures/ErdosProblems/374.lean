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
# Erdős Problem 374

*References:*
- [erdosproblems.com/374](https://www.erdosproblems.com/374)
- [ErGr76] Erdős, P. and Graham, R. L., _On products of factorials_ (1976).
- [LSS14] Luca, F., Saradha, N. and Shorey, T. N., _Squares and factorials in products of
  factorials_. Monatsh. Math. (2014).
-/

@[expose] public section

namespace Erdos374

open Filter Nat

/-- There are `a₁ < ⋯ < a_k = m` (positive integers) such that `a₁! ⋯ a_k!` is a square. -/
def FactorialSquareChain (m k : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ m ∈ A ∧ A.card = k ∧ IsSquare (∏ a ∈ A, a !)

/--
`D k` is the set of `m` such that `F(m) = k`, where `F(m)` is the minimal `k ≥ 2` such that there
are `a₁ < ⋯ < a_k = m` with `a₁! ⋯ a_k!` a square.
-/
def D (k : ℕ) : Set ℕ := {m | IsLeast {j | 2 ≤ j ∧ FactorialSquareChain m j} k}

/-- `4 ∈ D 2`, witnessed by `3! * 4! = 12 ^ 2`. -/
@[category test, AMS 11]
theorem four_mem_D_two : 4 ∈ D 2 := by
  refine ⟨⟨le_rfl, {3, 4}, ?_, ?_, ?_, 12, ?_⟩, fun j hj => hj.1⟩ <;> decide +kernel

/--
For any $m\in\mathbb{N}$, let $F(m)$ be the minimal $k\geq 2$ (if it exists) such that there are
$a_1<\cdots<a_k=m$ with $a_1!\cdots a_k!$ a square. Let $D_k=\{m : F(m)=k\}$. The question is the
order of growth of $\lvert D_k\cap\{1,\ldots,n\}\rvert$ for $3\leq k\leq 6$. For example, is it
true that $\lvert D_6\cap\{1,\ldots,n\}\rvert \gg n$?
-/
@[category research open, question, AMS 11]
theorem erdos_374 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ (D 6 ∩ Set.Icc 1 n).ncard := by
  sorry

end Erdos374
