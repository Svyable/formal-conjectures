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
# Erdős Problem 879

*References:*
- [erdosproblems.com/879](https://www.erdosproblems.com/879)
- Erdős and Van Lint.
-/

@[expose] public section

namespace Erdos879

open Filter

/-- A set `S` is admissible if `(a, b) = 1` for all `a ≠ b` in `S`. -/
def Admissible (S : Finset ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b

instance (S : Finset ℕ) : Decidable (Admissible S) := by
  unfold Admissible
  infer_instance

/-- The maximum of `∑_{a ∈ S} a` over admissible `S ⊆ {1, …, n}`. -/
def G (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter Admissible).sup fun S => ∑ a ∈ S, a

/-- `H(n) = ∑_{p < n} p + n π(n^{1/2})`. -/
def H (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, p + n * Nat.primeCounting (Nat.sqrt n)

/-- The admissible subsets of `{1, 2, 3, 4}` have maximal sum `8`, attained by `{1, 3, 4}`. -/
@[category test, AMS 11]
theorem G_four : G 4 = 8 := by
  decide +kernel

@[category test, AMS 11]
theorem H_four : H 4 = 9 := by
  decide +kernel

/--
Call a set $S\subseteq\{1,\ldots,n\}$ _admissible_ if $(a,b)=1$ for all $a\neq b\in S$. Define
$$G(n)=\max_{S\subseteq\{1,\ldots,n\}}\sum_{a\in S}a$$
(the maximum over admissible $S$) and
$$H(n)=\sum_{p<n}p+n\pi(n^{1/2}).$$
Is it true that $G(n)>H(n)-n^{1+o(1)}$?
-/
@[category research open, question, AMS 11]
theorem erdos_879.parts.i :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (H n : ℝ) - G n < (n : ℝ) ^ (1 + ε) := by
  sorry

end Erdos879
