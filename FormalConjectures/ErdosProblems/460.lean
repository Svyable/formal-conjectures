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
# Erdős Problem 460

*References:*
- [erdosproblems.com/460](https://www.erdosproblems.com/460)
- [Er77c] Erdős, P. (1977).
- [ErGr80] Erdős, P. and Graham, R., _Old and new problems and results in combinatorial number
  theory_ (1980).
-/

@[expose] public section

namespace Erdos460

open Filter

/--
The greedy sequence for `n`: `a₀ = 0`, `a₁ = 1`, and `a_k` is the least integer `> a_{k-1}` such
that `(n - a_k, n - a_i) = 1` for all `0 ≤ i < k`.

The gcd is taken in `ℤ`, since the sequence contains integers larger than `n`.
-/
noncomputable def seq (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => sInf {m | seq n (k + 1) < m ∧
      ∀ i : Fin (k + 2), Int.gcd ((n : ℤ) - m) ((n : ℤ) - seq n i) = 1}
termination_by k => k
decreasing_by all_goals (simp_wf <;> omega)

@[category test, AMS 11]
theorem seq_zero (n : ℕ) : seq n 0 = 0 := by
  rw [seq]

@[category test, AMS 11]
theorem seq_one (n : ℕ) : seq n 1 = 1 := by
  rw [seq]

/-- For `n = 5`, the least `a₂ > 1` coprime-compatible with `5` and `4` is `2`. -/
@[category test, AMS 11]
theorem seq_five_two : seq 5 2 = 2 := by
  rw [seq]
  refine le_antisymm (Nat.sInf_le ⟨?_, ?_⟩) (le_csInf ⟨2, ?_, ?_⟩ fun m hm => ?_)
  · simp [seq_one]
  · intro i
    fin_cases i <;> simp [seq_zero, seq_one] <;> decide
  · simp [seq_one]
  · intro i
    fin_cases i <;> simp [seq_zero, seq_one] <;> decide
  · have := hm.1
    simp [seq_one] at this
    omega

/-- For `n = 5`, the next term is `4`: `3` is excluded since `(5 - 3, 5 - 1) = (2, 4) = 2`. -/
@[category test, AMS 11]
theorem seq_five_three : seq 5 3 = 4 := by
  rw [seq]
  refine le_antisymm (Nat.sInf_le ⟨?_, ?_⟩) (le_csInf ⟨4, ?_, ?_⟩ fun m hm => ?_)
  · simp [seq_five_two]
  · intro i
    fin_cases i <;> simp [seq_zero, seq_one, seq_five_two]
  · simp [seq_five_two]
  · intro i
    fin_cases i <;> simp [seq_zero, seq_one, seq_five_two]
  · obtain ⟨h1, h2⟩ := hm
    simp [seq_five_two] at h1
    by_contra h
    have : m = 3 := by omega
    subst this
    have := h2 ⟨1, by omega⟩
    simp [seq_one] at this
    exact absurd this (by decide)

/--
The sum of `1 / a_i` over those `i` with `0 < a_i < n` that satisfy the predicate `P n a_i`.
-/
noncomputable def recipSum (n : ℕ) (P : ℕ → ℕ → Prop) : ℝ :=
  open scoped Classical in
  ∑ i ∈ (Finset.range n).filter (fun i => 0 < seq n i ∧ seq n i < n ∧ P n (seq n i)),
    (1 : ℝ) / seq n i

/-- `n - a` is divisible by some prime `p ≤ a`. -/
def HasSmallPrimeFactor (n a : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ (p : ℤ) ∣ (n : ℤ) - a

/--
Let $a_0=0$ and $a_1=1$. For $k\geq 2$, let $a_k$ be the least integer $>a_{k-1}$ such that
$(n-a_k,n-a_i)=1$ for all $0\leq i<k$. Is it true that
$$\sum_{0<a_i<n}\frac{1}{a_i}\to \infty$$
as $n\to \infty$?
-/
@[category research open, question, AMS 11]
theorem erdos_460 :
    Tendsto (fun n => recipSum n fun _ _ => True) atTop atTop := by
  sorry

/--
Does the same hold if the sum is restricted to those $i$ such that $n-a_i$ is divisible by some
prime $\leq a_i$?
-/
@[category research open, question, AMS 11]
theorem erdos_460.variants.small_prime_factor :
    Tendsto (fun n => recipSum n HasSmallPrimeFactor) atTop atTop := by
  sorry

/--
Does the same hold if the sum is restricted to those $i$ such that $n-a_i$ is not divisible by any
prime $\leq a_i$?
-/
@[category research open, question, AMS 11]
theorem erdos_460.variants.no_small_prime_factor :
    Tendsto (fun n => recipSum n fun n a => ¬ HasSmallPrimeFactor n a) atTop atTop := by
  sorry

end Erdos460
