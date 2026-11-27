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
# Erdős Problem 404

*References:*
- [erdosproblems.com/404](https://www.erdosproblems.com/404)
- [Li76] Lin, S., Bell Laboratories internal memorandum.
-/

@[expose] public section

namespace Erdos404

open Filter Nat

/--
The exponents `k` such that `p ^ k` divides `a₁! + ⋯ + a_n!` for some `a = a₁ < ⋯ < a_n`.
The finite set `A` is `{a₁, …, a_n}`, with least element `a`.
-/
def exponents (a p : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, IsLeast (A : Set ℕ) a ∧ p ^ k ∣ ∑ x ∈ A, x !}

/-- Taking `A = {a}` shows that every `k` with `p ^ k ∣ a !` is an exponent. -/
@[category test, AMS 11]
theorem mem_exponents_singleton (a p k : ℕ) (h : p ^ k ∣ a !) : k ∈ exponents a p :=
  ⟨{a}, ⟨by simp, by simp⟩, by simpa using h⟩

/-- Taking `A = {a}` shows that `0` is always an exponent. -/
@[category test, AMS 11]
theorem zero_mem_exponents (a p : ℕ) : 0 ∈ exponents a p :=
  mem_exponents_singleton a p 0 (by simp)

/-- The set of pairs `(a, p)` for which the exponent set is bounded is unknown. -/
def erdos_404.answer : Set (ℕ × ℕ) := sorry

/--
For which integers $a\geq 1$ and primes $p$ is there a finite upper bound on those $k$ such that
there are $a=a_1<\cdots<a_n$ with
$$p^k \mid (a_1!+\cdots+a_n!)?$$
If $f(a,p)$ is the greatest such $k$, how does this function behave?
-/
@[category research open, question value, AMS 11]
theorem erdos_404 :
    {x : ℕ × ℕ | 1 ≤ x.1 ∧ x.2.Prime ∧ BddAbove (exponents x.1 x.2)} = erdos_404.answer := by
  sorry

/--
Is there a prime $p$ and an infinite sequence $a_1<a_2<\cdots$ such that, if $p^{m_k}$ is the
highest power of $p$ dividing $\sum_{i\leq k}a_i!$, then $m_k\to \infty$?
-/
@[category research open, question, AMS 11]
theorem erdos_404.variants.sequence :
    ∃ p : ℕ, p.Prime ∧ ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      Tendsto (fun k => padicValNat p (∑ i ∈ Finset.range k, (a i)!)) atTop atTop := by
  sorry

end Erdos404
