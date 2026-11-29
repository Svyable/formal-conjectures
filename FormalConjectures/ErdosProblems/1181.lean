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
# Erdős Problem 1181

*Reference:* [erdosproblems.com/1181](https://www.erdosproblems.com/1181)
-/

@[expose] public section

open Filter

namespace Erdos1181

/-- Let $q(n, k)$ denote the least prime which does not divide
$\prod_{1 \le i \le k}(n + i)$. The product runs over $1 \le i \le \lfloor k \rfloor$, so `k` can
be a real number such as $\log n$. The product is nonzero, so such a prime exists. -/
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
  Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
    (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

/--
Let $q(n,k)$ denote the least prime which does not divide $\prod_{1\leq i\leq k}(n+i)$. Is it
true that there exists some $c>0$ such that, for all large $n$,
$$q(n,\log n)<(1-c)(\log n)^2?$$

This is also stated as `Erdos457.erdos_457.variants.one_sub`.
-/
@[category research open, question, AMS 11]
theorem erdos_1181 : ∃ c > (0 : ℝ),
    ∀ᶠ n in atTop, (q n (Real.log n) : ℝ) < (1 - c) * Real.log n ^ 2 := by
  sorry

/--
The upper bound $q(n,\log n)\leq (1+o(1))(\log n)^2$ follows from the fact that the product of
the primes below $q(n,k)$ is at most $\prod_{1\leq i\leq k}(n+i)$.
-/
@[category research solved, AMS 11]
theorem erdos_1181.variants.upper : ∀ ε > (0 : ℝ),
    ∀ᶠ n in atTop, (q n (Real.log n) : ℝ) ≤ (1 + ε) * Real.log n ^ 2 := by
  sorry

end Erdos1181
