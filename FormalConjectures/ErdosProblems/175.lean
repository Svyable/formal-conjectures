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
# Erdős Problem 175

*References:*
- [erdosproblems.com/175](https://www.erdosproblems.com/175)
- [Gu04] Guy, Richard K., *Unsolved problems in number theory* (2004), B33.
- [Sa85] A. Sárközy, *On divisors of binomial coefficients, I*, J. Number Theory 20
  (1985), 70–80.
- [GrRa96] A. Granville and O. Ramaré, *Explicit bounds on exponential sums and the scarcity
  of squarefree binomial coefficients*, Mathematika 43 (1996), 73–107.
- [Ve95] G. Velammal, *Is the binomial coefficient $\binom{2n}{n}$ square free?*,
  Hardy-Ramanujan Journal 18 (1995), 23–45.

Sárközy proved the assertion for all sufficiently large `n`; Granville--Ramaré and Velammal
independently proved the full range `n ≥ 5`.
-/

@[expose] public section

namespace Erdos175

set_option linter.style.formal_proof_palomar false in
/--
Show that, for any $n\geq 5$, the binomial coefficient $\binom{2n}{n}$ is not squarefree.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos175.lean#L678"]
theorem erdos_175 (n : ℕ) (hn : 5 ≤ n) :
    ¬ Squarefree ((2 * n).choose n) := by
  sorry

/--
It remains open whether $f(n) \gg \log n$ for all $n$, where $f(n)$ is the largest
exponent of a prime power dividing $\binom{2n}{n}$.
-/
@[category research open, question, AMS 11]
theorem erdos_175.variants.logarithmic :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      ∃ p k : ℕ, p.Prime ∧ p ^ k ∣ (2 * n).choose n ∧ c * Real.log n ≤ k := by
  sorry

/--
The largest $n$ known for which $\binom{2n}{n}$ is not divisible by the square of an odd
prime is $n=786$ (found by Levine). Guy [Gu04] reports that Erdős 'feels sure that there
are no larger such $n
theorem erdos_175.variants.odd_prime_square (n : ℕ) (hn : 786 < n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ^ 2 ∣ (2 * n).choose n := by
  sorry

end Erdos175
.

Granville and Ramaré [GrRa96, Theorem 1* and the following paragraph] confirm
that $786$ is the largest such $n$.
-/
@[category research solved, AMS 11]
theorem erdos_175.variants.odd_prime_square (n : ℕ) (hn : 786 < n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ^ 2 ∣ (2 * n).choose n := by
  sorry

end Erdos175
