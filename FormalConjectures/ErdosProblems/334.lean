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
# Erdős Problem 334

*References:*
- [erdosproblems.com/334](https://www.erdosproblems.com/334)
- [Ba89] Balog, A. (1989).
-/

@[expose] public section

namespace Erdos334

open Filter

/-- A natural number `a` is `m`-smooth if it is not divisible by any prime `p > m`. -/
def IsSmooth (m a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p ≤ m

/-- The least `m` such that `n = a + b` for some positive `m`-smooth integers `a` and `b`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ IsSmooth m a ∧ IsSmooth m b}

/-- `1`, `2` and `4` are `2`-smooth, while `3` is not. -/
@[category test, AMS 11]
theorem isSmooth_examples : IsSmooth 2 4 ∧ ¬ IsSmooth 2 3 := by
  refine ⟨fun p hp hpd => ?_, fun h => ?_⟩
  · have : p ∣ 2 ^ 2 := by simpa using hpd
    exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow this))
  · have := h 3 Nat.prime_three (dvd_refl 3)
    omega

/--
Find the best function $f(n)$ such that every $n$ can be written as $n=a+b$, where $a$ and $b$ are
both $f(n)$-smooth. Here "$f(n)$-smooth" means not divisible by any prime $p>f(n)$.

It is likely that $f(n)\leq n^{o(1)}$, or even $f(n)\leq e^{O(\sqrt{\log n})}$. This is the
stronger of the two conjectured bounds.
-/
@[category research open, AMS 11]
theorem erdos_334.upper_bound :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ Real.exp (C * √(Real.log n)) := by
  sorry

/--
Balog proved that for all $\epsilon>0$,
$$f(n)\ll_\epsilon n^{\frac{4}{9\sqrt{e}}+\epsilon}.$$
-/
@[category research solved, AMS 11]
theorem erdos_334.variants.balog :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      (f n : ℝ) ≤ C * (n : ℝ) ^ (4 / (9 * √(Real.exp 1)) + ε) := by
  sorry

end Erdos334
