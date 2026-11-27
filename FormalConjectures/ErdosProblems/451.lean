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
# Erdős Problem 451

*References:*
- [erdosproblems.com/451](https://www.erdosproblems.com/451)
- [Er79d] Erdős, P., _Some unconventional problems in number theory_. Acta Math. Acad. Sci.
  Hungar. (1979), 71-80.
-/

@[expose] public section

namespace Erdos451

open Filter Asymptotics

/--
The smallest integer `n > 2k` such that `∏_{1 ≤ i ≤ k} (n - i)` has no prime factor in the open
interval `(k, 2k)`.
-/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m | 2 * k < m ∧ ∀ p : ℕ, p.Prime → k < p → p < 2 * k → ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (m - i)}

/-- For `k = 2`, the interval `(2, 4)` contains only `3`, and `6` is the least admissible value. -/
@[category test, AMS 11]
theorem n_two : n 2 = 6 := by
  refine le_antisymm (Nat.sInf_le ⟨by norm_num, ?_⟩) (le_csInf ⟨6, by norm_num, ?_⟩ ?_)
  · intro p hp h1 h2
    have : p = 3 := by omega
    subst this
    decide +kernel
  · intro p hp h1 h2
    have : p = 3 := by omega
    subst this
    decide +kernel
  · intro m ⟨hm, hp⟩
    by_contra h
    have : m = 5 := by omega
    subst this
    exact hp 3 Nat.prime_three (by norm_num) (by norm_num) (by decide +kernel)

/--
Estimate $n_k$, the smallest integer $n_k > 2k$ such that
$$\prod_{1\leq i\leq k}(n_k-i)$$
has no prime factor in the open interval $(k,2k)$.

Erdős and Graham prove $n_k>k^{1+c}$ for some $c>0$ and write that "no doubt much more is true".
Erdős [Er79d] writes that probably $n_k > k^d$ for every constant $d$. This is the lower bound
conjectured there.
-/
@[category research open, AMS 11]
theorem erdos_451.lower_bound : ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ d < n k := by
  sorry

/--
Estimate $n_k$, the smallest integer $n_k > 2k$ such that
$$\prod_{1\leq i\leq k}(n_k-i)$$
has no prime factor in the open interval $(k,2k)$.

Erdős [Er79d] writes that probably $n_k < e^{o(k)}$, that is, $\log n_k = o(k)$. This is the upper
bound conjectured there. The easy bound $n_k \leq \prod_{k<p<2k}p = e^{O(k)}$ is known.
-/
@[category research open, AMS 11]
theorem erdos_451.upper_bound :
    (fun k : ℕ => Real.log (n k)) =o[atTop] (fun k : ℕ => (k : ℝ)) := by
  sorry

end Erdos451
