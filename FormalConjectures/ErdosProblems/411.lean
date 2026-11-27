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
# Erdős Problem 411

*References:*
- [erdosproblems.com/411](https://www.erdosproblems.com/411)
- [St25] Steinerberger (2025).
-/

@[expose] public section

namespace Erdos411

open Filter

/-- The map `g n = n + φ(n)`. The iterate `g_k(n)` is `g^[k] n`. -/
def g (n : ℕ) : ℕ := n + n.totient

@[category test, AMS 11]
theorem g_ten : g 10 = 14 := by
  decide +kernel

/-- The set of pairs `(n, r)` with `g_{k+r}(n) = 2 g_k(n)` for all large `k` is unknown. -/
def erdos_411.answer : Set (ℕ × ℕ) := sorry

/--
Let $g_1=g(n)=n+\phi(n)$ and $g_k(n)=g(g_{k-1}(n))$. For which $n$ and $r$ is it true that
$g_{k+r}(n)=2g_k(n)$ for all large $k$?
-/
@[category research open, question value, AMS 11]
theorem erdos_411 :
    {x : ℕ × ℕ | 1 ≤ x.1 ∧ 1 ≤ x.2 ∧
      ∀ᶠ k : ℕ in atTop, g^[k + x.2] x.1 = 2 * g^[k] x.1} = erdos_411.answer := by
  sorry

end Erdos411
