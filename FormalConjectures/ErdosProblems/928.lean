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
# Erdős Problem 928

*References:*
- [erdosproblems.com/928](https://www.erdosproblems.com/928)
- [Di30] Dickman (1930).
- [Sc67b] Schinzel (1967).
- [Er76e] Erdős (1976).
- [Te18] Teräväinen (2018).
- [Wa21] Wang (2021).
-/

@[expose] public section

namespace Erdos928

/--
Let $\alpha,\beta\in (0,1)$ and let $P(n)$ denote the largest prime divisor of $n$. Does the
density of integers $n$ such that $P(n)<n^{\alpha}$ and $P(n+1)<(n+1)^{\beta}$ exist?
-/
@[category research open, question, AMS 11]
theorem erdos_928 :
    ∀ α β : ℝ, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 →
      ∃ d : ℝ, {n : ℕ | (n.maxPrimeFac : ℝ) < (n : ℝ) ^ α ∧
        ((n + 1).maxPrimeFac : ℝ) < ((n : ℝ) + 1) ^ β}.HasDensity d := by
  sorry

end Erdos928
