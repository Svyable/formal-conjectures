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
# Erdős Problem 530

*References:*
- [erdosproblems.com/530](https://www.erdosproblems.com/530)
- [Ri69] Riddell (1969).
- [KSS75] Komlós, J., Sulyok, M. and Szemerédi, E. (1975).
- [AlEr85] Alon, N. and Erdős, P. (1985).
- [Gu04] Guy, R. K., _Unsolved problems in number theory_ (2004), problem C9.
-/

@[expose] public section

namespace Erdos530

open Filter Asymptotics

/--
`ell N` is the largest `k` such that every set `A ⊂ ℝ` of size `N` contains a Sidon subset of
size `k`.
-/
noncomputable def ell (N : ℕ) : ℕ :=
  sSup {k | ∀ A : Finset ℝ, A.card = N → ∃ S ⊆ A, IsSidon (S : Set ℝ) ∧ S.card = k}

/--
Let $\ell(N)$ be maximal such that in any finite set $A\subset \mathbb{R}$ of size $N$ there
exists a Sidon subset $S$ of size $\ell(N)$, i.e. the only solutions to $a+b=c+d$ in $S$ are the
trivial ones. Determine the order of $\ell(N)$. In particular, is it true that
$\ell(N)\sim N^{1/2}$?
-/
@[category research open, question, AMS 5 11]
theorem erdos_530 :
    (fun N : ℕ => (ell N : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) := by
  sorry

/--
Komlós, Sulyok, and Szemerédi proved that $N^{1/2} \ll \ell(N)$.
-/
@[category research solved, AMS 5 11]
theorem erdos_530.variants.lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (1 / 2 : ℝ) ≤ ell N := by
  sorry

/--
Erdős noted that $\ell(N) \leq (1+o(1))N^{1/2}$. This follows from the case $A=\{1,\ldots,N\}$.
-/
@[category research solved, AMS 5 11]
theorem erdos_530.variants.upper_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ell N : ℝ) ≤ (1 + ε) * (N : ℝ) ^ (1 / 2 : ℝ) := by
  sorry

end Erdos530
