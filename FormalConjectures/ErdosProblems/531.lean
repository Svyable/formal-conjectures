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
# Erdős Problem 531

*References:*
- [erdosproblems.com/531](https://www.erdosproblems.com/531)
- [ErSp89] Erdős, P. and Spencer, J., *Monochromatic sumsets*. J. Combin. Theory Ser. A 50
  (1989), 162-163.
- [BENTW17] Balogh, J., Eberhard, S., Narayanan, B., Treglown, A. and Wagner, A. Zs., *An improved
  lower bound for Folkman's theorem*. Bull. Lond. Math. Soc. 49 (2017), 745-747.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos531

/-- `HasMonoSubsetSums k N` says that for every two-colouring of $\{1, \ldots, N\}$ there is a set
$A$ of $k$ positive integers such that all subset sums $\sum_{a \in S} a$, for
$\emptyset \ne S \subseteq A$, lie in $\{1, \ldots, N\}$ and have the same colour.

A colouring is a function `ℕ → Fin 2`. Only its values on $\{1, \ldots, N\}$ matter, since every
nonempty subset sum of $A$ lies there. -/
def HasMonoSubsetSums (k N : ℕ) : Prop :=
  ∀ c : ℕ → Fin 2, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧
    (∀ S ⊆ A, S.Nonempty → S.sum id ≤ N) ∧
    ∃ i : Fin 2, ∀ S ⊆ A, S.Nonempty → c (S.sum id) = i

/-- $F(k)$ is the least $N$ such that every two-colouring of $\{1, \ldots, N\}$ has a set $A$ of
size $k$ whose nonempty subset sums are monochromatic. Such an $N$ exists by Folkman's theorem
(see `erdos_531.variants.folkman`), so `sInf` is a true minimum. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N : ℕ | HasMonoSubsetSums k N}

def erdos_531.answer : ℕ → ℝ := sorry

/--
Let $F(k)$ be the minimal $N$ such that if we two-colour $\{1,\ldots,N\}$ there is a set $A$ of
size $k$ such that all subset sums $\sum_{a\in S}a$ (for $\emptyset\neq S\subseteq A$) are
monochromatic. Estimate $F(k)$.

We read "estimate" as the order of magnitude `=Θ`.
-/
@[category research open, question value, AMS 5 11]
theorem erdos_531 :
    (fun k : ℕ ↦ (F k : ℝ)) =Θ[atTop] erdos_531.answer := by
  sorry

/--
$F(k)$ is well defined: for every $k$ some $N$ works. This was proved by Sanders and Folkman,
and also follows from Rado's theorem. It is commonly known as Folkman's theorem.
-/
@[category research solved, AMS 5 11]
theorem erdos_531.variants.folkman (k : ℕ) : ∃ N, HasMonoSubsetSums k N := by
  sorry

/--
Erdős and Spencer [ErSp89] proved that $F(k)\geq 2^{ck^2/\log k}$ for some constant $c>0$.
-/
@[category research solved, AMS 5 11]
theorem erdos_531.variants.erdos_spencer :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (c * k ^ 2 / Real.log k) ≤ F k := by
  sorry

/--
Balogh, Eberhard, Narayanan, Treglown, and Wagner [BENTW17] improved this to
$F(k)\geq 2^{2^{k-1}/k}$.
-/
@[category research solved, AMS 5 11]
theorem erdos_531.variants.balogh_et_al :
    ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ ((2 : ℝ) ^ (k - 1 : ℝ) / k) ≤ F k := by
  sorry

end Erdos531
