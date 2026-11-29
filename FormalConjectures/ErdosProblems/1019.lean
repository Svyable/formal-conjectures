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
# Erdős Problem 1019

*References:*
- [erdosproblems.com/1019](https://www.erdosproblems.com/1019)
- [Er69c] Erdős, P., *Über die in Graphen enthaltenen saturierten planaren Graphen*.
  Math. Nachr. (1969), 13-17.
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
-/

@[expose] public section

namespace Erdos1019

open SimpleGraph

/-- A graph on $m$ vertices is a *saturated planar graph* if $m \ge 3$, it is planar, and it has
$3m - 6$ edges, the most a planar graph on $m \ge 3$ vertices can have. -/
def IsSaturatedPlanar {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  3 ≤ m ∧ H.IsPlanar ∧ H.edgeSet.ncard = 3 * m - 6

/--
Does every graph on $n$ vertices with $\lfloor n^2/4 \rfloor + \lfloor (n+1)/2 \rfloor$ edges
contain a saturated planar graph with more than $3$ vertices?

Simonovits proved that the answer is yes.
-/
@[category research solved, question, AMS 5]
theorem erdos_1019 :
    ∀ n (G : SimpleGraph (Fin n)), n ^ 2 / 4 + (n + 1) / 2 ≤ G.edgeSet.ncard →
      ∃ m > 3, ∃ H : SimpleGraph (Fin m), IsSaturatedPlanar H ∧ H ⊑ G := by
  sorry

/--
Erdős [Er71] notes that there is a graph on $n$ vertices with
$\lfloor n^2/4 \rfloor + \lfloor (n-1)/2 \rfloor$ edges that contains no saturated planar graph with
more than $3$ vertices.
-/
@[category research solved, AMS 5]
theorem erdos_1019.variants.sharp :
    ∀ n, ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n ^ 2 / 4 + (n - 1) / 2 ∧
      ∀ m > 3, ∀ H : SimpleGraph (Fin m), IsSaturatedPlanar H → ¬ H ⊑ G := by
  sorry

/--
Erdős [Er69c] proved that every graph on $n$ vertices with $\lfloor n^2/4 \rfloor + k$ edges, where
$k \ge 1$, contains a saturated planar graph on $\gg k/n$ vertices. This answered a question of
Dirac.
-/
@[category research solved, AMS 5]
theorem erdos_1019.variants.dirac :
    ∃ c > (0 : ℝ), ∀ n k, 1 ≤ k → ∀ G : SimpleGraph (Fin n), n ^ 2 / 4 + k ≤ G.edgeSet.ncard →
      ∃ m : ℕ, c * k / n ≤ m ∧ ∃ H : SimpleGraph (Fin m), IsSaturatedPlanar H ∧ H ⊑ G := by
  sorry

/-- The double pyramid $C_\ell + 2K_1$: an $\ell$-cycle with two further vertices, not adjacent
to each other, each adjacent to every vertex of the cycle. For $\ell \ge 3$ it is a saturated planar
graph on $\ell + 2$ vertices. -/
def doublePyramid (l : ℕ) : SimpleGraph (Fin l ⊕ Fin 2) :=
  fromRel fun x y ↦
    match x, y with
    | .inl i, .inl j => (cycleGraph l).Adj i j
    | .inl _, .inr _ => True
    | .inr _, _ => False

/--
Simonovits proved more: a graph on $n$ vertices with
$\lfloor n^2/4 \rfloor + \lfloor (n+1)/2 \rfloor$ edges contains $K_4$ or $C_\ell + 2K_1$ for some
$\ell \ge 3$.
-/
@[category research solved, AMS 5]
theorem erdos_1019.variants.simonovits :
    ∀ n (G : SimpleGraph (Fin n)), n ^ 2 / 4 + (n + 1) / 2 ≤ G.edgeSet.ncard →
      (⊤ : SimpleGraph (Fin 4)) ⊑ G ∨ ∃ l ≥ 3, doublePyramid l ⊑ G := by
  sorry

end Erdos1019
