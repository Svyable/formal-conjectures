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
# Erdős Problem 1018

*References:*
- [erdosproblems.com/1018](https://www.erdosproblems.com/1018)
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [KoPy88] Kostochka, A. and Pyber, L., *Small topological complete subgraphs of "dense" graphs*.
  Combinatorica 8 (1988), 83-86.
-/

@[expose] public section

namespace Erdos1018

open Filter SimpleGraph

/-- For all large $n$, every graph on $n$ vertices with at least $n^{1+\varepsilon}$ edges has a
non-planar subgraph on at most $C$ vertices. -/
def HasSmallNonplanarSubgraph (ε : ℝ) (C : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), (n : ℝ) ^ (1 + ε) ≤ G.edgeSet.ncard →
    ∃ H : G.Subgraph, H.verts.ncard ≤ C ∧ ¬ H.coe.IsPlanar

/--
Let $\varepsilon > 0$. Is there a constant $C_\varepsilon$ such that, for all large $n$, every graph
on $n$ vertices with at least $n^{1+\varepsilon}$ edges contains a non-planar subgraph on at most
$C_\varepsilon$ vertices?

Kostochka and Pyber [KoPy88] proved that the answer is yes: such a graph contains a subdivision of
$K_5$ on $O_\varepsilon(1)$ vertices.
-/
@[category research solved, question, AMS 5]
theorem erdos_1018 : ∀ ε > (0 : ℝ), ∃ C, HasSmallNonplanarSubgraph ε C := by
  sorry

/--
Erdős [Er71] remarks that $C_\varepsilon \to \infty$ as $\varepsilon \to 0$.
-/
@[category research solved, AMS 5]
theorem erdos_1018.variants.constant_unbounded :
    ∀ M : ℕ, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ C,
      HasSmallNonplanarSubgraph ε C → M ≤ C := by
  sorry

end Erdos1018
