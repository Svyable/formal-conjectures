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
# Erdős Problem 736

*References:*
- [erdosproblems.com/736](https://www.erdosproblems.com/736)
- [KoSh05] Komjáth, P. and Shelah, S., *Finite subgraphs of uncountably chromatic graphs*.
  J. Graph Theory 49 (2005), 28-38.
-/

@[expose] public section

open Cardinal SimpleGraph

universe u v

namespace Erdos736

/--
Let $G$ be a graph with chromatic number $\aleph_1$. Is there, for every cardinal number
$\mathfrak{m}$, some graph $G_\mathfrak{m}$ of chromatic number $\mathfrak{m}$ such that every
finite subgraph of $G_\mathfrak{m}$ is a subgraph of $G$?

A conjecture of Walter Taylor. Komjáth and Shelah [KoSh05] proved it is consistent that the answer
is no: there can be a graph $G$ of chromatic number $\aleph_1$ such that every graph whose finite
subgraphs all embed in $G$ has chromatic number at most $\aleph_2$. So the statement below is not
provable in ZFC (if ZFC is consistent). Consistency results are not directly formalizable inside
Lean's fixed model, so only the question is recorded here.

"Is a subgraph of $G$" means "is isomorphic to a subgraph of $G$", which is `IsContained` (`⊑`).
The subgraph need not be induced. It suffices to check the finite induced subgraphs of
$G_\mathfrak{m}$, since every finite subgraph is contained in one of them.
-/
@[category research open, question, AMS 3 5]
theorem erdos_736 :
    ∀ (V : Type u) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∀ m : Cardinal.{v}, ∃ (W : Type v) (H : SimpleGraph W),
        H.chromaticCardinal = m ∧ ∀ s : Finset W, H.induce (s : Set W) ⊑ G := by
  sorry

/--
The general form of Taylor's conjecture replaces $\aleph_1$ by any uncountable cardinal
$\kappa$: if $G$ has chromatic number $\kappa$, then for every cardinal $\mathfrak{m}$ there is a
graph of chromatic number $\mathfrak{m}$ whose finite subgraphs are all subgraphs of $G$.
-/
@[category research open, question, AMS 3 5]
theorem erdos_736.variants.uncountable :
    ∀ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal →
      ∀ m : Cardinal.{v}, ∃ (W : Type v) (H : SimpleGraph W),
        H.chromaticCardinal = m ∧ ∀ s : Finset W, H.induce (s : Set W) ⊑ G := by
  sorry

end Erdos736
