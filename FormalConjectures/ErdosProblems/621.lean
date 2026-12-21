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
# Erdős Problem 621

*References:*
- [erdosproblems.com/621](https://www.erdosproblems.com/621)
- [EGT96] Erdős, Paul and Gallai, Tibor and Tuza, Zsolt, *Covering and independence in triangle
  structures*. Discrete Math. (1996), 89-101.
- [Er99] Erdős, Paul, *A selection of problems and results in combinatorics*.
  Combin. Probab. Comput. (1999), 1-6.
- [NoSu16] S. Norin and Y.-R. Sun, *Triangle-free independent sets vs. cuts*. arXiv:1602.04370
  (2016).
-/

@[expose] public section

open SimpleGraph

namespace Erdos621

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
Let $G$ be a graph on $n$ vertices, $\alpha_1(G)$ be the maximum number of edges that contain
at most one edge from every triangle, and $\tau_1(G)$ be the minimum number of edges that
contain at least one edge from every triangle.

Is it true that$$\alpha_1(G)+\tau_1(G) \leq \frac{n^2}{4}?$$

A problem of Erdős, Gallai, and Tuza [EGT96], who observe that this is probably quite difficult
since there are different examples where equality hold: the complete graph, the complete
bipartite graph, and the graph obtained from $K_{m,m}$ by adding one vertex joined to every
other.

This is true, and was proved by Norin and Sun [NoSu16], who in fact proved
that$$\alpha_1(G)+\tau_B(G) \leq \frac{n^2}{4},$$where $\tau_B(G)$ is the minimum number of
edges that need to be removed to make the graph bipartite.

Here $\alpha_1(G)$ and $\tau_1(G)$ are taken over subsets of the edge set of $G$, and the
inequality is stated multiplied through by $4$ so that it lives in the natural numbers.

The linked file states $\tau_1$ as the least number of edges whose deletion leaves $G$
triangle-free, which is the same as meeting every triangle of $G$, and quantifies over an
arbitrary `Fintype V` rather than `Fin n`.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/68da20b96673899166e94638f5a7fffeb7231d35/src/latest/ErdosProblems/Erdos621.lean"]
theorem erdos_621 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a t : ℕ),
      IsGreatest {k : ℕ | ∃ A ⊆ G.edgeFinset, A.card = k ∧
        ∀ x y z : Fin n, G.Adj x y → G.Adj y z → G.Adj x z →
          (({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 (Fin n))) ∩ A).card ≤ 1} a →
      IsLeast {k : ℕ | ∃ T ⊆ G.edgeFinset, T.card = k ∧
        ∀ x y z : Fin n, G.Adj x y → G.Adj y z → G.Adj x z →
          (T ∩ ({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 (Fin n)))).Nonempty} t →
      4 * (a + t) ≤ n ^ 2 := by
  sorry

/-- Deleting $T$ makes $G$ bipartite if the remaining edges admit a proper two-colouring. -/
def BipartiteAfter {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Sym2 (Fin n))) : Prop :=
  ∃ c : Fin n → Bool, ∀ x y, G.Adj x y → s(x, y) ∉ T → c x ≠ c y

/-- Every set of edges whose deletion makes $G$ bipartite meets every triangle.
In particular, $\tau_1(G)\leq\tau_B(G)$. -/
@[category API, AMS 5]
theorem BipartiteAfter.meets_triangle {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Sym2 (Fin n))} (h : BipartiteAfter G T)
    (x y z : Fin n) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    (T ∩ ({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 (Fin n)))).Nonempty := by
  obtain ⟨c, hc⟩ := h
  have hit (u v : Fin n) (huv : G.Adj u v) (he : c u = c v) : s(u, v) ∈ T := by
    by_contra hn
    exact hc u v huv hn he
  by_cases h₁ : c x = c y
  · exact ⟨_, Finset.mem_inter.mpr ⟨hit x y hxy h₁, by simp⟩⟩
  by_cases h₂ : c y = c z
  · exact ⟨_, Finset.mem_inter.mpr ⟨hit y z hyz h₂, by simp⟩⟩
  have h₃ : c x = c z := by
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all
  exact ⟨_, Finset.mem_inter.mpr ⟨hit x z hxz h₃, by simp⟩⟩

open scoped Classical in
/--
Norin and Sun [NoSu16] proved that $\alpha_1(G)+\tau_B(G)\leq n^2/4$,
where $\tau_B(G)$ is the minimum number of edges that need to be removed to
make the graph bipartite.
-/
@[category research solved, AMS 5]
theorem erdos_621.variants.norin_sun (n : ℕ) (G : SimpleGraph (Fin n))
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ G.edgeFinset)
    (h : ∀ x y z : Fin n, G.Adj x y → G.Adj y z → G.Adj x z →
      (({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 (Fin n))) ∩ A).card ≤ 1) :
    ∃ T ⊆ G.edgeFinset, BipartiteAfter G T ∧ 4 * (A.card + T.card) ≤ n ^ 2 := by
  sorry

end Erdos621
