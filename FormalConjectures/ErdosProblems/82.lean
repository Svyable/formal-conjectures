/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 82

*Reference:* [erdosproblems.com/82](https://www.erdosproblems.com/82)
-/

@[expose] public section

open SimpleGraph Filter

namespace Erdos82

variable {V : Type*} [Fintype V]

/--
A predicate that holds if $S$ is a regular induced subgraph of $G$
-/
def IsRegularInduced {G : SimpleGraph V} (S : Subgraph G) : Prop :=
  open scoped Classical in
  S.IsInduced ∧ ∃ k, (S.coe).IsRegularOfDegree k

/--
$F(n)$ is the maximal integer such that every graph on $n$ vertices
contains a regular induced subgraph on at least $F(n)$ vertices.
-/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {k | ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
    IsRegularInduced S ∧ k ≤ S.verts.ncard}

/--
$F(n) / \log n \to \infty as n \to \infty$
-/
@[category research open, AMS 5]
theorem erdos_82 : Tendsto (fun n => F n / Real.log n) atTop atTop := by
  sorry

/--
$F(n) \le O(n^{1/2} \ln ^ {3/4} n)$

Theorem 1.4 from [AKS07]

[AKS07] Alon, N. and Krivelevich, M. and Sudakov, B., Large nearly regular induced subgraphs. arXiv:0710.2106 (2007).
-/
@[category research solved, AMS 5]
theorem erdos_82.variants.F_upper_bound :
    (fun n => (F n : ℝ)) =O[atTop] (fun n => Real.sqrt n * (Real.log n) ^ (3 / 4 : ℝ)) := by
  sorry

/-- The set defining the worst-case regular-induced-subgraph size is bounded by
the number of vertices, including for the empty graph. -/
@[category test, AMS 5]
theorem regular_induced_sizes_bdd (n : ℕ) :
    BddAbove {k : ℕ | ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
      IsRegularInduced S ∧ k ≤ S.verts.ncard} := by
  refine ⟨n, ?_⟩
  intro k hk
  change ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
    IsRegularInduced S ∧ k ≤ S.verts.ncard at hk
  obtain ⟨S, _, hS⟩ := hk ⊥
  exact hS.trans (by simpa using Set.ncard_le_card S.verts)

/-- Any uniform size guarantee on all graphs with `n` vertices lower-bounds `F n`. -/
@[category test, AMS 5]
theorem le_F_of_uniform_regular_induced {n k : ℕ}
    (h : ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
      IsRegularInduced S ∧ k ≤ S.verts.ncard) : k ≤ F n := by
  unfold F
  exact le_csSup (regular_induced_sizes_bdd n) h

/-- Reduction of the original asymptotic question to explicit uniform finite graph
witnesses. The size bound must hold for every graph, with a threshold independent
of the graph. No such asymptotic bound is asserted here. -/
@[category test, AMS 5]
theorem tendsto_F_div_log_of_uniform_witnesses
    (h : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      C * Real.log (n : ℝ) ≤ (k : ℝ) ∧
      ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
        IsRegularInduced S ∧ k ≤ S.verts.ncard) :
    Tendsto (fun n => F n / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [h C, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  obtain ⟨k, hk, hG⟩ := hn
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hle : (k : ℝ) ≤ (F n : ℝ) := by
    exact_mod_cast (le_F_of_uniform_regular_induced hG)
  exact (le_div_iff₀ hlog).2 (hk.trans hle)

end Erdos82
