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
- Adapted for standalone comparison from Formal Conjectures, PR #10639.
-/
module

public import Mathlib

/-!
# The two classical lower bounds for the Erdős matching conjecture

For positive integers r and k with n ≥ rk − 1, the maximum size of an r-uniform family on n vertices with no matching of size k is at least the larger of the clique and fixed-set bounds. The clique uses rk − 1 vertices. The second family consists of all edges meeting a fixed set of k − 1 vertices. This proves only the lower bound.

See [Erdős Problem 1020](https://www.erdosproblems.com/1020).
-/

@[expose] public section

namespace Finset

/-- A family has a matching of size k if it contains k pairwise disjoint edges. -/
def HasHypergraphMatching {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum edge count among all admissible uniform families. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

end Hypergraph

namespace Erdos1020

/-- The maximum number of edges in an `r`-uniform hypergraph on `n` vertices containing no
matching of size `k` (i.e. no `k` pairwise vertex-disjoint edges). -/
noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k

/--
The two classical constructions give the lower bound predicted by Erdős Problem 1020:
all $r$-subsets of an $(rk-1)$-element set, and all $r$-subsets meeting a fixed
$(k-1)$-element set. Neither contains $k$ pairwise disjoint edges.
-/
theorem erdos_1020.variants.lower_bound (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  sorry

end Erdos1020
