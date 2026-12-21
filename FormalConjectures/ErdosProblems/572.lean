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
# Erdős Problem 572

*References:*
- [erdosproblems.com/572](https://www.erdosproblems.com/572)
- [Er64c] Erdős, P., Extremal problems in graph theory. Theory of Graphs and its
  Applications (1964), 29-36.
- [BoSi74] Bondy, J. A. and Simonovits, M., Cycles of even length in graphs.
  J. Combin. Theory Ser. B (1974), 97-105.
- [FuGu15] Füredi, Z. and Gunderson, D. S., Extremal numbers for odd cycles.
  Combin. Probab. Comput. (2015), 641–645. [arXiv:1310.6766](https://arxiv.org/abs/1310.6766).
- [LUW95] Lazebnik, F., Ustimenko, V. A. and Woldar, A. J., A new series of dense graphs
  of high girth. Bull. Amer. Math. Soc. (N.S.) (1995), 73-79.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos572

/--
Show that for $k\geq 3$
$$\mathrm{ex}(n;C_{2k})\gg n^{1+\frac{1}{k}}.$$

This problem is #46 in Extremal Graph Theory in the graphs problem collection.
-/
@[category research open, AMS 5]
theorem erdos_572 (k : ℕ) (hk : 3 ≤ k) :
    ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) := by
  sorry

/-- For odd cycles, the balanced complete bipartite graph gives
$\mathrm{ex}(n;C_m) \geq \lfloor n^2/4\rfloor$. This is a lower bound, not an
equality assertion at every order; see [FuGu15] for the full extremal number. -/
@[category textbook, AMS 5]
theorem erdos_572.variants.odd_cycle_lower (n m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) :
    n ^ 2 / 4 ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph m) := by
  have hc : (turanGraph n 2).Colorable 2 := by
    refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro v w h e
    exact (turanGraph_adj.mp h) (congrArg Fin.val e)
  have hfree : (cycleGraph m).Free (turanGraph n 2) := by
    rintro ⟨copy⟩
    have hle := (chromaticNumber_mono_of_hom copy.toHom).trans hc.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd m (by omega) hodd] at hle
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle
  have hle := card_edgeFinset_le_extremalNumber hfree
  change turanNumber n 2 ≤ extremalNumber (Fintype.card (Fin n)) (cycleGraph m) at hle
  simpa only [turanNumber_two, Fintype.card_fin] using hle

-- TODO: Add the known even-cycle estimates.

end Erdos572
