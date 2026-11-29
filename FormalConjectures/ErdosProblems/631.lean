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
# Erdős Problem 631

*References:*
- [erdosproblems.com/631](https://www.erdosproblems.com/631)
- [ERT80] Erdős, P. and Rubin, A. L. and Taylor, H., *Choosability in graphs*. Proceedings of the
  West Coast Conference on Combinatorics, Graph Theory and Computing (1979), Congress. Numer. XXVI
  (1980), 125-157.
- [Gu96] Gutner, S., *The complexity of planar graph choosability*. Discrete Math. 159 (1996),
  119-130.
- [Th94] Thomassen, C., *Every planar graph is 5-choosable*. J. Combin. Theory Ser. B 62 (1994),
  180-181.
- [Vo93] Voigt, M., *List colourings of planar graphs*. Discrete Math. 120 (1993), 215-219.
-/

@[expose] public section

namespace Erdos631

open SimpleGraph

/--
Does every planar graph $G$ have $\chi_L(G) \le 5$? Is this best possible?

Here $\chi_L(G)$ is the list chromatic number (`SimpleGraph.listChromaticNumber`), and graphs are
finite. Both answers are yes: Thomassen [Th94] proved that every planar graph is $5$-choosable,
and Voigt [Vo93] gave a planar graph with $\chi_L(G) = 5$. Gutner [Gu96] gave a simpler example.
-/
@[category research solved, question, AMS 5]
theorem erdos_631 :
    (∀ n (G : SimpleGraph (Fin n)), G.IsPlanar → G.listChromaticNumber ≤ 5) ∧
      ∃ n, ∃ G : SimpleGraph (Fin n), G.IsPlanar ∧ 4 < G.listChromaticNumber := by
  sorry

end Erdos631
