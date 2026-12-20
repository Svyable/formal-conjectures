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
# Patterson's zero-rotatable spider conjecture

*Reference:* [Patterson, *New Classes of Graceful Spiders* (2017), Conjecture 5.4.4](https://cardinalscholar.bsu.edu/server/api/core/bitstreams/b44ff232-a480-4d64-aa44-8dff4535e28c/content#page=28)

The edge labels use the convention of `Wikipedia/GracefulLabeling.lean`.
-/

@[expose] public section

namespace ZeroRotatableSpider

/-- Number the hub $0$, then the vertices of each leg in order of increasing
distance from the hub. Does index `i` start a leg? -/
def startsLeg : List ℕ → ℕ → Bool
  | [], _ => false
  | n :: ns, i => if i ≤ n then i == 1 else startsLeg ns (i - n)

/-- The hub and one vertex for each edge of each leg. -/
abbrev Vertex (ns : List ℕ) := Fin (ns.sum + 1)

/-- The neighbor towards the hub, fixing the hub itself. -/
def parent (ns : List ℕ) (i : Vertex ns) : Vertex ns :=
  ⟨if startsLeg ns i then 0 else i.val - 1, by split <;> omega⟩

/-- The spider with leg lengths `ns`. Each non-hub vertex contributes one edge. -/
def spider (ns : List ℕ) : SimpleGraph (Vertex ns) where
  Adj i j := (0 < i.val ∧ parent ns i = j) ∨ (0 < j.val ∧ parent ns j = i)
  symm := by
    constructor
    intro i j h
    exact Or.symm h
  loopless := by
    constructor
    intro i h
    have aux : 0 < i.val → parent ns i ≠ i := by
      intro hi e
      have := congrArg Fin.val e
      simp only [parent] at this
      split at this <;> omega
    rcases h with h | h <;> exact aux h.1 h.2

instance (ns : List ℕ) : DecidableRel (spider ns).Adj := fun i j =>
  inferInstanceAs (Decidable ((0 < i.val ∧ parent ns i = j) ∨ (0 < j.val ∧ parent ns j = i)))

/-- A graph is zero-rotatable if each vertex can be assigned zero in some graceful
labeling. The labeling is allowed to depend on the vertex. -/
def IsZeroRotatable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : Prop :=
  ∀ d : V,
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, f d = 0 ∧ Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - f v),
          fun u v => by
            show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
            rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

/-- In the spider with legs of lengths $2,1,1$, vertex $2$ is at depth two
and the next vertex starts a fresh leg. -/
@[category test, AMS 5]
lemma spider_leg_boundary :
    (spider [2, 1, 1]).Adj 1 2 ∧ (spider [2, 1, 1]).Adj 0 3 ∧
      ¬ (spider [2, 1, 1]).Adj 2 3 := by
  decide

/-- Patterson's Conjecture 5.4.4. Every spider with at least three legs is
zero-rotatable, except possibly those with one leg of length three and all
other legs of length one. Removing the unit legs makes the exception
independent of the order of the legs. -/
@[category research open, AMS 5]
theorem zero_rotatable_spider (ns : List ℕ) (hlegs : 3 ≤ ns.length)
    (hpos : ∀ n ∈ ns, 0 < n) (hne : ns.filter (· != 1) ≠ [3]) :
    IsZeroRotatable (spider ns) := by
  sorry

end ZeroRotatableSpider
