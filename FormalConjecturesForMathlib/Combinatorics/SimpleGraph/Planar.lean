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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PlaneEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Planar graphs

A simple graph is *planar* if it has a crossing-free drawing in the plane, given by a
`SimpleGraph.PlaneEmbedding`. This is the usual topological definition. It makes sense for every
vertex type, with no finiteness assumption.

Kuratowski's and Wagner's theorems, Euler's formula and the bound $|E| \le 3|V| - 6$ are theorems
about this notion, not part of the definition.

## Main definitions

* `SimpleGraph.IsPlanar G`: `G` has a crossing-free drawing in the plane.
* `SimpleGraph.PlaneEmbedding.comap`: restrict a drawing of `G` to a copy of `H` in `G`.

## Main results

* `SimpleGraph.IsPlanar.of_isContained`: a graph contained in a planar graph is planar.
* `SimpleGraph.IsPlanar.mono`: a subgraph on the same vertices of a planar graph is planar.
* `SimpleGraph.Iso.isPlanar_iff`: planarity is invariant under isomorphism.
* `SimpleGraph.isPlanar_bot`: an edgeless graph on a countable vertex type is planar.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is *planar* if it has a crossing-free drawing in the plane: distinct vertices
go to distinct points, each edge goes to a simple arc between its endpoints that meets no other
vertex, and the interiors of arcs of distinct edges are disjoint. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  Nonempty G.PlaneEmbedding

namespace PlaneEmbedding

/-- Restrict a drawing of `G` to a copy of `H` in `G`. -/
def comap (e : G.PlaneEmbedding) (f : Copy H G) : H.PlaneEmbedding where
  point v := e.point (f.toHom v)
  point_injective := e.point_injective.comp f.injective
  arc v w h := e.arc (f.toHom v) (f.toHom w) (f.toHom.map_adj h)
  arc_injective v w h := e.arc_injective (f.toHom v) (f.toHom w) (f.toHom.map_adj h)
  arc_reverse v w h := e.arc_reverse (f.toHom v) (f.toHom w) (f.toHom.map_adj h)
  arc_avoids_vertices v w h t z hz := by
    rcases e.arc_avoids_vertices (f.toHom v) (f.toHom w) (f.toHom.map_adj h) t (f.toHom z) hz
      with ⟨ht, hzv⟩ | ⟨ht, hzw⟩
    · exact Or.inl ⟨ht, f.injective hzv⟩
    · exact Or.inr ⟨ht, f.injective hzw⟩
  interiors_disjoint v w x y h k t s ht0 ht1 hs0 hs1 hts := by
    rcases e.interiors_disjoint (f.toHom v) (f.toHom w) (f.toHom x) (f.toHom y)
        (f.toHom.map_adj h) (f.toHom.map_adj k) t s ht0 ht1 hs0 hs1 hts
      with ⟨hvx, hwy⟩ | ⟨hvy, hwx⟩
    · exact Or.inl ⟨f.injective hvx, f.injective hwy⟩
    · exact Or.inr ⟨f.injective hvy, f.injective hwx⟩

end PlaneEmbedding

/-- A graph contained in a planar graph is planar. -/
theorem IsPlanar.of_isContained (hG : G.IsPlanar) (h : H ⊑ G) : H.IsPlanar := by
  obtain ⟨e⟩ := hG
  obtain ⟨f⟩ := h
  exact ⟨e.comap f⟩

/-- A subgraph on the same vertices of a planar graph is planar. -/
theorem IsPlanar.mono (hG : G.IsPlanar) (h : G' ≤ G) : G'.IsPlanar :=
  hG.of_isContained (IsContained.of_le h)

/-- A subgraph of a planar graph is planar. -/
theorem IsPlanar.coe_subgraph (hG : G.IsPlanar) (G'' : G.Subgraph) : G''.coe.IsPlanar :=
  hG.of_isContained G''.coe_isContained

/-- Planarity is invariant under isomorphism. -/
theorem Iso.isPlanar_iff (f : H ≃g G) : H.IsPlanar ↔ G.IsPlanar :=
  ⟨fun h ↦ h.of_isContained ⟨Iso.toCopy f.symm⟩, fun h ↦ h.of_isContained ⟨Iso.toCopy f⟩⟩

/-- An edgeless graph on a countable vertex type is planar: put the vertices at distinct points of
the $x$-axis. -/
theorem isPlanar_bot [Countable V] : (⊥ : SimpleGraph V).IsPlanar := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  exact ⟨{
    point v := ((f v : ℝ), 0)
    point_injective v w h := hf (by simpa using h)
    arc v w h := ((bot_adj v w).mp h).elim
    arc_injective v w h := ((bot_adj v w).mp h).elim
    arc_reverse v w h := ((bot_adj v w).mp h).elim
    arc_avoids_vertices v w h := ((bot_adj v w).mp h).elim
    interiors_disjoint v w _ _ h := ((bot_adj v w).mp h).elim }⟩

end SimpleGraph
