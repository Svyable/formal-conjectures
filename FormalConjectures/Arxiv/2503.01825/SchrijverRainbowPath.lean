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
# Schrijver's rainbow-path question

*Reference:* [Bucić, Frederickson, Müyesser, Pokrovskiy and Yepremyan,
Towards Graham's rearrangement conjecture via rainbow paths](https://arxiv.org/abs/2503.01825).
*Background:* [Schrijver, Rainbow paths in edge-coloured regular graphs]
(https://homepages.cwi.nl/~lex/files/rainbowpath.pdf).
-/

@[expose] public section

namespace SchrijverRainbowPath

/-- Does every nonempty finite simple graph that is $(d+1)$-regular and properly
edge-coloured with $d+1$ colours contain a rainbow path with $d$ edges?

The degree is written as $d+1$ to restrict to positive degrees.
Each vertex has exactly one neighbour of each colour. Symmetry of the colouring
is required only on edges. Injectivity of the vertex sequence makes the path
simple, and injectivity of its edge colours makes it rainbow. -/
@[category research open, question, AMS 5]
theorem schrijver_rainbow_path :
    ∀ (n d : ℕ), 0 < n →
      ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin (d + 1)),
        (∀ v w, G.Adj v w → c v w = c w v) →
        (∀ v i, ∃! w, G.Adj v w ∧ c v w = i) →
        ∃ p : Fin (d + 1) → Fin n,
          Function.Injective p ∧
          (∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)) ∧
          Function.Injective (fun i : Fin d ↦ c (p i.castSucc) (p i.succ)) := by
  sorry

end SchrijverRainbowPath
