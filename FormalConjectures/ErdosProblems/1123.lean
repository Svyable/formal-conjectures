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
# Erdős Problem 1123

*References:*
- [erdosproblems.com/1123](https://www.erdosproblems.com/1123)
- [JuKr84] Just, W. and Krawczyk, A., *On certain Boolean algebras $\mathcal{P}(\omega)/I$*.
  Trans. Amer. Math. Soc. 285 (1984), 411-429.
- [Fa00] Farah, I., *Analytic quotients: theory of liftings for quotients over analytic ideals on
  the integers*. Mem. Amer. Math. Soc. 148 (2000).
-/

@[expose] public section

open Cardinal
open scoped Cardinal
open scoped symmDiff

namespace Erdos1123

/-- `QuotientIso I J` says that the Boolean algebras $\mathcal{P}(\mathbb{N})/I$ and
$\mathcal{P}(\mathbb{N})/J$ are isomorphic. Here `I` and `J` are predicates on sets, meant to
be ideals, and two sets are equivalent modulo `I` when their symmetric difference satisfies `I`.

The isomorphism is given by a map `f` on representatives. The first condition says that `f`
respects the two equivalences in both directions, so it induces a well-defined injective map of
quotients. The second says that this map is surjective. The last two say that it preserves
unions and complements, hence all Boolean operations. -/
def QuotientIso (I J : Set ℕ → Prop) : Prop :=
  ∃ f : Set ℕ → Set ℕ,
    (∀ A B, I (A ∆ B) ↔ J (f A ∆ f B)) ∧
    (∀ B, ∃ A, J (f A ∆ B)) ∧
    (∀ A B, J (f (A ∪ B) ∆ (f A ∪ f B))) ∧
    (∀ A, J (f Aᶜ ∆ (f A)ᶜ))

/-- A set has natural density $0$. -/
def DensityZero (A : Set ℕ) : Prop := A.HasDensity 0

/-- A set has logarithmic density $0$. -/
def LogDensityZero (A : Set ℕ) : Prop := A.HasLogDensity 0

/--
Let $B_1$ be the Boolean algebra of sets of integers modulo sets of density $0$ (that is, in
which two sets are equivalent if and only if they differ by a set of density $0$) and let $B_2$
be the Boolean algebra of sets modulo sets of logarithmic density $0$. Prove that $B_1$ and $B_2$
are not isomorphic.

Erdős and Ulam had a proof around 1943-1944 that they could not reconstruct. The statement is
independent of ZFC: Just and Krawczyk [JuKr84] proved that the algebras are isomorphic under the
continuum hypothesis (see `erdos_1123.variants.ch`), and Farah [Fa00, Corollary 3.4.4] proved
that they are not isomorphic under the Open Coloring Axiom and Martin's Axiom. Consistency
results are not directly formalizable inside Lean's fixed model, so only the question is recorded
here.

Sets of integers are read as subsets of $\mathbb{N}$, where both densities are defined.
-/
@[category research open, AMS 3 6 11]
theorem erdos_1123 : ¬ QuotientIso DensityZero LogDensityZero := by
  sorry

/--
Just and Krawczyk [JuKr84] proved that, assuming the continuum hypothesis, $B_1$ and $B_2$ are
isomorphic.
-/
@[category research solved, AMS 3 6 11]
theorem erdos_1123.variants.ch (hCH : 𝔠 = ℵ_ 1) : QuotientIso DensityZero LogDensityZero := by
  sorry

/--
Erdős and Ulam observed that the Boolean algebra of sets modulo finite sets is not isomorphic to
$B_1$.
-/
@[category research solved, AMS 3 6 11]
theorem erdos_1123.variants.finite_density :
    ¬ QuotientIso Set.Finite DensityZero := by
  sorry

/--
Erdős and Ulam observed that the Boolean algebra of sets modulo finite sets is not isomorphic to
$B_2$.
-/
@[category research solved, AMS 3 6 11]
theorem erdos_1123.variants.finite_log_density :
    ¬ QuotientIso Set.Finite LogDensityZero := by
  sorry

end Erdos1123
