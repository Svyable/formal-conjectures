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
# Erdős Problem 327

*References:*
- [erdosproblems.com/327](https://www.erdosproblems.com/327)
- [ErGr80] Erdős, P. and Graham, R. L., *Old and new problems and results in combinatorial
  number theory*. Monographies de L'Enseignement Mathématique (1980).
-/

@[expose] public section

namespace Erdos327

/-- **Question 1** (open, as stated on the problem page), in the strong reading of
"substantially more than the odd numbers": there is a uniform `ε > 0` such that for
*every sufficiently large* `N` some admissible `A ⊆ {1,…,N}` has `|A| ≥ (1/2 + ε) N`. -/
def Question1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ Admissible1 A ∧ (1 / 2 + ε) * (N : ℝ) ≤ (A.card : ℝ)

/-- **Question 1**, weak reading: the same, but only for *infinitely many* `N`
(i.e. `limsup f₁(N)/N > 1/2`). -/
def Question1Weak : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ Admissible1 A ∧ (1 / 2 + ε) * (N : ℝ) ≤ (A.card : ℝ)

/-- **Question 2** (open on the problem page): must every `A ⊆ {1,…,N}` with the second
condition have `|A| = o(N)`, uniformly in `A`?  I.e. for every `ε > 0`, for all large `N`,
every such `A` has `|A| ≤ ε N`. -/
def Question2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → Admissible2 A → (A.card : ℝ) ≤ ε * (N : ℝ)

/-- Positive-density sets satisfying the second condition exist for every sufficiently large bound. -/
def PositiveDensity2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ Admissible2 A ∧ c * (N : ℝ) ≤ (A.card : ℝ)

/--
Suppose $A\subseteq \{1,\ldots,N\}$ is such that if $a,b\in A$ and $a\neq b$ then
$a+b\nmid ab$. Can $A$ be 'substantially more' than the odd numbers?

Here this means that a fixed positive density improvement over $1/2$ is possible
for arbitrarily large $N$.
-/
@[category research open, AMS 11, question]
theorem erdos_327.parts.i : Question1Weak := by
  sorry

/--
What if $a,b\in A$ with $a\neq b$ implies $a+b\nmid 2ab$? Must $\lvert A\rvert=o(N)$?
-/
@[category research open, AMS 11, question]
theorem erdos_327.parts.ii : Question2 := by
  sorry

/-- Does the first condition allow a fixed positive density improvement over $1/2$
for every sufficiently large $N$? -/
@[category research open, AMS 11, question]
theorem erdos_327.variants.eventual_density : Question1 := by
  sorry

/-! ## Logical relations between the density formulations -/

/-- The strong reading of Question 1 implies the weak reading. -/
@[category test, AMS 11]
theorem question1_imp_weak : Question1 → Question1Weak := by
  rintro ⟨ε, hε, N₀, h⟩
  exact ⟨ε, hε, fun M => ⟨max N₀ M, le_max_right _ _, h _ (le_max_left _ _)⟩⟩

/-- A positive-density construction for the second condition gives a negative answer to Question 2. -/
@[category test, AMS 11]
theorem positiveDensity2_imp_not_question2 : PositiveDensity2 → ¬ Question2 := by
  rintro ⟨c, hc, N₀, h⟩ hQ
  obtain ⟨N₁, hN₁⟩ := hQ (c / 2) (by positivity)
  set N := max N₀ N₁ + 1
  obtain ⟨A, hAsub, hAadm, hAcard⟩ := h N (by omega)
  have h2 := hN₁ N (by omega) A hAsub hAadm
  have hNpos : (0 : ℝ) < N := by positivity
  nlinarith

/--
For $A$ as in the first question, $|A|\leq 57N/64+3$. This improves the leading
constant in the $25/28+o(1)$ bound of Wouter van Doorn cited on the problem page.
For each $m/12 < k \leq m/6$, at least one of $3k,6k$ is missing. These pairs are
disjoint and lie in $(m/4,m]$, so we can repeat the count at smaller scales.
-/
@[category research solved, AMS 11]
theorem erdos_327.variants.three_scales {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (h : Admissible1 A) :
    64 * A.card ≤ 57 * N + 192 := by
  let missing (m : ℕ) := Finset.Icc 1 m \ A
  let f (k : ℕ) := if 3 * k ∈ A then 6 * k else 3 * k
  have step (m : ℕ) :
      (missing (m / 4)).card + (m / 6 - m / 12) ≤ (missing m).card := by
    let K := Finset.Ioc (m / 12) (m / 6)
    have bounds {k : ℕ} (hk : k ∈ K) : m / 4 < f k ∧ f k ≤ m := by
      have := Finset.mem_Ioc.mp hk
      unfold f
      split <;> omega
    have inj : Set.InjOn f (K : Set ℕ) := by
      intro i hi j hj he
      have := Finset.mem_Ioc.mp hi
      have h' := Finset.mem_Ioc.mp hj
      unfold f at he
      split_ifs at he <;> omega
    have sub : K.image f ⊆ missing m \ missing (m / 4) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hl, hu⟩ := bounds hk
      have hn : f k ∉ A := by
        unfold f
        split
        · rename_i ha
          intro hb
          have := Finset.mem_Ioc.mp hk
          exact h _ ha _ hb (by omega) ⟨2 * k, by ring⟩
        · assumption
      simp only [missing, Finset.mem_sdiff, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, hu⟩, hn⟩, fun h' => hl.not_ge h'.1.2⟩
    have hs : missing (m / 4) ⊆ missing m := by
      intro x hx
      simp only [missing, Finset.mem_sdiff, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset hs] at hc
    have := Finset.card_le_card hs
    simp only [K, Nat.card_Ioc] at hc
    omega
  have hN : (missing N).card = N - A.card := by
    simp [missing, Finset.card_sdiff_of_subset hA]
  have hsize : A.card ≤ N := by simpa using Finset.card_le_card hA
  have h₁ := step N
  have h₂ := step (N / 4)
  have h₃ := step (N / 4 / 4)
  omega

end Erdos327
