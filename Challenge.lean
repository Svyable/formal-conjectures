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
- Adapted for standalone comparison from Formal Conjectures, PR #10636.
-/
module

public import Mathlib

/-!
# Finite event tests for matching integers to distinct multiples

For a fixed finite set of positive integer labels and integral window width, a matching exists at every real start at least one exactly when it exists at start one and the multiples of the labels through one least common multiple period. The proof floors the start, translates by a common period and retains witnesses between consecutive events. The extremal function still quantifies over all ground set sizes and label sets.

See [Erdős Problem 650](https://www.erdosproblems.com/650).
-/

@[expose] public section

namespace Erdos650

/--
`f m` is the largest `r` such that whenever `A ⊆ {1, …, N}` has `m` elements, every interval
in `[1, ∞)` of length `2 * N` contains `r` distinct integers `b 0, …, b (r - 1)`, each `b i`
being divisible by some `a i ∈ A`, where `a 0, …, a (r - 1)` are distinct. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

/-- A matching of $r$ distinct labels to distinct multiples in an open window of width $w$. -/
def WindowMatching (A : Finset ℕ) (r w : ℕ) (x : ℝ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + (w : ℝ))) ∧
    (∀ i, a i ∣ b i)

/-- For integral width, checking integer starts suffices for all real starts. -/
theorem windowMatching_real_iff_nat (A : Finset ℕ) (r w : ℕ) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, 1 ≤ x → WindowMatching A r w (x : ℝ) := by
  sorry

/-- For a fixed set of labels, only one period of starting points needs to be checked.
Any positive common multiple of the labels can serve as the period. -/
theorem windowMatching_real_iff_finite (A : Finset ℕ) (r w period : ℕ)
    (hperiod : 0 < period) (hd : ∀ a ∈ A, a ∣ period) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 period → WindowMatching A r w (x : ℝ) := by
  sorry

/-- The least common multiple of the positive labels gives a finite test with no choice of period. -/
theorem windowMatching_real_iff_lcm (A : Finset ℕ) (r w : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → WindowMatching A r w (x : ℝ) := by
  sorry

/-- The real-window definition of `f` can be tested on a finite set of starts for each label set. -/
theorem f_eq_sSup_finite_starts (m : ℕ) :
    f m = sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m →
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → WindowMatching A r (2 * N) (x : ℝ)} := by
  sorry

/-- Only the first start and starts at a multiple of a label need to be tested. -/
theorem windowMatching_real_iff_event_starts (A : Finset ℕ) (r w : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) →
        (x = 1 ∨ ∃ a ∈ A, a ∣ x) → WindowMatching A r w (x : ℝ) := by
  sorry

end Erdos650
