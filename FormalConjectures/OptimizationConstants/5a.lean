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
# Tao's Optimization Constant 5a / A Sidon set constant

*References:*
- Tao's Optimization Constant 5a: https://teorth.github.io/optimizationproblems/constants/5a.html
- Erdős Problem 30; Palomar PALOMAR-2026-12-05-000029
  (`sidon_upper_bound`: `F(N) ≤ N^(1/2) + (2√2/3) N^(1/4) + 4/9`
  for `N ≥ 10^7`).
Code stack (each code has a job, not just a label):
- 05D99 (extremal combinatorics): largest Sidon subsets of `{1, …, N}`.
- 11B34 (representation functions): Sidon means all pairwise sums distinct.
- 11B83 (special sequences): Sidon sets as extremal sequences.
- math.CO / math.NT: the join keys to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant5a

/-- A Sidon set: all pairwise sums are distinct up to order. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- **Tao's Optimization Constant 5a / Sidon set constant**: the smallest
constant `C` such that Sidon sets in `{1, …, N}` have cardinality at most
`N^(1/2) + (C + o(1)) N^(1/4)`, stated in `ε`-form with an additive
constant absorbing lower-order terms. -/
@[optimization_constant "5a"]
noncomputable def C5a : ℝ :=
  sInf {C : ℝ | ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Finset.Icc 1 N → IsSidon A →
    (A.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + (C + ε) * (N : ℝ) ^ (1 / 4 : ℝ) + K}

/-- A known lower bound. -/
@[category research solved, AMS 5 11]
theorem c5a_lower_bound : 0 ≤ C5a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11]
theorem c5a_upper_bound : C5a ≤ 2 * Real.sqrt 2 / 3 := by
  sorry

def c5a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11]
theorem c5a_eq : C5a = c5a_eq.answer := by
  sorry

end Constant5a

