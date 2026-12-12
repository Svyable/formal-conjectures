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
# Tao's Optimization Constant 5b / Sidon set density inside (4,5) sets

*References:*
- Tao's Optimization Constant 5b: https://teorth.github.io/optimizationproblems/constants/5b.html
- Erdős Problem 757; Palomar PALOMAR-2026-12-05-000021
  (`Erdos757EightFifteenths.eight_fifteenths_le_sSup`, `8/15 ≤ C5b`) and
  PALOMAR-2026-11-30-000017 (`Erdos757Palomar.sSup_le_five_ninths`,
  `C5b ≤ 5/9`), both stated for the `sSup` form below.
Code stack (each code has a job, not just a label):
- 05B10 (difference sets): a `(4,5)`-set is defined by its differences.
- 05C65 (hypergraph discrepancy): the transversal inequality behind the
  lower bound.
- 05D15 (extremal set theory): largest Sidon subsets.
- 11B13 (additive bases, Sidon sets): the subset being found.
- math.CO / math.NT: the join keys to the Palomar entries above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant5b

/-- A Sidon set of reals: all pairwise sums are distinct up to order. -/
def IsSidon (A : Finset ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- A `(4,5)`-set: every four-element subset determines at least five
distinct differences. -/
def IsFourFive (A : Finset ℝ) : Prop :=
  ∀ S : Finset ℝ, S ⊆ A → S.card = 4 →
    5 ≤ (S ×ˢ S |>.image fun p : ℝ × ℝ => p.1 - p.2).card

/-- **Tao's Optimization Constant 5b / Sidon set density inside (4,5)
sets**: the largest constant `C` such that every `(4,5)`-set `A` contains
a Sidon subset of cardinality at least `C |A|`. -/
@[optimization_constant "5b"]
noncomputable def C5b : ℝ :=
  sSup {C : ℝ | ∀ A : Finset ℝ, IsFourFive A →
    ∃ B : Finset ℝ, B ⊆ A ∧ IsSidon B ∧ C * A.card ≤ B.card}

/-- A known lower bound. -/
@[category research solved, AMS 5 11]
theorem c5b_lower_bound : 8 / 15 ≤ C5b := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11]
theorem c5b_upper_bound : C5b ≤ 5 / 9 := by
  sorry

def c5b_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11]
theorem c5b_eq : C5b = c5b_eq.answer := by
  sorry

end Constant5b

