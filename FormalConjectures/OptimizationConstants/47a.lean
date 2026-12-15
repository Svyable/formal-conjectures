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
# Tao's Optimization Constant 47a / Centered Hardy–Littlewood maximal constant in dimension 2

*References:*
- Tao's Optimization Constant 47a: https://teorth.github.io/optimizationproblems/constants/47a.html
- Palomar PALOMAR-2026-09-19-000002
  (`CenteredMaximal.weakTypeConstant_two_le_upper` and companions:
  `1.6855 ≤ c₂ ≤ 3.879` for cubes, after Yongxi Lin).
Code stack (each code has a job, not just a label):
- 26D15 (inequalities for sums, series and integrals): the weak-type
  inequality is the statement.
- 35R11 (free boundary problems / maximal functions in PDE): where the
  maximal operator is consumed.
- 42B25 (maximal functions): the operator itself.
- math.CA / math.FA: the join keys to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

open MeasureTheory Set

namespace Constant47a

/-- The closed axis-parallel square of radius `r` centered at `x` in `ℝ²`,
as a closed `ℓ∞` ball. -/
def cube (x : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  {y | ∀ i, |y i - x i| ≤ r}

/-- The centered Hardy–Littlewood maximal operator associated to squares. -/
noncomputable def maximal (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r : ℝ, 0 < r ∧
    v = (∫ y in cube x r, |f y| ∂volume) / (volume (cube x r)).toReal}

/-- **Tao's Optimization Constant 47a / centered Hardy–Littlewood maximal
constant in dimension 2**: the smallest constant `c₂` such that
`α |{x : M₂ f(x) ≥ α}| ≤ c₂ ‖f‖₁` for every integrable `f` and `α > 0`. -/
@[optimization_constant "47a"]
noncomputable def C47a : ℝ :=
  sInf {c : ℝ | ∀ f : (Fin 2 → ℝ) → ℝ, Integrable f → ∀ α : ℝ, 0 < α →
    ENNReal.ofReal α * volume {x | α ≤ maximal f x} ≤
      ENNReal.ofReal c * ENNReal.ofReal (∫ y, |f y|)}

/-- A known lower bound. -/
@[category research solved, AMS 26 35 42]
theorem c47a_lower_bound : 1.6855 ≤ C47a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 26 35 42]
theorem c47a_upper_bound : C47a ≤ 3.879 := by
  sorry

def c47a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 26 35 42]
theorem c47a_eq : C47a = c47a_eq.answer := by
  sorry

end Constant47a

