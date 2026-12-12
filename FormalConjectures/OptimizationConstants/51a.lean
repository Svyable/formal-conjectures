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
# Tao's Optimization Constant 51a / Erdős maximum-term constant

*References:*
- Tao's Optimization Constant 51a: https://teorth.github.io/optimizationproblems/constants/51a.html
- Erdős Problem 513; Palomar PALOMAR-2026-12-05-000047
  (`Erdos513.maxTermConstant_le`, `C51a ≤ 31/50`).
- Lower bound `0.5850724`: see Tao's page for the reference.
Code stack (each code has a job, not just a label):
- 30D15 (entire functions, growth): `M(r, f)` and `μ(r, f)` are growth
  quantities of a transcendental entire function.
- 30D20 (entire functions, special classes): the extremal functions.
- 42A05 (trigonometric approximation): coefficient control along circles.
- math.CV: the join key to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant51a

/-- The Taylor coefficients of `f` at `0`. -/
noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / n.factorial

/-- The maximum term `μ(r, f) = max_n |aₙ| r^n`. -/
noncomputable def maxTerm (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun n : ℕ => ‖coeff f n‖ * r ^ n) '' Set.univ)

/-- The maximum modulus `M(r, f) = max_{|z| = r} |f(z)|`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖f z‖) '' {z | ‖z‖ = r})

/-- `β(f) = liminf_{r → ∞} μ(r, f) / M(r, f)`. -/
noncomputable def beta (f : ℂ → ℂ) : ℝ :=
  Filter.liminf (fun r : ℝ => maxTerm f r / maxModulus f r) Filter.atTop

/-- A transcendental entire function: entire and not a polynomial. -/
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ p : Polynomial ℂ, f ≠ fun z => p.eval z

/-- **Tao's Optimization Constant 51a / Erdős maximum-term constant**:
the supremum of `β(f)` over all transcendental entire functions `f`. -/
@[optimization_constant "51a"]
noncomputable def C51a : ℝ :=
  sSup {v : ℝ | ∃ f : ℂ → ℂ, IsTranscendentalEntire f ∧ v = beta f}

/-- A known lower bound. -/
@[category research solved, AMS 30 42]
theorem c51a_lower_bound : 0.5850724 ≤ C51a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 30 42]
theorem c51a_upper_bound : C51a ≤ 31 / 50 := by
  sorry

def c51a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 30 42]
theorem c51a_eq : C51a = c51a_eq.answer := by
  sorry

end Constant51a

