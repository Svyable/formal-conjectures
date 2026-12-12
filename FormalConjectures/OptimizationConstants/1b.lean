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
# Tao's Optimization Constant 1b / Erdős minimum overlap constant

*References:*
- Tao's Optimization Constant 1b: https://teorth.github.io/optimizationproblems/constants/1b.html
- Erdős Problem 36; Palomar PALOMAR-2026-12-07-000006
  (`minOverlap_lower_bound`, lower bound 0.38063623, discrete form),
  PALOMAR-2026-12-05-000043 (lower bound 0.380580), and
  PALOMAR-2026-12-09-000001 (`Erdos36UB.erdos_36_upper_decimal`,
  upper bound 0.380855628332898537).
Code stack (each code has a job, not just a label):
- 11B30 (additive bases): the overlap integral is a convolution of the two
  complementary densities; it controls the constant.
- 11B75 (combinatorial number theory): the discrete minimum-overlap problem
  whose limit this constant is.
- 05D99 (extremal combinatorics): finite overlap minimizers supply the
  extremal sequences.
- 42A05 (trigonometric approximation): Fourier/Bessel certificates are how
  the current lower bounds are proved.
- math.CO / math.NT: the join keys to the Palomar entries above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

open MeasureTheory Set

namespace Constant1b

/-- **Tao's Optimization Constant 1b / Erdős minimum overlap constant**:
the largest constant `C` such that
`sup_{x ∈ [-2,2]} ∫_{-1}^1 f(t) g(x+t) dt ≥ C` for all nonnegative
`f, g : [-1,1] → [0,1]` with `f + g = 1` on `[-1,1]` and `∫ f = 1`,
where `f, g` are extended by zero outside `[-1,1]`. Integrability is
required so that every integral in the statement is the Lebesgue integral
rather than the junk value. -/
@[optimization_constant "1b"]
noncomputable def C1b : ℝ :=
  sSup {C : ℝ | ∀ f g : ℝ → ℝ,
    Integrable f → Integrable g →
    (∀ x : ℝ, Integrable fun t => f t * g (x + t)) →
    (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1 ∧ 0 ≤ g t ∧ g t ≤ 1 ∧
      f t + g t = 1) →
    (∀ t ∉ Icc (-1 : ℝ) 1, f t = 0 ∧ g t = 0) →
    ∫ t, f t = 1 →
    C ≤ sSup {∫ t in (-1 : ℝ)..1, f t * g (x + t) | x ∈ Icc (-2 : ℝ) 2}}

/-- A known lower bound. -/
@[category research solved, AMS 5 11 42]
theorem c1b_lower_bound : 0.38063623 ≤ C1b := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11 42]
theorem c1b_upper_bound : C1b ≤ 0.380855628332898537 := by
  sorry

def c1b_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11 42]
theorem c1b_eq : C1b = c1b_eq.answer := by
  sorry

end Constant1b

