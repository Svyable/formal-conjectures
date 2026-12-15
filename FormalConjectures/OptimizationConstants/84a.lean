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
# Tao's Optimization Constant 84a / Erdős unit distance exponent

*References:*
- Tao's Optimization Constant 84a: https://teorth.github.io/optimizationproblems/constants/84a.html
- Palomar PALOMAR-2026-10-01-000018 formalizes the exponent `1.04315`
  conditionally on one zeta inequality; the unconditional lower bound
  `1.043171` is the paper result recorded on Tao's page.
- Upper bound `4/3`: Spencer–Szemerédi–Trotter; see Tao's page.
Code stack (each code has a job, not just a label):
- 11R37 (algebraic number theory, class field): the construction lives in
  a tower of quadratic extensions.
- 20C05 (group representations): incidence bounds via representation theory
  are a competing upper-bound route.
- 52C10 (discrete geometry, unit distances): the problem itself.
- math.CO / math.NT: the join keys to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant84a

/-- The number of unordered unit-distance pairs in a finite planar set. -/
noncomputable def unitPairs (P : Finset (ℝ × ℝ)) : ℕ :=
  ((P ×ˢ P).filter fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    p.1 < p.2 ∧ (p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2 = 1).card

/-- `u(n)`: the maximum number of unit distances among `n` planar points. -/
noncomputable def u (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ k = unitPairs P}

/-- **Tao's Optimization Constant 84a / Erdős unit distance exponent**:
`limsup_{n → ∞} log u(n) / log n`. Erdős conjectured the value `1`; this
was disproved in 2026 (see Tao's page). -/
@[optimization_constant "84a"]
noncomputable def C84a : ℝ :=
  Filter.limsup (fun n : ℕ => Real.log (u n) / Real.log n) Filter.atTop

/-- A known lower bound. -/
@[category research solved, AMS 11 20 52]
theorem c84a_lower_bound : 1.043171 ≤ C84a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 11 20 52]
theorem c84a_upper_bound : C84a ≤ 4 / 3 := by
  sorry

def c84a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 11 20 52]
theorem c84a_eq : C84a = c84a_eq.answer := by
  sorry

end Constant84a

