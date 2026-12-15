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
# Tao's Optimization Constant 3e / Unnormalized single-set sum-difference exponent

*References:*
- Tao's Optimization Constant 3e: https://teorth.github.io/optimizationproblems/constants/3e.html
- Palomar PALOMAR-2026-12-02-000008 (`PalomarC3e.c3e_world_record`,
  `C3e > 1.2725583638973` via an explicit finite set) and
  PALOMAR-2026-10-29-000038 (the companion constant `3a`).
- Upper bound `4/3`: Freiman–Pigaev; see Tao's page.
Code stack (each code has a job, not just a label):
- 11B30 (additive bases): one set, its sumset against its difference set.
- math.CO / math.NT: the join keys to the Palomar entries above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant3e

/-- **Tao's Optimization Constant 3e / unnormalized single-set
sum-difference exponent**: the least constant `C` such that
`|A - A| ≤ |A + A|^C` for every finite nonempty set `A` of integers.
Unlike `3a`, there is no normalization by `|A|`. -/
@[optimization_constant "3e"]
noncomputable def C3e : ℝ :=
  sInf {C : ℝ | ∀ A : Finset ℤ, A.Nonempty →
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ C}

/-- A known lower bound. -/
@[category research solved, AMS 5 11]
theorem c3e_lower_bound : 1.2725583638973 < C3e := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11]
theorem c3e_upper_bound : C3e ≤ 4 / 3 := by
  sorry

def c3e_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11]
theorem c3e_eq : C3e = c3e_eq.answer := by
  sorry

end Constant3e

