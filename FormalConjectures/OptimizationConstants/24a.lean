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
# Tao's Optimization Constant 24a / Komlós discrepancy constant

*References:*
- Tao's Optimization Constant 24a: https://teorth.github.io/optimizationproblems/constants/24a.html
- Palomar PALOMAR-2026-09-18-000003
  (`Komlos.exists_sign_forall_abs_sum_apply_le`, bound 36).
- Lower bound `1 + √2`: see Tao's page for the reference.
Code stack (each code has a job, not just a label):
- 05C65 (hypergraph discrepancy): signs are chosen against columns; this is
  the discrepancy being bounded.
- 05D40 (extremal set theory): extremal matrices witness the lower bound.
- 11K38 (irregularities of distribution): discrepancy of signed sums.
- 68R05 (discrete structures in computer science): the signing is an
  algorithm; its existence is the theorem.
- math.CO / cs.DM: the join keys to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant24a

/-- The sign discrepancy of a real matrix: the least, over sign vectors, of
the supremum norm of the signed column sum. -/
noncomputable def disc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ x : Fin n → Bool, ⨆ i, |∑ j, A i j * (if x j then 1 else -1)|

/-- **Tao's Optimization Constant 24a / Komlós discrepancy constant**:
the supremum, over all `n ≥ 1` and all real `n × n` matrices whose columns
have Euclidean norm at most `1`, of the sign discrepancy. The Komlós
conjecture, that this is finite, is proved; see the upper bound below. -/
@[optimization_constant "24a"]
noncomputable def C24a : ℝ :=
  sSup {d : ℝ | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    1 ≤ n ∧ (∀ j, ∑ i, (A i j) ^ 2 ≤ 1) ∧ d = disc A}

/-- A known lower bound. -/
@[category research solved, AMS 5 11 68]
theorem c24a_lower_bound : 1 + Real.sqrt 2 ≤ C24a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11 68]
theorem c24a_upper_bound : C24a ≤ 36 := by
  sorry

def c24a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11 68]
theorem c24a_eq : C24a = c24a_eq.answer := by
  sorry

end Constant24a

