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
# Tao's Optimization Constant 3a / The Gyarmati–Hennecart–Ruzsa sum-difference constant

*References:*
- Tao's Optimization Constant 3a: https://teorth.github.io/optimizationproblems/constants/3a.html
- Palomar PALOMAR-2026-10-29-000038 (`PalomarC3a.c3a_gt_121418`,
  `C3a > 1.21418`), PALOMAR-2026-09-30-000021 (upper bound
  `(13524e-7359)/(9451e-3286) = 1.312373302115…`, improving `4/3`), and
  PALOMAR-2026-12-02-000008 (the companion constant `3e`).
Code stack (each code has a job, not just a label):
- 11B30 (additive bases): sumset versus difference set growth is the whole
  statement.
- 11B75 (combinatorial number theory): finite integer sets are the objects
  quantified over.
- 94A17 (measures of information): non-Shannon entropy inequalities are the
  current upper-bound engine.
- math.CO / math.NT: the join keys to the Palomar entries above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant3a

/-- **Tao's Optimization Constant 3a / Gyarmati–Hennecart–Ruzsa
sum-difference constant**: the supremum of exponents `θ` such that for
every `K > 1` there is a positive constant `c` and arbitrarily large finite
nonempty integer sets `X` with nonempty partners `Y` satisfying
`|X + Y| ≤ K |X|` and `c |X + Y|^θ ≤ |X - Y|`. This is the quantifier form
used in Palomar PALOMAR-2026-10-29-000038. -/
@[optimization_constant "3a"]
noncomputable def C3a : ℝ :=
  sSup {θ : ℝ | ∀ K : ℝ, 1 < K → ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ,
    ∃ X Y : Finset ℤ, X.Nonempty ∧ Y.Nonempty ∧ M ≤ X.card ∧
      ((X + Y).card : ℝ) ≤ K * X.card ∧
      c * ((X + Y).card : ℝ) ^ θ ≤ ((X - Y).card : ℝ)}

/-- A known lower bound. -/
@[category research solved, AMS 5 11]
theorem c3a_lower_bound : 1.21418 < C3a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11]
theorem c3a_upper_bound : C3a ≤ 4 / 3 := by
  sorry

def c3a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11]
theorem c3a_eq : C3a = c3a_eq.answer := by
  sorry

end Constant3a

