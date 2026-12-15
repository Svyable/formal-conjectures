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
# Tao's Optimization Constant 4b / Furstenberg–Sárközy exponent for square-difference-free sets

*References:*
- Tao's Optimization Constant 4b: https://teorth.github.io/optimizationproblems/constants/4b.html
- Palomar PALOMAR-2026-09-19-000006
  (`SarkozySubmission.improved_bound`, exponent `0.7580758318008816`),
  PALOMAR-2026-09-21-000004 (perfect-power differences), and
  PALOMAR-2026-08-26-000004 (`FsFormal.sdf_liminf_ge`).
- Upper bound: a power saving `C4b < 1`; see Tao's page.
Code stack (each code has a job, not just a label):
- 05C20 (directed graphs): square differences are edges to avoid.
- 05D05 (extremal set theory): largest square-difference-free subsets.
- 11B30 (additive bases): difference sets avoiding squares.
- 11B75 (combinatorial number theory): the finite sets quantified over.
- math.CO / math.NT: the join keys to the Palomar entries above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant4b

/-- A finite set of naturals has no nonzero square difference. -/
def SquareDifferenceFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ n : ℕ, 0 < n → (a : ℤ) - b ≠ n ^ 2

/-- **Tao's Optimization Constant 4b / Furstenberg–Sárközy exponent**:
the least constant `C` such that the largest square-difference-free subset
of `{1, …, N}` has size at most `N^(C + o(1))`, stated in `ε`-form:
for every `ε > 0` there is `K` with `|A| ≤ K N^(C + ε)` for all `N` and
all square-difference-free `A ⊆ {1, …, N}`. -/
@[optimization_constant "4b"]
noncomputable def C4b : ℝ :=
  sInf {C : ℝ | ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Finset.Icc 1 N → SquareDifferenceFree A →
    (A.card : ℝ) ≤ K * (N : ℝ) ^ (C + ε)}

/-- A known lower bound. -/
@[category research solved, AMS 5 11]
theorem c4b_lower_bound : 0.7580758318008816 ≤ C4b := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5 11]
theorem c4b_upper_bound : C4b < 1 := by
  sorry

def c4b_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11]
theorem c4b_eq : C4b = c4b_eq.answer := by
  sorry

end Constant4b

