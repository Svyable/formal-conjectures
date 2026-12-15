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
# Tao's Optimization Constant 94a / Online bin packing asymptotic competitive ratio

*References:*
- Tao's Optimization Constant 94a: https://teorth.github.io/optimizationproblems/constants/94a.html
- Palomar PALOMAR-2026-12-04-000001 (`Constant94a.c94_le_exact` and
  `Constant94a.c94_le_1570479158429`, upper bound `1.570479158429`).
- Lower bound `(1363 - √1387369) / 120 ≈ 1.5427809064`: see Tao's page.
Code stack (each code has a job, not just a label):
- 68W27 (online algorithms): irrevocable assignment is the constraint
  defining the constant.
- 90C05 (linear programming): dual pricing certificates prove the upper
  bounds.
- 90C27 (combinatorial optimization): bin packing itself.
- cs.DS / math.CO: the join keys to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant94a

/-- A deterministic online bin packing algorithm: the bin chosen for an
item may depend only on the items already seen and on the item itself. -/
structure OnlineAlgorithm where
  assign : List ℝ → ℝ → ℕ

/-- Run an online algorithm on a list of items, returning the bin chosen
for each item in order. -/
def runFrom (A : OnlineAlgorithm) : List ℝ → List ℝ → List ℕ
  | _, [] => []
  | hist, x :: xs => A.assign hist x :: runFrom A (hist ++ [x]) xs

/-- The number of bins used by `A` on `items`. -/
def binsUsed (A : OnlineAlgorithm) (items : List ℝ) : ℕ :=
  ((runFrom A [] items).map (· + 1)).foldr max 0

/-- An online algorithm is valid if it never overfills a bin, on any
instance with item sizes in `(0, 1]`. -/
def IsValid (A : OnlineAlgorithm) : Prop :=
  ∀ items : List ℝ, (∀ x ∈ items, 0 < x ∧ x ≤ 1) → ∀ b : ℕ,
    List.sum (((items.zip (runFrom A [] items)).filter
      (fun p => p.2 = b)).map Prod.fst) ≤ 1

/-- `OPT(I)`: the offline minimum number of bins for `items`. -/
noncomputable def optBins (items : List ℝ) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin items.length → ℕ,
    (∀ i, f i < k) ∧ ∀ b : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i => f i = b), items.get i ≤ 1}

/-- The asymptotic competitive ratio of an online algorithm, in the
equivalent form `inf {R : ∃ C, ∀ I, A(I) ≤ R · OPT(I) + C}`. -/
noncomputable def ratio (A : OnlineAlgorithm) : ℝ :=
  sInf {R : ℝ | ∃ C : ℝ, ∀ items : List ℝ,
    (∀ x ∈ items, 0 < x ∧ x ≤ 1) →
    (binsUsed A items : ℝ) ≤ R * optBins items + C}

/-- **Tao's Optimization Constant 94a / online bin packing asymptotic
competitive ratio**: the infimum of the asymptotic competitive ratio over
all deterministic online algorithms. -/
@[optimization_constant "94a"]
noncomputable def C94a : ℝ :=
  sInf {R : ℝ | ∃ A : OnlineAlgorithm, IsValid A ∧ R = ratio A}

/-- A known lower bound. -/
@[category research solved, AMS 68 90]
theorem c94a_lower_bound : (1363 - Real.sqrt 1387369) / 120 ≤ C94a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 68 90]
theorem c94a_upper_bound : C94a ≤ 1.570479158429 := by
  sorry

def c94a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 68 90]
theorem c94a_eq : C94a = c94a_eq.answer := by
  sorry

end Constant94a

