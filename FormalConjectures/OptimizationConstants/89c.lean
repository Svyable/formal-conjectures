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
# Tao's Optimization Constant 89c / Ramsey multiplicity constant of K₆

*References:*
- Tao's Optimization Constant 89c: https://teorth.github.io/optimizationproblems/constants/89c.html
- Palomar PALOMAR-2026-12-02-000004
  (`QuenchCerts.c89c_le_exact`, the exact rational upper bound below, and
  `QuenchCerts.c89c_le_07406877630_mul_2pow_neg14`).
- Lower bound: averaging over `K₂₅₂`, since `R(6, 6) ≤ 252`; see Tao's
  page. Bounds are usually quoted as multiples of `2^(-14)`.
Code stack (each code has a job, not just a label):
- 05C35 (extremal graph theory): monochromatic `K₆` density.
- 05D10 (Ramsey theory): the multiplicity constant is a Ramsey density.
- math.CO: the join key to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant89c

/-- The number of monochromatic `K₆` vertex sets in a symmetric
2-colouring of the edges of `Kₙ`. -/
def monoCount (n : ℕ) (c : Fin n → Fin n → Bool) : ℕ :=
  ((Finset.univ.powersetCard 6).filter fun S : Finset (Fin n) =>
    ∃ b : Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i j = b).card

/-- The minimum monochromatic `K₆` density over 2-colourings of `Kₙ`. -/
noncomputable def minDensity (n : ℕ) : ℝ :=
  ⨅ c : {c : Fin n → Fin n → Bool // ∀ i j, c i j = c j i},
    (monoCount n c.1 : ℝ) / (n.choose 6 : ℝ)

/-- **Tao's Optimization Constant 89c / Ramsey multiplicity constant of
`K₆`**: the limit of the minimum monochromatic `K₆` density, stated as a
`liminf` (the limit is known to exist, by graphon compactness). -/
@[optimization_constant "89c"]
noncomputable def C89c : ℝ :=
  Filter.liminf minDensity Filter.atTop

/-- A known lower bound. -/
@[category research solved, AMS 5]
theorem c89c_lower_bound : 1 / (Nat.choose 252 6 : ℝ) ≤ C89c := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 5]
theorem c89c_upper_bound : C89c ≤ 291642684592835492281149 / 6451130939727446197512699904 := by
  sorry

def c89c_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5]
theorem c89c_eq : C89c = c89c_eq.answer := by
  sorry

end Constant89c

