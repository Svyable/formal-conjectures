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
# Tao's Optimization Constant 60a / Favard-length decay exponent

*References:*
- Tao's Optimization Constant 60a: https://teorth.github.io/optimizationproblems/constants/60a.html
- Palomar PALOMAR-2026-09-24-000001
  (`Favard.one_quarter_le_decayExponent`, `1/4 ≤ C60a`, and
  `Favard.decayExponent_le_one`, `C60a ≤ 1`).
Code stack (each code has a job, not just a label):
- 28A75 (length, area, volume): Favard length is an averaged projection
  length.
- 28A80 (fractals): the four-corner Cantor set approximants `Kₙ`.
- 42A38 (Fourier analysis on fractals): projection decay is Fourier decay.
- math.CA / math.MG: the join keys to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

open MeasureTheory Set

namespace Constant60a

/-- The `n`-th stage of the middle-half Cantor set: keep `[0, 1/4]` and
`[3/4, 1]`, and iterate. -/
def cantorStage : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun x => x / 4) '' cantorStage n ∪
      (fun x => 3 / 4 + x / 4) '' cantorStage n

/-- The four-corner Cantor approximant `Kₙ = Cₙ × Cₙ`. -/
def K (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ cantorStage n ∧ p.2 ∈ cantorStage n}

/-- Orthogonal projection of a planar set onto the direction at angle `θ`. -/
def proj (θ : ℝ) (E : Set (ℝ × ℝ)) : Set ℝ :=
  {t : ℝ | ∃ p ∈ E, t = Real.cos θ * p.1 + Real.sin θ * p.2}

/-- The Favard length: mean projected length over all directions. -/
noncomputable def favardLength (E : Set (ℝ × ℝ)) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (volume (proj θ E)).toReal

/-- **Tao's Optimization Constant 60a / Favard-length decay exponent**:
the supremum of `α ≥ 0` for which `Fav(Kₙ) ≤ C n^(-α)` for some `C > 0`
and all `n`. The shift `n ↦ n + 1` only avoids the junk value at `n = 0`. -/
@[optimization_constant "60a"]
noncomputable def C60a : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    favardLength (K n) ≤ C * ((n : ℝ) + 1) ^ (-α)}

/-- A known lower bound. -/
@[category research solved, AMS 28 42]
theorem c60a_lower_bound : 1 / 4 ≤ C60a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 28 42]
theorem c60a_upper_bound : C60a ≤ 1 := by
  sorry

def c60a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 28 42]
theorem c60a_eq : C60a = c60a_eq.answer := by
  sorry

end Constant60a

