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
# Kovalev's upper Hardy-norm inequality for matrices

* [L. V. Kovalev, *Hardy-type norms of matrices*, arXiv:2607.17373,
  equation (6.6)](https://arxiv.org/abs/2607.17373)
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Arxiv.«2607.17373»

local notation "E" n => EuclideanSpace ℝ (Fin n)
local notation "S" n => Metric.sphere (0 : E n) 1

/-- Normalized surface measure on the Euclidean unit sphere. -/
noncomputable def sphereLaw (n : ℕ) : Measure (S n) :=
  let μ := (volume : Measure (E n)).toSphere
  (μ Set.univ)⁻¹ • μ

/-- Squared Euclidean norm of the matrix applied to a unit vector. -/
noncomputable def normSqMul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : S n) : ℝ :=
  ∑ i, (∑ j, A i j * x.val j) ^ 2

/-- The Hardy norm $H^1$ of a real matrix. -/
noncomputable def hardyOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ x, Real.sqrt (normSqMul A x) ∂(sphereLaw n)

/-- The Hardy norm $H^4$ of a real matrix. -/
noncomputable def hardyFour {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (∫ x, normSqMul A x ^ 2 ∂(sphereLaw n)))

/-- For real $n\times n$ matrices with $n>2$, the normalized trace pairing of $A$ and $B$
is bounded by the product of the $H^4$ norm of $A$ and the $H^1$ norm of $B$. -/
@[category research open, AMS 15 46]
theorem upper_hardy_duality {n : ℕ} (hn : 2 < n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (A.transpose * B) / (n : ℝ) ≤ hardyFour A * hardyOne B := by
  sorry

end Arxiv.«2607.17373»
