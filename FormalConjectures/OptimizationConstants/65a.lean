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
# Tao's Optimization Constant 65a / Linnik's constant

*References:*
- Tao's Optimization Constant 65a: https://teorth.github.io/optimizationproblems/constants/65a.html
- Palomar PALOMAR-2026-10-01-000020 formalizes components of the proof
  that `C65a ≤ 3.99`; its abstract states explicitly that the bound itself
  is not formally verified there, so the upper bound below is the classical
  `5` of Xylouris (see Tao's page).
Code stack (each code has a job, not just a label):
- 11M20 (Dirichlet L-functions): zeros of `L`-functions control the least
  prime in a progression.
- 11M26 (nonvanishing of L-functions): zero-free regions are the input.
- 11N13 (primes in progressions): the least-prime function `P(a, q)`.
- 11N35 (sieves): the near-density estimates behind current exponents.
- 11Y35 (analytic computations): certificate checking in the `3.99` proof.
- 68V15 (theorem proving): the Palomar formalization of those components.
- 90C05 (linear programming): the LP certificates in the terminal cases.
- math.NT: the join key to the Palomar entry above.

Exact label: statement-only. The bounds below are stated with `sorry`, as is
standard in this repository; no proof is claimed in this file. Palomar entries
cited above prove bounds for their own Challenge encodings; equivalence with
the definition below is not formalized here, so no `formal_proof` attribute is
attached.
-/

@[expose] public section

namespace Constant65a

/-- The least prime in the progression `a mod q` (junk value `0` if there
is none, which Dirichlet's theorem rules out for `Nat.Coprime a q`). -/
noncomputable def leastPrime (a q : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p % q = a % q}

/-- **Tao's Optimization Constant 65a / Linnik's constant**: the infimum of
exponents `L` for which `P(a, q) ≤ C q^L` for some constant `C`, uniformly
over `q ≥ 2` and `a` coprime to `q`. -/
@[optimization_constant "65a"]
noncomputable def C65a : ℝ :=
  sInf {L : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∀ a : ℕ,
    Nat.Coprime a q → (leastPrime a q : ℝ) ≤ C * (q : ℝ) ^ L}

/-- A known lower bound. -/
@[category research solved, AMS 11 68 90]
theorem c65a_lower_bound : 1 ≤ C65a := by
  sorry

/-- A known upper bound. -/
@[category research solved, AMS 11 68 90]
theorem c65a_upper_bound : C65a ≤ 5 := by
  sorry

def c65a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 11 68 90]
theorem c65a_eq : C65a = c65a_eq.answer := by
  sorry

end Constant65a

