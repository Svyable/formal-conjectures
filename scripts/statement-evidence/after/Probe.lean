/-
Copyright 2025 The Formal Conjectures Authors.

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
import FormalConjecturesUtil.Attributes.Basic
open ProblemAttributes
namespace FCStatementProbe
@[category textbook] theorem target (n : Nat) : n = n := by sorry
theorem good (m : Nat) : m = m := rfl
theorem wrong (n : Nat) (_h : n > 0) : n = n := rfl
theorem usesPlaceholder (n : Nat) : n = n := target n
@[category textbook] theorem strengthened (n : Nat) (_h : n > 0) : n = n := by sorry
@[category textbook] theorem weakened (n : Nat) : n = n := by sorry
@[category textbook, formal_proof using lean4 at "https://example.invalid/new"] theorem linkOnly : True := by sorry
@[category research solved] theorem categoryOnly : True := by sorry
@[category textbook] theorem renamedNew : True := by sorry
@[category textbook] theorem hypothesis : ∀ n : Nat, n = n := by sorry
@[category textbook, conditional formal_proof using lean4 at "https://example.invalid/conditional" assuming hypothesis]
theorem conditionalLink : True := by sorry
end FCStatementProbe
