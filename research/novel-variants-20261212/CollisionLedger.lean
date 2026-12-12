/- SPDX-License-Identifier: Apache-2.0
Research candidate, AI-assisted. Not yet kernel-audited.
This file proves local witnesses, not the global cardinality theorem.
-/
import Mathlib

namespace NovelVariants.CollisionLedger

theorem shifted_collision {A : Finset ℤ} {x y d : ℤ}
    (hx : x ∈ A) (hy : y ∈ A) (hxd : x + d ∈ A)
    (hyd : y + d ∈ A) (hxy : x < y) (hd : 0 < d) :
    x ∈ A ∧ y + d ∈ A ∧ x ≤ y + d ∧
      ∃ u ∈ A, ∃ v ∈ A, x < u ∧ u ≤ v ∧ u + v = x + (y + d) := by
  refine ⟨hx, hyd, by omega, ?_⟩
  by_cases h : y ≤ x + d
  · exact ⟨y, hy, x + d, hxd, hxy, h, by omega⟩
  · exact ⟨x + d, hxd, y, hy, by omega, by omega, by omega⟩

theorem three_shift_sums_ordered {x y z d : ℤ} (hxy : x < y) (hyz : y < z) :
    x + y + d < x + z + d ∧ x + z + d < y + z + d := by
  constructor <;> omega

#print axioms shifted_collision
#print axioms three_shift_sums_ordered

end NovelVariants.CollisionLedger
