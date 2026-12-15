import Mathlib

/-! Arithmetic core of insertion-matching rigidity. The existence of the
matching, its incidence bounds and the discrepancy estimate are not
formalized here. See insertion-matching-rigidity.md. -/
namespace InsertionMatchingRigidity

theorem upper_wrap_geometry (v x y u w : ℝ)
    (hy : y < v) (hu : u < v) (hw : 0 ≤ w)
    (h : y + u = x + w + v) :
    x < y ∧ x < u ∧
      ((2*y-x-v) + (2*u-x-v))/2 = w := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem lower_wrap_geometry (v x y u w : ℝ)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hw : w < v)
    (h : y + u = x + w - v) :
    y < x ∧ u < x ∧
      ((x-2*y) + (x-2*u))/2 = v-w := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Aggregate arithmetic after matching and discrepancy estimates.
The sum is normalized by the positive circumference. -/
theorem linear_deletion_bound (m d discrepancy g : ℝ)
    (hlower : (m/2-4*d-4*discrepancy)/8-4*d ≤ g)
    (hupper : g ≤ 3*discrepancy) :
    m/72-7*discrepancy/9 ≤ d := by
  linarith

#print axioms upper_wrap_geometry
#print axioms lower_wrap_geometry
#print axioms linear_deletion_bound

end InsertionMatchingRigidity
