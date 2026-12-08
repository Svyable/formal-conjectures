import Mathlib

/-! A finite arithmetic certificate from the LB-001 rational pairing model.
This file does not encode the hyperbolic manifold, smooth surfaces, Seiberg–Witten
invariants, or a global integral characteristic class. -/

namespace LB001Research

def linkRows : List (List ℤ) :=
  [[1,-1,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
   [0,1,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0],
   [1,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0],
   [0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0],
   [0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0],
   [0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,0],
   [0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,-1],
   [0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0],
   [0,-1,0,0,0,0,0,0,0,0,1,0,0,0,1,1],
   [1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
   [0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0],
   [0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0],
   [0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0],
   [0,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,1]]

def a : List ℤ := [2,-2,2,2,-2,-2,2,-2,-2,-2,2,2,2,2,2,-2]
def b : List ℤ := [-2,2,-2,1,-2,2,2,-2,-2,2,-1,2,2,2,2,-2]
def z : List ℤ := [-6,-4,4,4,-10,6,8,-8,-8,6,4,4,-6,4,8,-14]

def dot (u v : List ℤ) : ℤ := (List.zipWith (· * ·) u v).sum

theorem link_certificate : linkRows.map (fun row => dot row z) = a := by
  decide

theorem square_certificate : 16 * dot b z = 2176 := by
  decide

end LB001Research
