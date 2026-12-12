import Mathlib

set_option autoImplicit false

namespace Erdos1005WXZ

/-- Verbatim Farey condition of the formal-conjectures problem. -/
def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

/-- The opposite-order condition in the exact source specification. -/
def Opposite (n : ℕ) (x y : ℚ) : Prop :=
  IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0

/-- Exact target, using the original intervening-fractions convention. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, Opposite n x y ∧ betweenCount n x y = k}

/-- Wang–Xie–Zhao's four residue-class upper bounds. -/
def U (n : ℕ) : ℕ :=
  n / 4 + (if n % 4 = 0 then 1 else if n % 4 = 3 then 4 else 2)

/-- The fifteen exceptional orders in Theorem 1.3. -/
def exceptions : Finset ℕ :=
  {7,9,11,15,19,23,25,27,31,35,39,49,51,63,91}

def Expected (n : ℕ) : ℕ :=
  U n - (if n = 15 ∨ n = 27 then 2 else if n ∈ exceptions then 1 else 0)

/-- Exact finite-to-global reduction in the correct implication direction.
    Its two arithmetic premises are not claimed or postulated as theorems. -/
theorem exact_from_bounds
    (lower : ∀ n ≥ 4, ∀ x y : ℚ,
      Opposite n x y → Expected n ≤ betweenCount n x y)
    (attained : ∀ n ≥ 4, ∃ x y : ℚ,
      Opposite n x y ∧ betweenCount n x y = Expected n) :
    ∀ n ≥ 4, f n = Expected n := by
  intro n hn
  obtain ⟨x, y, hxy, hcount⟩ := attained n hn
  have hmem : Expected n ∈
      {k | ∃ a b : ℚ, Opposite n a b ∧ betweenCount n a b = k} := by
    exact ⟨x,y,hxy,hcount⟩
  unfold f
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨Expected n, hmem⟩
    intro k hk
    obtain ⟨a,b,hab,rfl⟩ := hk
    exact lower n hn a b hab

/-- The source's exceptional-case convention, checked at six boundary orders. -/
example : Expected 4 = 2 := by decide
example : Expected 7 = 4 := by decide
example : Expected 15 = 5 := by decide
example : Expected 27 = 8 := by decide
example : Expected 91 = 25 := by decide
example : Expected 92 = 24 := by decide

/- BLOCKED: certify the two exact mathematical inputs to `exact_from_bounds`:
  (1) uniform lower bound for every opposite Farey pair, for all n >= 4;
  (2) existence of a pair attaining the predicted exceptional formula.
  WXZ Theorem 1.3 uses an analytic range n >= 5504798 and a finite
  verification for all 4 <= n <= 5504797. Neither is certified here.
  The conditional implication is NOT a proof of the all-n equality. -/

#print axioms exact_from_bounds
end Erdos1005WXZ
