import Mathlib

/-!
Research-only Lean draft; not yet compiled. Run from the repository root:
  lake env lean research/erdos-1218/ChainGate.lean
No infinite-cardinal result is asserted here.
The linear order is the chain of meet nodes in the monotone case.
-/

namespace Erdos1218Research

/-- None is zero; some (orientation, colour) is a nonzero colour. -/
def tag (b : Bool) (c : Option Nat) : Option (Bool × Nat) :=
  c.map (fun n => (b, n))

theorem tag_eq_some {b d : Bool} {c : Option Nat} {n : Nat}
    (h : tag b c = some (d, n)) : b = d ∧ c = some n := by
  cases c with
  | none => simp [tag] at h
  | some m =>
    change some (b, m) = some (d, n) at h
    have hp := Option.some.inj h
    exact ⟨congrArg Prod.fst hp,
      congrArg (fun p : Bool × Nat => some p.2) hp⟩

def liftPair {α : Type*} [LinearOrder α] (f : α → α → Option Nat)
    (a b : α) : Option (Bool × Nat) :=
  if a < b then tag true (f a b) else tag false (f b a)

/-- Algebraic comparator for the four triple tests on consecutive first differences.
The min identities and the existence of the relevant chain of meet nodes
are separate mathematical obligations. -/
theorem no_nonzero_quadruple {α : Type*} [LinearOrder α]
    (f : α → α → Option Nat)
    (gate : ∀ a b c : α, ∀ n : Nat, a < b → b < c →
      f a b = some n → f b c = some n → f a c = some n → False)
    {a b c : α} (habne : a ≠ b) (hbcne : b ≠ c)
    {side : Bool} {n : Nat}
    (h₁ : liftPair f a b = some (side, n))
    (h₂ : liftPair f b c = some (side, n))
    (h₃ : liftPair f a (min b c) = some (side, n))
    (h₄ : liftPair f (min a b) c = some (side, n)) : False := by
  by_cases hab : a < b
  · have ha : tag true (f a b) = some (side, n) := by
      simpa [liftPair, hab] using h₁
    by_cases hbc : b < c
    · have hb : tag true (f b c) = some (side, n) := by
        simpa [liftPair, hbc] using h₂
      have hac := lt_trans hab hbc
      have hc : tag true (f a c) = some (side, n) := by
        simpa [liftPair, min_eq_left (le_of_lt hab), hac] using h₄
      exact gate a b c n hab hbc (tag_eq_some ha).2
        (tag_eq_some hb).2 (tag_eq_some hc).2
    · have hb : tag false (f c b) = some (side, n) := by
        simpa [liftPair, hbc] using h₂
      have h := (tag_eq_some ha).1.trans (tag_eq_some hb).1.symm
      cases h
  · have ha : tag false (f b a) = some (side, n) := by
      simpa [liftPair, hab] using h₁
    by_cases hbc : b < c
    · have hb : tag true (f b c) = some (side, n) := by
        simpa [liftPair, hbc] using h₂
      have h := (tag_eq_some ha).1.trans (tag_eq_some hb).1.symm
      cases h
    · have hb : tag false (f c b) = some (side, n) := by
        simpa [liftPair, hbc] using h₂
      have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) habne.symm
      have hcb : c < b := lt_of_le_of_ne (le_of_not_gt hbc) hbcne.symm
      have hca := lt_trans hcb hba
      have hc : tag false (f c a) = some (side, n) := by
        simpa [liftPair, min_eq_right (le_of_lt hcb), not_lt_of_ge (le_of_lt hca)] using h₃
      exact gate c b a n hcb hba (tag_eq_some hb).2
        (tag_eq_some ha).2 (tag_eq_some hc).2

#print axioms no_nonzero_quadruple

end Erdos1218Research
