import Lean.Elab.Tactic.Omega

/-! Arithmetic interface for the sharp seven-edit stability theorem.
    The combinatorial realization of these hypotheses is a separate target. -/
namespace Erdos1008Repair

theorem componentwise_budget (z t u d q l delta edits : ℕ)
    (hdelta : delta = z + t + u)
    (hd : d ≤ t)
    (hq : q = u + t + d)
    (hl : l ≤ d + q)
    (hedits : edits ≤ delta + 2 * l) :
    edits ≤ z + 3 * u + 7 * t := by
  omega

theorem seven_edit_budget (z t u d q l delta edits : ℕ)
    (hdelta : delta = z + t + u)
    (hd : d ≤ t)
    (hq : q = u + t + d)
    (hl : l ≤ d + q)
    (hedits : edits ≤ delta + 2 * l) :
    edits ≤ 7 * delta := by
  have h := componentwise_budget z t u d q l delta edits hdelta hd hq hl hedits
  omega

theorem sharp_budget (removed added : ℕ) (hr : 3 ≤ removed)
    (hadd : added = removed + 1) : 7 ≤ removed + added := by
  omega

example : ¬ (7 : ℕ) ≤ 6 := by decide

#print axioms componentwise_budget
#print axioms seven_edit_budget
#print axioms sharp_budget

end Erdos1008Repair
