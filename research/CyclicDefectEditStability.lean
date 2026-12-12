import Mathlib

/-!
# One-sided cyclic defect charging

Research-only proof candidate. The geometric incidence bound is an explicit
hypothesis; this file proves the finite charging step, not the HZ inverse theorem.
Replay: lake env lean research/CyclicDefectEditStability.lean
-/

namespace CyclicDefectEditStability

/-- A weighted family of missing classes charged to deleted marks is bounded
by the number of marks times the uniform bound on each charge fiber. -/
theorem weighted_charge_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (missing : Finset α) (deleted : Finset β) (charge : α → β)
    (w : α → ℕ) (H L : ℕ)
    (hcharge : ∀ a ∈ missing, charge a ∈ deleted)
    (hw : ∀ a ∈ missing, w a ≤ H)
    (hfiber : ∀ b ∈ deleted,
      (missing.filter (fun a => charge a = b)).card ≤ L) :
    (∑ a ∈ missing, w a) ≤ deleted.card * (L * H) := by
  classical
  calc
    (∑ a ∈ missing, w a) ≤ ∑ a ∈ missing, H :=
      Finset.sum_le_sum hw
    _ = missing.card * H := by simp [Nat.mul_comm]
    _ ≤ (deleted.card * L) * H := by
      apply Nat.mul_le_mul_right
      calc
        missing.card = ∑ b ∈ deleted,
            (missing.filter (fun a => charge a = b)).card := by
          simpa only [Finset.card_eq_sum_ones] using
            (Finset.sum_fiberwise_of_maps_to hcharge (fun _ : α => (1 : ℕ))).symm
        _ ≤ ∑ _b ∈ deleted, L := Finset.sum_le_sum hfiber
        _ = deleted.card * L := by simp [Nat.mul_comm]
    _ = deleted.card * (L * H) := Nat.mul_assoc _ _ _

/-- A positive weighted missing-class lower bound forces a deletion budget,
without an insertion parameter. -/
theorem deletion_budget (defect d L H target : ℕ)
    (hlower : target ≤ defect) (hupper : defect ≤ d * (L * H)) :
    target ≤ d * (L * H) :=
  hlower.trans hupper

#print axioms weighted_charge_bound
#print axioms deletion_budget

end CyclicDefectEditStability
