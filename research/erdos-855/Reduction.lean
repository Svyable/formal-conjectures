import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Finite reductions for Chahal–Elma–Fellini–Vatwani–Vo, Corollaries 1.2 and 1.5.
    This file assumes neither RH nor Schoenfeld's theorem. -/
namespace Erdos855Reduction

def exceptions (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 X).product (Finset.Icc 2 X)).filter fun p =>
    p.2 ≤ p.1 ∧ Nat.primeCounting p.1 + Nat.primeCounting p.2 <
      Nat.primeCounting (p.1 + p.2)

theorem exception_card_le (X A H : ℕ)
    (h : ∀ x y : ℕ, A ≤ x → x ≤ X → H ≤ y → y ≤ x →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y) :
    (exceptions X).card ≤ A * A + (X + 1) * H := by
  let small := (Finset.range A).product (Finset.range A)
  let short := (Finset.range (X + 1)).product (Finset.range H)
  have cover : exceptions X ⊆ small ∪ short := by
    intro p hp
    obtain ⟨hp, horder, hfail⟩ := Finset.mem_filter.mp hp
    have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2
    apply Finset.mem_union.mpr
    by_cases ha : p.1 < A
    · exact Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr (lt_of_le_of_lt horder ha)⟩)
    · have hy : p.2 < H := by
        by_contra! hn
        exact (not_lt_of_ge (h p.1 p.2 (Nat.le_of_not_gt ha) hx hn horder)) hfail
      exact Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx), Finset.mem_range.mpr hy⟩)
  calc
    (exceptions X).card ≤ (small ∪ short).card := Finset.card_le_card cover
    _ ≤ small.card + short.card := Finset.card_union_le _ _
    _ = A * A + (X + 1) * H := by simp [small, short]


/-- If a model's subadditivity margin pays the three errors, so does the sequence. -/
theorem subadditive_of_model_margin {P L E : ℕ → ℝ} {x y : ℕ}
    (hx : |P x - L x| ≤ E x) (hy : |P y - L y| ≤ E y)
    (hxy : |P (x + y) - L (x + y)| ≤ E (x + y))
    (hm : E x + E y + E (x + y) ≤ L x + L y - L (x + y)) :
    P (x + y) ≤ P x + P y := by
  have hx' := (abs_le.mp hx).1
  have hy' := (abs_le.mp hy).1
  have hxy' := (abs_le.mp hxy).2
  linarith

/-- At a fixed base point, use the sharp error budget near the lower cutoff
and the coarse budget after the second cutoff. The same model margin pays both. -/
theorem subadditive_of_two_cutoffs {P L E : ℕ → ℝ} {x a b : ℕ}
    (hab : a ≤ b)
    (hmono : MonotoneOn (fun y => L x + L y - L (x + y)) (Set.Ici a))
    (herrors : ∀ t : ℕ, a ≤ t → |P t - L t| ≤ E t)
    (hnear : ∀ y : ℕ, a ≤ y → y ≤ b →
      E x + E y + E (x + y) ≤ L x + L a - L (x + a))
    (hfar : ∀ y : ℕ, b ≤ y → y ≤ x →
      E x + E y + E (x + y) ≤ L x + L b - L (x + b))
    {y : ℕ} (hay : a ≤ y) (hyx : y ≤ x) :
    P (x + y) ≤ P x + P y := by
  apply subadditive_of_model_margin (herrors x (hay.trans hyx)) (herrors y hay)
    (herrors (x + y) (by omega))
  by_cases hyb : y ≤ b
  · exact (hnear y hay hyb).trans (hmono (Set.mem_Ici.mpr le_rfl) hay hay)
  · have hby : b ≤ y := Nat.le_of_not_ge hyb
    exact (hfar y hby hyx).trans (hmono hab hay hby)

end Erdos855Reduction

#print axioms Erdos855Reduction.exception_card_le
#print axioms Erdos855Reduction.subadditive_of_model_margin
#print axioms Erdos855Reduction.subadditive_of_two_cutoffs
