import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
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

open Filter Asymptotics

/-- The entire exceptional-set Big-O deduction from a monotone real cutoff. -/
theorem exception_count_isBigO {g : ℕ → ℝ} (hg : Monotone g)
    (hg1 : ∀ᶠ X in atTop, 1 ≤ g X)
    (h : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, g x ≤ (y : ℝ) → y ≤ x →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y) :
    (fun X => ((exceptions X).card : ℝ)) =O[atTop] fun X => (X : ℝ) * g X := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  refine Asymptotics.IsBigO.of_bound ((A : ℝ) * A + 4) ?_
  filter_upwards [hg1, eventually_ge_atTop (1 : ℕ)] with X hXg hXn
  let H := ⌊g X⌋₊ + 1
  have hc : (exceptions X).card ≤ A * A + (X + 1) * H :=
    exception_card_le X A H fun x y hAx hx hHy hyx =>
      hA x hAx y ((hg hx).trans ((Nat.lt_floor_add_one (g X)).le.trans (by exact_mod_cast hHy))) hyx
  have hH : (H : ℝ) ≤ g X + 1 := by
    simp only [H, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ g X)) 1
  have hX : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXn
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hg0 : 0 ≤ g X := by linarith
  have hXg' : 1 ≤ (X : ℝ) * g X := by
    calc 1 = (1 : ℝ) * 1 := by norm_num
         _ ≤ (X : ℝ) * g X := mul_le_mul hX hXg zero_le_one hX0
  change |((exceptions X).card : ℝ)| ≤ _ * |(X : ℝ) * g X|
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (mul_nonneg hX0 hg0)]
  calc
    _ ≤ (A : ℝ) * A + ((X : ℝ) + 1) * (H : ℝ) := by exact_mod_cast hc
    _ ≤ (A : ℝ) * A + (2 * (X : ℝ)) * (2 * g X) := by
      apply add_le_add_right
      exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by positivity)
    _ ≤ ((A : ℝ) * A + 4) * ((X : ℝ) * g X) := by
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) A)
          (Nat.cast_nonneg (α := ℝ) A)) (sub_nonneg.mpr hXg')]

/-- The exact right-hand side of the published exception variant follows from
the eventual subadditivity variant at epsilon = 1. -/
theorem exceptions_of_rh_window
    (h : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      3 * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ (y : ℝ) → y ≤ x →
        Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y) :
    (fun X => ((exceptions X).card : ℝ)) =O[atTop]
      fun X => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ (2 : ℕ) := by
  let c := (3 : ℝ) / (8 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℕ → ℝ := fun x => c * Real.sqrt x * Real.log x ^ (2 : ℕ)
  have hg : Monotone g := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    dsimp [g]
    by_cases ha : a = 0
    · subst a
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul]
      positivity
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
      have hl : 0 ≤ Real.log a := Real.log_nonneg ha1
      have hl' : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab'
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab') hc.le)
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hl') (add_nonneg hl (hl.trans hl'))])
        (sq_nonneg _) (by positivity)
  have hg1 : ∀ᶠ X in atTop, 1 ≤ g X := by
    have ht : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (max 1 (1 / c)), eventually_ge_atTop (1 : ℕ)]
      with X hlog hX
    have hX' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hm := mul_le_mul_of_nonneg_left ((le_max_right 1 (1 / c)).trans hlog) hc.le
    have hL := (le_max_left 1 (1 / c)).trans hlog
    have hcs : 1 ≤ c * Real.log X := by
      rwa [show c * (1 / c) = 1 by field_simp] at hm
    have hs : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX'
    dsimp [g]
    calc
      1 = (1 : ℝ) * 1 * 1 := by norm_num
      _ ≤ (c * Real.log X) * Real.sqrt X * Real.log X := by
        exact mul_le_mul (mul_le_mul hcs hs zero_le_one (by linarith))
          hL zero_le_one (by positivity)
      _ = _ := by ring
  have h' : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, g x ≤ (y : ℝ) → y ≤ x →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
    filter_upwards [h] with X hX y hy hyx
    apply hX y _ hyx
    convert hy using 1
    dsimp [g, c]
    ring
  have hh := exception_count_isBigO hg hg1 h'
  have hh' : (fun X => ((exceptions X).card : ℝ)) =O[atTop]
      (fun X : ℕ => c * ((X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ (2 : ℕ))) := by
    apply hh.congr' EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    have hXp : 0 < (X : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hX)
    have he : (X : ℝ) ^ (3 / 2 : ℝ) = (X : ℝ) * Real.sqrt X := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hXp,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    change (X : ℝ) * g X = c * ((X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ (2 : ℕ))
    rw [he]
    dsimp [g]
    ring
  exact hh'.of_const_mul_right

end Erdos855Reduction

#print axioms Erdos855Reduction.exception_card_le
#print axioms Erdos855Reduction.subadditive_of_model_margin
#print axioms Erdos855Reduction.subadditive_of_two_cutoffs
#print axioms Erdos855Reduction.exception_count_isBigO
#print axioms Erdos855Reduction.exceptions_of_rh_window
