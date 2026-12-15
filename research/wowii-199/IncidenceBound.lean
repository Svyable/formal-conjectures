/-
Research arithmetic bridge for Written on the Wall II conjecture 199.
The full graph reduction is described in README.md.
-/
import Mathlib

namespace Wowii199CliqueNeighborhood

/-- The aggregate row, column and double-star bounds cannot coexist with
two more independent vertices than clique vertices. -/
theorem no_neighborhood_excess
    (c m d e : ℝ)
    (hc : 0 < c) (hd : 0 < d)
    (hrows : m * d ≤ e)
    (hcols : e ≤ c * (d + 1))
    (hpairs : 2 * d * (m * c - e) ≤ d * c * (c - 1)) :
    m < c + 2 := by
  by_contra! hm
  have hmd : (c + 2) * d ≤ m * d :=
    mul_le_mul_of_nonneg_right hm hd.le
  have hd2 : 2 * d ≤ c := by
    nlinarith only [hmd, hrows, hcols]
  have hpair' : 2 * (m * c - e) ≤ c * (c - 1) := by
    by_contra! hn
    have hpos : 0 < d * (2 * (m * c - e) - c * (c - 1)) :=
      mul_pos hd (sub_pos.mpr hn)
    nlinarith only [hpos, hpairs]
  have hmc : (c + 2) * c ≤ m * c :=
    mul_le_mul_of_nonneg_right hm hc.le
  have hdc : (2 * d) * c ≤ c * c :=
    mul_le_mul_of_nonneg_right hd2 hc.le
  nlinarith only [hpair', hmc, hdc, hcols, hc]

/-- Integral version of the arithmetic obstruction. -/
theorem no_nat_neighborhood_excess
    (c m d e : ℕ) (hc : 0 < c) (hd : 0 < d)
    (hrows : m * d ≤ e)
    (hcols : e ≤ c * (d + 1))
    (hpairs : 2 * d * m * c ≤ 2 * d * e + d * c * (c - 1)) :
    m ≤ c + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (m : ℝ) * d ≤ e := by exact_mod_cast hrows
  have hcol : (e : ℝ) ≤ c * (d + 1) := by exact_mod_cast hcols
  have hpr : (2 : ℝ) * d * m * c ≤
      2 * d * e + d * c * ((c : ℝ) - 1) := by
    have hs : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ c by omega)]
      norm_num
    -- Cast the natural inequality first, then replace the cast subtraction.
    have hh : (2 : ℝ) * d * m * c ≤ 2 * d * e + d * c * ((c - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpairs
    simpa only [hs] using hh
  have hpair : 2 * (d : ℝ) * ((m : ℝ) * c - e) ≤
      d * c * ((c : ℝ) - 1) := by
    nlinarith only [hpr]
  have h := no_neighborhood_excess (c : ℝ) m d e hc' hd' hr hcol hpair
  have hn : m < c + 2 := by exact_mod_cast h
  omega

end Wowii199CliqueNeighborhood

#print axioms Wowii199CliqueNeighborhood.no_neighborhood_excess
#print axioms Wowii199CliqueNeighborhood.no_nat_neighborhood_excess
