import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Interval counts for the squarefree extension sieve

The number of integers in a half-open interval lying in one residue class is a
difference of integer quotients. In particular its error from the interval length
divided by the modulus is strictly less than one.
-/

namespace Erdos1103

private theorem div_le_iff_residue_le {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (X j : ℕ) : (X + (q - 1 - r)) / q ≤ j ↔ X ≤ r + q * j := by
  let t := q - 1 - r
  change (X + t) / q ≤ j ↔ _
  have ht : t + r + 1 = q := by dsimp [t]; omega
  have he := Nat.mod_add_div (X + t) q
  have hm := Nat.mod_lt (X + t) hq
  constructor
  · intro hj
    have hp := Nat.mul_le_mul_left q hj
    omega
  · intro hj
    by_contra! hbad
    have hp := Nat.mul_le_mul_left q (show j + 1 ≤ (X + t) / q by omega)
    rw [Nat.mul_succ] at hp
    omega

/-- The exact count in `[X,X+H)` of a residue class modulo `q`. -/
theorem card_residue_interval {q r : ℕ} (hq : 0 < q) (hr : r < q) (X H : ℕ) :
    ((Finset.Ico X (X + H)).filter (fun n => n % q = r)).card =
      (X + H + (q - 1 - r)) / q - (X + (q - 1 - r)) / q := by
  let t := q - 1 - r
  let J := Finset.Ico ((X + t) / q) ((X + H + t) / q)
  let S := (Finset.Ico X (X + H)).filter (fun n => n % q = r)
  have hcard : J.card = S.card := by
    refine Finset.card_bij (fun j _ => r + q * j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
      have hlo' := (div_le_iff_residue_le hq hr X j).mp hlo
      have hhi' : r + q * j < X + H :=
        lt_of_not_ge (fun h => (not_le_of_gt hhi) ((div_le_iff_residue_le hq hr (X + H) j).mpr h))
      have hres : (r + q * j) % q = r := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hr, Nat.add_zero,
          Nat.mod_eq_of_lt hr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo', hhi'⟩, hres⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hij)
    · intro n hn
      obtain ⟨hn, hres⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
      have he : r + q * (n / q) = n := hres ▸ Nat.mod_add_div n q
      refine ⟨n / q, Finset.mem_Ico.mpr ⟨?_, ?_⟩, he⟩
      · exact (div_le_iff_residue_le hq hr X _).mpr (he.symm ▸ hlo)
      · exact lt_of_not_ge (fun h =>
          (not_le_of_gt hhi) (he ▸ (div_le_iff_residue_le hq hr (X + H) _).mp h))
  change S.card = _
  rw [← hcard]
  exact Nat.card_Ico _ _

/-- The integer-scaled absolute error in one residue-class interval count is below
the modulus. This is equivalent to an error strictly less than one before scaling. -/
theorem card_residue_interval_error {q r : ℕ} (hq : 0 < q) (hr : r < q) (X H : ℕ) :
    let C := ((Finset.Ico X (X + H)).filter (fun n => n % q = r)).card
    H < q * C + q ∧ q * C < H + q := by
  dsimp only
  rw [card_residue_interval hq hr]
  let t := q - 1 - r
  let a := (X + t) / q
  let b := (X + H + t) / q
  change H < q * (b - a) + q ∧ q * (b - a) < H + q
  have hab : a ≤ b := Nat.div_le_div_right (by omega : X + t ≤ X + H + t)
  have hmul : q * a ≤ q * b := Nat.mul_le_mul_left q hab
  have ha := Nat.mod_add_div (X + t) q
  have hb := Nat.mod_add_div (X + H + t) q
  change (X + t) % q + q * a = X + t at ha
  change (X + H + t) % q + q * b = X + H + t at hb
  have hma := Nat.mod_lt (X + t) hq
  have hmb := Nat.mod_lt (X + H + t) hq
  rw [Nat.mul_sub]
  omega

/-- For a finite set of residue classes, the total rounding error does not exceed
the number of classes. This is the counting bound used after applying CRT. -/
theorem card_residue_set_interval_error {q : ℕ} (hq : 0 < q) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) (X H : ℕ) :
    let C := ((Finset.Ico X (X + H)).filter (fun n => n % q ∈ R)).card
    H * R.card ≤ q * C + q * R.card ∧ q * C ≤ H * R.card + q * R.card := by
  dsimp only
  let I := Finset.Ico X (X + H)
  let T (r : ℕ) := I.filter (fun n => n % q = r)
  have heq : I.filter (fun n => n % q ∈ R) = R.biUnion T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, T]
    constructor
    · rintro ⟨hi, hr⟩
      exact ⟨x % q, hr, hi, rfl⟩
    · rintro ⟨r, hr, hi, h⟩
      exact ⟨hi, h.symm ▸ hr⟩
  have hdis : (↑R : Set ℕ).PairwiseDisjoint T := by
    intro a _ b _ hab
    change Disjoint (T a) (T b)
    rw [Finset.disjoint_left]
    intro n hna hnb
    exact hab ((Finset.mem_filter.mp hna).2.symm.trans (Finset.mem_filter.mp hnb).2)
  have hl : (∑ _r ∈ R, H) ≤ ∑ r ∈ R, (q * (T r).card + q) :=
    Finset.sum_le_sum fun r hr => ((card_residue_interval_error hq (hR r hr) X H).1).le
  have hu : (∑ r ∈ R, q * (T r).card) ≤ ∑ _r ∈ R, (H + q) :=
    Finset.sum_le_sum fun r hr => ((card_residue_interval_error hq (hR r hr) X H).2).le
  change H * R.card ≤ q * (I.filter (fun n => n % q ∈ R)).card + q * R.card ∧
    q * (I.filter (fun n => n % q ∈ R)).card ≤ H * R.card + q * R.card
  rw [heq, Finset.card_biUnion hdis]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hl
  rw [← Finset.mul_sum] at hu
  simp only [Finset.sum_const, nsmul_eq_mul] at hl hu
  change R.card * H ≤ q * (∑ r ∈ R, (T r).card) + R.card * q at hl
  change q * (∑ r ∈ R, (T r).card) ≤ R.card * (H + q) at hu
  rw [Nat.mul_comm R.card H, Nat.mul_comm R.card q] at hl
  rw [Nat.mul_comm R.card (H + q), Nat.add_mul] at hu
  exact ⟨hl, hu⟩

end Erdos1103

#print axioms Erdos1103.card_residue_interval
#print axioms Erdos1103.card_residue_interval_error

#print axioms Erdos1103.card_residue_set_interval_error

