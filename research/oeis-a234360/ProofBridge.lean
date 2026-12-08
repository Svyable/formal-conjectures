/-
Research-only replay bridge. The counterexample and full Lean proof are due to
Dev Pratap Singh (2026-11-26), with AI assistance (Claude).
Source, MIT: https://github.com/DevSingh05/oeis-a234360/tree/2dd137006c176c1b8780f50452e9a102f695d80c
This file is meant to be checked in that pinned project's Lake environment.
-/
import OeisA234360.Main

namespace SunA234360Replay

/-- The even-exponent case forces a unique candidate natural number. -/
theorem even_power_forces_candidate (k m p : ℕ)
    (h : (p + 1)^2 = k^2 * (k + 1)^(2*m)) :
    p = k * (k + 1)^m - 1 := by
  have he : (p + 1)^2 = (k * (k + 1)^m)^2 := by
    rw [h]
    ring
  have hs : p + 1 = k * (k + 1)^m :=
    Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) he
  omega

/-- A strict gap between consecutive squares rules out all natural square roots. -/
theorem no_square_between (q X : ℕ) (hlo : q^2 < X) (hhi : X < (q+1)^2) :
    ¬ ∃ p : ℕ, p^2 = X := by
  rintro ⟨p, hp⟩
  rw [← hp] at hlo hhi
  have h1 : q < p := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hlo
  have h2 : p < q + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hhi
  omega

/-- Exact negation of the benchmark's universal conjecture_4.
The imported certificate proof, not the open benchmark declaration, supplies this result. -/
theorem conjecture_4_refuted :
    ¬ ∀ n : ℕ, 3 < n →
      ∃ k, 0 < k ∧ k < n ∧
        ∃ p : ℕ, p.Prime ∧ (p + 1)^2 = k^2 * (k + 1)^(n - k).totient :=
  OeisA234360.conjecture_4_false

end SunA234360Replay

#print axioms SunA234360Replay.even_power_forces_candidate
#print axioms SunA234360Replay.no_square_between
#print axioms SunA234360Replay.conjecture_4_refuted
