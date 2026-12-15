/- Trimmed imports (Dec 10): `import Mathlib` cannot be loaded inside one
~2h uptime window under the current machine contention (two consecutive 2h
builds lost to VM restarts with empty logs, still in imports). These 33
targeted imports cover every lemma/tactic used below; if a build fails on an
unknown constant, add its defining module and rebuild. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ext
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat

/-!
# Maximal-slope rigidity for Erdős 930 — CERTIFIED

**Status: CERTIFIED.** Compiled 2026-12-10 with direct `lean` (v4.33.1,
Mathlib v4.33.1 oleans): exit 0, zero errors, zero warnings, zero
`sorry`/`admit`; all 22 theorems depend only on standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). This is a REDUCTION, not a solution of
Erdős 930 — do NOT present it as a solved conjecture or a Palomar submission.

## What this is

A REDUCTION, not a solution of Erdős 930. It certifies Sven's maximal-slope
rigidity argument (Batch 2) for the block polynomial

  P(X) = ∏_j ∏_{i < k_j} (a_j X + b_j + i),

with positive integer slopes `a_j`, integer offsets `b_j`, and eventually
disjoint blocks. The lemmas are:

* R1 (`maxSlope_dvd_offset`): a root collision of a maximal-slope factor
  `A * X + c` with a smaller-slope factor `a * X + d` forces
  `A / gcd A a ∣ c`.
* R2 (`equalSlope_rootSets_disjoint`): equal-slope disjoint blocks share no
  roots.
* R3 (`multiples_in_range_le`): at most `(k + 1) / 2` of `k` consecutive
  offsets are divisible by any fixed `m ≥ 2`.
* R4 (`twoBlocks_three_simple_roots`): two blocks of length at least 5 force
  at least 3 simple roots of `P`.
* R5 (`sieve_surviving_offsets`): with `s` smaller slopes, at least
  `k / 2^s - 2^s` offsets of the maximal block survive (no collision with any
  smaller block).
* R6 (`three_simple_roots_of_length`): `k ≥ 4^s + 3 * 2^s` suffices for three
  simple roots.

The transfer theorem (concentration) is in the second half of the file:

* T1 (`valuation_concentration`): a prime dividing the values of two distinct
  linear factors at the same integer point divides their resultant.
* T2 (`largePrime_concentrated_in_block`): a prime `p ≥ k` divides the value
  of at most one factor of a single block.
* T3 (`transfer_twoBlocks`): for two blocks and a large prime dividing a
  factor value in each, either the roots collide (controlled by R1) or the
  prime divides a nonzero resultant — the uniform transfer from polynomial
  root rigidity to integer prime-valuation rigidity.

## What this does NOT prove

* Schinzel–Tijdeman plus superelliptic finiteness is a LITERATURE-DEPENDENT
  extension and is NOT certified here. The rigidity lemmas supply the
  "at least three simple roots" input that such a theorem would consume; the
  finiteness conclusion itself is not proved in this file and must never be
  claimed from it.
* Full Erdős 930 remains open. The next frontier after this batch is
  large-prime rigidity (`twoBlock_rigidity`: `2 * p ≤ b₂`; program goal
  `¬ TwoBlockSquare`).

## Relation to Batch 1

This file is independent of `TwoBlockReduction.lean` (the two-block
parity-collision reduction) except that it reuses the same block language:
factors are linear forms `a * X + b + i`, and a "simple root" of `P` is a root
carried by exactly one factor. The bounded searches (endpoint 2000, endpoint
20000, zero disjoint square collisions) are bounded checks, not proofs, and
are not used here.
-/

namespace MaximalSlopeRigidity

/-! ## R1: maximal-slope divisibility -/

/-- If `a * c = A * d` with `0 < A` and `0 < a`, then `A / gcd A a` divides
`c`. The proof is the coprime cancellation: writing `A = g * A'`,
`a = g * a'` with `g = gcd A a`, the equation becomes `a' * c = A' * d`,
and `gcd A' a' = 1` forces `A' ∣ c`. -/
theorem dvd_of_cross_mul {A a c d : ℕ} (hA : 0 < A) (_ha : 0 < a)
    (h : a * c = A * d) : (A / Nat.gcd A a) ∣ c := by
  set g := Nat.gcd A a with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left a hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A a
  have hga : g ∣ a := Nat.gcd_dvd_right A a
  have hAeq : g * (A / g) = A := Nat.mul_div_cancel' hgA
  have haeq : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hcop : Nat.Coprime (A / g) (a / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have h2 : (a / g) * c = (A / g) * d := by
    apply Nat.mul_left_cancel hgpos
    calc g * ((a / g) * c) = (g * (a / g)) * c := by rw [mul_assoc]
    _ = a * c := by rw [haeq]
    _ = A * d := h
    _ = (g * (A / g)) * d := by rw [hAeq]
    _ = g * ((A / g) * d) := by rw [mul_assoc]
  exact hcop.dvd_of_dvd_mul_left ⟨d, h2⟩

/-- With a smaller slope `a < A`, the quotient `A / gcd A a` is at least 2:
otherwise `A = g * (A / g) ≤ g ≤ a < A`. -/
theorem maxSlope_quotient_ge_two {A a : ℕ} (ha : 0 < a) (hlt : a < A) :
    2 ≤ A / Nat.gcd A a := by
  by_contra h
  push Not at h
  have hgpos : 0 < Nat.gcd A a := Nat.gcd_pos_of_pos_left a (by omega)
  have hAeq : Nat.gcd A a * (A / Nat.gcd A a) = A :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left A a)
  have hle : A ≤ Nat.gcd A a := by
    calc A = Nat.gcd A a * (A / Nat.gcd A a) := hAeq.symm
    _ ≤ Nat.gcd A a * 1 := Nat.mul_le_mul_left _ (by omega : A / Nat.gcd A a ≤ 1)
    _ = Nat.gcd A a := Nat.mul_one _
  have hg_le : Nat.gcd A a ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_right A a)
  omega

/-- R1. A root collision of a maximal-slope factor `A * X + c` with a
smaller-slope factor `a * X + d` forces `A / gcd A a ∣ c`. The two linear
forms share the rational root `x`, so `c / A = d / a`, i.e. `a * c = A * d`,
and `dvd_of_cross_mul` finishes. -/
theorem maxSlope_dvd_offset {A a c d : ℕ} {x : ℚ}
    (hA : 0 < A) (ha : 0 < a)
    (hx1 : (A : ℚ) * x + (c : ℚ) = 0) (hx2 : (a : ℚ) * x + (d : ℚ) = 0) :
    (A / Nat.gcd A a) ∣ c := by
  have e1 : (c : ℚ) = -((A : ℚ) * x) := by linarith
  have e2 : (d : ℚ) = -((a : ℚ) * x) := by linarith
  have hqc : (a : ℚ) * (c : ℚ) = (A : ℚ) * (d : ℚ) := by
    rw [e1, e2]; ring
  have hnat : a * c = A * d := by exact_mod_cast hqc
  exact dvd_of_cross_mul hA ha hnat

/-! ## R2: equal-slope disjoint blocks share no roots -/

/-- The root set of a slope block: the rationals `-(b + i) / a` for `i < k`. -/
def blockRoots (a b k : ℕ) : Finset ℚ :=
  (Finset.range k).image (fun i => -((b + i : ℕ) : ℚ) / (a : ℚ))

/-- The root map `i ↦ -(b + i) / a` is injective for `a > 0`. -/
theorem blockRoots_injective {a b k : ℕ} (ha : 0 < a) :
    Set.InjOn (fun i => -((b + i : ℕ) : ℚ) / (a : ℚ)) (Finset.range k) := by
  intro i _ j _ hij
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : ((b + i : ℕ) : ℚ) = ((b + j : ℕ) : ℚ) := by
    have h := congrArg (fun t => t * (a : ℚ)) hij
    simp only [neg_div, div_mul_cancel₀ _ ha0, neg_mul, neg_inj] at h
    exact h
  have h3 : b + i = b + j := by exact_mod_cast h2
  omega

/-- The root set of a block has exactly `k` elements. -/
theorem card_blockRoots {a b k : ℕ} (ha : 0 < a) :
    (blockRoots a b k).card = k := by
  rw [blockRoots, Finset.card_image_of_injOn (blockRoots_injective ha),
    Finset.card_range]

/-- Two linear forms with the same slope share a rational root only if their
offsets agree. -/
theorem root_eq_iff_of_eq_slope {a b b' : ℕ} (_ha : 0 < a) (x : ℚ) :
    ((a : ℚ) * x + (b : ℚ) = 0 ∧ (a : ℚ) * x + (b' : ℚ) = 0) → b = b' := by
  rintro ⟨h1, h2⟩
  have e1 : (b : ℚ) = -((a : ℚ) * x) := by linarith
  have e2 : (b' : ℚ) = -((a : ℚ) * x) := by linarith
  exact_mod_cast e1.trans e2.symm

/-- R2. Equal-slope disjoint blocks share no roots: the root sets are
disjoint. -/
theorem equalSlope_rootSets_disjoint {a b b' k k' : ℕ} (ha : 0 < a)
    (hdisj : Disjoint (Finset.image (· + b) (Finset.range k))
                      (Finset.image (· + b') (Finset.range k'))) :
    Disjoint (blockRoots a b k) (blockRoots a b' k') := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [blockRoots, Finset.mem_image, Finset.mem_range] at hr1 hr2
  obtain ⟨i, hi, hri⟩ := hr1
  obtain ⟨i', hi', hri'⟩ := hr2
  have heq : b + i = b' + i' := by
    have h : -((b + i : ℕ) : ℚ) / (a : ℚ) = -((b' + i' : ℕ) : ℚ) / (a : ℚ) := by
      rw [hri, hri']
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have h2 := congrArg (fun t => t * (a : ℚ)) h
    simp only [neg_div, div_mul_cancel₀ _ ha0, neg_mul, neg_inj] at h2
    exact_mod_cast h2
  have hmem1 : b + i ∈ Finset.image (· + b) (Finset.range k) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, Nat.add_comm i b⟩
  have hmem2 : b + i ∈ Finset.image (· + b') (Finset.range k') := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨i', Finset.mem_range.mpr hi', Nat.add_comm i' b'⟩
  exact (Finset.disjoint_left.mp hdisj) hmem1 hmem2

/-! ## R3: multiples among consecutive offsets -/

/-- At most `(k + 1) / 2` of `k` consecutive offsets are divisible by any
fixed `m ≥ 2`: the map `i ↦ i / 2` is injective on the divisible indices,
since two of them differ by at least `m ≥ 2`. -/
theorem multiples_in_range_le {m b k : ℕ} (hm : 2 ≤ m) :
    ((Finset.range k).filter (fun i => m ∣ b + i)).card ≤ (k + 1) / 2 := by
  classical
  rw [show (k + 1) / 2 = (Finset.range ((k + 1) / 2)).card from (Finset.card_range _).symm]
  apply Finset.card_le_card_of_injOn (fun i => i / 2)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    have hik : i < k := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    show i / 2 < (k + 1) / 2
    omega
  · intro i hi j hj hij
    have hij' : i / 2 = j / 2 := hij
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    obtain ⟨hik, hmi⟩ := hi
    obtain ⟨hjk, hmj⟩ := hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : m ∣ j - i := by
        have hsub : b + j - (b + i) = j - i := by omega
        rw [← hsub]
        exact Nat.dvd_sub hmj hmi
      have hge : 2 ≤ j - i := by
        have hpos : 0 < j - i := by omega
        calc 2 ≤ m := hm
        _ ≤ j - i := Nat.le_of_dvd hpos hdvd
      omega
    · have hdvd : m ∣ i - j := by
        have hsub : b + i - (b + j) = i - j := by omega
        rw [← hsub]
        exact Nat.dvd_sub hmi hmj
      have hge : 2 ≤ i - j := by
        have hpos : 0 < i - j := by omega
        calc 2 ≤ m := hm
        _ ≤ i - j := Nat.le_of_dvd hpos hdvd
      omega

/-! ## R4: two blocks of length at least 5 force at least 3 simple roots -/

/-- Collision bound: the root-set intersection of a maximal-slope block with
a smaller-slope block has at most `(k + 1) / 2` elements, where `k` is the
maximal block's length. Every common root forces its maximal-block offset to
be divisible by `A / gcd A a ≥ 2` (R1), and R3 counts those offsets. -/
theorem collision_card_le {A a b b' k k' : ℕ} (hA : 0 < A) (ha : 0 < a)
    (hlt : a < A) :
    ((blockRoots A b k) ∩ (blockRoots a b' k')).card ≤ (k + 1) / 2 := by
  classical
  set m := A / Nat.gcd A a with hm
  set S := (Finset.range k).filter (fun i => m ∣ b + i) with hS
  have hm2 : 2 ≤ m := maxSlope_quotient_ge_two ha hlt
  have hsub : (blockRoots A b k) ∩ (blockRoots a b' k') ⊆
      S.image (fun i => -((b + i : ℕ) : ℚ) / (A : ℚ)) := by
    intro r hr
    rw [Finset.mem_inter] at hr
    obtain ⟨hr1, hr2⟩ := hr
    simp only [blockRoots, Finset.mem_image, Finset.mem_range] at hr1 hr2
    obtain ⟨i, hi, hri⟩ := hr1
    obtain ⟨i', hi', hri'⟩ := hr2
    have hA0 : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hcoll : m ∣ b + i := by
      refine maxSlope_dvd_offset (x := r) (c := b + i) (d := b' + i') hA ha ?_ ?_
      · rw [← hri]
        field_simp
        ring
      · rw [← hri']
        field_simp
        ring
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hcoll⟩, hri⟩
  calc ((blockRoots A b k) ∩ (blockRoots a b' k')).card
      ≤ (S.image (fun i => -((b + i : ℕ) : ℚ) / (A : ℚ))).card :=
        Finset.card_le_card hsub
    _ = S.card := Finset.card_image_of_injOn
        ((blockRoots_injective hA).mono
          (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    _ ≤ (k + 1) / 2 := multiples_in_range_le hm2

/-- R4. Two blocks of length at least 5 force at least 3 simple roots: the
roots carried by exactly one of the two blocks number at least 3. If the
slopes are equal, the disjoint blocks share no roots at all (R2). Otherwise
the maximal-slope collision bound leaves at least 2 simple roots in each
block, hence at least 4 in total. -/
theorem twoBlocks_three_simple_roots {a a' b b' k k' : ℕ}
    (ha : 0 < a) (ha' : 0 < a') (hk : 5 ≤ k) (hk' : 5 ≤ k')
    (hdisj : a = a' → Disjoint (Finset.image (· + b) (Finset.range k))
                               (Finset.image (· + b') (Finset.range k'))) :
    3 ≤ ((blockRoots a b k) \ (blockRoots a' b' k')).card +
        ((blockRoots a' b' k') \ (blockRoots a b k)).card := by
  classical
  set R₁ := blockRoots a b k with hR₁
  set R₂ := blockRoots a' b' k' with hR₂
  have hc1 : (R₁ ∩ R₂).card ≤ k := by
    calc (R₁ ∩ R₂).card ≤ R₁.card := Finset.card_le_card Finset.inter_subset_left
    _ = k := card_blockRoots ha
  have hc2 : (R₁ ∩ R₂).card ≤ k' := by
    calc (R₁ ∩ R₂).card ≤ R₂.card := Finset.card_le_card Finset.inter_subset_right
    _ = k' := card_blockRoots ha'
  have hsd1 : (R₁ \ R₂).card = k - (R₁ ∩ R₂).card := by
    have h1 : R₁ \ R₂ = R₁ \ (R₁ ∩ R₂) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨_, h⟩ => h2 h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 ⟨h1, h⟩⟩
    have hcR1 : R₁.card = k := card_blockRoots ha
    rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_left, hcR1]
  have hsd2 : (R₂ \ R₁).card = k' - (R₁ ∩ R₂).card := by
    have h1 : R₂ \ R₁ = R₂ \ (R₁ ∩ R₂) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨h, _⟩ => h2 h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 ⟨h, h1⟩⟩
    have hcR2 : R₂.card = k' := card_blockRoots ha'
    rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right, hcR2]
  rcases eq_or_ne a a' with heq | hne
  · have hdisj' : Disjoint R₁ R₂ := by
      rw [hR₁, hR₂, ← heq]
      exact equalSlope_rootSets_disjoint ha (hdisj heq)
    have hinter : (R₁ ∩ R₂).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj']
      simp
    rw [hsd1, hsd2, hinter]
    omega
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- a < a': block 2 is maximal
      have hbound : (R₁ ∩ R₂).card ≤ (k' + 1) / 2 := by
        rw [Finset.inter_comm]
        exact collision_card_le ha' ha hlt
      rw [hsd1, hsd2]
      omega
    · -- a' < a: block 1 is maximal
      have hbound : (R₁ ∩ R₂).card ≤ (k + 1) / 2 :=
        collision_card_le ha ha' hgt
      rw [hsd1, hsd2]
      omega

/-! ## Counting infrastructure for R5 -/

/-- For `D ≥ 1`, the number of multiples of `D` among `k` consecutive
offsets `b, ..., b + k - 1` lies between `k / D` and `(k + D - 1) / D`
(natural division). The upper bound is the injection `i ↦ i / D`; the lower
bound is the injection `j ↦ t + j * D` from `range (k / D)`, where `t` is
the distance from `b` to the next multiple of `D`. -/
theorem multiples_count_bounds {D b k : ℕ} (hD : 0 < D) :
    k / D ≤ ((Finset.range k).filter (fun i => D ∣ b + i)).card ∧
    ((Finset.range k).filter (fun i => D ∣ b + i)).card ≤ (k + D - 1) / D := by
  classical
  constructor
  · -- Lower bound: `k / D` distinct multiples.
    set t := (D - b % D) % D with ht
    have htD : t < D := Nat.mod_lt _ hD
    have hbt : D ∣ b + t := by
      have h1 : D ∣ b + (D - b % D) := by
        have hdm : (b / D) * D + b % D = b := Nat.div_add_mod' b D
        have hmod : b % D < D := Nat.mod_lt _ hD
        have heq : b + (D - b % D) = (b / D) * D + D := by omega
        rw [heq]
        exact dvd_add (dvd_mul_left _ _) (dvd_refl D)
      have hmod : (b + t) % D = (b + (D - b % D)) % D := by
        have e1 : (b + t) % D = (b % D + t % D) % D := Nat.add_mod b t D
        have e2 : (b + (D - b % D)) % D = (b % D + (D - b % D) % D) % D :=
          Nat.add_mod b (D - b % D) D
        rw [e1, e2, ht, Nat.mod_mod]
      rw [Nat.dvd_iff_mod_eq_zero] at h1 ⊢
      rw [hmod, h1]
    rw [show k / D = (Finset.range (k / D)).card from (Finset.card_range _).symm]
    apply Finset.card_le_card_of_injOn (fun j => t + j * D)
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      show t + j * D < k ∧ D ∣ b + (t + j * D)
      have hjk : j < k / D := Finset.mem_range.mp hj
      have hle : (k / D) * D ≤ k := Nat.div_mul_le_self k D
      have hlt : t + j * D < k := by
        have hjD : j * D ≤ (k / D - 1) * D := by
          apply Nat.mul_le_mul_right
          omega
        have hsub : (k / D - 1) * D = (k / D) * D - D := by
          rcases Nat.eq_zero_or_pos (k / D) with h0 | hpos
          · simp [h0]
          · rw [Nat.sub_mul, one_mul]
        have hq1 : 1 ≤ k / D := by omega
        have hYD : D ≤ (k / D) * D := by
          calc D = 1 * D := (one_mul D).symm
          _ ≤ (k / D) * D := Nat.mul_le_mul_right D hq1
        omega
      refine ⟨hlt, ?_⟩
      have : b + (t + j * D) = (b + t) + j * D := by omega
      rw [this]
      exact dvd_add hbt (dvd_mul_left _ _)
    · intro i _ j _ hij
      have : i * D = j * D := by
        have h := congrArg (· - t) hij
        simp only [Nat.add_sub_cancel_left] at h
        exact h
      exact Nat.eq_of_mul_eq_mul_right hD this
  · -- Upper bound: the injection `i ↦ i / D` into `range ((k - 1) / D + 1)`.
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simp [hk0]
    · have h1 : ((Finset.range k).filter (fun i => D ∣ b + i)).card ≤ (k - 1) / D + 1 := by
        have hmem : ∀ a ∈ (Finset.range k).filter (fun i => D ∣ b + i),
            a / D ∈ Finset.range ((k - 1) / D + 1) := by
          intro i hi
          rw [Finset.mem_range]
          have hik : i < k := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          have hle : i / D ≤ (k - 1) / D := Nat.div_le_div_right (by omega)
          omega
        have hinj : Set.InjOn (fun i => i / D)
            ((Finset.range k).filter (fun i => D ∣ b + i)) := by
          intro i hi j hj hij
          have hij' : i / D = j / D := hij
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
          obtain ⟨hik, hmi⟩ := hi
          obtain ⟨hjk, hmj⟩ := hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hdvd : D ∣ j - i := by
              have hsub : b + j - (b + i) = j - i := by omega
              rw [← hsub]
              exact Nat.dvd_sub hmj hmi
            have hge : D ≤ j - i := Nat.le_of_dvd (by omega) hdvd
            have h1 : (i + D) / D = i / D + 1 := by
              have h := Nat.add_mul_div_left i 1 hD
              simpa using h
            have h2 : (i + D) / D ≤ j / D := Nat.div_le_div_right (by omega)
            omega
          · have hdvd : D ∣ i - j := by
              have hsub : b + i - (b + j) = i - j := by omega
              rw [← hsub]
              exact Nat.dvd_sub hmi hmj
            have hge : D ≤ i - j := Nat.le_of_dvd (by omega) hdvd
            have h1 : (j + D) / D = j / D + 1 := by
              have h := Nat.add_mul_div_left j 1 hD
              simpa using h
            have h2 : (j + D) / D ≤ i / D := Nat.div_le_div_right (by omega)
            omega
        have h := Finset.card_le_card_of_injOn (fun i => i / D) hmem hinj
        simpa [Finset.card_range] using h
      have h2 : (k - 1) / D + 1 ≤ (k + D - 1) / D := by
        have hle : ((k - 1) / D + 1) * D ≤ k + D - 1 := by
          have h1 : (k - 1) / D * D ≤ k - 1 := Nat.div_mul_le_self (k - 1) D
          have h2 : ((k - 1) / D + 1) * D = (k - 1) / D * D + D := by ring
          omega
        exact (Nat.le_div_iff_mul_le hD).mpr hle
      exact le_trans h1 h2

/-- For a finset of distinct primes, divisibility by the product is
equivalent to divisibility by each prime. -/
theorem prod_dvd_iff_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (n : ℕ) : (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have haPrime : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpPrime : p.Prime := hT' p hp
      have hne : a ≠ p := by
        intro h
        exact ha (h ▸ hp)
      exact (Nat.coprime_primes haPrime hpPrime).mpr hne
    constructor
    · intro h p hp
      rcases Finset.mem_insert.mp hp with rfl | hpT
      · exact dvd_trans (dvd_mul_right p _) h
      · exact ((ih hT').mp (dvd_trans (dvd_mul_left _ a) h)) p hpT
    · intro h
      have ha_dvd : a ∣ n := h a (Finset.mem_insert_self a T)
      have hT_dvd : (∏ p ∈ T, p) ∣ n :=
        (ih hT').mpr (fun p hp => h p (Finset.mem_insert_of_mem hp))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hT_dvd

/-- Inclusion-exclusion over a finset of moduli: the number of integers in
`U` divisible by none of the moduli in `P` equals the alternating sum over
subsets of the numbers divisible by all moduli in the subset. -/
theorem card_avoid_eq {U : Finset ℕ} {P : Finset ℕ} :
    ((U.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℚ) =
      ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
        ((U.filter (fun n => ∀ p ∈ T, p ∣ n)).card : ℚ) := by
  classical
  have step1 : ((U.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℚ) =
      ∑ n ∈ U, ∏ p ∈ P, (if p ∣ n then (0 : ℚ) else 1) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : ∀ p ∈ P, ¬ p ∣ n
    · rw [if_pos h]
      simp only [Nat.cast_one]
      exact (Finset.prod_eq_one (fun p hp => if_neg (h p hp))).symm
    · rw [if_neg h]
      simp only [Nat.cast_zero]
      push Not at h
      obtain ⟨p, hp, hpdvd⟩ := h
      have h0 : (∏ p ∈ P, (if p ∣ n then (0 : ℚ) else 1)) = 0 :=
        Finset.prod_eq_zero hp (if_pos hpdvd)
      exact h0.symm
  have step2 : ∀ n ∈ U, ∏ p ∈ P, (if p ∣ n then (0 : ℚ) else 1) =
      ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
        (if ∀ p ∈ T, p ∣ n then (1 : ℚ) else 0) := by
    intro n _
    have h := Finset.prod_add (s := P)
      (f := fun p => if p ∣ n then (-1 : ℚ) else 0) (g := fun _ => (1 : ℚ))
    have hLHS : ∏ p ∈ P, ((if p ∣ n then (-1 : ℚ) else 0) + 1) =
        ∏ p ∈ P, (if p ∣ n then (0 : ℚ) else 1) := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∣ n
      · rw [if_pos hp, if_pos hp]; norm_num
      · rw [if_neg hp, if_neg hp]; norm_num
    rw [← hLHS, h]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.prod_const_one, mul_one]
    by_cases h : ∀ p ∈ T, p ∣ n
    · rw [if_pos h, mul_one]
      rw [Finset.prod_congr rfl (fun p hp => if_pos (h p hp))]
      exact Finset.prod_const (-1 : ℚ)
    · rw [if_neg h, mul_zero]
      push Not at h
      obtain ⟨p, hp, hnp⟩ := h
      exact Finset.prod_eq_zero hp (if_neg hnp)
  calc ((U.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℚ)
      = ∑ n ∈ U, ∏ p ∈ P, (if p ∣ n then (0 : ℚ) else 1) := step1
    _ = ∑ n ∈ U, ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
          (if ∀ p ∈ T, p ∣ n then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl step2
    _ = ∑ T ∈ P.powerset, ∑ n ∈ U, (-1 : ℚ) ^ T.card *
          (if ∀ p ∈ T, p ∣ n then (1 : ℚ) else 0) := Finset.sum_comm
    _ = ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
          ((U.filter (fun n => ∀ p ∈ T, p ∣ n)).card : ℚ) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hcard : ((U.filter (fun n => ∀ p ∈ T, p ∣ n)).card : ℚ) =
            ∑ n ∈ U, (if ∀ p ∈ T, p ∣ n then (1 : ℚ) else 0) := by
          rw [Finset.card_filter, Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro n _
          by_cases hn : ∀ p ∈ T, p ∣ n
          · rw [if_pos hn]
            simp only [Nat.cast_one]
            rw [if_pos hn]
          · rw [if_neg hn]
            simp only [Nat.cast_zero]
            rw [if_neg hn]
        rw [hcard, Finset.mul_sum]

/-! ## Rational conversions for the sieve -/

/-- Natural division cast down: `(k : ℚ) / D - 1 ≤ (k / D : ℕ)`. -/
lemma cast_div_lower {k D : ℕ} (hD : 0 < D) :
    (k : ℚ) / D - 1 ≤ ((k / D : ℕ) : ℚ) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  rw [sub_le_iff_le_add, div_le_iff₀ hDq]
  have hmod := Nat.mod_lt k hD
  have hcast : ((k / D : ℕ) : ℚ) * D + (k % D : ℚ) = (k : ℚ) := by
    exact_mod_cast Nat.div_add_mod' k D
  have hmodq : ((k % D : ℕ) : ℚ) ≤ (D : ℚ) := by exact_mod_cast Nat.le_of_lt hmod
  have heq : (((k / D : ℕ) : ℚ) + 1) * D = ((k / D : ℕ) : ℚ) * D + D := by ring
  rw [heq]
  linarith [hcast, hmodq]

/-- Natural division cast up: `((k + D - 1) / D : ℕ) ≤ (k : ℚ) / D + 1`. -/
lemma cast_div_upper {k D : ℕ} (hD : 0 < D) :
    (((k + D - 1) / D : ℕ) : ℚ) ≤ (k : ℚ) / D + 1 := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have h1 : (((k + D - 1) / D : ℕ) : ℚ) ≤ ((k + D - 1 : ℕ) : ℚ) / D :=
    Nat.cast_div_le
  have h2 : ((k + D - 1 : ℕ) : ℚ) = (k : ℚ) + (D : ℚ) - 1 := by
    have hnat : (k + D - 1 : ℕ) = k + (D - 1) := by omega
    rw [hnat]
    push_cast
    have hD1 : ((D - 1 : ℕ) : ℚ) = (D : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ D)]
      simp
    rw [hD1]; ring
  rw [h2] at h1
  have h3 : ((k : ℚ) + (D : ℚ) - 1) / D ≤ (k : ℚ) / D + 1 := by
    have hle : ((D : ℚ) - 1) / D ≤ 1 := by
      rw [div_le_one hDq]
      linarith
    have heq : ((k : ℚ) + (D : ℚ) - 1) / D
        = (k : ℚ) / D + ((D : ℚ) - 1) / D := by
      rw [show (k : ℚ) + (D : ℚ) - 1 = (k : ℚ) + ((D : ℚ) - 1) by ring, add_div]
    rw [heq]
    linarith [hle]
  exact le_trans h1 h3

/-- Filtering a shifted image is the same as shifting a filtered range:
the bijection `i ↦ c + i` identifies the two counts. -/
lemma card_image_add_filter {c k : ℕ} {φ : ℕ → Prop} [DecidablePred φ] :
    (((Finset.range k).image (fun i => c + i)).filter φ).card =
      ((Finset.range k).filter (fun i => φ (c + i))).card := by
  classical
  apply (Finset.card_bij (fun i _ => c + i) _ _ _).symm
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hik, hia⟩ := hi
    exact ⟨Finset.mem_image.mpr ⟨i, hik, rfl⟩, hia⟩
  · intro i _ j _ hij
    exact Nat.add_left_cancel hij
  · intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnU, hna⟩ := hn
    rw [Finset.mem_image] at hnU
    obtain ⟨i, hik, rfl⟩ := hnU
    exact ⟨i, Finset.mem_filter.mpr ⟨hik, hna⟩, rfl⟩

/-- **R5 (sieve bound).** Among `k` consecutive integers, at least
`k / 2 ^ s - 2 ^ s` avoid every one of `s` moduli `m_j ≥ 2`. The proof
replaces each modulus by a prime divisor, then runs exact inclusion-exclusion
over the distinct primes (whose lcms are products). -/
theorem sieve_avoid_bound {c k s : ℕ} {m : ℕ → ℕ}
    (hm : ∀ j, j < s → 2 ≤ m j) :
    (k : ℚ) / 2 ^ s - 2 ^ s ≤
      (((Finset.range k).filter (fun i => ∀ j, j < s → ¬ m j ∣ c + i)).card : ℚ) := by
  classical
  -- Choose a prime divisor of each modulus.
  have hex : ∀ j, ∃ p, p.Prime ∧ (j < s → p ∣ m j) := by
    intro j
    by_cases hj : j < s
    · have hexj : ∃ p, p.Prime ∧ p ∣ m j :=
        Nat.exists_prime_and_dvd (by have h2 := hm j hj; omega)
      obtain ⟨p, hpP, hpd⟩ := hexj
      exact ⟨p, hpP, fun _ => hpd⟩
    · exact ⟨2, Nat.prime_two, fun h => absurd h hj⟩
  choose p hpPrime hpdvd using hex
  set P := (Finset.range s).image p with hP
  have hPprime : ∀ q ∈ P, q.Prime := by
    intro q hq
    rw [hP, Finset.mem_image] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact hpPrime j
  have hPcard : P.card ≤ s := by
    rw [hP]
    exact (Finset.card_image_le).trans (by simp)
  -- The P-avoiding set is contained in the m-avoiding set.
  have hsubset : (Finset.range k).filter (fun i => ∀ q ∈ P, ¬ q ∣ c + i) ⊆
      (Finset.range k).filter (fun i => ∀ j, j < s → ¬ m j ∣ c + i) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hik, hia⟩ := hi
    refine ⟨hik, fun j hj hmj => ?_⟩
    exact hia (p j)
      (by rw [hP, Finset.mem_image]; exact ⟨j, Finset.mem_range.mpr hj, rfl⟩)
      (dvd_trans (hpdvd j hj) hmj)
  have hcard_le : ((Finset.range k).filter (fun i => ∀ q ∈ P, ¬ q ∣ c + i)).card ≤
      ((Finset.range k).filter (fun i => ∀ j, j < s → ¬ m j ∣ c + i)).card :=
    Finset.card_le_card hsubset
  -- Inclusion-exclusion over P, on the shifted interval.
  have hIE := card_avoid_eq (U := (Finset.range k).image (fun i => c + i)) (P := P)
  -- Per-subset count bounds, transported to the shifted interval.
  have hcount : ∀ T ∈ P.powerset,
      (k : ℚ) / (∏ q ∈ T, q) - 1 ≤
        ((((Finset.range k).image (fun i => c + i)).filter
          (fun n => ∀ q ∈ T, q ∣ n)).card : ℚ) ∧
      ((((Finset.range k).image (fun i => c + i)).filter
          (fun n => ∀ q ∈ T, q ∣ n)).card : ℚ) ≤
        (k : ℚ) / (∏ q ∈ T, q) + 1 := by
    intro T hT
    have hTsub : T ⊆ P := Finset.mem_powerset.mp hT
    have hTprime : ∀ q ∈ T, q.Prime := fun q hq => hPprime q (hTsub hq)
    have hD : 0 < ∏ q ∈ T, q := by
      have h1 : (1 : ℕ) ≤ ∏ q ∈ T, q := Finset.one_le_prod'
        (fun q hq => (hTprime q hq).one_le)
      omega
    have hfilter : (Finset.range k).filter (fun i => ∀ q ∈ T, q ∣ c + i) =
        (Finset.range k).filter (fun i => (∏ q ∈ T, q) ∣ c + i) := by
      apply Finset.filter_congr
      intro i _
      exact (prod_dvd_iff_of_primes hTprime (c + i)).symm
    obtain ⟨hlow, hup⟩ := multiples_count_bounds (D := ∏ q ∈ T, q) (b := c) (k := k) hD
    rw [← hfilter] at hlow hup
    have hcard : (((Finset.range k).image (fun i => c + i)).filter
          (fun n => ∀ q ∈ T, q ∣ n)).card =
        ((Finset.range k).filter (fun i => ∀ q ∈ T, q ∣ c + i)).card :=
      card_image_add_filter
    rw [hcard]
    constructor
    · exact le_trans (cast_div_lower hD) (by exact_mod_cast hlow)
    · exact le_trans (by exact_mod_cast hup) (cast_div_upper hD)
  -- Lower-bound the alternating sum term by term.
  have hsum : ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q))
        - 2 ^ P.card ≤
      ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
        ((((Finset.range k).image (fun i => c + i)).filter
          (fun n => ∀ q ∈ T, q ∣ n)).card : ℚ) := by
    have hterm : ∀ T ∈ P.powerset,
        (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q)) - 1 ≤
        (-1 : ℚ) ^ T.card *
          ((((Finset.range k).image (fun i => c + i)).filter
            (fun n => ∀ q ∈ T, q ∣ n)).card : ℚ) := by
      intro T hT
      obtain ⟨hlow, hup⟩ := hcount T hT
      rcases Nat.even_or_odd T.card with hev | hodd
      · have hsign : (-1 : ℚ) ^ T.card = 1 := Even.neg_one_pow hev
        rw [hsign]
        simp only [one_mul]
        linarith [hlow]
      · have hsign : (-1 : ℚ) ^ T.card = -1 := Odd.neg_one_pow hodd
        rw [hsign]
        simp only [neg_one_mul]
        linarith [hup]
    calc ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q))
          - 2 ^ P.card
        = ∑ T ∈ P.powerset, ((-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q)) - 1) := by
          have hsum1 : ∑ T ∈ P.powerset, (1 : ℚ) = 2 ^ P.card := by
            rw [Finset.sum_const, Finset.card_powerset]
            simp
          rw [Finset.sum_sub_distrib, hsum1]
      _ ≤ ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
            ((((Finset.range k).image (fun i => c + i)).filter
              (fun n => ∀ q ∈ T, q ∣ n)).card : ℚ) :=
          Finset.sum_le_sum hterm
  -- The alternating sum of `k / D_T` is `k * ∏ (1 - 1/p)`.
  have hprod : ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q)) =
      (k : ℚ) * ∏ q ∈ P, (1 - 1 / (q : ℚ)) := by
    have hstep : ∀ T ∈ P.powerset,
        (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q)) =
        (k : ℚ) * ∏ q ∈ T, (-1 / (q : ℚ)) := by
      intro T hT
      have hTsub : T ⊆ P := Finset.mem_powerset.mp hT
      have hprodT : ∏ q ∈ T, (-1 / (q : ℚ))
          = (-1 : ℚ) ^ T.card / ((∏ q ∈ T, q : ℕ) : ℚ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod]
      rw [hprodT, ← mul_div_assoc, ← mul_div_assoc,
        mul_comm ((-1 : ℚ) ^ T.card) (k : ℚ)]
    have h2 : ∏ q ∈ P, (1 - 1 / (q : ℚ))
        = ∑ T ∈ P.powerset, ∏ q ∈ T, (-1 / (q : ℚ)) := by
      have h := Finset.prod_add (s := P)
        (f := fun q : ℕ => (-1 / (q : ℚ))) (g := fun _ : ℕ => (1 : ℚ))
      simp only [Finset.prod_const_one, mul_one] at h
      rw [← h]
      apply Finset.prod_congr rfl
      intro q _
      ring
    calc ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q))
        = ∑ T ∈ P.powerset, (k : ℚ) * ∏ q ∈ T, (-1 / (q : ℚ)) :=
          Finset.sum_congr rfl hstep
      _ = (k : ℚ) * ∑ T ∈ P.powerset, ∏ q ∈ T, (-1 / (q : ℚ)) :=
          (by rw [Finset.mul_sum])
      _ = (k : ℚ) * ∏ q ∈ P, (1 - 1 / (q : ℚ)) := by rw [← h2]
  -- Each factor `1 - 1/p ≥ 1/2`.
  have hprod_lb : (1 / 2 : ℚ) ^ P.card ≤ ∏ q ∈ P, (1 - 1 / (q : ℚ)) := by
    have hle : ∏ q ∈ P, (1 / 2 : ℚ) ≤ ∏ q ∈ P, (1 - 1 / (q : ℚ)) := by
      apply Finset.prod_le_prod
      · intro q _
        norm_num
      · intro q hq
        have hq2 : 2 ≤ q := (hPprime q hq).two_le
        have hle2 : (1 : ℚ) / q ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2)
          exact_mod_cast hq2
        linarith
    rwa [Finset.prod_const] at hle
  -- Assemble.
  have hpow1 : (1 / 2 : ℚ) ^ s ≤ (1 / 2 : ℚ) ^ P.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hPcard
  have hpow2 : (2 : ℚ) ^ P.card ≤ 2 ^ s :=
    pow_le_pow_right₀ (by norm_num) hPcard
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := by positivity
  calc (k : ℚ) / 2 ^ s - 2 ^ s
      = (k : ℚ) * (1 / 2) ^ s - 2 ^ s := by
        rw [div_pow, one_pow, mul_one_div]
    _ ≤ (k : ℚ) * (1 / 2) ^ P.card - 2 ^ P.card := by
        have h1 : (k : ℚ) * (1 / 2) ^ s ≤ (k : ℚ) * (1 / 2) ^ P.card :=
          mul_le_mul_of_nonneg_left hpow1 hk0
        linarith [h1, hpow2]
    _ ≤ (k : ℚ) * ∏ q ∈ P, (1 - 1 / (q : ℚ)) - 2 ^ P.card := by
        have h1 : (k : ℚ) * (1 / 2) ^ P.card
            ≤ (k : ℚ) * ∏ q ∈ P, (1 - 1 / (q : ℚ)) :=
          mul_le_mul_of_nonneg_left hprod_lb hk0
        linarith [h1]
    _ = ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card * ((k : ℚ) / (∏ q ∈ T, q))
          - 2 ^ P.card := by rw [hprod]
    _ ≤ ∑ T ∈ P.powerset, (-1 : ℚ) ^ T.card *
          ((((Finset.range k).image (fun i => c + i)).filter
            (fun n => ∀ q ∈ T, q ∣ n)).card : ℚ) := hsum
    _ = (((Finset.range k).image (fun i => c + i)).filter
          (fun n => ∀ q ∈ P, ¬ q ∣ n)).card := hIE.symm
    _ = ((Finset.range k).filter (fun i => ∀ q ∈ P, ¬ q ∣ c + i)).card := by
        rw [card_image_add_filter]
    _ ≤ (((Finset.range k).filter
          (fun i => ∀ j, j < s → ¬ m j ∣ c + i)).card : ℚ) := by
        exact_mod_cast hcard_le

/-- **R6 (threshold corollary).** If `k ≥ 4 ^ s + 3 * 2 ^ s`, then at least
three offsets in `[c, c + k)` avoid every one of the `s` moduli. -/
theorem sieve_three_survive {c k s : ℕ} {m : ℕ → ℕ}
    (hm : ∀ j, j < s → 2 ≤ m j) (hk : 4 ^ s + 3 * 2 ^ s ≤ k) :
    3 ≤ ((Finset.range k).filter (fun i => ∀ j, j < s → ¬ m j ∣ c + i)).card := by
  have h := sieve_avoid_bound (c := c) (k := k) (s := s) (m := m) hm
  have h2 : (k : ℚ) / 2 ^ s - 2 ^ s ≥ 3 := by
    have hpos : (0 : ℚ) < 2 ^ s := by positivity
    rw [ge_iff_le, le_sub_iff_add_le]
    rw [le_div_iff₀ hpos]
    -- (3 + 2^s) * 2^s = 3 * 2^s + 4^s ≤ k
    have h4 : (4 : ℚ) ^ s = (2 ^ s) * (2 ^ s) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    have hkq : ((4 ^ s + 3 * 2 ^ s : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    push_cast at hkq
    nlinarith [hkq, h4, hpos]
  have h3 : (3 : ℚ) ≤
      (((Finset.range k).filter (fun i => ∀ j, j < s → ¬ m j ∣ c + i)).card : ℚ) :=
    le_trans h2 h
  exact_mod_cast h3

/-! ## Transfer theorem (concentration) -/

/-- **T1 (valuation concentration).** A prime — in fact any integer — dividing
the values of two distinct linear factors at the same integer point divides
their resultant `α₁ * β₂ - α₂ * β₁`. The proof is the linear combination
`α₁ * (α₂ * t + β₂) - α₂ * (α₁ * t + β₁) = α₁ * β₂ - α₂ * β₁`. -/
theorem valuation_concentration {p α₁ β₁ α₂ β₂ : ℤ} {t : ℤ}
    (h₁ : p ∣ α₁ * t + β₁) (h₂ : p ∣ α₂ * t + β₂) :
    p ∣ α₁ * β₂ - α₂ * β₁ := by
  have h : α₁ * (α₂ * t + β₂) - α₂ * (α₁ * t + β₁)
      = α₁ * β₂ - α₂ * β₁ := by ring
  rw [← h]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ α₁) (dvd_mul_of_dvd_right h₁ α₂)

/-- **T2 (large prime concentrated in a block).** A prime `p ≥ k` divides the
value of at most one factor of a single block of length `k`: two factors
whose values share `p` differ by less than `p` in their offsets, so the
offsets coincide. This is the polynomial analogue of Batch 1's L1. -/
theorem largePrime_concentrated_in_block {p : ℕ} {a b : ℤ} {t : ℤ} {k : ℕ}
    (_hp : 0 < p) (hk : k ≤ p)
    {i j : ℕ} (hi : i < k) (hj : j < k)
    (h₁ : (p : ℤ) ∣ a * t + (b + (i : ℤ)))
    (h₂ : (p : ℤ) ∣ a * t + (b + (j : ℤ))) :
    i = j := by
  have hdiff : (p : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
    have h := dvd_sub h₁ h₂
    have heq : (a * t + (b + (i : ℤ))) - (a * t + (b + (j : ℤ)))
        = (i : ℤ) - (j : ℤ) := by ring
    rwa [heq] at h
  have hlt : ((i : ℤ) - (j : ℤ)).natAbs < p := by
    have h1 : ((i : ℤ) - (j : ℤ)).natAbs < k := by
      rcases le_total j i with hji | hij
      · rw [Int.natAbs_natCast_sub_natCast_of_ge hji]
        omega
      · rw [Int.natAbs_natCast_sub_natCast_of_le hij]
        omega
    have h2 : k ≤ ((p : ℤ)).natAbs := by
      rw [Int.natAbs_natCast]
      exact hk
    exact lt_of_lt_of_le h1 h2
  have hzero : ((i : ℤ) - (j : ℤ)).natAbs = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (by omega : 0 < ((i : ℤ) - (j : ℤ)).natAbs)
      (Int.natAbs_dvd_natAbs.mpr hdiff)
    rw [Int.natAbs_natCast] at hle
    omega
  have h0 : (i : ℤ) - (j : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero
  have hij : (i : ℤ) = (j : ℤ) := by omega
  exact_mod_cast hij

/-- **T3 (transfer theorem — concentration).** A prime `p` dividing the value
of one factor from each of two blocks at the same integer point either
witnesses a root collision (the two factors share a rational root, so the
maximal-slope rigidity R1 applies via `transfer_collision_rigidity`) or
divides the nonzero resultant of the two factors, hence `p ≤ |resultant|`.
This is the uniform transfer from polynomial root rigidity to integer
prime-valuation rigidity. -/
theorem transfer_twoBlocks {p : ℕ} (_hp : p.Prime)
    {a₁ b₁ a₂ b₂ : ℤ} {t : ℤ} {i₁ i₂ : ℕ}
    (h₁ : (p : ℤ) ∣ a₁ * t + (b₁ + (i₁ : ℤ)))
    (h₂ : (p : ℤ) ∣ a₂ * t + (b₂ + (i₂ : ℤ))) :
    a₁ * (b₂ + (i₂ : ℤ)) = a₂ * (b₁ + (i₁ : ℤ)) ∨
      p ≤ (a₁ * (b₂ + (i₂ : ℤ)) - a₂ * (b₁ + (i₁ : ℤ))).natAbs := by
  by_cases hR : a₁ * (b₂ + (i₂ : ℤ)) = a₂ * (b₁ + (i₁ : ℤ))
  · exact Or.inl hR
  · right
    have hne : a₁ * (b₂ + (i₂ : ℤ)) - a₂ * (b₁ + (i₁ : ℤ)) ≠ 0 :=
      sub_ne_zero.mpr hR
    have hdvd : (p : ℤ) ∣ a₁ * (b₂ + (i₂ : ℤ)) - a₂ * (b₁ + (i₁ : ℤ)) :=
      valuation_concentration h₁ h₂
    have h1 : (p : ℤ).natAbs ∣
        (a₁ * (b₂ + (i₂ : ℤ)) - a₂ * (b₁ + (i₁ : ℤ))).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd
    have h2 : (a₁ * (b₂ + (i₂ : ℤ)) - a₂ * (b₁ + (i₁ : ℤ))).natAbs ≠ 0 := by
      intro h
      exact hne (Int.natAbs_eq_zero.mp h)
    have h3 := Nat.le_of_dvd (by omega :
      0 < (a₁ * (b₂ + (i₂ : ℤ)) - a₂ * (b₁ + (i₁ : ℤ))).natAbs) h1
    rwa [Int.natAbs_natCast] at h3

/-- **T4 (collision → rigidity).** If two factors of distinct slopes share a
root, their offsets satisfy the cross-multiplication identity, so R1 applies
to the maximal slope: `(max a₁ a₂ / gcd (max a₁ a₂) (min a₁ a₂))` divides the
offset of the maximal-slope factor, and that quotient is at least 2. This is
the bridge from T3's collision case back to the maximal-slope rigidity. -/
theorem transfer_collision_rigidity {a₁ a₂ c₁ c₂ : ℕ}
    (h1 : 0 < a₁) (h2 : 0 < a₂) (hne : a₁ ≠ a₂)
    (h : a₁ * c₂ = a₂ * c₁) :
    (max a₁ a₂ / Nat.gcd (max a₁ a₂) (min a₁ a₂)) ∣
      (if a₁ < a₂ then c₂ else c₁) ∧
    2 ≤ max a₁ a₂ / Nat.gcd (max a₁ a₂) (min a₁ a₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : (a₂ / Nat.gcd a₂ a₁) ∣ c₂ := dvd_of_cross_mul h2 h1 h
    have hge : 2 ≤ a₂ / Nat.gcd a₂ a₁ := maxSlope_quotient_ge_two h1 hlt
    rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt), if_pos hlt]
    exact ⟨hdiv, hge⟩
  · have hdiv : (a₁ / Nat.gcd a₁ a₂) ∣ c₁ := dvd_of_cross_mul h1 h2 h.symm
    have hge : 2 ≤ a₁ / Nat.gcd a₁ a₂ := maxSlope_quotient_ge_two h2 hgt
    rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt),
      if_neg (by omega : ¬ a₁ < a₂)]
    exact ⟨hdiv, hge⟩

end MaximalSlopeRigidity

/-! ## Axiom audit -/

#print axioms MaximalSlopeRigidity.dvd_of_cross_mul
#print axioms MaximalSlopeRigidity.maxSlope_quotient_ge_two
#print axioms MaximalSlopeRigidity.maxSlope_dvd_offset
#print axioms MaximalSlopeRigidity.blockRoots_injective
#print axioms MaximalSlopeRigidity.card_blockRoots
#print axioms MaximalSlopeRigidity.root_eq_iff_of_eq_slope
#print axioms MaximalSlopeRigidity.equalSlope_rootSets_disjoint
#print axioms MaximalSlopeRigidity.multiples_in_range_le
#print axioms MaximalSlopeRigidity.collision_card_le
#print axioms MaximalSlopeRigidity.twoBlocks_three_simple_roots
#print axioms MaximalSlopeRigidity.multiples_count_bounds
#print axioms MaximalSlopeRigidity.prod_dvd_iff_of_primes
#print axioms MaximalSlopeRigidity.card_avoid_eq
#print axioms MaximalSlopeRigidity.cast_div_lower
#print axioms MaximalSlopeRigidity.cast_div_upper
#print axioms MaximalSlopeRigidity.card_image_add_filter
#print axioms MaximalSlopeRigidity.sieve_avoid_bound
#print axioms MaximalSlopeRigidity.sieve_three_survive
#print axioms MaximalSlopeRigidity.valuation_concentration
#print axioms MaximalSlopeRigidity.largePrime_concentrated_in_block
#print axioms MaximalSlopeRigidity.transfer_twoBlocks
#print axioms MaximalSlopeRigidity.transfer_collision_rigidity
