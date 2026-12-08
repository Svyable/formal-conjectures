import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

/-!
# Local saturation at a prime square

A squarefree-sum seed can preserve a saturated residue projection or enlarge an
unsaturated one. This file does not prove that the choices at infinitely many primes
combine into a short interval; that is the separate sieve step.
-/

namespace Erdos1103

open scoped Classical

private theorem add_mod_zero_complement {q c r : ℕ}
    (hc : 0 < c) (hcq : c < q) (hrq : r < q)
    (h : (c + r) % q = 0) : q - r = c := by
  have hge : q ≤ c + r := by
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at h
    omega
  have hs : c + r - q < q := by omega
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hs] at h
  omega

/-- A local residue set with no zero or opposite pair can attain the next maximal
cardinality, up to the opposite-pair cap. -/
theorem exists_saturating_residue {q : ℕ} (R : Finset ℕ) (hne : R.Nonempty)
    (hR : ∀ r ∈ R, 0 < r ∧ r < q)
    (hopp : ∀ r ∈ R, q - r ∉ R) :
    ∃ c : ℕ, 0 < c ∧ c < q ∧
      (∀ r ∈ R, (c + r) % q ≠ 0) ∧
      (insert c R).card = min (R.card + 1) ((q - 1) / 2) := by
  let N := R.image (fun r => q - r)
  have hN : N.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have h1 := (hR x hx).2
    have h2 := (hR y hy).2
    change q - x = q - y at hxy
    omega
  have hDisj : Disjoint R N := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    exact hopp r hr hx
  have hU : R ∪ N ⊆ Finset.Ioo 0 q := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_Ioo.mpr (hR i hi)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hr0, hrq⟩ := hR r hr
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hCard := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hDisj, hN, Nat.card_Ioo] at hCard
  have hCap : R.card ≤ (q - 1) / 2 := by omega
  by_cases hSat : R.card = (q - 1) / 2
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨hc0, hcq⟩ := hR c hc
    refine ⟨c, hc0, hcq, ?_, ?_⟩
    · intro r hr hb
      have he := add_mod_zero_complement hc0 hcq (hR r hr).2 hb
      exact hopp r hr (he.symm ▸ hc)
    · rw [Finset.insert_eq_of_mem hc, Nat.min_eq_right (by omega : (q - 1) / 2 ≤ R.card + 1)]
      exact hSat
  · have hStrict : (R ∪ N).card < (Finset.Ioo 0 q).card := by
      rw [Finset.card_union_of_disjoint hDisj, hN, Nat.card_Ioo]
      omega
    have hExist : ∃ c ∈ Finset.Ioo 0 q, c ∉ R ∪ N := by
      by_contra! hbad
      exact (not_le_of_gt hStrict) (Finset.card_le_card hbad)
    obtain ⟨c, hc, hcu⟩ := hExist
    obtain ⟨hc0, hcq⟩ := Finset.mem_Ioo.mp hc
    have hcR : c ∉ R := fun h => hcu (Finset.mem_union_left _ h)
    refine ⟨c, hc0, hcq, ?_, ?_⟩
    · intro r hr hb
      have he := add_mod_zero_complement hc0 hcq (hR r hr).2 hb
      exact hcu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, he⟩))
    · rw [Finset.card_insert_of_notMem hcR,
        Nat.min_eq_left (by omega : R.card + 1 ≤ (q - 1) / 2)]

/-- The finite local step for squarefree-sum seeds modulo a prime square. At odd
primes the nonzero residue also ensures that the new diagonal sum avoids the square. -/
theorem squarefree_seed_local_step {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hA₀ : A.Nonempty) (hA : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) :
    ∃ c : ℕ, 0 < c ∧ c < p ^ 2 ∧
      (∀ a ∈ A, (c + a) % p ^ 2 ≠ 0) ∧
      ((insert c A).image (· % p ^ 2)).card =
        min ((A.image (· % p ^ 2)).card + 1) ((p ^ 2 - 1) / 2) := by
  let q := p ^ 2
  let R := A.image (· % q)
  have hq : 0 < q := by
    have := hp.two_le
    dsimp [q]
    positivity
  have hR : ∀ r ∈ R, 0 < r ∧ r < q := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ hq⟩
    intro hz
    have hd : q ∣ a := Nat.dvd_of_mod_eq_zero hz
    have hd' : p * p ∣ a + a := by simpa [q, pow_two] using dvd_add hd hd
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hA a ha a ha p hd'))
  have ho : ∀ r ∈ R, q - r ∉ R := by
    intro r hr hnr
    have hlt := (hR r hr).2
    obtain ⟨a, ha, haR⟩ := Finset.mem_image.mp hr
    obtain ⟨b, hb, hbR⟩ := Finset.mem_image.mp hnr
    have hsum : a % q + b % q = q := by omega
    have hzero : (a + b) % q = 0 := by rw [Nat.add_mod, hsum, Nat.mod_self]
    have hd : p * p ∣ a + b := by
      simpa [q, pow_two] using Nat.dvd_of_mod_eq_zero hzero
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hA a ha b hb p hd))
  obtain ⟨c, hc0, hcq, havoid, hstep⟩ :=
    exists_saturating_residue R (hA₀.image _) hR ho
  refine ⟨c, hc0, hcq, ?_, ?_⟩
  · intro a ha hz
    apply havoid (a % q) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    change (c + a) % q = 0 at hz
    rw [Nat.add_mod c a q, Nat.mod_eq_of_lt hcq] at hz
    exact hz
  · change ((insert c A).image (· % q)).card = min (R.card + 1) ((q - 1) / 2)
    rw [Finset.image_insert, Nat.mod_eq_of_lt hcq]
    exact hstep

/-- The local update rules can be met simultaneously at every prime in a finite list,
above any prescribed lower bound. No constraint is asserted at the unlisted primes. -/
theorem squarefree_seed_finite_steps (A P : Finset ℕ) (M : ℕ)
    (hne : A.Nonempty) (hA : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b))
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ x > M, ∀ p ∈ P, (2 * x) % p ^ 2 ≠ 0 ∧
      (∀ a ∈ A, (x + a) % p ^ 2 ≠ 0) ∧
      ((insert x A).image (· % p ^ 2)).card =
        min ((A.image (· % p ^ 2)).card + 1) ((p ^ 2 - 1) / 2) := by
  classical
  have hLocal : ∀ p ∈ P, ∃ c : ℕ, 0 < c ∧ c < p ^ 2 ∧
      (∀ a ∈ A, (c + a) % p ^ 2 ≠ 0) ∧
      ((insert c A).image (· % p ^ 2)).card =
        min ((A.image (· % p ^ 2)).card + 1) ((p ^ 2 - 1) / 2) :=
    fun p hp => squarefree_seed_local_step (hP p hp).1 A hne hA
  let c (p : ℕ) : ℕ := if hp : p ∈ P then Classical.choose (hLocal p hp) else 0
  have hc (p : ℕ) (hp : p ∈ P) : 0 < c p ∧ c p < p ^ 2 ∧
      (∀ a ∈ A, (c p + a) % p ^ 2 ≠ 0) ∧
      ((insert (c p) A).image (· % p ^ 2)).card =
        min ((A.image (· % p ^ 2)).card + 1) ((p ^ 2 - 1) / 2) := by
    simpa only [c, dif_pos hp] using Classical.choose_spec (hLocal p hp)
  let q (p : ℕ) := p ^ 2
  have hq (p : ℕ) (hp : p ∈ P) : 0 < q p := by
    have := (hP p hp).1.two_le
    dsimp [q]
    positivity
  have hco : Set.Pairwise (↑P : Set ℕ) (fun p r => (q p).Coprime (q r)) := by
    intro p hp r hr hpr
    have hp' := (hP p hp).1
    have hr' := (hP r hr).1
    have co : p.Coprime r := hp'.coprime_iff_not_dvd.mpr
      (fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp' hr').mp h))
    exact Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ co)
  let b := Nat.chineseRemainderOfFinset c q P (fun p hp => (hq p hp).ne') hco
  let W := ∏ p ∈ P, q p
  have hW : 0 < W := Finset.prod_pos hq
  let x := (b : ℕ) + (M + 1) * W
  have hx : M < x := by
    have hle := Nat.mul_le_mul_left (M + 1) (show 1 ≤ W by omega)
    rw [Nat.mul_one] at hle
    dsimp [x]
    omega
  refine ⟨x, hx, ?_⟩
  intro p hp
  obtain ⟨hc0, hcq, hs, hn⟩ := hc p hp
  have hD : q p ∣ (M + 1) * W := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hp) _
  have hz : (M + 1) * W ≡ 0 [MOD q p] := by
    exact Nat.modEq_zero_iff_dvd.mpr hD
  have hm : x ≡ c p [MOD q p] := by
    simpa [x] using (b.property p hp).add hz
  have hres : x % p ^ 2 = c p := by
    change x % p ^ 2 = c p % p ^ 2 at hm
    exact hm.trans (Nat.mod_eq_of_lt hcq)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := hm.mul_left 2
    change (2 * x) % p ^ 2 = (2 * c p) % p ^ 2 at he
    have hd : (2 * c p) % p ^ 2 = 0 := he.symm.trans h
    have hEq := add_mod_zero_complement hc0 hcq hcq (by simpa only [two_mul] using hd)
    have hOdd : Odd (p ^ 2) := ((hP p hp).1.odd_of_ne_two (hP p hp).2).pow
    obtain ⟨m, hM⟩ := hOdd
    omega
  · intro a ha hh
    have he := hm.add_right a
    change (x + a) % p ^ 2 = (c p + a) % p ^ 2 at he
    exact hs a ha (he.symm.trans hh)
  · rw [Finset.image_insert, hres]
    rwa [Finset.image_insert, Nat.mod_eq_of_lt hcq] at hn

end Erdos1103

#print axioms Erdos1103.exists_saturating_residue
#print axioms Erdos1103.squarefree_seed_local_step

#print axioms Erdos1103.squarefree_seed_finite_steps

