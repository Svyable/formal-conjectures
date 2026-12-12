import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset


/-! Erdős #30 Cook: exact short-difference and endpoint ownership certificates.
This is a finite combinatorial layer, not an asymptotic upper bound. -/

namespace Erdos30Cook

open scoped BigOperators

/-- The usual unique-unordered-sums condition on a finite set of natural numbers. -/
def UniqueSums (A : Finset ℕ) : Prop :=
  ∀ a b c d : ℕ, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Distinct increasing pairs have distinct positive differences. -/
theorem positive_difference_injective (A : Finset ℕ) (hA : UniqueSums A) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2)
      {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1} := by
  intro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  change a ∈ A ∧ b ∈ A ∧ b < a at hp
  change c ∈ A ∧ d ∈ A ∧ d < c at hq
  change a - b = c - d at he
  have hsum : a + d = c + b := by omega
  rcases hA a d c b hp.1 hq.2.1 hq.1 hp.2.1 hsum with h | h
  · exact Prod.ext h.1 h.2.symm
  · omega

/-- Pairs contributing to the window second moment at width H. -/
def shortPairs (A : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (A.product A).filter fun p => p.2 < p.1 ∧ p.1 - p.2 < H

def covered (A : Finset ℕ) (H : ℕ) : Finset ℕ :=
  (shortPairs A H).image fun p => p.1 - p.2

def missing (A : Finset ℕ) (H : ℕ) : Finset ℕ :=
  Finset.Ico 1 H \ covered A H

theorem covered_subset (A : Finset ℕ) (H : ℕ) :
    covered A H ⊆ Finset.Ico 1 H := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  have h := (Finset.mem_filter.mp hp).2
  exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩

/-- Exact weighted short-difference defect, with no asymptotic or uniformity assumption. -/
theorem weighted_short_difference (A : Finset ℕ) (H : ℕ) (hA : UniqueSums A) :
    (∑ p ∈ shortPairs A H, (H - (p.1 - p.2))) +
      (∑ d ∈ missing A H, (H - d)) =
      ∑ d ∈ Finset.Ico 1 H, (H - d) := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2)
      (↑(shortPairs A H) : Set (ℕ × ℕ)) := by
    apply (positive_difference_injective A hA).mono
    intro p hp
    have h := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact ⟨(Finset.mem_product.mp h.1).1, (Finset.mem_product.mp h.1).2, h.2.1⟩
  have hs : (∑ d ∈ covered A H, (H - d)) =
      ∑ p ∈ shortPairs A H, (H - (p.1 - p.2)) := by
    unfold covered
    exact Finset.sum_image hi
  rw [← hs, add_comm]
  exact Finset.sum_sdiff (covered_subset A H)

/-- Left/right strip pairs own distinct reflected distances. -/
def leftStrip (A : Finset ℕ) (s : ℕ) := A.filter (fun a => a < s)
def rightStrip (A : Finset ℕ) (v s : ℕ) := A.filter (fun b => v - s ≤ b)
def reflected (A : Finset ℕ) (v s : ℕ) : Finset ℕ :=
  ((rightStrip A v s).product (leftStrip A s)).image (fun p => v - (p.1 - p.2))

theorem reflected_card (A : Finset ℕ) (v s : ℕ)
    (hA : UniqueSums A) (hv : ∀ a ∈ A, a < v) (hs : 2*s ≤ v) :
    (reflected A v s).card = (rightStrip A v s).card * (leftStrip A s).card := by
  unfold reflected
  rw [Finset.product_eq_sprod, Finset.card_image_of_injOn, Finset.card_product]
  intro ⟨b,a⟩ hp ⟨d,c⟩ hq he
  change (b,a) ∈ (rightStrip A v s).product (leftStrip A s) at hp
  change (d,c) ∈ (rightStrip A v s).product (leftStrip A s) at hq
  obtain ⟨hb, ha⟩ := Finset.mem_product.mp hp
  obtain ⟨hd, hc⟩ := Finset.mem_product.mp hq
  obtain ⟨hbA, hbL⟩ := Finset.mem_filter.mp hb
  obtain ⟨haA, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hdA, hdL⟩ := Finset.mem_filter.mp hd
  obtain ⟨hcA, hcL⟩ := Finset.mem_filter.mp hc
  have hbv := hv b hbA
  have hdv := hv d hdA
  change v - (b-a) = v - (d-c) at he
  apply positive_difference_injective A hA (show (b,a) ∈ _ from ⟨hbA, haA, by omega⟩)
    (show (d,c) ∈ _ from ⟨hdA, hcA, by omega⟩)
  change b-a = d-c
  omega

theorem reflected_subset (A : Finset ℕ) (v s : ℕ)
    (hv : ∀ a ∈ A, a < v) (hs : 2*s ≤ v) :
    reflected A v s ⊆ Finset.Ico 1 (2*s) := by
  intro x hx
  obtain ⟨⟨b,a⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb, ha⟩ := Finset.mem_product.mp hp
  obtain ⟨hbA, hbL⟩ := Finset.mem_filter.mp hb
  obtain ⟨haA, haL⟩ := Finset.mem_filter.mp ha
  have hbv := hv b hbA
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- Exact endpoint ownership: every reflected cross-pair is either a missing short
difference or an occupied short difference. No distance can pay twice within either class. -/
theorem endpoint_ownership (A : Finset ℕ) (v s : ℕ)
    (hA : UniqueSums A) (hv : ∀ a ∈ A, a < v) (hs : 2*s ≤ v) :
    (rightStrip A v s).card * (leftStrip A s).card ≤
      (missing A (2*s)).card +
      ((reflected A v s) ∩ covered A (2*s)).card := by
  classical
  let R := reflected A v s
  let C := covered A (2*s)
  have hsub : R \ C ⊆ missing A (2*s) := by
    intro d hd
    obtain ⟨hdR, hdC⟩ := Finset.mem_sdiff.mp hd
    exact Finset.mem_sdiff.mpr ⟨reflected_subset A v s hv hs hdR, hdC⟩
  have hcard := Finset.card_sdiff_add_card_inter R C
  have hle := Finset.card_le_card hsub
  rw [← reflected_card A v s hA hv hs]
  change R.card ≤ (missing A (2*s)).card + (R ∩ C).card
  omega

#print axioms weighted_short_difference
#print axioms endpoint_ownership

end Erdos30Cook
