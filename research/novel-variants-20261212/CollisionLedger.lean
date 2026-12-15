/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Prod
import FiniteImage

/-!
# Popular shifts force sum collisions

The exact finite cardinality bound includes diagonal pair representations.
The arithmetic witnesses are connected to the finite-image budget; no estimate
of an asymptotic constant or solution of Erdős 840 is assumed.
-/

open scoped Pointwise

namespace NovelVariants.CollisionLedger

/-- Unordered representations, encoded by increasing pairs with repetitions. -/
def orderedPairs (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.1 ≤ p.2

@[simp] theorem mem_orderedPairs {A : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ orderedPairs A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 := by
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem orderedPairs_eq_union (A : Finset ℤ) :
    orderedPairs A = ((A ×ˢ A).filter fun p => p.1 < p.2) ∪ A.diag := by
  ext p
  simp only [mem_orderedPairs, Finset.mem_union, Finset.mem_filter,
    Finset.mem_product, Finset.mem_diag]
  constructor
  · rintro ⟨ha, hb, hab⟩
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
    · exact Or.inr ⟨ha, heq⟩
  · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨ha, heq⟩)
    · exact ⟨ha, hb, le_of_lt hlt⟩
    · exact ⟨ha, heq ▸ ha, le_of_eq heq⟩

theorem orderedPairs_card (A : Finset ℤ) :
    (orderedPairs A).card = (A.card + 1).choose 2 := by
  have hdisj : Disjoint ((A ×ˢ A).filter fun p => p.1 < p.2) A.diag := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hlt := (Finset.mem_filter.mp hp).2
    have heq := (Finset.mem_diag.mp hq).2
    omega
  rw [orderedPairs_eq_union, Finset.card_union_of_disjoint hdisj,
    Finset.card_product_filter_lt, Finset.diag_card]
  simpa only [Nat.choose_one_right, Nat.add_comm] using
    (Nat.choose_succ_succ' A.card 1).symm

theorem orderedPairs_image_add (A : Finset ℤ) :
    (orderedPairs A).image (fun p => p.1 + p.2) = A + A := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb, _⟩ := mem_orderedPairs.mp hp
    exact Finset.mem_add.mpr ⟨p.1, ha, p.2, hb, rfl⟩
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    by_cases hab : a ≤ b
    · exact Finset.mem_image.mpr
        ⟨(a, b), mem_orderedPairs.mpr ⟨ha, hb, hab⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨(b, a), mem_orderedPairs.mpr ⟨hb, ha, by omega⟩, add_comm b a⟩

/-- Every pair of starts gives a representation with a better alternative. -/
theorem shifted_collision {A : Finset ℤ} {x y d : ℤ}
    (hx : x ∈ A) (hy : y ∈ A) (hxd : x + d ∈ A)
    (hyd : y + d ∈ A) (hxy : x < y) (hd : 0 < d) :
    x ∈ A ∧ y + d ∈ A ∧ x ≤ y + d ∧
      ∃ u ∈ A, ∃ v ∈ A, x < u ∧ u ≤ v ∧ u + v = x + (y + d) := by
  refine ⟨hx, hyd, by omega, ?_⟩
  by_cases h : y ≤ x + d
  · exact ⟨y, hy, x + d, hxd, hxy, h, by omega⟩
  · exact ⟨x + d, hxd, y, hy, by omega, by omega, by omega⟩

theorem three_shift_sums_ordered {x y z d : ℤ} (hxy : x < y) (hyz : y < z) :
    x + y + d < x + z + d ∧ x + z + d < y + z + d := by
  constructor <;> omega

/-- The actual pairs charged to the sumset deficit for a fixed shift. -/
def shiftWitnesses (A : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  ((((A.filter fun x => x + d ∈ A) ×ˢ (A.filter fun x => x + d ∈ A)).filter
    fun p => p.1 < p.2).image fun p => (p.1, p.2 + d))

theorem shiftWitnesses_card (A : Finset ℤ) (d : ℤ) :
    (shiftWitnesses A d).card = ((A.filter fun x => x + d ∈ A).card).choose 2 := by
  have hinj : Function.Injective (fun p : ℤ × ℤ => (p.1, p.2 + d)) := by
    intro p q h
    apply Prod.ext
    · exact congrArg Prod.fst h
    · have hs := congrArg Prod.snd h
      dsimp at hs
      omega
  rw [shiftWitnesses, Finset.card_image_of_injective _ hinj]
  exact Finset.card_product_filter_lt

/-- Positive-shift witnesses are actual ordered representations. -/
theorem shiftWitnesses_subset (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    shiftWitnesses A d ⊆ orderedPairs A := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hq
  have hx := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
  have hy := Finset.mem_filter.mp (Finset.mem_product.mp hq).2
  exact mem_orderedPairs.mpr ⟨hx.1, hy.2, by omega⟩

/-- A witness improves strictly while preserving its represented sum. -/
theorem shiftWitnesses_improves (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    ∀ p ∈ shiftWitnesses A d, ∃ q ∈ orderedPairs A,
      q.1 + q.2 = p.1 + p.2 ∧ p.1 < q.1 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hq
  have hx := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
  have hy := Finset.mem_filter.mp (Finset.mem_product.mp hq).2
  obtain ⟨_, _, _, u, hu, v, hv, hxu, huv, hadd⟩ :=
    shifted_collision hx.1 hy.1 hx.2 hy.2 hlt hd
  exact ⟨(u, v), mem_orderedPairs.mpr ⟨hu, hv, huv⟩, hadd, hxu⟩

/-- Exact finite popular-shift bound, including diagonal representations. -/
theorem popular_shift_card (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    ((A.filter fun x => x + d ∈ A).card).choose 2 + (A + A).card ≤
      (A.card + 1).choose 2 := by
  have h := card_add_image_le_of_improves
    (orderedPairs A) (shiftWitnesses A d) (fun p => p.1 + p.2) Prod.fst
    (shiftWitnesses_subset A hd) (shiftWitnesses_improves A hd)
  simpa only [shiftWitnesses_card, orderedPairs_image_add, orderedPairs_card] using h

/-- Combining shifts uses a union of witnesses, so overlaps are charged once. -/
theorem multi_shift_card (A : Finset ℤ) (D : Finset ℤ)
    (hD : ∀ d ∈ D, 0 < d) :
    (D.biUnion (shiftWitnesses A)).card + (A + A).card ≤
      (A.card + 1).choose 2 := by
  have hsub : D.biUnion (shiftWitnesses A) ⊆ orderedPairs A := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    exact shiftWitnesses_subset A (hD d hd) hpd
  have himp : ∀ p ∈ D.biUnion (shiftWitnesses A), ∃ q ∈ orderedPairs A,
      q.1 + q.2 = p.1 + p.2 ∧ p.1 < q.1 := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    exact shiftWitnesses_improves A (hD d hd) p hpd
  have h := card_add_image_le_of_improves
    (orderedPairs A) (D.biUnion (shiftWitnesses A))
    (fun p => p.1 + p.2) Prod.fst hsub himp
  simpa only [orderedPairs_image_add, orderedPairs_card] using h

/-- The exact overlap correction needed to combine two shift bounds. -/
theorem two_shift_card (A : Finset ℤ) {d e : ℤ} (hd : 0 < d) (he : 0 < e) :
    ((A.filter fun x => x + d ∈ A).card).choose 2 +
        ((A.filter fun x => x + e ∈ A).card).choose 2 + (A + A).card ≤
      (A.card + 1).choose 2 +
        (shiftWitnesses A d ∩ shiftWitnesses A e).card := by
  have hpos : ∀ t ∈ ({d, e} : Finset ℤ), 0 < t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hd
    · have hte := Finset.mem_singleton.mp ht
      simpa only [hte] using he
  have hu : (shiftWitnesses A d ∪ shiftWitnesses A e).card + (A + A).card ≤
      (A.card + 1).choose 2 := by
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion] using
      multi_shift_card A {d, e} hpos
  have hc := Finset.card_union_add_card_inter (shiftWitnesses A d) (shiftWitnesses A e)
  simp only [shiftWitnesses_card] at hc
  omega

/-- Every improving representation is detected by an actual positive difference. -/
theorem mem_biUnion_shiftWitnesses_of_improves (A : Finset ℤ)
    {p q : ℤ × ℤ} (hp : p ∈ orderedPairs A) (hq : q ∈ orderedPairs A)
    (hsum : q.1 + q.2 = p.1 + p.2) (hbetter : p.1 < q.1) :
    p ∈ ((A - A).filter fun d => 0 < d).biUnion (shiftWitnesses A) := by
  have hpA := mem_orderedPairs.mp hp
  have hqA := mem_orderedPairs.mp hq
  have hleft : p.1 + (q.1 - p.1) = q.1 := by omega
  have hright : q.2 + (q.1 - p.1) = p.2 := by omega
  refine Finset.mem_biUnion.mpr ⟨q.1 - p.1, ?_, ?_⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_sub.mpr ⟨q.1, hqA.1, p.1, hpA.1, rfl⟩, by omega⟩
  · unfold shiftWitnesses
    refine Finset.mem_image.mpr ⟨(p.1, q.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨hpA.1, by simpa only [hleft] using hqA.1⟩
      · exact Finset.mem_filter.mpr
          ⟨hqA.2.1, by simpa only [hright] using hpA.2.1⟩
      · have hqle := hqA.2.2
        change p.1 < q.2
        omega
    · exact Prod.ext rfl hright

/-- All positive differences together account for the whole sumset deficit. -/
theorem all_shift_card (A : Finset ℤ) :
    (((A - A).filter fun d => 0 < d).biUnion (shiftWitnesses A)).card +
      (A + A).card = (A.card + 1).choose 2 := by
  let D := (A - A).filter fun d => 0 < d
  have hsub : D.biUnion (shiftWitnesses A) ⊆ orderedPairs A := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    exact shiftWitnesses_subset A (Finset.mem_filter.mp hd).2 hpd
  have himp : ∀ p ∈ D.biUnion (shiftWitnesses A), ∃ q ∈ orderedPairs A,
      q.1 + q.2 = p.1 + p.2 ∧ p.1 < q.1 := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    exact shiftWitnesses_improves A (Finset.mem_filter.mp hd).2 p hpd
  have h := card_add_image_eq_of_improves
    (orderedPairs A) (D.biUnion (shiftWitnesses A))
    (fun p => p.1 + p.2) Prod.fst hsub himp
    (fun _ hp _ hq hs hr => mem_biUnion_shiftWitnesses_of_improves A hp hq hs hr)
    (by
      intro p _ q _ hs hr
      apply Prod.ext hr
      dsimp at hs hr ⊢
      omega)
  simpa only [orderedPairs_image_add, orderedPairs_card] using h

/-- Number of redundant unordered sum representations, with diagonals allowed. -/
def sumDefect (A : Finset ℤ) : ℕ :=
  (A.card + 1).choose 2 - (A + A).card

theorem popular_shift_defect (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    ((A.filter fun x => x + d ∈ A).card).choose 2 ≤ sumDefect A := by
  have h := popular_shift_card A hd
  unfold sumDefect
  omega

/-- Cardinality form of the complete positive-difference collision ledger. -/
theorem all_shift_defect (A : Finset ℤ) :
    (((A - A).filter fun d => 0 < d).biUnion (shiftWitnesses A)).card = sumDefect A := by
  have h := all_shift_card A
  unfold sumDefect
  omega

end NovelVariants.CollisionLedger
