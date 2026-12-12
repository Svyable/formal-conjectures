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

/-- Exact finite popular-shift bound, including the diagonal sum representations. -/
theorem popular_shift_card (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    ((A.filter fun x => x + d ∈ A).card).choose 2 + (A + A).card ≤
      (A.card + 1).choose 2 := by
  have hsub : shiftWitnesses A d ⊆ orderedPairs A := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hq
    have hx := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
    have hy := Finset.mem_filter.mp (Finset.mem_product.mp hq).2
    exact mem_orderedPairs.mpr ⟨hx.1, hy.2, by omega⟩
  have himp : ∀ p ∈ shiftWitnesses A d, ∃ q ∈ orderedPairs A,
      q.1 + q.2 = p.1 + p.2 ∧ p.1 < q.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hq
    have hx := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
    have hy := Finset.mem_filter.mp (Finset.mem_product.mp hq).2
    obtain ⟨_, _, _, u, hu, v, hv, hxu, huv, hadd⟩ :=
      shifted_collision hx.1 hy.1 hx.2 hy.2 hlt hd
    exact ⟨(u, v), mem_orderedPairs.mpr ⟨hu, hv, huv⟩, hadd, hxu⟩
  have h := card_add_image_le_of_improves
    (orderedPairs A) (shiftWitnesses A d) (fun p => p.1 + p.2) Prod.fst hsub himp
  simpa only [shiftWitnesses_card, orderedPairs_image_add, orderedPairs_card] using h

/-- Number of redundant unordered sum representations, with diagonals allowed. -/
def sumDefect (A : Finset ℤ) : ℕ :=
  (A.card + 1).choose 2 - (A + A).card

theorem popular_shift_defect (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    ((A.filter fun x => x + d ∈ A).card).choose 2 ≤ sumDefect A := by
  have h := popular_shift_card A hd
  unfold sumDefect
  omega

end NovelVariants.CollisionLedger
