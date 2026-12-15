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
import SignedLayers

/-! Exact statement checks and transitive axiom audit for this research scope. -/

open scoped Pointwise
open NovelVariants.CollisionLedger NovelVariants.SignedLayers

example (A : Finset ℤ) {d : ℤ} (hd : 0 < d) :
    ((A.filter fun x => x + d ∈ A).card).choose 2 + (A + A).card ≤
      (A.card + 1).choose 2 := popular_shift_card A hd

example (A B C : Finset ℤ) (s : Bool) (c e : ℤ) (hce : c ≠ e)
    (hfirst : signedLayer s c B ⊆ A) (hsecond : signedLayer s e C ⊆ A) :
    (B ∩ C).card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 :=
  two_layer_intersection_budget A B C s c e hce hfirst hsecond

example (B : Finset ℤ) (c₀ c₁ c₂ : ℤ) (s₀ s₁ s₂ : Bool)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) :
    B.card.choose 2 ≤ sumDefect (threeSignedLayers B c₀ c₁ c₂ s₀ s₁ s₂) := by
  have h := threeSignedLayers_budget B c₀ c₁ c₂ s₀ s₁ s₂ hc₀₁ hc₀₂ hc₁₂
  unfold sumDefect
  omega

example : sumDefect (∅ : Finset ℤ) = 0 := by decide
example : sumDefect ({0} : Finset ℤ) = 0 := by decide
example : sumDefect ({0, 1, 10, 11} : Finset ℤ) = 1 := by decide
example : sumDefect ({0, 1, 2, 3} : Finset ℤ) = 3 := by decide
-- Nonzero shift is essential.
example : ¬ ((({0, 1} : Finset ℤ).filter fun x => x + 0 ∈ ({0, 1} : Finset ℤ)).card.choose 2
    ≤ sumDefect ({0, 1} : Finset ℤ)) := by decide
-- Summing individual shift bills without disjoint witnesses is invalid.
example : (3 : ℕ).choose 2 + (2 : ℕ).choose 2 >
    sumDefect ({0, 1, 2, 3} : Finset ℤ) := by decide


example (A : Finset ℤ) :
    (((A - A).filter fun d => 0 < d).biUnion (shiftWitnesses A)).card +
      (A + A).card = (A.card + 1).choose 2 := all_shift_card A

-- Two shifts overlap in exactly the representation (0,3).
example : (shiftWitnesses ({0, 1, 2, 3} : Finset ℤ) 1 ∩
    shiftWitnesses ({0, 1, 2, 3} : Finset ℤ) 2).card = 1 := by decide
-- Distinct centers cannot be dropped, even when both orientations occur.
example : sumDefect ({0, 1, 4, 10, 90, 96, 99, 100} : Finset ℤ) = 3 := by decide
-- Arbitrary dilation factors can instead give a Sidon union.
example : sumDefect ({0, 1, 3, 7, 15, 31} : Finset ℤ) = 0 := by decide

#print axioms NovelVariants.CollisionLedger.card_add_image_le_of_improves
#print axioms NovelVariants.CollisionLedger.mem_orderedPairs
#print axioms NovelVariants.CollisionLedger.orderedPairs_eq_union
#print axioms NovelVariants.CollisionLedger.orderedPairs_card
#print axioms NovelVariants.CollisionLedger.orderedPairs_image_add
#print axioms NovelVariants.CollisionLedger.shifted_collision
#print axioms NovelVariants.CollisionLedger.three_shift_sums_ordered
#print axioms NovelVariants.CollisionLedger.shiftWitnesses_card
#print axioms NovelVariants.CollisionLedger.popular_shift_card
#print axioms NovelVariants.CollisionLedger.popular_shift_defect
#print axioms NovelVariants.SignedLayers.two_injective_translates_budget
#print axioms NovelVariants.SignedLayers.two_translates_budget
#print axioms NovelVariants.SignedLayers.signedValue_injective
#print axioms NovelVariants.SignedLayers.signedLayer_card
#print axioms NovelVariants.SignedLayers.two_signed_layers_budget
#print axioms NovelVariants.SignedLayers.two_layer_intersection_budget
#print axioms NovelVariants.SignedLayers.three_signed_layers_budget
#print axioms NovelVariants.SignedLayers.threeSignedLayers_card_le
#print axioms NovelVariants.SignedLayers.threeSignedLayers_budget

#print axioms NovelVariants.CollisionLedger.card_add_image_eq_of_improves
#print axioms NovelVariants.CollisionLedger.shiftWitnesses_subset
#print axioms NovelVariants.CollisionLedger.shiftWitnesses_improves
#print axioms NovelVariants.CollisionLedger.multi_shift_card
#print axioms NovelVariants.CollisionLedger.two_shift_card
#print axioms NovelVariants.CollisionLedger.mem_biUnion_shiftWitnesses_of_improves
#print axioms NovelVariants.CollisionLedger.all_shift_card
#print axioms NovelVariants.CollisionLedger.all_shift_defect
