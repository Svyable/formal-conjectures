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
import CollisionLedger

/-!
# Signed copies and sum collisions

Finite consequences of the popular-shift inequality. Actual layers may overlap.
Three signed copies of a common seed at distinct centers force a quadratic
sum-collision deficit. The full Erdős 840 asymptotic constant remains open.
-/

open scoped Pointwise

namespace NovelVariants.SignedLayers

open NovelVariants.CollisionLedger

private theorem injected_shift_budget (A B : Finset ℤ) (f : ℤ → ℤ)
    (hf : Function.Injective f) (c d : ℤ) (hd : 0 < d)
    (hfirst : ∀ b ∈ B, c + f b ∈ A)
    (hsecond : ∀ b ∈ B, c + f b + d ∈ A) :
    B.card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 := by
  have hcard : B.card ≤ (A.filter fun x => x + d ∈ A).card := by
    apply Finset.card_le_card_of_injOn (fun b => c + f b)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨hfirst b hb, hsecond b hb⟩
    · intro x _ y _ hxy
      exact hf (add_left_cancel hxy)
  exact (Nat.add_le_add_right (Nat.choose_le_choose 2 hcard) _).trans
    (popular_shift_card A hd)

/-- Two distinct translates of an injective seed map force a deficit.
The two actual copies need not be disjoint. -/
theorem two_injective_translates_budget (A B : Finset ℤ) (f : ℤ → ℤ)
    (hf : Function.Injective f) (c e : ℤ) (hce : c ≠ e)
    (hfirst : ∀ b ∈ B, c + f b ∈ A)
    (hsecond : ∀ b ∈ B, e + f b ∈ A) :
    B.card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 := by
  by_cases hlt : c < e
  · apply injected_shift_budget A B f hf c (e - c) (by omega) hfirst
    intro b hb
    have heq : c + f b + (e - c) = e + f b := by omega
    rw [heq]
    exact hsecond b hb
  · apply injected_shift_budget A B f hf e (c - e) (by omega) hsecond
    intro b hb
    have heq : e + f b + (c - e) = c + f b := by omega
    rw [heq]
    exact hfirst b hb

/-- The unsigned translate obstruction. -/
theorem two_translates_budget (A B : Finset ℤ) (c e : ℤ) (hce : c ≠ e)
    (hfirst : ∀ b ∈ B, c + b ∈ A)
    (hsecond : ∀ b ∈ B, e + b ∈ A) :
    B.card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 := by
  exact two_injective_translates_budget A B id (fun _ _ h => h)
    c e hce hfirst hsecond

/-- The two orientations of an integer seed. -/
def signedValue (s : Bool) (b : ℤ) : ℤ := if s then b else -b

theorem signedValue_injective (s : Bool) : Function.Injective (signedValue s) := by
  intro x y h
  cases s <;> simpa [signedValue] using h

/-- A translated or reflected copy of a finite seed. -/
def signedLayer (s : Bool) (c : ℤ) (B : Finset ℤ) : Finset ℤ :=
  B.image fun b => c + signedValue s b

@[simp] theorem signedLayer_card (s : Bool) (c : ℤ) (B : Finset ℤ) :
    (signedLayer s c B).card = B.card := by
  unfold signedLayer
  apply Finset.card_image_of_injective
  intro x y h
  exact signedValue_injective s (add_left_cancel h)

/-- Two copies with the same orientation and different centers suffice. -/
theorem two_signed_layers_budget (A B : Finset ℤ) (s : Bool)
    (c e : ℤ) (hce : c ≠ e)
    (hfirst : signedLayer s c B ⊆ A)
    (hsecond : signedLayer s e B ⊆ A) :
    B.card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 := by
  apply two_injective_translates_budget A B (signedValue s)
    (signedValue_injective s) c e hce
  · intro b hb
    exact hfirst (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  · intro b hb
    exact hsecond (Finset.mem_image.mpr ⟨b, hb, rfl⟩)

/-- Same-orientation layers with unequal seeds pay for their common seed. -/
theorem two_layer_intersection_budget (A B C : Finset ℤ) (s : Bool)
    (c e : ℤ) (hce : c ≠ e)
    (hfirst : signedLayer s c B ⊆ A)
    (hsecond : signedLayer s e C ⊆ A) :
    (B ∩ C).card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 := by
  apply two_signed_layers_budget A (B ∩ C) s c e hce
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact hfirst (Finset.mem_image.mpr ⟨b, (Finset.mem_inter.mp hb).1, rfl⟩)
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact hsecond (Finset.mem_image.mpr ⟨b, (Finset.mem_inter.mp hb).2, rfl⟩)

/-- Among three orientations two coincide. Distinct centers force a
quadratic collision deficit, even when the actual layers overlap. -/
theorem three_signed_layers_budget (A B : Finset ℤ)
    (c₀ c₁ c₂ : ℤ) (s₀ s₁ s₂ : Bool)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂)
    (h₀ : signedLayer s₀ c₀ B ⊆ A)
    (h₁ : signedLayer s₁ c₁ B ⊆ A)
    (h₂ : signedLayer s₂ c₂ B ⊆ A) :
    B.card.choose 2 + (A + A).card ≤ (A.card + 1).choose 2 := by
  have hsame : s₀ = s₁ ∨ s₀ = s₂ ∨ s₁ = s₂ := by
    cases s₀ <;> cases s₁ <;> cases s₂ <;> decide
  rcases hsame with h | h | h
  · subst s₁
    exact two_signed_layers_budget A B s₀ c₀ c₁ hc₀₁ h₀ h₁
  · subst s₂
    exact two_signed_layers_budget A B s₀ c₀ c₂ hc₀₂ h₀ h₂
  · subst s₂
    exact two_signed_layers_budget A B s₁ c₁ c₂ hc₁₂ h₁ h₂

/-- Union of three signed copies, with no disjointness assumption. -/
def threeSignedLayers (B : Finset ℤ) (c₀ c₁ c₂ : ℤ) (s₀ s₁ s₂ : Bool) : Finset ℤ :=
  signedLayer s₀ c₀ B ∪ signedLayer s₁ c₁ B ∪ signedLayer s₂ c₂ B

theorem threeSignedLayers_card_le (B : Finset ℤ) (c₀ c₁ c₂ : ℤ)
    (s₀ s₁ s₂ : Bool) :
    (threeSignedLayers B c₀ c₁ c₂ s₀ s₁ s₂).card ≤ 3 * B.card := by
  have h₁ := Finset.card_union_le (signedLayer s₀ c₀ B) (signedLayer s₁ c₁ B)
  have h₂ := Finset.card_union_le
    (signedLayer s₀ c₀ B ∪ signedLayer s₁ c₁ B) (signedLayer s₂ c₂ B)
  simp only [signedLayer_card] at h₁ h₂
  unfold threeSignedLayers
  omega

/-- Unconditional finite obstruction for three signed copies at distinct
centers, including constructions with overlapping copies. -/
theorem threeSignedLayers_budget (B : Finset ℤ) (c₀ c₁ c₂ : ℤ)
    (s₀ s₁ s₂ : Bool)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) :
    B.card.choose 2 +
      (threeSignedLayers B c₀ c₁ c₂ s₀ s₁ s₂ +
        threeSignedLayers B c₀ c₁ c₂ s₀ s₁ s₂).card ≤
      ((threeSignedLayers B c₀ c₁ c₂ s₀ s₁ s₂).card + 1).choose 2 := by
  apply three_signed_layers_budget _ B c₀ c₁ c₂ s₀ s₁ s₂ hc₀₁ hc₀₂ hc₁₂
  · intro x hx
    simp only [threeSignedLayers, Finset.mem_union]
    exact Or.inl (Or.inl hx)
  · intro x hx
    simp only [threeSignedLayers, Finset.mem_union]
    exact Or.inl (Or.inr hx)
  · intro x hx
    simp only [threeSignedLayers, Finset.mem_union]
    exact Or.inr hx

end NovelVariants.SignedLayers
