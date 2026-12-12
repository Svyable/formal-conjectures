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
import Mathlib.Data.Finset.Max

/-!
# Finite image collision budget

A marked element with a strictly larger-ranked representative of the same image
cannot be the maximal representative of its fiber.
-/

namespace NovelVariants.CollisionLedger

/-- Strict rank improvements in each marked fiber consume collision deficit.
No injectivity of the improvement witnesses is required. -/
theorem card_add_image_le_of_improves {α β γ : Type*}
    [DecidableEq β] [LinearOrder γ]
    (S T : Finset α) (f : α → β) (rank : α → γ)
    (hTS : T ⊆ S)
    (himp : ∀ x ∈ T, ∃ y ∈ S, f y = f x ∧ rank x < rank y) :
    T.card + (S.image f).card ≤ S.card := by
  classical
  have hImage : (S \ T).image f = S.image f := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image Finset.sdiff_subset
    · intro z hz
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hz
      let F := S.filter (fun y => f y = f x)
      have hF : F.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F rank hF
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      have hmf : f m = f x := (Finset.mem_filter.mp hm).2
      have hmT : m ∉ T := by
        intro hmT
        obtain ⟨y, hy, hfy, hgt⟩ := himp m hmT
        have hyF : y ∈ F := Finset.mem_filter.mpr ⟨hy, hfy.trans hmf⟩
        exact (not_lt_of_ge (hmax y hyF)) hgt
      exact Finset.mem_image.mpr
        ⟨m, Finset.mem_sdiff.mpr ⟨hmS, hmT⟩, hmf.trans hfx⟩
  calc
    T.card + (S.image f).card = T.card + ((S \ T).image f).card := by
      rw [hImage]
    _ ≤ T.card + (S \ T).card :=
      Nat.add_le_add_left Finset.card_image_le _
    _ = S.card := by
      simpa only [Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hTS


/-- Completeness of the marks and separation by rank make the budget exact. -/
theorem card_add_image_eq_of_improves {α β γ : Type*}
    [DecidableEq β] [LinearOrder γ]
    (S T : Finset α) (f : α → β) (rank : α → γ)
    (hTS : T ⊆ S)
    (himp : ∀ x ∈ T, ∃ y ∈ S, f y = f x ∧ rank x < rank y)
    (hcomplete : ∀ x ∈ S, ∀ y ∈ S,
      f y = f x → rank x < rank y → x ∈ T)
    (hrankinj : ∀ x ∈ S, ∀ y ∈ S,
      f x = f y → rank x = rank y → x = y) :
    T.card + (S.image f).card = S.card := by
  classical
  have hinj : Set.InjOn f (↑(S \ T) : Set α) := by
    intro x hx y hy hxy
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hxT := (Finset.mem_sdiff.mp hx).2
    have hyS := (Finset.mem_sdiff.mp hy).1
    have hyT := (Finset.mem_sdiff.mp hy).2
    apply hrankinj x hxS y hyS hxy
    apply le_antisymm
    · exact le_of_not_gt (fun hlt => hyT (hcomplete y hyS x hxS hxy hlt))
    · exact le_of_not_gt (fun hlt => hxT (hcomplete x hxS y hyS hxy.symm hlt))
  have hc : (S \ T).card ≤ (S.image f).card := by
    calc
      (S \ T).card = ((S \ T).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.image f).card :=
        Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
  refine le_antisymm (card_add_image_le_of_improves S T f rank hTS himp) ?_
  calc
    S.card = T.card + (S \ T).card := by
      simpa only [Nat.add_comm] using (Finset.card_sdiff_add_card_eq_card hTS).symm
    _ ≤ T.card + (S.image f).card := Nat.add_le_add_left hc _

end NovelVariants.CollisionLedger
