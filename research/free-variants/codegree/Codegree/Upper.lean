/- 
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Codegree.Basic

/-!
# Two-point local-to-global bound from pair-codegree

A large star forces one of the two covering vertices. Its outside edges
then satisfy a one-point local-to-global condition. This proves the bound
max (4*d+1) (3*d+3) without a uniformity or matrix-existence hypothesis.
Source: the adjacent written specification 644-codegree-conference.md.
-/

namespace Erdos644.Codegree

variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable {R : E → V → Prop} [DecidableRel R]

omit [DecidableEq E] [DecidableEq V] in
theorem PairCodegreeLE.mono {F H : Finset E} {d : ℕ}
    (h : PairCodegreeLE R H d) (hFH : F ⊆ H) : PairCodegreeLE R F d := by
  intro u v huv
  apply le_trans (Finset.card_le_card ?_) (h u v huv)
  intro e he
  obtain ⟨heF, heR⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hFH heF, heR⟩

omit [DecidableEq E] in
/-- More than d common edges identify a vertex uniquely. -/
theorem eq_of_many_common_edges {F H : Finset E} {d : ℕ} {u v : V}
    (hcodeg : PairCodegreeLE R H d) (hFH : F ⊆ H) (hcard : d < F.card)
    (hu : ∀ e ∈ F, R e u) (hv : ∀ e ∈ F, R e v) : u = v := by
  by_contra huv
  have hsub : F ⊆ H.filter (fun e => R e u ∧ R e v) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨hFH he, hu e he, hv e he⟩
  have hc := (Finset.card_le_card hsub).trans (hcodeg u v huv)
  omega

omit [DecidableEq V] in
theorem card_le_star_add_star {F : Finset E} {u v : V}
    (h : CoversPair R F u v) :
    F.card ≤ (star R F u).card + (star R F v).card := by
  have hsub : F ⊆ star R F u ∪ star R F v := by
    intro e he
    rcases h e he with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hv⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Every pair covering more than 2*d edges through v contains v. -/
theorem pair_contains_center {S H : Finset E} {d : ℕ} {v u w : V}
    (hcodeg : PairCodegreeLE R H d) (hSH : S ⊆ H)
    (hstar : ∀ e ∈ S, R e v) (hsize : 2 * d < S.card)
    (hcover : CoversPair R S u w) : u = v ∨ w = v := by
  by_contra h
  have huv : u ≠ v := fun he => h (Or.inl he)
  have hwv : w ≠ v := fun he => h (Or.inr he)
  have hu : (star R S u).card ≤ d := by
    apply le_trans (Finset.card_le_card ?_) (hcodeg u v huv)
    intro e he
    obtain ⟨heS, heu⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hSH heS, heu, hstar e heS⟩
  have hw : (star R S w).card ≤ d := by
    apply le_trans (Finset.card_le_card ?_) (hcodeg w v hwv)
    intro e he
    obtain ⟨heS, hew⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hSH heS, hew, hstar e heS⟩
  have hc := card_le_star_add_star hcover
  omega

/-- A common vertex for every d+2 edges yields a common vertex for the family. -/
theorem commonVertex_of_local {H : Finset E} {d : ℕ}
    (hcodeg : PairCodegreeLE R H d)
    (hlocal : ∀ F ⊆ H, F.card ≤ d + 2 → ∃ v, ∀ e ∈ F, R e v) :
    ∃ v, ∀ e ∈ H, R e v := by
  by_cases hsmall : H.card ≤ d + 1
  · exact hlocal H (fun _ h => h) (by omega)
  · obtain ⟨F, hFH, hFcard⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ H.card by omega)
    obtain ⟨v, hv⟩ := hlocal F hFH (by omega)
    refine ⟨v, ?_⟩
    intro e he
    have hiH : insert e F ⊆ H := Finset.insert_subset_iff.mpr ⟨he, hFH⟩
    have hicard : (insert e F).card ≤ d + 2 := by
      have hc := Finset.card_insert_le e F
      omega
    obtain ⟨w, hw⟩ := hlocal (insert e F) hiH hicard
    have hvw : v = w := eq_of_many_common_edges hcodeg hFH (by omega)
      hv (fun f hf => hw f (Finset.mem_insert_of_mem hf))
    rw [hvw]
    exact hw e (Finset.mem_insert_self e F)

/-- A large star closes the two-point problem with a local cutoff of 3*d+3. -/
theorem twoPierceable_of_large_star {H : Finset E} {d r : ℕ} {v : V}
    (hcodeg : PairCodegreeLE R H d) (hlocal : LocallyTwoPierceable R H r)
    (hr : 3 * d + 3 ≤ r) (hdegree : 2 * d + 1 ≤ (star R H v).card) :
    TwoPierceable R H := by
  let : Nonempty V := ⟨v⟩
  obtain ⟨S, hSstar, hScard⟩ := Finset.exists_subset_card_eq hdegree
  have hSH : S ⊆ H := fun e he => (Finset.mem_filter.mp (hSstar he)).1
  have hSv : ∀ e ∈ S, R e v := fun e he => (Finset.mem_filter.mp (hSstar he)).2
  let G := H.filter (fun e => ¬ R e v)
  have hGH : G ⊆ H := Finset.filter_subset _ _
  have hone : ∀ F ⊆ G, F.card ≤ d + 2 → ∃ w, ∀ e ∈ F, R e w := by
    intro F hFG hFcard
    have hFH : F ⊆ H := hFG.trans hGH
    have hSFH : S ∪ F ⊆ H := Finset.union_subset hSH hFH
    have hSFcard : (S ∪ F).card ≤ r := by
      have hc := Finset.card_union_le S F
      omega
    obtain ⟨u, w, huw⟩ := (twoPierceable_iff_pair R (S ∪ F)).mp
      (hlocal (S ∪ F) hSFH hSFcard)
    have hpair : CoversPair R S u w := fun e he => huw e (Finset.mem_union_left F he)
    rcases pair_contains_center hcodeg hSH hSv (by omega) hpair with huv | hwv
    · subst u
      refine ⟨w, ?_⟩
      intro e he
      have hnot : ¬ R e v := (Finset.mem_filter.mp (hFG he)).2
      exact (huw e (Finset.mem_union_right S he)).resolve_left hnot
    · subst w
      refine ⟨u, ?_⟩
      intro e he
      have hnot : ¬ R e v := (Finset.mem_filter.mp (hFG he)).2
      exact (huw e (Finset.mem_union_right S he)).resolve_right hnot
  obtain ⟨w, hw⟩ := commonVertex_of_local (hcodeg.mono hGH) hone
  apply coversPair_twoPierceable (u := v) (v := w)
  intro e he
  by_cases hev : R e v
  · exact Or.inl hev
  · exact Or.inr (hw e (Finset.mem_filter.mpr ⟨he, hev⟩))

/-- Any obstruction with the local cutoff 3*d+3 has all degrees at most 2*d. -/
theorem star_card_le_of_not_twoPierceable {H : Finset E} {d r : ℕ}
    (hcodeg : PairCodegreeLE R H d) (hlocal : LocallyTwoPierceable R H r)
    (hr : 3 * d + 3 ≤ r) (hnot : ¬ TwoPierceable R H) (v : V) :
    (star R H v).card ≤ 2 * d := by
  by_contra h
  exact hnot (twoPierceable_of_large_star (v := v) hcodeg hlocal hr (by omega))

/-- Unconditional local-to-global two-transversal theorem with bounded pair-codegree. -/
theorem twoPierceable_of_boundedCodegree {H : Finset E} {d : ℕ}
    (hcodeg : PairCodegreeLE R H d)
    (hlocal : LocallyTwoPierceable R H (max (4 * d + 1) (3 * d + 3))) :
    TwoPierceable R H := by
  let r := max (4 * d + 1) (3 * d + 3)
  have hr4 : 4 * d + 1 ≤ r := le_max_left _ _
  have hr3 : 3 * d + 3 ≤ r := le_max_right _ _
  by_cases hsmall : H.card ≤ r
  · exact hlocal H (fun _ h => h) hsmall
  · obtain ⟨F, hFH, hFcard⟩ := Finset.exists_subset_card_eq (show r ≤ H.card by omega)
    have hF := hlocal F hFH (by omega)
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have hnV : Nonempty V := by
      obtain ⟨T, _, hcover⟩ := hF
      obtain ⟨v, _, _⟩ := hcover e he
      exact ⟨v⟩
    let : Nonempty V := hnV
    obtain ⟨u, v, huv⟩ := (twoPierceable_iff_pair R F).mp hF
    have hc := card_le_star_add_star huv
    have hdegree : 2 * d + 1 ≤ (star R F u).card ∨
        2 * d + 1 ≤ (star R F v).card := by omega
    have hm (w : V) : (star R F w).card ≤ (star R H w).card := by
      apply Finset.card_le_card
      intro f hf
      obtain ⟨hfF, hfw⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨hFH hfF, hfw⟩
    rcases hdegree with hu | hv
    · exact twoPierceable_of_large_star hcodeg hlocal hr3 (hu.trans (hm u))
    · exact twoPierceable_of_large_star hcodeg hlocal hr3 (hv.trans (hm v))

/-- At codegree two the universal cutoff is nine. -/
theorem twoPierceable_of_codegree_two {H : Finset E}
    (hcodeg : PairCodegreeLE R H 2) (hlocal : LocallyTwoPierceable R H 9) :
    TwoPierceable R H := by
  apply twoPierceable_of_boundedCodegree hcodeg
  simpa using hlocal

/-- The degree bound required by conference extraction, at the exact local cutoff. -/
theorem extremal_star_card_le {H : Finset E} {d : ℕ} (hd : 3 ≤ d)
    (hcodeg : PairCodegreeLE R H d) (hlocal : LocallyTwoPierceable R H (4 * d))
    (hnot : ¬ TwoPierceable R H) (v : V) : (star R H v).card ≤ 2 * d :=
  star_card_le_of_not_twoPierceable hcodeg hlocal (by omega) hnot v

end Erdos644.Codegree
