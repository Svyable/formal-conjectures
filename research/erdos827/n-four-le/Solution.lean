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
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
open scoped Finset
open EuclideanGeometry
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open scoped EuclideanGeometry
namespace Set
variable {α : Type*}
protected def Triplewise (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set
namespace EuclideanGeometry
variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

/-- A collection $x_1, \dots, x_n\in\mathbb{R}^2$ is in _general position_
if no three are collinear and no four lie on a circle.

Stated for `Set ℝ²` so that infinite collections are covered; a `Finset` argument coerces. -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry
namespace Erdos827
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Distinct triples of points of `S` never lie on circles of the same radius. For a set with no
three collinear points, every triple lies on exactly one circle, so this says that the
$\binom{|S|}{3}$ circumradii are pairwise different. -/
def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- $n_k$: the least $m$ such that every set of $m$ points of $\mathbb{R}^2$ in general position
(no three collinear, no four concyclic) contains $k$ points whose $\binom{k}{3}$ triples
determine circles of pairwise different radii. By [MaRo15] such an $m$ exists for every $k$, so
`sInf` is a true minimum. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y}

private theorem four_concyclic_forbidden {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b x y c : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (da : dist a c = r) (db : dist b c = r) (dx : dist x c = r) (dy : dist y c = r) : False := by
  let T : Finset ℝ² := {a,b,x,y}
  have hc : T.card = 4 := by simp [T,hab,hax,hay,hbx,hby,hxy]
  apply hX (T : Set ℝ²)
  · intro p hp
    simp [T] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · simpa using hc
  · refine ⟨c,r,?_⟩
    intro p hp
    simp [T] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

private theorem same_center {a b x c d : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (ha : dist a c = r) (hb : dist b c = r) (hx : dist x c = r)
    (ha' : dist a d = s) (hb' : dist b d = s) (hx' : dist x d = s) : c = d := by
  by_contra hcd
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (by simp : Module.finrank ℝ ℝ² = 2) hcd hab ha hb hx ha' hb' hx').elim hxa hxb

private theorem no_three_same_radius {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b x y z c d e : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ac : dist a c = r) (bc : dist b c = r) (xc : dist x c = r)
    (ad : dist a d = r) (bd : dist b d = r) (yd : dist y d = r)
    (ae : dist a e = r) (be : dist b e = r) (ze : dist z e = r) : False := by
  by_cases hcd : c = d
  · subst d
    exact four_concyclic_forbidden hX ha hb hx hy hab hax hay hbx hby hxy ac bc xc yd
  have he : e = c ∨ e = d :=
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (by simp : Module.finrank ℝ ℝ² = 2) hab hcd
      (by simpa [dist_comm] using ac) (by simpa [dist_comm] using ad)
      (by simpa [dist_comm] using ae) (by simpa [dist_comm] using bc)
      (by simpa [dist_comm] using bd) (by simpa [dist_comm] using be)
  rcases he with rfl | rfl
  · exact four_concyclic_forbidden hX ha hb hx hz hab hax haz hbx hbz hxz ac bc xc ze
  · exact four_concyclic_forbidden hX ha hb hy hz hab hay haz hby hbz hyz ad bd yd ze

#print axioms no_three_same_radius

private theorem no_fork {X B : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    (hBX : B ⊆ X) (hB : B.card = 2)
    {x y z : ℝ²} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxB : x ∉ B) (hyB : y ∉ B) (hzB : z ∉ B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {r s : ℝ} (hxr : OnCircleOfRadius (insert x B) r)
    (hyr : OnCircleOfRadius (insert y B) r)
    (hxs : OnCircleOfRadius (insert x B) s)
    (hzs : OnCircleOfRadius (insert z B) s) : False := by
  classical
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hB
  have ha : a ∈ X := hBX (by simp)
  have hb : b ∈ X := hBX (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB hyB hzB
  obtain ⟨c,hc⟩ := hxr
  obtain ⟨d,hd⟩ := hyr
  obtain ⟨c',hc'⟩ := hxs
  obtain ⟨e,he⟩ := hzs
  have hcEq : c = c' := same_center hab hxB.1 hxB.2
    (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
    (hc' a (by simp)) (hc' b (by simp)) (hc' x (by simp))
  subst c'
  have hrs : r = s := (hc x (by simp)).symm.trans (hc' x (by simp))
  subst s
  exact no_three_same_radius hX ha hb hx hy hz hab (fun h => hxB.1 h.symm) (fun h => hyB.1 h.symm) (fun h => hzB.1 h.symm)
    (fun h => hxB.2 h.symm) (fun h => hyB.2 h.symm) (fun h => hzB.2 h.symm) hxy hxz hyz
    (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
    (hd a (by simp)) (hd b (by simp)) (hd y (by simp))
    (he a (by simp)) (he b (by simp)) (he z (by simp))

private theorem bad_quad_base {Q : Finset ℝ²} (hQ : Q.card = 4)
    (hbad : ¬ HasDistinctCircumradii Q) :
    ∃ B ⊆ Q, B.card = 2 ∧ ∃ r : ℝ, ∀ x ∈ Q \ B, OnCircleOfRadius (insert x B) r := by
  classical
  unfold HasDistinctCircumradii at hbad
  push Not at hbad
  obtain ⟨T,hT,U,hU,hTc,hUc,hne,r,hTr,hUr⟩ := hbad
  have hTU : T ∪ U ⊆ Q := Finset.union_subset hT hU
  have hunion : T ∪ U = Q := by
    apply Finset.eq_of_subset_of_card_le hTU
    have hsub : T ⊆ T ∪ U := Finset.subset_union_left
    have hneq : T ≠ T ∪ U := by
      intro he
      apply hne
      apply (Finset.eq_of_subset_of_card_le (show U ⊆ T by rw [he]; exact Finset.subset_union_right) (by omega)).symm
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
    omega
  have hbase : (T ∩ U).card = 2 := by
    have h := Finset.card_union_add_card_inter T U
    rw [hunion] at h
    omega
  refine ⟨T ∩ U, Finset.inter_subset_left.trans hT, hbase, r, ?_⟩
  intro x hx
  have hxQ := (Finset.mem_sdiff.mp hx).1
  have hxb := (Finset.mem_sdiff.mp hx).2
  rw [← hunion, Finset.mem_union] at hxQ
  rcases hxQ with hxT | hxU
  · have hi : insert x (T ∩ U) = T := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hxT,Finset.inter_subset_left⟩
      · rw [Finset.card_insert_of_notMem hxb]; omega
    simpa [hi] using hTr
  · have hi : insert x (T ∩ U) = U := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hxU,Finset.inter_subset_right⟩
      · rw [Finset.card_insert_of_notMem hxb]; omega
    simpa [hi] using hUr

private theorem extra_disjoint {X B Q R : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hB : B.card = 2)
    (hQ : Q ⊆ X) (hR : R ⊆ X) (hQB : B ⊆ Q) (hRB : B ⊆ R)
    (hQc : Q.card = 4) (hRc : R.card = 4) (hQR : Q ≠ R)
    (hQr : ∃ r : ℝ, ∀ x ∈ Q \ B, OnCircleOfRadius (insert x B) r)
    (hRr : ∃ r : ℝ, ∀ x ∈ R \ B, OnCircleOfRadius (insert x B) r) :
    Disjoint (Q \ B) (R \ B) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxQ hxR
  have hQ2 : (Q \ B).card = 2 := by rw [Finset.card_sdiff_of_subset hQB]; omega
  have hR2 : (R \ B).card = 2 := by rw [Finset.card_sdiff_of_subset hRB]; omega
  have hpairQ : ∃ y, x ≠ y ∧ Q \ B = {x,y} := by
    obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp hQ2
    rw [he] at hxQ
    simp at hxQ
    rcases hxQ with rfl | rfl
    · exact ⟨v,huv,he⟩
    · exact ⟨u,huv.symm,by rw [he]; ext a; simp [or_comm]⟩
  have hpairR : ∃ z, x ≠ z ∧ R \ B = {x,z} := by
    obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp hR2
    rw [he] at hxR
    simp at hxR
    rcases hxR with rfl | rfl
    · exact ⟨v,huv,he⟩
    · exact ⟨u,huv.symm,by rw [he]; ext a; simp [or_comm]⟩
  obtain ⟨y,hxy,hQe⟩ := hpairQ
  obtain ⟨z,hxz,hRe⟩ := hpairR
  have hyz : y ≠ z := by
    intro he
    subst z
    apply hQR
    calc Q = (Q \ B) ∪ B := (Finset.sdiff_union_of_subset hQB).symm
         _ = (R \ B) ∪ B := by rw [hQe,hRe]
         _ = R := Finset.sdiff_union_of_subset hRB
  have hyQ : y ∈ Q \ B := by rw [hQe]; simp
  have hzR : z ∈ R \ B := by rw [hRe]; simp
  obtain ⟨r,hr⟩ := hQr
  obtain ⟨s,hs⟩ := hRr
  exact no_fork hX (hQB.trans hQ) hB
    (hQ (Finset.mem_sdiff.mp hxQ).1) (hQ (Finset.mem_sdiff.mp hyQ).1)
    (hR (Finset.mem_sdiff.mp hzR).1)
    (Finset.mem_sdiff.mp hxQ).2 (Finset.mem_sdiff.mp hyQ).2 (Finset.mem_sdiff.mp hzR).2
    hxy hxz hyz (hr x hxQ) (hr y hyQ) (hs x hxR) (hs z hzR)

theorem erdos_827.variants.n_four_le : n 4 ≤ 9 := by
  classical
  apply Nat.sInf_le
  intro X hX hgp
  by_contra! hbad
  let Qs := X.powersetCard 4
  let Bs := X.powersetCard 2
  have hQcard : Qs.card = 126 := by simp [Qs,hX]; decide
  have hBcard : Bs.card = 36 := by simp [Bs,hX]; decide
  have hb (Q : Finset ℝ²) (hQ : Q ∈ Qs) :
      ∃ B ⊆ Q, B.card = 2 ∧ ∃ r : ℝ, ∀ x ∈ Q \ B, OnCircleOfRadius (insert x B) r := by
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hQ
    exact bad_quad_base hcard (hbad Q hsub hcard)
  let f (Q : Finset ℝ²) : Finset ℝ² :=
    if h : Q ∈ Qs then Classical.choose (hb Q h) else ∅
  have hf (Q : Finset ℝ²) (hQ : Q ∈ Qs) :
      f Q ⊆ Q ∧ (f Q).card = 2 ∧ ∃ r : ℝ, ∀ x ∈ Q \ f Q, OnCircleOfRadius (insert x (f Q)) r := by
    simpa only [f,dite_eq_left hQ] using Classical.choose_spec (hb Q hQ)
  have hmaps : (Qs : Set (Finset ℝ²)).MapsTo f Bs := by
    intro Q hQ
    exact Finset.mem_powersetCard.mpr ⟨(hf Q hQ).1.trans (Finset.mem_powersetCard.mp hQ).1,(hf Q hQ).2.1⟩
  have hbound (B : Finset ℝ²) (hB : B ∈ Bs) : (Qs.filter (fun Q => f Q = B)).card ≤ 3 := by
    let F := Qs.filter (fun Q => f Q = B)
    have hB2 := (Finset.mem_powersetCard.mp hB).2
    have hBsub := (Finset.mem_powersetCard.mp hB).1
    have hprop (Q : Finset ℝ²) (hQ : Q ∈ F) :
        Q ⊆ X ∧ Q.card = 4 ∧ B ⊆ Q ∧ ∃ r : ℝ, ∀ x ∈ Q \ B, OnCircleOfRadius (insert x B) r := by
      obtain ⟨hq,he⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hq
      have h := hf Q hq
      rw [he] at h
      exact ⟨hs,hc,h.1,h.2.2⟩
    have hdis : (F : Set (Finset ℝ²)).PairwiseDisjoint (fun Q => Q \ B) := by
      intro Q hQ R hR hne
      obtain ⟨hs,hc,hbs,hr⟩ := hprop Q hQ
      obtain ⟨hs',hc',hbs',hr'⟩ := hprop R hR
      exact extra_disjoint hgp.2 hB2 hs hs' hbs hbs' hc hc' hne hr hr'
    have hsub : F.biUnion (fun Q => Q \ B) ⊆ X \ B := by
      intro x hx
      obtain ⟨Q,hQ,hxQ⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_sdiff.mpr ⟨(hprop Q hQ).1 (Finset.mem_sdiff.mp hxQ).1,(Finset.mem_sdiff.mp hxQ).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdis, Finset.card_sdiff_of_subset hBsub,hX,hB2] at hcard
    have hsum : (∑ Q ∈ F, (Q \ B).card) = 2 * F.card := by
      calc
        _ = ∑ _Q ∈ F, 2 := Finset.sum_congr rfl (fun Q hQ => by
          rw [Finset.card_sdiff_of_subset (hprop Q hQ).2.2.1,(hprop Q hQ).2.1,hB2])
        _ = _ := by simp [Nat.mul_comm]
    rw [hsum] at hcard
    change F.card ≤ 3
    omega
  have hsum : Qs.card ≤ Bs.card * 3 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      _ ≤ ∑ _B ∈ Bs, 3 := Finset.sum_le_sum hbound
      _ = _ := by simp
  omega

#print axioms erdos_827.variants.n_four_le
end Erdos827
