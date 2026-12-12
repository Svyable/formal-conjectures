import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Erdos123Snug

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, (a : ℝ) < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (h : IsSnug ε A) :
    IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hne, hsnug⟩ := h
  have hm : 0 < A.min' hne := by
    by_contra hn
    have hz : A.min' hne = 0 := by omega
    have hh := hsnug _ (Finset.min'_mem A hne)
    rw [hz] at hh
    norm_num at hh
  intro a ha b hb hab hdvd
  have ha' : A.min' hne ≤ a := Finset.min'_le A a ha
  have hb' := hsnug b hb
  obtain ⟨k, hk⟩ := hdvd
  have hbpos : 0 < b := by
    have := Finset.min'_le A b hb
    omega
  have hk2 : 2 ≤ k := by
    by_contra hh
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · simp at hk
      omega
    · simp at hk
      exact hab hk.symm
  have hlow : 2 * A.min' hne ≤ b := by
    rw [hk]
    calc
      2 * A.min' hne ≤ 2 * a := Nat.mul_le_mul_left 2 ha'
      _ = a * 2 := Nat.mul_comm _ _
      _ ≤ a * k := Nat.mul_le_mul_left a hk2
  have hlowR : (2 : ℝ) * A.min' hne ≤ b := by exact_mod_cast hlow
  have hmR : (0 : ℝ) ≤ A.min' hne := by positivity
  have hbound : (1 + ε) * (A.min' hne : ℝ) ≤ 2 * A.min' hne :=
    mul_le_mul_of_nonneg_right (by linarith) hmR
  linarith

#print axioms snug_antichain

end Erdos123Snug

namespace Erdos650Three

def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

noncomputable def Neighbors (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈x + 3 * (N : ℝ)⌉₊ + 1)).filter
    (fun b => (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b)

theorem mem_neighbors {N : ℕ} {x : ℝ} {a b : ℕ} :
    b ∈ Neighbors N x a ↔
      (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b := by
  classical
  unfold Neighbors
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hc : (b : ℝ) ≤ (⌈x + 3 * (N : ℝ)⌉₊ : ℝ) :=
      le_trans (le_of_lt h.1.2) (Nat.le_ceil _)
    exact Nat.lt_succ_of_le (by exact_mod_cast hc)

theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  classical
  obtain ⟨a, b, ha, hb, hm, hi, hd⟩ :=
    h m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
  let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i, hm i⟩
  have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
  have hc := Fintype.card_le_of_injective a' ha'
  simpa using hc

theorem f3_le (m : ℕ) : f3 m ≤ m := by
  unfold f3
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N A hA hm x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  · intro r hr
    exact good_le hr

/-- Historical Hall-pair reduction: the supplied estimate alone settles
every proper subset of a nine-element instance. The unconditional
two-cut theorem below supersedes this reduction. -/
theorem proper_hall_pair (s g : ℕ) (hs : s ≤ 8)
    (h : 6*s ≤ g*(g-1)+4) : s ≤ g := by
  by_contra hn
  have hg : g ≤ 7 := by omega
  interval_cases g <;> omega

theorem hall_pair_nine (s g : ℕ) (hs : s ≤ 9)
    (h : 6*s ≤ g*(g-1)+4) : s ≤ g+1 := by
  by_contra hn
  have hg : g ≤ 7 := by omega
  interval_cases g <;> omega

/-- Exact conditional Hall reduction; the premise is not a proved
arithmetic bound. It isolates the full-neighborhood issue. -/
theorem nine_of_hall_pair_and_full
    (hpair : ∀ (N : ℕ) (A : Finset ℕ) (x : ℝ),
      A ⊆ Finset.Icc 1 N → A.card = 9 → 1 ≤ x →
      ∀ S : Finset A,
      6*S.card ≤ (S.biUnion fun a => Neighbors N x a.val).card *
        ((S.biUnion fun a => Neighbors N x a.val).card-1)+4)
    (hfull : ∀ (N : ℕ) (A : Finset ℕ) (x : ℝ),
      A ⊆ Finset.Icc 1 N → A.card = 9 → 1 ≤ x →
      9 ≤ (Finset.univ.biUnion fun (a : A) => Neighbors N x a.val).card) :
    f3 9 = 9 := by
  classical
  have hg : Good 9 9 := by
    intro N A hA hcard x hx
    let t : A → Finset ℕ := fun a => Neighbors N x a.val
    have hh : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
      intro S
      have hs : S.card ≤ 9 := by
        calc
          S.card ≤ (Finset.univ : Finset A).card :=
            Finset.card_le_card (Finset.subset_univ S)
          _ = 9 := by simpa using hcard
      by_cases h8 : S.card ≤ 8
      · exact proper_hall_pair _ _ h8 (hpair N A x hA hcard hx S)
      · have heq : S = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
          simp
          omega
        rw [heq]
        simpa [t, hcard] using hfull N A x hA hcard hx
    obtain ⟨f, hf, hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
    let e : Fin 9 ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card A = 9)).symm
    refine ⟨fun i => (e i).val, fun i => f (e i), ?_, hf.comp e.injective,
      fun i => (e i).property, ?_, ?_⟩
    · intro i j he
      exact e.injective (Subtype.ext he)
    · intro i
      exact (mem_neighbors.mp (hm (e i))).1
    · intro i
      exact (mem_neighbors.mp (hm (e i))).2
  apply le_antisymm (f3_le 9)
  unfold f3
  exact le_csSup ⟨9, fun r hr => good_le hr⟩ hg

#print axioms f3_le
#print axioms proper_hall_pair
#print axioms hall_pair_nine
#print axioms nine_of_hall_pair_and_full

/-- Eight matches follow from the Hall pair estimate alone. -/
theorem eight_of_pair
    (hpair : ∀ (N : ℕ) (A : Finset ℕ) (x : ℝ),
      A ⊆ Finset.Icc 1 N → A.card = 9 → 1 ≤ x →
      ∀ S : Finset A,
      6*S.card ≤ (S.biUnion fun a => Neighbors N x a.val).card *
        ((S.biUnion fun a => Neighbors N x a.val).card-1)+4) :
    8 ≤ f3 9 := by
  classical
  have hg : Good 9 8 := by
    intro N A hA hcard x hx
    let e : Fin 9 ≃ A := (Fintype.equivFinOfCardEq
      (by simpa using hcard : Fintype.card A = 9)).symm
    let t : Fin 8 → Finset ℕ := fun i => Neighbors N x (e (Fin.castLE (by decide : 8 ≤ 9) i)).val
    let j : Fin 8 ↪ A := ⟨fun i => e (Fin.castLE (by decide : 8 ≤ 9) i),
      e.injective.comp (fun a b h => Fin.ext (congrArg (fun z : Fin 9 => z.val) h))⟩
    have hh : ∀ S : Finset (Fin 8), S.card ≤ (S.biUnion t).card := by
      intro S
      have hs : S.card ≤ 8 := by
        simpa using Finset.card_le_card (Finset.subset_univ S)
      have he : (S.map j).biUnion (fun a => Neighbors N x a.val) = S.biUnion t := by
        ext b
        simp [Finset.mem_biUnion, t, j]
      have hp := hpair N A x hA hcard hx (S.map j)
      rw [Finset.card_map, he] at hp
      exact proper_hall_pair _ _ hs hp
    obtain ⟨f,hf,hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
    refine ⟨fun i => (j i).val,f,?_,hf,fun i => (j i).property,?_,?_⟩
    · intro i k he
      exact j.injective (Subtype.ext he)
    · intro i
      exact (mem_neighbors.mp (hm i)).1
    · intro i
      exact (mem_neighbors.mp (hm i)).2
  unfold f3
  exact le_csSup ⟨9, fun r hr => good_le hr⟩ hg

#print axioms eight_of_pair

end Erdos650Three

namespace Erdos1005Exact

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

def Opposite (n : ℕ) (x y : ℚ) : Prop :=
  IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num-y.num)*((x.den : ℤ)-y.den) < 0

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, Opposite n x y ∧ betweenCount n x y = k}

def U (n : ℕ) : ℕ :=
  n/4 + (if n%4=0 then 1 else if n%4=3 then 4 else 2)

def exceptional : Finset ℕ := {7,9,11,15,19,23,25,27,31,35,39,49,51,63,91}

def expected (n : ℕ) : ℕ :=
  U n - (if n=15 ∨ n=27 then 2 else if n ∈ exceptional then 1 else 0)

/-- Exact target reduction, with both directions and the attainment
requirement explicit; no analytic lemma is postulated as an axiom. -/
theorem exact_of_bounds
    (lower : ∀ n ≥ 4, ∀ x y, Opposite n x y → expected n ≤ betweenCount n x y)
    (upper : ∀ n ≥ 4, ∃ x y, Opposite n x y ∧ betweenCount n x y ≤ expected n) :
    ∀ n ≥ 4, f n = expected n := by
  intro n hn
  obtain ⟨x,y,hxy,hup⟩ := upper n hn
  have hm : betweenCount n x y ∈ {k | ∃ x y : ℚ,
      Opposite n x y ∧ betweenCount n x y = k} := ⟨x,y,hxy,rfl⟩
  unfold f
  apply le_antisymm
  · exact le_trans (Nat.sInf_le hm) hup
  · apply le_csInf ⟨_, hm⟩
    intro k hk
    obtain ⟨a,b,hab,rfl⟩ := hk
    exact lower n hn a b hab

#print axioms exact_of_bounds

instance fareyDecidable (n : ℕ) (q : ℚ) : Decidable (IsFarey n q) := by
  unfold IsFarey
  infer_instance

instance oppositeDecidable (n : ℕ) (x y : ℚ) : Decidable (Opposite n x y) := by
  unfold Opposite
  infer_instance

def fareyFinset (n : ℕ) : Finset ℚ :=
  (((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).image
    (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))).filter (IsFarey n)

theorem mem_fareyFinset (n : ℕ) (q : ℚ) :
    q ∈ fareyFinset n ↔ IsFarey n q := by
  unfold fareyFinset
  rw [Finset.mem_filter]
  refine ⟨And.right, ?_⟩
  intro h
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h.1
  have hq : q.num ≤ (q.den : ℤ) := by
    have hh := (Rat.le_iff q 1).mp h.2.1
    simpa using hh
  have ha : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hn
  have ha' : q.num.toNat ≤ n := by
    have hd := h.2.2
    omega
  refine ⟨Finset.mem_image.mpr ⟨(q.num.toNat,q.den),?_,?_⟩,h⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by have := h.2.2; omega)⟩
  · change (q.num.toNat : ℚ) / (q.den : ℚ) = q
    rw [← Rat.intCast_natCast,ha,Rat.num_div_den]

def finiteBetween (n : ℕ) (x y : ℚ) : ℕ :=
  ((fareyFinset n).filter (fun q => x<q ∧ q<y)).card

theorem between_eq_finite (n : ℕ) (x y : ℚ) :
    betweenCount n x y = finiteBetween n x y := by
  unfold betweenCount finiteBetween
  have he : {q : ℚ | IsFarey n q ∧ x < q ∧ q < y} =
      ↑((fareyFinset n).filter (fun q => x<q ∧ q<y)) := by
    ext q
    simp [mem_fareyFinset]
  rw [he,Set.ncard_coe_finset]

def finiteCosts (n : ℕ) : Finset ℕ :=
  (((fareyFinset n) ×ˢ (fareyFinset n)).filter
    (fun p => Opposite n p.1 p.2)).image (fun p => finiteBetween n p.1 p.2)

theorem mem_finiteCosts (n k : ℕ) :
    k ∈ finiteCosts n ↔ ∃ x y : ℚ, Opposite n x y ∧ betweenCount n x y = k := by
  unfold finiteCosts
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    exact ⟨p.1,p.2,(Finset.mem_filter.mp hp).2,(between_eq_finite n _ _).trans he⟩
  · rintro ⟨x,y,hxy,he⟩
    refine Finset.mem_image.mpr ⟨(x,y),?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_fareyFinset n x).mpr hxy.1,(mem_fareyFinset n y).mpr hxy.2.1⟩,hxy⟩
    · exact (between_eq_finite n x y).symm.trans he

theorem f_eq_min (n : ℕ) (h : (finiteCosts n).Nonempty) :
    f n = (finiteCosts n).min' h := by
  unfold f
  apply le_antisymm
  · apply Nat.sInf_le
    exact (mem_finiteCosts n _).mp (Finset.min'_mem _ h)
  · apply le_csInf
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,(mem_finiteCosts n k).mp hk⟩
    · intro k hk
      exact Finset.min'_le _ _ ((mem_finiteCosts n k).mpr hk)

#print axioms mem_fareyFinset
#print axioms between_eq_finite
#print axioms mem_finiteCosts
#print axioms f_eq_min

/- BLOCKED: Wang–Xie–Zhao (arXiv:2608.15681, Theorem 1.3).
Exact missing premises are lower and upper in exact_of_bounds.
In particular the uniform lower bound for n ≥ 5504798 and the
certified finite verification for 4 ≤ n ≤ 5504797 are not supplied.
No claim of exact all-n equality follows from the conditional theorem. -/

end Erdos1005Exact

/-!
Three-block, two-cut strengthening of the Hall argument.
Compare van Doorn, Li and Tang, arXiv:2603.28636, section 4
(two-block split for interval length 2N). The proof here uses two cuts
for length 3N, proves the boundary loss directly, and does not import
their theorem or the supplied Hall-pair estimate. No priority claim.
The middle block is
the common side of both products. The two crossing pairs for each
modulus are distinct and collectively occupy middle × outer.

For a modulus equal to N the final open endpoint can exclude one
crossing pair; we discard that second pair only. No other losses.
-/
namespace Erdos650Three

noncomputable def lastMultiple (y : ℝ) (a : ℕ) : ℕ :=
  ⌊y / (a : ℝ)⌋₊ * a

theorem lastMultiple_bounds {y : ℝ} {a : ℕ} (hy : 0 ≤ y) (ha : 0 < a) :
    (lastMultiple y a : ℝ) ≤ y ∧
    y < (lastMultiple y a : ℝ) + a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hf := Nat.floor_le (div_nonneg hy (le_of_lt haR))
  have hg := Nat.lt_floor_add_one (y / (a : ℝ))
  have h1 := (le_div_iff₀ haR).mp hf
  have h2 := (div_lt_iff₀ haR).mp hg
  unfold lastMultiple
  push_cast
  constructor
  · exact h1
  · linarith only [h2, show (↑⌊y / (a : ℝ)⌋₊ + 1) * (a : ℝ) =
        (↑⌊y / (a : ℝ)⌋₊ : ℝ) * a + a by ring]

theorem lastMultiple_dvd (y : ℝ) (a : ℕ) : a ∣ lastMultiple y a :=
  dvd_mul_left a _

theorem nextMultiple_dvd (y : ℝ) (a : ℕ) : a ∣ lastMultiple y a + a :=
  dvd_add (lastMultiple_dvd y a) (dvd_refl a)

theorem cut_capacity_hall (s l r : ℕ) (hs : s ≤ 9)
    (h : 2*s ≤ l*r+1) : s ≤ l+r := by
  by_contra hn
  have hl : l ≤ 8 := by omega
  interval_cases l <;> omega

theorem two_cut_bound {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset A) :
    ∃ m o : ℕ, m+o = (S.biUnion fun a => Neighbors N x a.val).card ∧
      2*S.card ≤ m*o+1 := by
  classical
  let G := S.biUnion fun a => Neighbors N x a.val
  let middle (b : ℕ) : Prop := x + N < (b : ℝ) ∧ (b : ℝ) ≤ x + 2 * N
  let M := G.filter middle
  let O := G.filter fun b => ¬ middle b
  let S' := S.filter fun a => a.val < N
  let T := S.filter fun a => ¬ a.val < N
  let l (a : A) := lastMultiple (x + N) a.val
  let r (a : A) := lastMultiple (x + 2*N) a.val
  let F (a : A) : ℕ × ℕ := (l a + a.val, l a)
  let H (a : A) : ℕ × ℕ := (r a, r a + a.val)
  have haBound (a : A) : 0 < a.val ∧ a.val ≤ N := by
    have ha := Finset.mem_Icc.mp (hA a.property)
    omega
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hL (a : A) : (l a : ℝ) ≤ x+N ∧
      x+N < (l a : ℝ)+a.val := lastMultiple_bounds (by linarith) (haBound a).1
  have hR (a : A) : (r a : ℝ) ≤ x+2*N ∧
      x+2*N < (r a : ℝ)+a.val := lastMultiple_bounds (by linarith) (haBound a).1
  have hFinj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change l a+a.val = l b+b.val at h1
    change l a = l b at h2
    omega
  have hHinj : Function.Injective H := by
    intro a b h
    apply Subtype.ext
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change r a = r b at h1
    change r a+a.val = r b+b.val at h2
    omega
  have hFmem (a : A) (ha : a ∈ S) : F a ∈ M ×ˢ O := by
    have haR : (a.val : ℝ) ≤ N := by exact_mod_cast (haBound a).2
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by
      have := haBound a
      omega)
    obtain ⟨hl1,hl2⟩ := hL a
    have hleft : x < (l a : ℝ) := by linarith
    have hright : (l a : ℝ)+a.val ≤ x+2*N := by linarith
    have hlmem : l a ∈ G := Finset.mem_biUnion.mpr ⟨a,ha,
      mem_neighbors.mpr ⟨⟨hleft,by linarith⟩,lastMultiple_dvd _ _⟩⟩
    have hrmem : l a+a.val ∈ G := Finset.mem_biUnion.mpr ⟨a,ha,
      mem_neighbors.mpr ⟨⟨by push_cast; linarith,by push_cast; linarith⟩,
        nextMultiple_dvd _ _⟩⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hrmem,?_⟩,Finset.mem_filter.mpr ⟨hlmem,?_⟩⟩
    · change x + N < ((l a+a.val : ℕ) : ℝ) ∧ ((l a+a.val : ℕ) : ℝ) ≤ x+2*N
      push_cast
      exact ⟨hl2,hright⟩
    · unfold middle
      exact fun hh => (not_lt_of_ge hl1) hh.1
  have hHmem (a : A) (ha : a ∈ S') : H a ∈ M ×ˢ O := by
    obtain ⟨has,haN⟩ := Finset.mem_filter.mp ha
    have haR : (a.val : ℝ) < N := by exact_mod_cast haN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by
      have := haBound a
      omega)
    obtain ⟨hr1,hr2⟩ := hR a
    have hmid : x+N < (r a : ℝ) := by linarith
    have hright : (r a : ℝ)+a.val < x+3*N := by linarith
    have hlmem : r a ∈ G := Finset.mem_biUnion.mpr ⟨a,has,
      mem_neighbors.mpr ⟨⟨by linarith,by linarith⟩,lastMultiple_dvd _ _⟩⟩
    have hrmem : r a+a.val ∈ G := Finset.mem_biUnion.mpr ⟨a,has,
      mem_neighbors.mpr ⟨⟨by push_cast; linarith,by push_cast; linarith⟩,
        nextMultiple_dvd _ _⟩⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hlmem,⟨hmid,hr1⟩⟩,
      Finset.mem_filter.mpr ⟨hrmem,?_⟩⟩
    change ¬ (x+N < ((r a+a.val : ℕ) : ℝ) ∧ ((r a+a.val : ℕ) : ℝ) ≤ x+2*N)
    push_cast
    exact fun hh => (not_le_of_gt hr2) hh.2
  have hdisj : Disjoint (S.image F) (S'.image H) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hb
    obtain ⟨a',ha',he'⟩ := Finset.mem_image.mp hb'
    have hEq := congrArg Prod.snd (he.trans he'.symm)
    change l a = r a'+a'.val at hEq
    have hc : (l a : ℝ) = (r a' : ℝ)+a'.val := by exact_mod_cast hEq
    have hh := (hL a).1
    have hh' := (hR a').2
    linarith
  have hu : (S.image F ∪ S'.image H) ⊆ M ×ˢ O := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hFmem a ha
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hHmem a ha
  have hcap := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective _ hFinj,
    Finset.card_image_of_injective _ hHinj,Finset.card_product] at hcap
  have hT : T.card ≤ 1 := by
    have hm : T.card ≤ ({N} : Finset ℕ).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro a ha
        have hh := (Finset.mem_filter.mp (show a ∈ T from ha)).2
        have he := (haBound a).2
        change a.val ∈ ({N} : Finset ℕ)
        simp only [Finset.mem_singleton]
        omega
      · intro a _ b _ h
        exact Subtype.ext h
    simpa using hm
  have hpart : S'.card + T.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  refine ⟨M.card,O.card,Finset.card_filter_add_card_filter_not middle,?_⟩
  omega

theorem hall_three_small {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset A) (hs : S.card ≤ 9) :
    S.card ≤ (S.biUnion fun a => Neighbors N x a.val).card := by
  obtain ⟨m,o,he,h⟩ := two_cut_bound hA hx S
  rw [← he]
  exact cut_capacity_hall _ _ _ hs h

theorem f3_eq_self_of_le_nine (m : ℕ) (hm : m ≤ 9) : f3 m = m := by
  classical
  have hg : Good m m := by
    intro N A hA hcard x hx
    let t : A → Finset ℕ := fun a => Neighbors N x a.val
    have hh : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
      intro S
      have hS : S.card ≤ m := by
        calc
          S.card ≤ (Finset.univ : Finset A).card :=
            Finset.card_le_card (Finset.subset_univ S)
          _ = m := by simpa using hcard
      exact hall_three_small hA hx S (le_trans hS hm)
    obtain ⟨f,hf,hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
    let e : Fin m ≃ A :=
      (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card A = m)).symm
    refine ⟨fun i => (e i).val,fun i => f (e i),?_,hf.comp e.injective,
      fun i => (e i).property,?_,?_⟩
    · intro i j he
      exact e.injective (Subtype.ext he)
    · intro i
      exact (mem_neighbors.mp (hmem (e i))).1
    · intro i
      exact (mem_neighbors.mp (hmem (e i))).2
  apply le_antisymm (f3_le m)
  unfold f3
  exact le_csSup ⟨m,fun _ hr => good_le hr⟩ hg

theorem f3_nine : f3 9 = 9 :=
  f3_eq_self_of_le_nine 9 (by decide)

#print axioms lastMultiple_bounds
#print axioms cut_capacity_hall
#print axioms two_cut_bound
#print axioms hall_three_small
#print axioms f3_eq_self_of_le_nine
#print axioms f3_nine

end Erdos650Three
