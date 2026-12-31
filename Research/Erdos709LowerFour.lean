/-
Copyright 2026 Sven Hardy Benson.
Released under the Apache License, Version 2.0.
-/
module

public import FormalConjectures.ErdosProblems.«709»
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Three-layer deficient windows approaching four times the largest modulus

The finite pattern is the 17-progression construction of Beltrán (credit
[submission 5vnp72](https://www.erdosproblemaday.com/submission/5vnp72)).
We use an independently
derived widening interval and the native real-infimum definition in
FormalConjectures. The parameter is unbounded; no finite example alone
would prove the limiting real lower bound. No claim of novelty or of
determining the asymptotic order in Erdős #709. No donor code copied.
-/

@[expose] public section
open Finset
namespace Erdos709.LowerFour

def U : Finset ℕ := {0, 1, 3, 4, 7, 8}
def Mid : Finset ℕ := {4, 7, 8, 11}

def beta : Fin 17 → ℕ := ![8,7,7,8,4,7,3,4,4,3,1,4,0,3,1,0,0]
def gamma : Fin 17 → ℕ := ![0,0,1,3,0,4,1,3,4,4,3,7,4,8,7,7,8]

theorem layer_control : ∀ i : Fin 17,
    beta i ∈ U ∧ gamma i ∈ U ∧ beta i + gamma i ∈ Mid ∧
      beta i + i.val = gamma i + 8 ∧
      3 * beta i ≤ gamma i + 24 ∧ beta i ≤ 3 * gamma i + 8 ∧
      beta i ≤ 8 ∧ gamma i ≤ 8 := by decide +kernel

/-- The product of primes at most sixteen. The fourth power covers all
nonzero possible differences in the seventeen progression steps. -/
theorem differences_dvd : ∀ i j : Fin 17, (j.val - i.val) ≠ 0 →
    j.val - i.val ∣ (30030 : ℕ)^4 := by decide +kernel

def A (q : ℕ) : ℕ := 30030 * (100 + q) + 1
def modulus (q : ℕ) (i : Fin 17) : ℕ := 30030 * (92 + q + i.val) + 1
def M (q : ℕ) : ℕ := modulus q 16

theorem modulus_injective (q : ℕ) : Function.Injective (modulus q) := by
  intro i j e
  apply Fin.ext
  unfold modulus at e
  omega

private theorem ordered_coprime (q : ℕ) (i j : Fin 17) (h : i.val < j.val) :
    Nat.Coprime (modulus q i) (modulus q j) := by
  have hd : j.val - i.val ≠ 0 := by omega
  have hD : Nat.Coprime (30030 : ℕ) (modulus q i) := by
    unfold modulus
    exact (Nat.coprime_mul_left_add_right 30030 1 (92 + q + i.val)).mpr (by simp)
  have hp : Nat.Coprime ((30030 : ℕ)^5) (modulus q i) :=
    (Nat.coprime_pow_left_iff (by decide) _ _).mpr hD
  have hdiv : 30030 * (j.val - i.val) ∣ (30030 : ℕ)^5 := by
    rw [show (30030 : ℕ)^5 = 30030 * 30030^4 by norm_num]
    exact Nat.mul_dvd_mul_left _ (differences_dvd i j hd)
  have hdiff : modulus q j - modulus q i = 30030 * (j.val - i.val) := by
    unfold modulus
    omega
  have hmono : modulus q i ≤ modulus q j := by unfold modulus; omega
  have hc := hp.of_dvd_left hdiv
  rw [← hdiff] at hc
  exact ((Nat.coprime_sub_self_left hmono).mp hc).symm

theorem pairwise_coprime (q : ℕ) :
    Set.Pairwise (↑(univ : Finset (Fin 17)) : Set (Fin 17))
      (fun i j => Nat.Coprime (modulus q i) (modulus q j)) := by
  intro i _ j _ hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered_coprime q i j h
  · exact (ordered_coprime q j i h).symm

/-- A positive CRT solution can be shifted without changing divisibility. -/
theorem crt_start (q : ℕ) :
    ∃ x : ℕ, A q ≤ x ∧ ∀ i : Fin 17, modulus q i ∣ x + 2 * beta i * 30030 := by
  classical
  let r : Fin 17 → ℕ := fun i => modulus q i - 2 * beta i * 30030
  let P : ℕ := ∏ i : Fin 17, modulus q i
  have hn : ∀ i ∈ (univ : Finset (Fin 17)), modulus q i ≠ 0 := by
    intro i _
    unfold modulus
    omega
  let t := Nat.chineseRemainderOfFinset r (modulus q) univ hn (pairwise_coprime q)
  have hP : 0 < P := by
    exact Finset.prod_pos fun i hi => Nat.pos_of_ne_zero (hn i hi)
  let x := t.val + (A q + 1) * P
  refine ⟨x, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left (A q + 1) (show 1 ≤ P by omega)
    simp only [Nat.mul_one] at h
    unfold x
    omega
  · intro i
    have hb := (layer_control i).2.2.2.2.2.2.1
    have hb' : 2 * beta i * 30030 ≤ modulus q i := by unfold modulus; omega
    have h := (t.property i (mem_univ i)).add_right (2 * beta i * 30030)
    change t.val + 2 * beta i * 30030 ≡
      modulus q i - 2 * beta i * 30030 + 2 * beta i * 30030 [MOD modulus q i] at h
    rw [Nat.sub_add_cancel hb'] at h
    have hd : modulus q i ∣ t.val + 2 * beta i * 30030 :=
      Nat.modEq_zero_iff_dvd.mp (h.trans Nat.modulus_modEq_zero)
    have hp : modulus q i ∣ P := by
      exact Finset.dvd_prod_of_mem (modulus q) (mem_univ i)
    have hx := dvd_add hd (dvd_mul_of_dvd_right hp (A q + 1))
    unfold x
    convert hx using 1 <;> omega

def S (q : ℕ) : Finset ℕ := (univ : Finset (Fin 17)).image (modulus q)

theorem S_card (q : ℕ) : (S q).card = 17 := by
  rw [S, card_image_of_injective _ (modulus_injective q)]
  simp

theorem S_contains_max (q : ℕ) : M q ∈ S q := by
  exact mem_image.mpr ⟨16, mem_univ _, rfl⟩

theorem S_inside (q : ℕ) : S q ⊆ Icc 2 (M q) := by
  intro d hd
  obtain ⟨i, _, rfl⟩ := mem_image.mp hd
  rw [mem_Icc]
  have hi := i.isLt
  unfold M modulus
  omega

def start (q x : ℕ) : ℕ := x - A q + 24 * 30030
def length (q : ℕ) : ℕ := 4 * A q - 32 * 30030 - 1

def layers (q x : ℕ) : Finset ℕ :=
  ((U.image fun u => x + 2 * u * 30030) ∪
    (Mid.image fun v => x + A q + v * 30030)) ∪
      (U.image fun u => x + 2 * A q + 2 * u * 30030)

theorem layers_card (q x : ℕ) : (layers q x).card ≤ 16 := by
  have hU : U.card = 6 := by decide +kernel
  have hMid : Mid.card = 4 := by decide +kernel
  have h₁ := card_image_le (f := fun u => x + 2*u*30030) (s := U)
  have h₂ := card_image_le (f := fun v => x + A q + v*30030) (s := Mid)
  have h₃ := card_image_le (f := fun u => x + 2*A q + 2*u*30030) (s := U)
  unfold layers
  have h₄ := card_union_le (U.image fun u => x + 2*u*30030)
    (Mid.image fun v => x + A q + v*30030)
  have h₅ := card_union_le
    ((U.image fun u => x + 2*u*30030) ∪ (Mid.image fun v => x + A q + v*30030))
    (U.image fun u => x + 2*A q + 2*u*30030)
  omega

/-- A divisible point in the widened window must be one of the three
known multiples of its modulus. -/
theorem layer_exhaustion (q x y : ℕ) (i : Fin 17) (hx : A q ≤ x)
    (hfirst : modulus q i ∣ x + 2 * beta i * 30030)
    (hy : y ∈ window (start q x) (length q)) (hdy : modulus q i ∣ y) :
    y ∈ layers q x := by
  obtain ⟨hb, hg, hm, hdiff, hprev, hnext, hb8, hg8⟩ := layer_control i
  have hi := i.isLt
  have hwin : start q x < y ∧ y ≤ start q x + length q := by
    simpa [window, Nat.succ_le_iff] using hy
  let p := x + 2 * beta i * 30030
  let d := modulus q i
  have hd : 0 < d := by unfold d modulus; omega
  have hpl : p < y + d := by
    dsimp [p, d, start, length, A, modulus] at *
    omega
  have hpu : y < p + 3*d := by
    dsimp [p, d, start, length, A, modulus] at *
    omega
  have hp : p ≤ y := by
    by_contra! b
    have hsub : d ∣ p-y := Nat.dvd_sub hfirst hdy
    have hle := Nat.le_of_dvd (show 0 < p-y by omega) hsub
    omega
  obtain ⟨k, hk⟩ := Nat.dvd_sub hdy hfirst
  change y - p = d*k at hk
  have he : y = p+d*k := by omega
  have hlt : k < 3 := by
    by_contra! h
    have hm' := Nat.mul_le_mul_left d h
    rw [Nat.mul_comm d 3] at hm'
    omega
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · have e : y = x + 2 * beta i * 30030 := by simpa [p] using he
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨beta i,hb,e.symm⟩))
  · have e : y = x + A q + (beta i+gamma i)*30030 := by
      dsimp [p,d,A,modulus] at he ⊢
      omega
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hm,e.symm⟩))
  · have e : y = x + 2*A q + 2*gamma i*30030 := by
      dsimp [p,d,A,modulus] at he ⊢
      omega
    exact mem_union_right _ (mem_image.mpr ⟨gamma i,hg,e.symm⟩)

/-- The deficient subset remains deficient when unused divisor labels are
added to reach any prescribed finite cardinality. -/
theorem bad_windows (n q : ℕ) (hn : 17 ≤ n) (hq : n+1 ≤ M q) :
    ∃ B : Finset ℕ, B.card = n ∧ (∀ d ∈ B, 2 ≤ d) ∧
      B.sup id = M q ∧ ∃ s, ¬ HasDistinctMultiples B s (length q) := by
  classical
  obtain ⟨x, hx, hcrt⟩ := crt_start q
  have hs : (S q).card ≤ n := by rw [S_card]; exact hn
  have hc : n ≤ (Icc 2 (M q)).card := by rw [Nat.card_Icc]; omega
  obtain ⟨B, hSB, hBI, hBcard⟩ := exists_subsuperset_card_eq (S_inside q) hs hc
  have hmax : B.sup id = M q := by
    apply le_antisymm
    · apply Finset.sup_le
      intro d hd
      exact (mem_Icc.mp (hBI hd)).2
    · exact Finset.le_sup (f := id) (hSB (S_contains_max q))
  refine ⟨B, hBcard, fun d hd => (mem_Icc.mp (hBI hd)).1, hmax, start q x, ?_⟩
  rintro ⟨choice, hinj, hchoice⟩
  have hi : Set.InjOn choice (S q : Set ℕ) := by
    intro u hu v hv h
    exact hinj (hSB hu) (hSB hv) h
  have hsub : (S q).image choice ⊆ layers q x := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    have hm : modulus q i ∈ S q := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    obtain ⟨hw, hdvd⟩ := hchoice _ (hSB hm)
    exact layer_exhaustion q x _ i hx (hcrt i) hw hdvd
  have h := card_le_card hsub
  rw [card_image_of_injOn hi, S_card] at h
  have hc' := layers_card q x
  omega

/-- The admissible set is nonempty, via Hall: each nonempty subfamily has
one divisor with n distinct multiples in any block of length at least nM. -/
theorem admissible_card (n : ℕ) : IsAdmissible n (n : ℝ) := by
  classical
  intro B hB htwo s L hL
  let m := B.sup id
  have hLm : n*m ≤ L := by
    change (n : ℝ)*(m : ℝ) ≤ (L : ℝ) at hL
    exact_mod_cast hL
  let w : {d // d ∈ B} → Finset ℕ := fun d =>
    (window s L).filter (fun y => d.val ∣ y)
  have every (d : {d // d ∈ B}) : n ≤ (w d).card := by
    have hd : 0 < d.val := by have := htwo d.val d.property; omega
    have hdm : d.val ≤ m := Finset.le_sup d.property
    obtain ⟨p, hp, hdp⟩ := exists_multiple_in_window d.val m s hd hdm
    have hpi : s < p ∧ p ≤ s+m := by simpa [window, Nat.succ_le_iff] using hp
    let g : ℕ → ℕ := fun j => p+j*d.val
    have gi : Function.Injective g := by
      intro i j e
      have h : i*d.val = j*d.val := by unfold g at e; omega
      exact Nat.mul_right_cancel hd h
    have hsub : (range n).image g ⊆ w d := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have hlt := mem_range.mp hj
      have hle : j*d.val ≤ j*m := Nat.mul_le_mul_left j hdm
      have hle' : (j+1)*m ≤ n*m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle'
      have hw : g j ∈ window s L := by
        simp only [window, mem_Icc]
        unfold g
        omega
      exact mem_filter.mpr ⟨hw, dvd_add hdp (Dvd.intro j (mul_comm _ _))⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ gi, card_range] at hc
    exact hc
  obtain ⟨f, fi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective w).mp (by
    intro R
    by_cases hn : R.Nonempty
    · obtain ⟨d, hd⟩ := hn
      have hR : R.card ≤ n := by
        have hh := R.card_le_univ
        simpa [hB] using hh
      exact hR.trans ((every d).trans (card_le_card
        (fun y hy => mem_biUnion.mpr ⟨d,hd,hy⟩)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp)
  refine ⟨fun a => if ha : a ∈ B then f ⟨a,ha⟩ else 0, ?_, ?_⟩
  · intro a ha b hb h
    simp only [Finset.mem_coe] at ha hb
    simp only [ha,hb,↓reduceDIte] at h
    exact congrArg Subtype.val (fi h)
  · intro a ha
    simpa [w, ha] using hf ⟨a,ha⟩

/-- For the real infimum, the available interval length approaches 4M. -/
theorem f_ge_four (n : ℕ) (hn : 17 ≤ n) : 4 ≤ f n := by
  unfold f
  apply le_csInf ⟨(n : ℝ), admissible_card n⟩
  intro c hc
  change IsAdmissible n c at hc
  by_contra! h
  obtain ⟨q, hq⟩ := exists_nat_gt ((64*30030+1 : ℝ)/(4-c) + n+1)
  have hpos : 0 < 4-c := by linarith
  have hMq : n+1 ≤ M q := by
    -- The strict choice of q is larger than n+1.
    have hb : 0 ≤ (64*30030+1 : ℝ)/(4-c) := by positivity
    have hqn : (n : ℝ)+1 ≤ (q : ℝ) := by linarith
    have hq' : n+1 ≤ q := by exact_mod_cast hqn
    unfold M modulus
    omega
  have hqreal : (64*30030+1 : ℝ)/(4-c) < (q : ℝ) := by
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hqmul : (64*30030+1 : ℝ) < (q : ℝ)*(4-c) :=
    (div_lt_iff₀ hpos).mp hqreal
  have hqM : (q : ℝ) ≤ M q := by
    exact_mod_cast (show q ≤ M q by unfold M modulus; omega)
  have hmul := mul_le_mul_of_nonneg_right hqM hpos.le
  have heNat : length q + (64*30030+1) = 4*M q := by
    unfold length M A modulus
    omega
  have he : (length q : ℝ) + (64*30030+1) = 4*(M q : ℝ) := by exact_mod_cast heNat
  have hlen : c*(M q : ℝ) ≤ length q := by nlinarith [hqmul,hmul,he]
  obtain ⟨B,hB,ht,hmax,s,hbad⟩ := bad_windows n q hn hMq
  apply hbad
  exact hc B hB ht s (length q) (by rw [hmax]; exact hlen)

end Erdos709.LowerFour
