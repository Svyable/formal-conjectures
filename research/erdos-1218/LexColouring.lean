import FormalConjectures.ErdosProblems.«1218»

/-!
# The lexicographic colouring, kernel-checked

Research file for Erdős Problem 1218. Run from the repository root:

  lake env lean research/erdos-1218/LexColouring.lean

Main results, all without `sorry`:

* `no_long_chain`: in `α → Bool` with the lexicographic order, no subset of size at least
  `ν` of a well-ordered index type is mapped strictly increasingly, when `ν` is regular and
  `#α < ν`.
* `not_rel`: if `ℵ₀ ≤ μ`, `λ ≤ 2 ^ μ` and `μ < κ₀`, then
  `λ ↛ (κ₀, 4, 4, …)³`. This is the classical colouring `2 ^ μ ↛ (μ⁺, 4)³`.
* `same_first_target`: `ℵ_{β+1} ↛ (ℵ_{β+1}, 4, 4, …)³` for `β = ω_{ω+1}`, in ZFC.
* `of_not_strongLimit`: `κ⁺ ↛ (κ, 4, 4, …)³` when `μ < κ`, `cf κ ≤ μ` and `κ ≤ 2 ^ μ`.
* `erdos_1218_of_not_strongLimit`: the corrected Problem 1218 relation at `β = ω_{ω+1}` holds
  in ZFC unless `ℵ_β` is a strong limit.
-/

open Cardinal Ordinal Combinatorics Set

namespace Erdos1218Research.Lex


universe u

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- `x` is lexicographically below `y`, with first difference strictly before `d`. -/
def LtBelow (d : WithTop α) (x y : α → Bool) : Prop :=
  ∃ e : α, (e : WithTop α) < d ∧ (∀ e' < e, x e' = y e') ∧ x e = false ∧ y e = true

omit [WellFoundedLT α] in
theorem ltBelow_irrefl (d : WithTop α) (x : α → Bool) : ¬ LtBelow d x x := by
  rintro ⟨e, -, -, h1, h2⟩
  simp [h1] at h2

omit [WellFoundedLT α] in
theorem ltBelow_asymm {d : WithTop α} {x y : α → Bool} (h : LtBelow d x y) :
    ¬ LtBelow d y x := by
  rintro ⟨e₂, -, hag₂, hy₂, hx₂⟩
  obtain ⟨e₁, -, hag₁, hx₁, hy₁⟩ := h
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · have := hag₂ e₁ hlt
    simp [hx₁, hy₁] at this
  · simp [hx₁] at hx₂
  · have := hag₁ e₂ hgt
    simp [hx₂, hy₂] at this

theorem ltBelow_total {x y : α → Bool} (hxy : x ≠ y) : LtBelow ⊤ x y ∨ LtBelow ⊤ y x := by
  have hne : {e | x e ≠ y e}.Nonempty := by
    by_contra h
    exact hxy (funext fun e ↦ by
      by_contra he
      exact h ⟨e, he⟩)
  obtain ⟨e, hmem, hmin⟩ := wellFounded_lt.has_min _ hne
  have hag : ∀ e' < e, x e' = y e' := fun e' he' ↦ by
    by_contra hd
    exact hmin e' hd he'
  cases hx : x e <;> cases hy : y e <;> simp_all
  · exact Or.inl ⟨e, WithTop.coe_lt_top e, hag, hx, hy⟩
  · exact Or.inr ⟨e, WithTop.coe_lt_top e, fun e' he' ↦ (hag e' he').symm, hy, hx⟩

/-- **Core lemma.** If `ν` is regular and `#α < ν`, then no subset of size at least `ν` of a
well-ordered index type is mapped strictly increasingly into `α → Bool` for `LtBelow d`. -/
theorem no_long_chain {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {ν : Cardinal.{u}} (hν : ν.IsRegular) (hα : #α < ν) (f : ι → α → Bool) :
    ∀ (d : WithTop α) (S : Set ι), ν ≤ #S →
      ¬ ∀ i ∈ S, ∀ j ∈ S, i < j → LtBelow d (f i) (f j) := by
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
  intro S hS hmono
  have hν0 : ℵ₀ ≤ ν := hν.aleph0_le
  -- the non-maximal elements of `S`
  set S' : Set ι := {i | i ∈ S ∧ ∃ j ∈ S, i < j} with hS'_def
  have hsub : (S \ S').Subsingleton := by
    rintro x ⟨hxS, hxS'⟩ y ⟨hyS, hyS'⟩
    rcases lt_trichotomy x y with h | h | h
    · exact absurd ⟨hxS, y, hyS, h⟩ hxS'
    · exact h
    · exact absurd ⟨hyS, x, hxS, h⟩ hyS'
  have hS' : ν ≤ #S' := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : #(S \ S' : Set ι) ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.2 hsub
    have : #S ≤ #S' + 1 := by
      calc #S ≤ #(S' ∪ (S \ S') : Set ι) := mk_le_mk_of_subset (fun x hx ↦ by
              by_cases h : x ∈ S'
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩)
        _ ≤ #S' + #(S \ S' : Set ι) := mk_union_le _ _
        _ ≤ #S' + 1 := by gcongr
    exact absurd (hS.trans this) (not_le.2 (add_lt_of_lt hν0 hlt (one_lt_aleph0.trans_le hν0)))
  -- the successor in `S` of a non-maximal element
  have hne : ∀ i : S', {j | j ∈ S ∧ (i : ι) < j}.Nonempty := fun i ↦ by
    obtain ⟨-, j, hj, hij⟩ := i.2
    exact ⟨j, hj, hij⟩
  have hmin : ∀ i : S', ∃ n ∈ {j | j ∈ S ∧ (i : ι) < j},
      ∀ j ∈ {j | j ∈ S ∧ (i : ι) < j}, ¬ j < n := fun i ↦ wellFounded_lt.has_min _ (hne i)
  let nxt : S' → ι := fun i ↦ Classical.choose (hmin i)
  have nxt_mem : ∀ i, nxt i ∈ S ∧ (i : ι) < nxt i := fun i ↦ (Classical.choose_spec (hmin i)).1
  have nxt_le : ∀ i : S', ∀ j ∈ S, (i : ι) < j → nxt i ≤ j := fun i j hj hij ↦
    not_lt.1 ((Classical.choose_spec (hmin i)).2 j ⟨hj, hij⟩)
  -- the first difference between `i` and its successor
  have hstep : ∀ i : S', LtBelow d (f i) (f (nxt i)) := fun i ↦
    hmono _ i.2.1 _ (nxt_mem i).1 (nxt_mem i).2
  let D : S' → α := fun i ↦ Classical.choose (hstep i)
  have hD : ∀ i : S', ((D i : α) : WithTop α) < d ∧ (∀ e' < D i, f i e' = f (nxt i) e') ∧
      f i (D i) = false ∧ f (nxt i) (D i) = true := fun i ↦ Classical.choose_spec (hstep i)
  -- pigeonhole on the first difference
  obtain ⟨e, he⟩ := infinite_pigeonhole_card D ν hS' hν0 (by rw [hν.cof_ord]; exact hα)
  set T : Set ι := Subtype.val '' (D ⁻¹' {e}) with hT_def
  have hT : ν ≤ #T := by
    rw [hT_def, mk_image_eq Subtype.val_injective]
    exact he
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Cardinal.mk_eq_zero] at hT
    exact absurd hT (not_le.2 (aleph0_pos.trans_le hν0))
  have hed : (e : WithTop α) < d := by
    obtain ⟨_, ⟨a, ha, rfl⟩⟩ := hTne
    have : D a = e := ha
    rw [← this]
    exact (hD a).1
  refine ih e hed T hT ?_
  -- the subsequence on the fibre is increasing below `e`
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hDa : D a = e := ha
  have hDb : D b = e := hb
  obtain ⟨-, hag, hfa, hfn⟩ := hD a
  obtain ⟨-, -, hfb, -⟩ := hD b
  rw [hDa] at hag hfa hfn
  rw [hDb] at hfb
  set n := nxt a
  have hnS := (nxt_mem a).1
  have hnj : n ≤ (b : ι) := nxt_le a b b.2.1 hab
  have hne' : n ≠ (b : ι) := by
    intro h
    rw [h] at hfn
    simp [hfn] at hfb
  obtain ⟨e₁, -, hag₁, hn₁, hb₁⟩ := hmono n hnS b b.2.1 (lt_of_le_of_ne hnj hne')
  have he₁ : e₁ < e := by
    rcases lt_trichotomy e₁ e with h | rfl | h
    · exact h
    · simp [hfn] at hn₁
    · have := hag₁ e h
      simp [hfn, hfb] at this
  refine ⟨e₁, WithTop.coe_lt_coe.2 he₁, fun e' he' ↦ ?_, ?_, hb₁⟩
  · rw [hag e' (he'.trans he₁)]
    exact hag₁ e' he'
  · rw [hag e₁ he₁]
    exact hn₁


omit [WellFoundedLT α] in
theorem ltBelow_not {d : WithTop α} {x y : α → Bool} (h : LtBelow d x y) :
    LtBelow d (fun e ↦ !y e) (fun e ↦ !x e) := by
  obtain ⟨e, hed, hag, hx, hy⟩ := h
  exact ⟨e, hed, fun e' he' ↦ by simp [hag e' he'], by simp [hy], by simp [hx]⟩

-- ### The colouring

/-- Colour `0` of `ω` colours. -/
noncomputable def c0 : (ω : Ordinal.{0}).ToType :=
  enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨0, by simp [omega0_pos]⟩

/-- Colour `1` of `ω` colours. -/
noncomputable def c1 : (ω : Ordinal.{0}).ToType :=
  enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨1, by simp [one_lt_omega0]⟩

theorem typein_c0 : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) c0 = 0 := by
  unfold c0
  erw [typein_enum]

theorem typein_c1 : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) c1 = 1 := by
  unfold c1
  erw [typein_enum]

section Colouring

variable {α A : Type} [LinearOrder α] [WellFoundedLT α] [LinearOrder A] (emb : A → α → Bool)

/-- Lexicographic comparison of two points through `emb`. -/
def L (a b : A) : Prop := LtBelow ⊤ (emb a) (emb b)

omit [LinearOrder A] in
theorem card_pos_of_three (s : {s : Finset A // s.card = 3}) : s.1.Nonempty :=
  Finset.card_pos.1 (by rw [s.2]; norm_num)

open scoped Classical in
/-- A triple gets colour `1` iff its least point in the order of `A` lies lexicographically
strictly between the other two. -/
noncomputable def col (s : {s : Finset A // s.card = 3}) : (ω : Ordinal.{0}).ToType :=
  if ∃ p ∈ s.1, ∃ q ∈ s.1, L emb p (s.1.min' (card_pos_of_three s)) ∧
      L emb (s.1.min' (card_pos_of_three s)) q then c1 else c0

theorem card_triple {m u v : A} (hmu : m < u) (hmv : m < v) (huv : u ≠ v) :
    ({m, u, v} : Finset A).card = 3 :=
  Finset.card_eq_three.2 ⟨m, u, v, hmu.ne, hmv.ne, huv, rfl⟩

theorem min'_triple {m u v : A} (hmu : m < u) (hmv : m < v) (h : ({m, u, v} : Finset A).Nonempty) :
    ({m, u, v} : Finset A).min' h = m := by
  refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ ?_)
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact le_rfl
  · exact hmu.le
  · exact hmv.le

omit [WellFoundedLT α] in
theorem col_triple_of {m u v : A} (hmu : m < u) (hmv : m < v) (huv : u ≠ v)
    (h1 : L emb u m) (h2 : L emb m v) :
    col emb ⟨{m, u, v}, card_triple hmu hmv huv⟩ = c1 := by
  unfold col
  rw [if_pos]
  rw [min'_triple hmu hmv]
  exact ⟨u, by simp, v, by simp, h1, h2⟩

omit [WellFoundedLT α] in
theorem xor_of_col_triple {m u v : A} (hmu : m < u) (hmv : m < v) (huv : u ≠ v)
    (hc : col emb ⟨{m, u, v}, card_triple hmu hmv huv⟩ = c1) :
    (L emb u m ↔ ¬ L emb v m) := by
  have h01 : c0 ≠ c1 := fun h ↦ by
    have := typein_c0
    rw [h, typein_c1] at this
    exact one_ne_zero this
  unfold col at hc
  split_ifs at hc with hcond
  · rw [min'_triple hmu hmv] at hcond
    obtain ⟨p, hp, q, hq, hpm, hmq⟩ := hcond
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    have hpq : p ≠ q := by
      rintro rfl
      exact ltBelow_asymm hpm hmq
    rcases hp with rfl | rfl | rfl
    · exact absurd hpm (ltBelow_irrefl _ _)
    · rcases hq with rfl | rfl | rfl
      · exact absurd hmq (ltBelow_irrefl _ _)
      · exact absurd rfl hpq
      · exact ⟨fun _ hv ↦ ltBelow_asymm hv hmq, fun _ ↦ hpm⟩
    · rcases hq with rfl | rfl | rfl
      · exact absurd hmq (ltBelow_irrefl _ _)
      · exact ⟨fun hu ↦ absurd hu (ltBelow_asymm hmq), fun h ↦ absurd hpm h⟩
      · exact absurd rfl hpq
  · exact absurd hc h01

end Colouring

-- ### The negative partition relation

theorem not_rel (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) {lam κ₀ : Cardinal.{0}}
    (hlam : lam ≤ 2 ^ μ) (hκ₀ : μ < κ₀) :
    ¬ cardinalPartitionRel lam 3 ω (Erdos1218.targets κ₀ 4) := by
  intro hrel
  have hα : #μ.ord.ToType = μ := mk_ord_toType μ
  have hA : #lam.ord.ToType = lam := mk_ord_toType lam
  have hle : #lam.ord.ToType ≤ #(μ.ord.ToType → Bool) := by
    rw [hA, mk_arrow, hα]
    simpa using hlam
  obtain ⟨emb⟩ := (le_def _ _).1 hle
  obtain ⟨i, H, hH, hhom⟩ := hrel _ hA (col emb)
  have htot : ∀ a b : lam.ord.ToType, a ≠ b → L emb a b ∨ L emb b a := fun a b hab ↦
    ltBelow_total (emb.injective.ne hab)
  by_cases hi : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0
  · -- colour `0`: every triple avoids colour `1`
    have hHk : #H = κ₀ := by rw [hH]; simp [Erdos1218.targets, hi]
    have noone : ∀ m u v, m ∈ H → u ∈ H → v ∈ H → (hmu : m < u) → (hmv : m < v) →
        (huv : u ≠ v) → L emb u m → L emb m v → False := by
      intro m u v hm hu hv hmu hmv huv h1 h2
      have hc := hhom _ (card_triple hmu hmv huv) (by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      rw [col_triple_of emb hmu hmv huv h1 h2] at hc
      rw [← hc, typein_c1] at hi
      exact one_ne_zero hi
    set Hm : Set lam.ord.ToType := {y | y ∈ H ∧ ∀ x ∈ H, y < x → L emb y x}
    set Hp : Set lam.ord.ToType := {y | y ∈ H ∧ ∀ x ∈ H, y < x → L emb x y}
    have hcover : H ⊆ Hm ∪ Hp := by
      intro y hy
      by_cases h1 : ∀ x ∈ H, y < x → L emb y x
      · exact Or.inl ⟨hy, h1⟩
      · refine Or.inr ⟨hy, fun x hx hyx ↦ ?_⟩
        simp only [not_forall] at h1
        obtain ⟨x1, hx1, hyx1, hn⟩ := h1
        have hL1 : L emb x1 y := (htot y x1 hyx1.ne).resolve_left hn
        by_contra hn2
        have hL2 : L emb y x := (htot x y hyx.ne').resolve_left hn2
        have hx1x : x1 ≠ x := by
          rintro rfl
          exact hn hL2
        exact noone y x1 x hy hx1 hx hyx1 hyx hx1x hL1 hL2
    have hsucc : Order.succ μ ≤ #H := hHk ▸ Order.succ_le_of_lt hκ₀
    have hreg := isRegular_succ hμ
    have hαlt : #μ.ord.ToType < Order.succ μ := by
      rw [hα]
      exact Order.lt_succ_of_not_isMax (not_isMax μ)
    by_cases hm : Order.succ μ ≤ #Hm
    · exact no_long_chain hreg hαlt emb ⊤ Hm hm (fun a ha b hb hab ↦ ha.2 b hb.1 hab)
    · have hp : Order.succ μ ≤ #Hp := by
        by_contra hp
        rw [not_le] at hm hp
        have : #H ≤ #Hm + #Hp := (mk_le_mk_of_subset hcover).trans (mk_union_le _ _)
        exact absurd (hsucc.trans this)
          (not_le.2 (add_lt_of_lt (hμ.trans (Order.le_succ μ)) hm hp))
      exact no_long_chain hreg hαlt (fun a e ↦ !(emb a e)) ⊤ Hp hp
        (fun a ha b hb hab ↦ ltBelow_not (ha.2 b hb.1 hab))
  · -- a colour `≠ 0`: the target is `4`
    have hH4 : #H = (4 : ℕ) := by rw [hH]; simp [Erdos1218.targets, hi]
    obtain ⟨t, ht, htc⟩ := mk_set_eq_nat_iff_finset.1 hH4
    have htne : t.Nonempty := Finset.card_pos.1 (by omega)
    set m := t.min' htne
    have hmt : m ∈ t := Finset.min'_mem _ _
    obtain ⟨a, b, c, hab, hac, hbc, habc⟩ :=
      Finset.card_eq_three.1 (show (t.erase m).card = 3 by rw [Finset.card_erase_of_mem hmt, htc])
    have hmem : ∀ x ∈ t.erase m, x ∈ H ∧ m < x := fun x hx ↦
      ⟨ht ▸ Finset.mem_coe.2 (Finset.mem_of_mem_erase hx),
        lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx).symm⟩
    have ha := hmem a (by simp [habc])
    have hb := hmem b (by simp [habc])
    have hc := hmem c (by simp [habc])
    have hsub : ∀ u v, u ∈ H → v ∈ H → (({m, u, v} : Finset _) : Set _) ⊆ H := by
      intro u v hu hv x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht ▸ Finset.mem_coe.2 hmt
      · exact hu
      · exact hv
    by_cases hi1 : i = c1
    · have x1 := xor_of_col_triple emb ha.2 hb.2 hab
        ((hhom _ (card_triple ha.2 hb.2 hab) (hsub a b ha.1 hb.1)).trans hi1)
      have x2 := xor_of_col_triple emb ha.2 hc.2 hac
        ((hhom _ (card_triple ha.2 hc.2 hac) (hsub a c ha.1 hc.1)).trans hi1)
      have x3 := xor_of_col_triple emb hb.2 hc.2 hbc
        ((hhom _ (card_triple hb.2 hc.2 hbc) (hsub b c hb.1 hc.1)).trans hi1)
      tauto
    · have h := hhom _ (card_triple ha.2 hb.2 hab) (hsub a b ha.1 hb.1)
      unfold col at h
      split_ifs at h
      · exact hi1 h.symm
      · exact hi (h ▸ typein_c0)

-- ### Corollaries

theorem aleph_add_one (o : Ordinal) : ℵ_ (o + 1) = Order.succ (ℵ_ o) := by
  exact (succ_aleph o).symm

/-- The same-first-target form of Problem 1218 holds in ZFC. -/
theorem same_first_target :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω
      (Erdos1218.targets (ℵ_ (ω_ (ω + 1) + 1)) 4) := by
  refine not_rel (ℵ_ (ω_ (ω + 1))) (aleph0_le_aleph _) ?_ ?_
  · rw [aleph_add_one]
    exact Order.succ_le_of_lt (cantor _)
  · rw [aleph_add_one]
    exact Order.lt_succ_of_not_isMax (not_isMax _)

/-- If some `μ < κ` with `cf κ ≤ μ` has `κ ≤ 2 ^ μ`, then `κ⁺ ↛ (κ, 4, 4, …)³`. -/
theorem of_not_strongLimit {κ μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ)
    (hcf : κ.ord.cof ≤ μ) (h2 : κ ≤ 2 ^ μ) :
    ¬ cardinalPartitionRel (Order.succ κ) 3 ω (Erdos1218.targets κ 4) := by
  have hne : κ ≠ 2 ^ μ := by
    rintro rfl
    exact absurd hcf (not_le.2 (lt_cof_ord_power hμ one_lt_two))
  exact not_rel μ hμ (Order.succ_le_of_lt (lt_of_le_of_ne h2 hne)) hμκ

/-- The corrected Problem 1218 relation holds in ZFC unless `ℵ_β` is a strong limit. -/
theorem erdos_1218_of_not_strongLimit
    (h : ∃ μ : Cardinal.{0}, μ < ℵ_ (ω_ (ω + 1)) ∧ ℵ_ (ω_ (ω + 1)) ≤ 2 ^ μ) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (Erdos1218.targets (ℵ_ (ω_ (ω + 1))) 4) := by
  obtain ⟨μ, hμκ, h2⟩ := h
  have hθ : ℵ_ (ω + 1) < ℵ_ (ω_ (ω + 1)) := by
    rw [aleph_lt_aleph, lt_omega_iff_card_lt]
    simp
  have hcf : (ℵ_ (ω_ (ω + 1))).ord.cof = ℵ_ (ω + 1) := by
    rw [ord_aleph, cof_omega (isSuccLimit_omega _), cof_omega_add_one]
  rw [aleph_add_one]
  refine of_not_strongLimit (μ := max μ (ℵ_ (ω + 1))) ((aleph0_le_aleph _).trans (le_max_right _ _))
    (max_lt hμκ hθ) (hcf ▸ le_max_right _ _) (h2.trans ?_)
  exact power_le_power_left two_ne_zero (le_max_left _ _)

end Erdos1218Research.Lex

-- Links to the repository statements, checked by Lean.

/-- The proof discharges the main statement `Erdos1218.erdos_1218` whenever `ℵ_β` is not a
strong limit. -/
example (h : ∃ μ : Cardinal.{0}, μ < ℵ_ (ω_ (ω + 1)) ∧ ℵ_ (ω_ (ω + 1)) ≤ 2 ^ μ) :
    type_of% @Erdos1218.erdos_1218 :=
  fun _ ↦ Erdos1218Research.Lex.erdos_1218_of_not_strongLimit h

/-- The variant with first target `ℵ_{β+1}` holds even without its GCH hypothesis. -/
example : type_of% @Erdos1218.erdos_1218.variants.komjath :=
  fun _ ↦ Erdos1218Research.Lex.same_first_target

#print axioms Erdos1218Research.Lex.no_long_chain
#print axioms Erdos1218Research.Lex.not_rel
#print axioms Erdos1218Research.Lex.same_first_target
#print axioms Erdos1218Research.Lex.of_not_strongLimit
#print axioms Erdos1218Research.Lex.erdos_1218_of_not_strongLimit
