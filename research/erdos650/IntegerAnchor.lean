import Mathlib

set_option autoImplicit false

namespace Erdos650Three

/-- The exact three-N matching statement for integral interval starts. -/
def GoodInteger (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
    ∀ z : ℕ, 1 ≤ z →
    ∃ a b : Fin r → ℕ,
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, z < b i ∧ b i < z + 3 * N) ∧
      (∀ i, a i ∣ b i)

/-- The exact real-start definition of the three-N variant. -/
def GoodReal (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
    ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ,
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)

/-- Integer starts are the worst case for an open interval with integral
    length. This direction is the one needed to reduce the full target. -/
theorem integer_to_real {m r : ℕ} (h : GoodInteger m r) : GoodReal m r := by
  intro N A hA hcard x hx
  let z := ⌊x⌋₊
  have hz0 : 0 ≤ x := by linarith
  have hzlow : (z : ℝ) ≤ x := Nat.floor_le hz0
  have hzhi : x < (z : ℝ) + 1 := Nat.lt_floor_add_one x
  have hz1 : 1 ≤ z := by
    have : (1 : ℝ) ≤ z := by
      have : (⌊(1 : ℝ)⌋₊ : ℕ) ≤ z := Nat.floor_le_floor hx
      norm_num at this ⊢
      exact this
    exact_mod_cast this
  obtain ⟨a,b,hia,hib,hm,hi,hdiv⟩ := h N A hA hcard z hz1
  refine ⟨a,b,hia,hib,hm,?_,hdiv⟩
  intro i
  obtain ⟨hl,hu⟩ := hi i
  have hlr : (z : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hl)
  have hur : (b i : ℝ) < (z : ℝ) + 3 * (N : ℝ) := by exact_mod_cast hu
  exact ⟨lt_of_lt_of_le hzhi hlr, by linarith⟩

/-- The reverse transfer is direct specialization to integral starts. -/
theorem real_to_integer {m r : ℕ} (h : GoodReal m r) : GoodInteger m r := by
  intro N A hA hcard z hz
  obtain ⟨a,b,hia,hib,hm,hi,hdiv⟩ := h N A hA hcard z (by exact_mod_cast hz)
  refine ⟨a,b,hia,hib,hm,?_,hdiv⟩
  intro i
  have h := hi i
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- Exact equivalence: full quantification over real interval starts can be
    certified by quantifying only over positive integers. -/
theorem matching_integer_iff_real {m r : ℕ} :
    GoodInteger m r ↔ GoodReal m r :=
  ⟨integer_to_real, real_to_integer⟩

/-- A finite period for every allowed divisor a ≤ N: a divides N!. -/
theorem permitted_divides_period {N a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    a ∣ N.factorial := by
  exact Nat.dvd_factorial (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2

/-- Finite-check formulation: for each (N,A), only the integer starts
    1,...,N! are required. The factorial is a coarse common period. -/
def GoodFinite (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
    ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
    ∃ a b : Fin r → ℕ,
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, z < b i ∧ b i < z + 3 * N) ∧
      (∀ i, a i ∣ b i)

/-- The exact finite-to-all-integer reduction for the 3N matching problem. -/
theorem finite_to_integer {m r : ℕ} (h : GoodFinite m r) :
    GoodInteger m r := by
  intro N A hA hcard z hz
  let M : ℕ := N.factorial
  have hM : 0 < M := Nat.factorial_pos N
  let u : ℕ := (z-1) % M + 1
  let k : ℕ := (z-1) / M
  have hu1 : 1 ≤ u := by omega
  have huM : u ≤ M := by
    have hmod := Nat.mod_lt (z-1) hM
    omega
  have hdecomp : z = u + M*k := by
    have ht := Nat.mod_add_div (z-1) M
    dsimp [u,k]
    omega
  obtain ⟨a,b,hia,hib,ha,hi,hdvd⟩ := h N A hA hcard u hu1 huM
  refine ⟨a,fun i => b i + M*k,hia,?_,ha,?_,?_⟩
  · intro i j he
    apply hib
    exact Nat.add_right_cancel he
  · intro i
    change z < b i + M*k ∧ b i + M*k < z + 3*N
    obtain ⟨hl,hr⟩ := hi i
    constructor <;> omega
  · intro i
    have hm : a i ∣ M := permitted_divides_period (hA (ha i))
    have hmk : a i ∣ M*k := dvd_mul_of_dvd_left hm k
    exact Nat.dvd_add (hdvd i) hmk

/-- The original integer-start statement trivially supplies each period. -/
theorem integer_to_finite {m r : ℕ} (h : GoodInteger m r) :
    GoodFinite m r := by
  intro N A hA hcard z hz _
  exact h N A hA hcard z hz

/-- Complete reduction of the unbounded real interval parameter to a
    bounded integer search for every finite input A. -/
theorem finite_iff_real {m r : ℕ} : GoodFinite m r ↔ GoodReal m r := by
  constructor
  · exact fun h => integer_to_real (finite_to_integer h)
  · exact fun h => integer_to_finite (real_to_integer h)

/-- The exact finite neighborhood of a divisor in a 3N interval. -/
def Neighbors (N z a : ℕ) : Finset ℕ :=
  (Finset.Ioo z (z + 3 * N)).filter (fun b => a ∣ b)

theorem mem_neighbors {N z a b : ℕ} :
    b ∈ Neighbors N z a ↔ z < b ∧ b < z + 3 * N ∧ a ∣ b := by
  simp [Neighbors, and_assoc]

/-- The Hall pair bound cannot fail Hall's condition on a left set of
    at most eight vertices. -/
theorem hall_proper_arithmetic {s g : ℕ}
    (hs : s ≤ 8) (hp : 6 * s ≤ g * (g - 1) + 4) : s ≤ g := by
  by_cases hsg : s ≤ g
  · exact hsg
  · have hg : g ≤ 7 := by omega
    have hmul : g * (g - 1) ≤ 6 * g := by
      calc
        g * (g - 1) ≤ g * 6 := Nat.mul_le_mul_left g (by omega)
        _ = 6 * g := Nat.mul_comm g 6
    omega

/-- Certified implication from the exact Hall-pair premise and the
    independent full-set nine-neighbor premise to a complete matching.
    These two arithmetic premises are not proved by this theorem. -/
theorem finite_nine_of_pair_and_full
    (hpair : ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → A.card = 9 →
      ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
      ∀ S : Finset A,
      6 * S.card ≤
        (S.biUnion (fun a => Neighbors N z a.val)).card *
          ((S.biUnion (fun a => Neighbors N z a.val)).card - 1) + 4)
    (hfull : ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → A.card = 9 →
      ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
      9 ≤ ((Finset.univ : Finset A).biUnion
        (fun a => Neighbors N z a.val)).card) :
    GoodFinite 9 9 := by
  classical
  intro N A hA hcard z hz hzmax
  let t : A → Finset ℕ := fun a => Neighbors N z a.val
  have hfc : Fintype.card A = 9 := by simpa using hcard
  have huniv : (Finset.univ : Finset A).card = 9 := by simpa using hfc
  have hhall : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
    intro S
    have hscard : S.card ≤ 9 := by
      calc
        S.card ≤ (Finset.univ : Finset A).card :=
          Finset.card_le_card (Finset.subset_univ S)
        _ = 9 := by simpa using hfc
    by_cases hs8 : S.card ≤ 8
    · apply hall_proper_arithmetic hs8
      exact hpair N A hA hcard z hz hzmax S
    · have heq : S = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
        rw [huniv]
        omega
      rw [heq]
      rw [huniv]
      exact hfull N A hA hcard z hz hzmax
  obtain ⟨f,hfi,hfm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let e : Fin 9 ≃ A := (Fintype.equivFinOfCardEq hfc).symm
  refine ⟨fun i => (e i).val,fun i => f (e i),?_,?_,?_,?_,?_⟩
  · intro i j he
    exact e.injective (Subtype.ext he)
  · exact hfi.comp e.injective
  · exact fun i => (e i).property
  · intro i
    exact ⟨(mem_neighbors.mp (hfm (e i))).1, (mem_neighbors.mp (hfm (e i))).2.1⟩
  · intro i
    exact (mem_neighbors.mp (hfm (e i))).2.2

/-- Exact bridge to every real interval start, not merely the finite set
    of factorial-period representatives. -/
theorem real_nine_of_pair_and_full
    (hpair : ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → A.card = 9 →
      ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
      ∀ S : Finset A,
      6 * S.card ≤
        (S.biUnion (fun a => Neighbors N z a.val)).card *
          ((S.biUnion (fun a => Neighbors N z a.val)).card - 1) + 4)
    (hfull : ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → A.card = 9 →
      ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
      9 ≤ ((Finset.univ : Finset A).biUnion
        (fun a => Neighbors N z a.val)).card) :
    GoodReal 9 9 :=
  finite_iff_real.mp (finite_nine_of_pair_and_full hpair hfull)

/-- The largest uniform matching size in intervals of length 3N. -/
noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | GoodReal m r}

/-- No injective matching can use more left vertices than are available. -/
theorem good_real_le {m r : ℕ} (h : GoodReal m r) : r ≤ m := by
  classical
  have hcard : (Finset.Icc 1 m).card = m := by simp
  obtain ⟨a,b,hia,hib,hm,hi,hdiv⟩ :=
    h m (Finset.Icc 1 m) (Finset.Subset.rfl) hcard 1 (by norm_num)
  let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) :=
    fun i => ⟨a i, hm i⟩
  have ha' : Function.Injective a' := by
    intro i j h
    exact hia (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective a' ha'
  simpa [a', hcard] using hc

/-- A matching with zero left vertices always exists, so f₃ is well-posed. -/
theorem good_real_zero (m : ℕ) : GoodReal m 0 := by
  intro N A hA hcard x hx
  refine ⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

/-- Absolute upper bound on the three-N matching invariant. -/
theorem f3_le (m : ℕ) : f3 m ≤ m := by
  unfold f3
  apply csSup_le
  · exact ⟨0, good_real_zero m⟩
  · intro r hr
    exact good_real_le hr

/-- Exact value reduction with both arithmetic assumptions exposed.
    This is conditional, not a resolution of f₃(9). -/
theorem f3_nine_of_pair_and_full
    (hpair : ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → A.card = 9 →
      ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
      ∀ S : Finset A,
      6 * S.card ≤
        (S.biUnion (fun a => Neighbors N z a.val)).card *
          ((S.biUnion (fun a => Neighbors N z a.val)).card - 1) + 4)
    (hfull : ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → A.card = 9 →
      ∀ z : ℕ, 1 ≤ z → z ≤ N.factorial →
      9 ≤ ((Finset.univ : Finset A).biUnion
        (fun a => Neighbors N z a.val)).card) :
    f3 9 = 9 := by
  apply le_antisymm (f3_le 9)
  unfold f3
  apply le_csSup
  · exact ⟨9, fun r hr => good_real_le hr⟩
  · exact real_nine_of_pair_and_full hpair hfull

/- BLOCKED: certify `hpair` for every actual divisibility neighborhood,
   then exclude nine vertices with only eight neighbors (`hfull`).
   The numerical Hall-pair inequality alone does not exclude (9,8).
   No unresolved assumption is discharged by this conditional theorem. -/

#print axioms f3_nine_of_pair_and_full
#print axioms f3_le
#print axioms good_real_le
#print axioms good_real_zero

#print axioms real_nine_of_pair_and_full
#print axioms finite_nine_of_pair_and_full
#print axioms hall_proper_arithmetic
#print axioms mem_neighbors

#print axioms permitted_divides_period
#print axioms finite_to_integer
#print axioms integer_to_finite
#print axioms finite_iff_real

#print axioms integer_to_real
#print axioms real_to_integer
#print axioms matching_integer_iff_real
end Erdos650Three
