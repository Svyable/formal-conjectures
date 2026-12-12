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

#print axioms integer_to_real
#print axioms real_to_integer
#print axioms matching_integer_iff_real
end Erdos650Three
