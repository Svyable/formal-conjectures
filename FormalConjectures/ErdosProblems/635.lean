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
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 635

*References:*
- [erdosproblems.com/635](https://www.erdosproblems.com/635)
- [Gu83] Guy, R., _A Miscellany of Erdős Problems_. Amer. Math. Monthly (1983), 118–120.
- [Ru99] Ruzsa, I., _Erdős and the Integers_. J. Number Theory (1999), 115–163.
- [El79] Elliott, P. D. T. A., _Probabilistic number theory. I_. Springer-Verlag (1979).
- [Discussion](https://www.erdosproblems.com/forum/thread/635)
-/

@[expose] public section

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

open scoped Classical in
/-- The largest size of an admissible subset of $\{1,\ldots,N\}$. -/
noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

/-- Every admissible subset has size at most `maxCard`. -/
@[category API, AMS 5 11]
theorem card_le_maxCard {t N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (h : IsAdmissible t A) : A.card ≤ maxCard t N := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hA, h⟩)

/-- The extremal size is bounded by the size of the ambient interval. -/
@[category API, AMS 5 11]
theorem maxCard_le (t N : ℕ) : maxCard t N ≤ N := by
  classical
  apply Finset.sup_le
  intro A hA
  have h := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  simpa using h

def erdos_635.parts.i.answer : ℕ+ → ℕ → ℕ := by sorry

/--
Let $t\geq 1$ and $A\subseteq \{1,\ldots,N\}$ be such that whenever $a,b\in A$ with
$b-a\geq t$ we have $b-a\nmid b$. How large can $\lvert A\rvert$ be?
-/
@[question value, category research open, AMS 5 11]
theorem erdos_635.parts.i : (fun (t : ℕ+) (N : ℕ) ↦ maxCard t N) = erdos_635.parts.i.answer := by
  sorry

/--
Is it true that $\lvert A\rvert \leq (\frac{1}{2}+o_t(1))N$?

The second question has been resolved in the affirmative by ChatGPT-5.2 (prompted by Leeham);
Tao has since observed that a positive answer also follows fairly quickly from an inequality
due to Elliott [El79].
-/
@[question, category research solved, AMS 5 11]
theorem erdos_635.parts.ii : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsAdmissible t A →
        (A.card : ℝ) ≤ (1 / 2 + ε) * N := by
  sorry

/--
Erdős observes that when $t=1$ the maximum possible is
$\lvert A\rvert=\lfloor\frac{N+1}{2}\rfloor$, achieved by taking $A$ to be all odd numbers
in $\{1,\ldots,N\}$. Pair consecutive numbers as $\{1,2\},\{3,4\},\ldots$, with the
last odd number unpaired if necessary. Each pair contributes at most one element, since a
difference of one divides the larger endpoint. The odd numbers attain the bound: a positive
difference between odd numbers is even and cannot divide the odd larger endpoint.
-/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.t_eq_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  classical
  refine le_antisymm (Finset.sup_le fun A hA => ?_) ?_
  · -- `A` has no two consecutive elements, so `a ↦ (a + 1) / 2` is injective on it.
    obtain ⟨hA, h⟩ := Finset.mem_filter.mp hA
    have hA := Finset.mem_powerset.mp hA
    calc A.card = (A.image fun a => (a + 1) / 2).card := by
          refine (Finset.card_image_of_injOn fun a ha b hb hab => ?_).symm
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h a ha b hb (by omega) (by rw [show b - a = 1 by omega]; simp)
          · exact h b hb a ha (by omega) (by rw [show a - b = 1 by omega]; simp)
      _ ≤ (Finset.Icc 1 ((N + 1) / 2)).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have := Finset.mem_Icc.mp (hA ha)
          simp only [Finset.mem_Icc]; omega
      _ = (N + 1) / 2 := by simp
  · -- The odd numbers: an even difference never divides an odd number.
    have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by simpa using h
    calc (N + 1) / 2 = ((Finset.range ((N + 1) / 2)).image fun k => 2 * k + 1).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ maxCard 1 N := by
          refine card_le_maxCard (fun x hx => ?_) ?_
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
          · simp only [IsAdmissible, Finset.mem_image]
            rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h hd
            rw [show 2 * j + 1 - (2 * i + 1) = 2 * (j - i) by omega] at hd
            have := (dvd_mul_right 2 (j - i)).trans hd
            omega

/--
Erdős's construction for $t=2$ is admissible. Take the union of all odd numbers
together with numbers of the shape $2^k$ with $k$ odd, truncated at any bound.
-/
@[category API, AMS 5 11]
theorem admissible_odd_powers {A : Finset ℕ}
    (hA : ∀ a ∈ A, a % 2 = 1 ∨ ∃ i : ℕ, a = 2 ^ (2 * i + 1)) :
    IsAdmissible 2 A := by
  intro a ha b hb hgap hd
  have hd' : b - a ∣ a := by
    have := Nat.dvd_sub hd (dvd_refl (b - a))
    rwa [show b - (b - a) = a by omega] at this
  have even_diff {i : ℕ} (h : b - a ∣ 2 ^ i) : 2 ∣ b - a := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    cases j with
    | zero => simp at hj; omega
    | succ j => rw [hj, pow_succ]; exact dvd_mul_left _ _
  have he : 2 ∣ b - a := by
    rcases hA a ha with h | ⟨i, hi⟩
    · rcases hA b hb with h' | ⟨j, hj⟩
      · omega
      · exact even_diff (hd.trans (dvd_of_eq hj) : b - a ∣ 2 ^ (2 * j + 1))
    · exact even_diff (hd'.trans (dvd_of_eq hi) : b - a ∣ 2 ^ (2 * i + 1))
  have both_even : 2 ∣ a ∧ 2 ∣ b := ⟨he.trans hd', he.trans hd⟩
  obtain ⟨i, rfl⟩ := (hA a ha).resolve_left (by omega)
  obtain ⟨j, rfl⟩ := (hA b hb).resolve_left (by omega)
  have hij : i < j := by
    by_contra! h
    have := pow_le_pow_right₀ (show 1 ≤ (2 : ℕ) by decide)
      (show 2 * j + 1 ≤ 2 * i + 1 by omega)
    omega
  have hsep := pow_le_pow_right₀ (show 1 ≤ (2 : ℕ) by decide)
    (show 2 * i + 1 + 2 ≤ 2 * j + 1 by omega)
  rw [pow_add _ (2 * i + 1) 2, show (2 : ℕ) ^ 2 = 4 by decide] at hsep
  have := Nat.le_of_dvd (by positivity) hd'
  omega

/-- The odd numbers and the odd powers of two give an explicit finite lower bound. -/
@[category API, AMS 5 11]
theorem exists_admissible_odd_powers (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 2 A ∧
      A.card = (N + 1) / 2 + (Nat.log 2 N + 1) / 2 := by
  by_cases hN : N = 0
  · subst N
    exact ⟨∅, by simp [IsAdmissible]⟩
  let k : ℕ := (Nat.log 2 N + 1) / 2
  let O := (range ((N + 1) / 2)).image fun i => 2 * i + 1
  let P : Finset ℕ := (range k).image fun i => 2 ^ (2 * i + 1)
  have hp : ∀ a ∈ P, 2 ∣ a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rw [pow_succ]
    exact dvd_mul_left _ _
  refine ⟨O ∪ P, ?_, admissible_odd_powers ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with ho | he
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
      simp only [mem_range] at hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hi' : 2 * i + 1 ≤ Nat.log 2 N := by
        have : i < (Nat.log 2 N + 1) / 2 := mem_range.mp hi
        omega
      exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity),
        (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hi').trans
        (Nat.pow_log_le_self 2 hN)⟩
  · intro a ha
    rcases mem_union.mp ha with ho | he
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ho
      exact Or.inl (by omega)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact Or.inr ⟨i, rfl⟩
  · have hd : Disjoint O P := by
      refine disjoint_left.mpr fun a ha hb => ?_
      have := hp a hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      omega
    have io : Function.Injective fun i : ℕ => 2 * i + 1 := fun _ _ e => by omega
    have hi : Function.Injective fun i : ℕ => (2 : ℕ) ^ (2 * i + 1) :=
      fun _ _ e => by have := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective e; omega
    rw [card_union_of_disjoint hd]
    dsimp only [O, P]
    rw [card_image_of_injective _ io, card_image_of_injective _ hi,
      card_range, card_range]

/--
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨1 / (3 * Real.log 2), by positivity, 2, ?_⟩
  intro N hN
  let k := (Nat.log 2 N + 1) / 2
  obtain ⟨A, hA, ha, hc⟩ := exists_admissible_odd_powers N
  refine ⟨A, hA, ha, ?_⟩
  rw [hc, Nat.cast_add]
  have hk : Nat.log 2 N + 1 ≤ 3 * k := by
    have := Nat.log_pos (by decide : 1 < 2) hN
    unfold k
    omega
  have hl : Real.log N ≤ (3 * k : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk)
  have hn : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 2 * ((N + 1) / 2) by omega)
  push_cast at hl
  change (N : ℝ) / 2 + _ ≤ _ + (k : ℝ)
  refine add_le_add (by linarith only [hn]) ?_
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ (show 0 < 3 * Real.log 2 by positivity)).mpr
  linarith only [hl]

end Erdos635
