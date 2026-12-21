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

/-- Below $4t$, the forbidden pairs are $(d,2d)$ and $(2d,3d)$ for $d \ge t$.
Deleting the doubles suffices, and the disjoint pairs $(d,2d)$ force as many deletions. -/
@[category test, AMS 5 11]
theorem maxCard_of_lt_four_mul {t N : ℕ} (hN : N < 4 * t) :
    maxCard t N = N - (N / 2 + 1 - t) := by
  classical
  let D := Icc t (N / 2)
  have hD : D ⊆ Icc 1 N := fun i hi => by
    have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  have hc : (Icc 1 N \ D).card = N - (N / 2 + 1 - t) := by
    rw [card_sdiff_of_subset hD]
    simp [D, Nat.card_Icc]
  refine le_antisymm (Finset.sup_le fun A hA => ?_) ?_
  · obtain ⟨hs, ha⟩ := mem_filter.mp hA
    have hs := mem_powerset.mp hs
    have hle : D.card ≤ (Icc 1 N \ A).card := by
      refine card_le_card_of_injOn (fun d => if d ∈ A then 2 * d else d) ?_ ?_
      · intro d hd
        have := mem_Icc.mp hd
        dsimp only
        split_ifs with hm
        · refine mem_sdiff.mpr ⟨mem_Icc.mpr (by omega), fun h => ha d hm (2 * d) h
            (by omega) ?_⟩
          exact ⟨2, by omega⟩
        · exact mem_sdiff.mpr ⟨hD hd, by assumption⟩
      · intro a ha b hb he
        have h₁ := mem_Icc.mp ha
        have h₂ := mem_Icc.mp hb
        dsimp only at he
        split_ifs at he <;> omega
    rw [card_sdiff_of_subset hs] at hle
    rw [← hc, card_sdiff_of_subset hD]
    have := card_le_card hs
    omega
  · let B := D.image (fun d => 2 * d)
    have hB : B ⊆ Icc 1 N := by
      intro i hi
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hi
      have := mem_Icc.mp hd
      exact mem_Icc.mpr (by omega)
    rw [← hc, card_sdiff_of_subset hD, ← card_image_of_injective D
      (show Function.Injective (fun d : ℕ => 2 * d) from fun a b h => by simpa using h),
      ← card_sdiff_of_subset hB]
    refine card_le_maxCard sdiff_subset ?_
    intro a ha b hb hdiv hd
    obtain ⟨ha, ha'⟩ := mem_sdiff.mp ha
    obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
    have h₁ := mem_Icc.mp ha
    have h₂ := mem_Icc.mp hb
    obtain ⟨k, hk⟩ := hd
    have hk4 : k < 4 := by
      by_contra! h
      have := Nat.mul_le_mul hdiv h
      omega
    interval_cases k
    · omega
    · omega
    · exact hb' (mem_image.mpr ⟨b - a, mem_Icc.mpr (by omega), by omega⟩)
    · exact ha' (mem_image.mpr ⟨b - a, mem_Icc.mpr (by omega), by omega⟩)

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
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  sorry

end Erdos635
