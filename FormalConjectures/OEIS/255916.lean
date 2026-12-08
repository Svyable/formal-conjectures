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
# Representations of $n$ as a sum of generalized heptagonal, octagonal, and nonagonal numbers

The sequence $a(n)$ counts the number of ways to write $n$ as the sum of a generalized heptagonal
number $G_7(k) = \frac{5k^2 - 3k}{2}$ ($k \in \mathbb{Z}$), an octagonal number
$P_8(x) = x(3x - 2)$ ($x \ge 0$), and a nonagonal number $P_9(y) = \frac{y(7y - 5)}{2}$ ($y \ge 0$).

*References:*
- [A255916](https://oeis.org/A255916)
-/

@[expose] public section

namespace OeisA255916

open Nat Finset

/-- Number of ways to write $n$ as the sum of a generalized heptagonal number, an octagonal
number, and a nonagonal number. -/
def a (n : ℕ) : ℕ :=
  let nBound : ℕ := n + 1
  ∑ i ∈ Finset.range (2 * n + 3),
    let k : ℤ := (i : ℤ) - (n + 1 : ℤ)
    ∑ x ∈ Finset.range nBound, ∑ y ∈ Finset.range nBound,
      if Nat.generalizedPolygonalNumber 7 k + Nat.polygonalNumber 8 x + Nat.polygonalNumber 9 y = n
      then 1 else 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

/-- Predicate asserting that $n$ can be written as the sum of a generalized $m$-gonal number
and two polygonal numbers $P_j$ and $P_k$. -/
def IsSumOfGmPjPk (m n j k : ℕ) : Prop :=
  ∃ (z : ℤ) (x y : ℕ),
    Nat.generalizedPolygonalNumber m z + Nat.polygonalNumber j x + Nat.polygonalNumber k y = n

/-- The set of ordered pairs $(j, k)$ from part (i) of Sun's conjecture. -/
def sunPolygonalPairsSet1 : Finset (ℕ × ℕ) :=
  let kValsJ3 : Finset ℕ := (Icc 3 19) ∪ (Icc 21 24) ∪ {26, 27, 29, 30}
  let set3K := kValsJ3.image (fun k => (3, k))
  let kValsJ4 : Finset ℕ := (Icc 4 11) ∪ {13, 14, 17, 19, 20, 23, 26}
  let set4K := kValsJ4.image (fun k => (4, k))
  set3K ∪ set4K ∪ {(5, 6), (5, 9), (6, 7), (8, 9)}

/-- The set of ordered pairs $(j, k)$ from part (ii) of Sun's conjecture. -/
def sunPolygonalPairsSet2 : Finset (ℕ × ℕ) :=
  let kValsJ3 : Finset ℕ := (Icc 3 20) ∪ {22, 24, 25} ∪ (Icc 28 30) ∪ {32, 37}
  let set3K := kValsJ3.image (fun k => (3, k))
  let kValsJ4 : Finset ℕ :=
    (Icc 4 13) ∪ {15, 16, 18} ∪ (Icc 20 25) ∪ {27, 28, 31, 33, 34}
  let set4K := kValsJ4.image (fun k => (4, k))
  let kValsJ5 : Finset ℕ := (Icc 6 12) ∪ {20}
  let set5K := kValsJ5.image (fun k => (5, k))
  let kValsJ6 : Finset ℕ := Icc 7 10
  let set6K := kValsJ6.image (fun k => (6, k))
  set3K ∪ set4K ∪ set5K ∪ set6K ∪ {(7, 9), (7, 11), (8, 10), (9, 11)}

/--
Conjecture: $a(n) > 0$ for all $n$.
- _Zhi-Wei Sun_
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) : 0 < a n := by
  sorry

/--
Conjecture (i): For $k \ge j \ge 3$, every nonnegative integer can be written as the sum of a
generalized heptagonal number, a $j$-gonal number and a $k$-gonal number, if and only if $(j, k)$
is among the following ordered pairs:
$(3, k)$ ($k = 3..19, 21..24, 26, 27, 29, 30$),
$(4, k)$ ($k = 4..11, 13, 14, 17, 19, 20, 23, 26$),
$(5, 6), (5, 9), (6, 7), (8, 9)$.
- _Zhi-Wei Sun_
-/
@[category research open, AMS 11]
theorem conjecture_2 (j k : ℕ) (hjk : 3 ≤ j ∧ j ≤ k) :
    (∀ n : ℕ, IsSumOfGmPjPk 7 n j k) ↔ (j, k) ∈ sunPolygonalPairsSet1 := by
  sorry

/--
Conjecture (ii): For $k \ge j \ge 3$, every nonnegative integer can be written as the sum of a
generalized pentagonal number, a $j$-gonal number and a $k$-gonal number, if and only if $(j, k)$
is among the following ordered pairs:
$(3, k)$ ($k = 3..20, 22, 24, 25, 28..30, 32, 37$),
$(4, k)$ ($k = 4..13, 15, 16, 18, 20..25, 27, 28, 31, 33, 34$),
$(5, k)$ ($k = 6..12, 20$), $(6, k)$ ($k = 7..10$), $(7, 9), (7, 11), (8, 10), (9, 11)$.
- _Zhi-Wei Sun_
-/
@[category research open, AMS 11]
theorem conjecture_3 (j k : ℕ) (hjk : 3 ≤ j ∧ j ≤ k) :
    (∀ n : ℕ, IsSumOfGmPjPk 5 n j k) ↔ (j, k) ∈ sunPolygonalPairsSet2 := by
  sorry

/-- From index two onward an ordinary polygonal number is at least its order. -/
@[category API, AMS 11]
theorem polygonal_order_le (m x : ℕ) (hm : 3 ≤ m) (hx : 2 ≤ x) :
    m ≤ Nat.polygonalNumber m x := by
  have h₁ : (m - 2) * 2 ≤ (m - 2) * x := Nat.mul_le_mul_left _ hx
  have h₂ : (m - 2) * x ≤ (m - 2) * x * (x - 1) := by
    calc
      (m - 2) * x = (m - 2) * x * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold Nat.polygonalNumber
  omega

/-- A generalized pentagonal or heptagonal number bounds its signed index in absolute value. -/
@[category API, AMS 11]
theorem generalized_index_bound (m n : ℕ) (z : ℤ) (hm : m = 5 ∨ m = 7)
    (h : Nat.generalizedPolygonalNumber m z ≤ n) :
    -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := by
  have h₁ : 0 ≤ z * (z - 1) := by
    by_cases hz : z ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ z * (z + 1) := by
    by_cases hz : 0 ≤ z
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₃ : 3 ≤ m := by omega
  unfold Nat.generalizedPolygonalNumber at h
  rw [if_pos h₃] at h
  have h₄ : (((m : ℤ) - 2) * z ^ 2 - ((m : ℤ) - 4) * z) / 2 ≤ (n : ℤ) := by
    omega
  have h₅ : 2 * z ≤ ((m : ℤ) - 2) * z ^ 2 - ((m : ℤ) - 4) * z := by
    rcases hm with rfl | rfl <;> norm_num <;> nlinarith [sq_nonneg z]
  have h₆ : -2 * z ≤ ((m : ℤ) - 2) * z ^ 2 - ((m : ℤ) - 4) * z := by
    rcases hm with rfl | rfl <;> norm_num <;> nlinarith [sq_nonneg z]
  omega

/-- No representation with the third summand restricted to zero or one, using bounded
indices for the first two summands. -/
def SmallThirdGap (m j n : ℕ) : Prop :=
  ∀ (i : Fin (2 * n + 1)) (x : Fin (n + 1)) (r : Fin 2),
    Nat.generalizedPolygonalNumber m ((i.val : ℤ) - (n : ℤ)) +
      Nat.polygonalNumber j x.val + r.val ≠ n

/-- A missing small value rules out every third polygonal order larger than that value. -/
@[category API, AMS 11]
theorem small_third_gap_blocks (m j k n : ℕ) (hm : m = 5 ∨ m = 7)
    (hk : 3 ≤ k) (hnk : n < k) (hg : SmallThirdGap m j n) :
    ¬ IsSumOfGmPjPk m n j k := by
  rintro ⟨z, x, y, h⟩
  have hz := generalized_index_bound m n z hm (by omega)
  have hx : x ≤ n := by
    have hp : x ≤ Nat.polygonalNumber j x := by
      unfold Nat.polygonalNumber
      omega
    omega
  have hy : y < 2 := by
    by_contra! hy
    have hp := polygonal_order_le k y hk hy
    omega
  have hy' : Nat.polygonalNumber k y = y := by
    interval_cases y <;> simp
  let i : Fin (2 * n + 1) := ⟨(z + (n : ℤ)).toNat, by omega⟩
  have hi : (i.val : ℤ) - (n : ℤ) = z := by
    dsimp [i]
    omega
  rw [hy'] at h
  apply hg i ⟨x, by omega⟩ ⟨y, hy⟩
  change Nat.generalizedPolygonalNumber m ((i.val : ℤ) - (n : ℤ)) +
    Nat.polygonalNumber j x + y = n
  rw [hi]
  exact h

/-- Row cutoffs obtained by restricting the third polygonal summand to zero or one. -/
def thirdOrderCap (m j : ℕ) : ℕ :=
  if m = 5 then
    match j with
    | 3 => 65
    | 4 => 34
    | 5 => 33
    | 6 => 10
    | 7 => 11
    | 8 => 18
    | 9 => 18
    | 10 => 19
    | _ => 10
  else
    match j with
    | 3 => 51
    | 4 => 42
    | 5 => 11
    | 6 => 12
    | 7 => 10
    | 8 => 11
    | 9 => 12
    | 10 => 16
    | _ => 10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The row cutoffs are certified by a finite search over bounded indices. -/
@[category test, AMS 11]
theorem third_order_cap_gap (m j : ℕ) (hm : m = 5 ∨ m = 7)
    (hj : 3 ≤ j) (hj' : j ≤ 11) : SmallThirdGap m j (thirdOrderCap m j) := by
  rcases hm with rfl | rfl <;> interval_cases j <;>
    unfold SmallThirdGap <;> decide +kernel

/-- A universal sum has second polygonal order at most ten. -/
@[category API, AMS 11]
theorem universal_second_order_le_ten (m j k : ℕ) (hm : m = 5 ∨ m = 7)
    (hjk : j ≤ k) (hu : ∀ n : ℕ, IsSumOfGmPjPk m n j k) : j ≤ 10 := by
  by_contra! hj
  obtain ⟨z, x, y, h⟩ := hu 10
  have hx : x < 2 := by
    by_contra! hx
    have hp := polygonal_order_le j x (by omega) hx
    omega
  have he : Nat.polygonalNumber 11 x = Nat.polygonalNumber j x := by
    interval_cases x <;> simp
  have hg := third_order_cap_gap m 11 hm (by omega) (by omega)
  have hc : thirdOrderCap m 11 = 10 := by
    rcases hm with rfl | rfl <;> decide
  rw [hc] at hg
  exact small_third_gap_blocks m 11 k 10 hm (by omega) (by omega) hg
    ⟨z, x, y, by simpa only [he] using h⟩

/-- A universal sum must occur in the finite region specified by the row cutoffs. -/
@[category API, AMS 11]
theorem universal_order_cutoffs (m j k : ℕ) (hm : m = 5 ∨ m = 7)
    (hjk : 3 ≤ j ∧ j ≤ k) (hu : ∀ n : ℕ, IsSumOfGmPjPk m n j k) :
    j ≤ 10 ∧ k ≤ thirdOrderCap m j := by
  have hj := universal_second_order_le_ten m j k hm hjk.2 hu
  refine ⟨hj, ?_⟩
  by_contra! hk
  exact small_third_gap_blocks m j k (thirdOrderCap m j) hm (by omega) hk
    (third_order_cap_gap m j hm hjk.1 (by omega)) (hu _)

end OeisA255916
