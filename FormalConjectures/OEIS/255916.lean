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


private theorem twice_generalized_pentagonal (z : ℤ) :
    2 * (Nat.generalizedPolygonalNumber 5 z : ℤ) = 3 * z ^ 2 - z := by
  have hnon : 0 ≤ 3 * z ^ 2 - z := by
    by_cases hz : z ≤ 0
    · nlinarith [sq_nonneg z]
    · have hz₁ : 1 ≤ z := by omega
      nlinarith [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z - 1 by omega)]
  let t := z / 2
  have ht : z = 2 * t ∨ z = 2 * t + 1 := by
    dsimp [t]
    omega
  have he : (3 * z ^ 2 - z) % 2 = 0 := by
    rcases ht with ht | ht
    · have h : 3 * z ^ 2 - z = 2 * (6 * t ^ 2 - t) := by
        rw [ht]
        ring
      rw [h]
      omega
    · have h : 3 * z ^ 2 - z = 2 * (6 * t ^ 2 + 5 * t + 1) := by
        rw [ht]
        ring
      rw [h]
      omega
  change 2 * (((3 * z ^ 2 - z) / 2).toNat : ℤ) = 3 * z ^ 2 - z
  rw [Int.toNat_of_nonneg (show 0 ≤ (3 * z ^ 2 - z) / 2 by omega)]
  omega

private theorem twice_triangular (x : ℕ) :
    2 * (Nat.polygonalNumber 3 x : ℤ) = (x : ℤ) ^ 2 + x := by
  cases x with
  | zero => simp
  | succ t =>
    have hpar : ((t + 1) * t) % 2 = 0 := by
      have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rw [Nat.mul_mod]
      rcases h with h | h <;> simp [Nat.add_mod, h]
    have he : 2 * ((t + 1) * t / 2) = (t + 1) * t := by omega
    have hc : (2 : ℤ) * ((((t + 1) * t / 2 : ℕ)) : ℤ) =
        ((t : ℤ) + 1) * t := by exact_mod_cast he
    have hp : Nat.polygonalNumber 3 (t + 1) = (t + 1) * t / 2 + (t + 1) := by
      simp [Nat.polygonalNumber]
    rw [show t.succ = t + 1 by rfl, hp]
    push_cast at hc ⊢
    nlinarith only [hc]

/-- An inert prime dividing an Eisenstein norm divides it to at least the second power. -/
@[category API, AMS 11]
theorem inert_norm_dvd_sq (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (a b : ℤ)
    (h : (p : ℤ) ∣ a ^ 2 + a * b + b ^ 2) :
    (p : ℤ) ^ 2 ∣ a ^ 2 + a * b + b ^ 2 := by
  have hz : (a : ZMod p) ^ 2 + (a : ZMod p) * (b : ZMod p) +
      (b : ZMod p) ^ 2 = 0 := by
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at h'
    exact h'
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    let t := (a : ZMod p) / (b : ZMod p)
    have ht : t ^ 2 + t + 1 = 0 := by
      dsimp [t]
      field_simp [hb] <;> linear_combination hz
    have hc : t ^ 3 = 1 := by linear_combination (t - 1) * ht
    have hn : t ≠ 0 := by
      intro hzero
      simp [hzero] at hc
    have hf := ZMod.pow_card_sub_one_eq_one hn
    have he : p - 1 = 3 * (p / 3) + 1 := by omega
    rw [he, pow_add, pow_mul, hc, one_pow, one_mul] at hf
    rw [hf] at ht
    have hthree : (3 : ZMod p) = 0 := by linear_combination ht
    have hd : p ∣ 3 := (ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).1 (by exact_mod_cast hthree)
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    have htwo : p = 2 := by omega
    rw [htwo] at hd
    norm_num at hd
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz
    simpa [pow_two] using hz
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 ha
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 hb
  refine ⟨c ^ 2 + c * d + d ^ 2, ?_⟩
  rw [hc, hd]
  ring

/-- A pentagonal and triangular sum has no inert prime of valuation one in $6r+1$. -/
@[category API, AMS 11]
theorem pentagonal_triangular_inert_obstruction (r : ℤ) (z : ℤ) (x : ℕ)
    (h : (Nat.generalizedPolygonalNumber 5 z : ℤ) + Nat.polygonalNumber 3 x = r)
    (p : ℕ) (hp : p.Prime) (hpmod : p % 3 = 2)
    (hd : (p : ℤ) ∣ 6 * r + 1) : (p : ℤ) ^ 2 ∣ 6 * r + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let a : ℤ := 3 * z - (x : ℤ) - 1
  let b : ℤ := 2 * (x : ℤ) + 1
  have he : 6 * r + 1 = a ^ 2 + a * b + b ^ 2 := by
    dsimp [a, b]
    nlinarith only [h, twice_generalized_pentagonal z, twice_triangular x]
  rw [he] at hd ⊢
  exact inert_norm_dvd_sq p hpmod a b hd

private def prefixPrime : ℕ → ℕ
  | 0 => 5
  | 1 => 71
  | 2 => 11
  | 3 => 17
  | 4 => 311
  | 5 => 5
  | 6 => 17
  | 7 => 479
  | 8 => 18041
  | 9 => 71
  | 10 => 5
  | 11 => 107
  | 12 => 1721
  | 13 => 11
  | 14 => 53
  | 15 => 383
  | 16 => 23
  | 17 => 2411
  | 18 => 23
  | 19 => 257
  | 20 => 5
  | 21 => 1481
  | 22 => 17981
  | 23 => 17
  | 24 => 11
  | 25 => 5
  | 26 => 5717
  | 27 => 1181
  | 28 => 353
  | 29 => 1409
  | 30 => 5
  | 31 => 41
  | _ => 5

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem prefix_certificate (y : ℕ) (hy : y < 32) :
    let p := prefixPrime y
    p.Prime ∧ p % 3 = 2 ∧
      (p : ℤ) ∣ 6 * (62835344 - (Nat.polygonalNumber 57 y : ℤ)) + 1 ∧
      ¬ (p : ℤ) ^ 2 ∣ 6 * (62835344 - (Nat.polygonalNumber 57 y : ℤ)) + 1 := by
  interval_cases y <;> norm_num [prefixPrime, Nat.polygonalNumber] <;> decide +kernel

/-- The number $62835344$ has no such representation with 57-gonal index below $32$. -/
@[category test, AMS 11]
theorem witness_57_requires_index_32 (z : ℤ) (x y : ℕ)
    (h : Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 3 x +
      Nat.polygonalNumber 57 y = 62835344) : 32 ≤ y := by
  by_contra! hy
  have hsum : (Nat.generalizedPolygonalNumber 5 z : ℤ) +
      Nat.polygonalNumber 3 x = 62835344 - (Nat.polygonalNumber 57 y : ℤ) := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at h'
    omega
  obtain ⟨hp, hm, hd, hn⟩ := prefix_certificate y hy
  exact hn (pentagonal_triangular_inert_obstruction _ z x hsum _ hp hm hd)

/-- A concrete representation of $62835344$ attains 57-gonal index $32$. -/
@[category test, AMS 11]
theorem witness_57_index_32 :
    Nat.generalizedPolygonalNumber 5 (-3671) + Nat.polygonalNumber 3 9229 +
      Nat.polygonalNumber 57 32 = 62835344 := by decide

/-- A finite obstruction to universality when the third polygonal order exceeds this bound.
The table is used only for orders $m \in \{5,7\}$ and $3 \le j \le 10$. -/
def gapBound : ℕ → ℕ → ℕ
  | 5, 3 => 65
  | 5, 4 => 34
  | 5, 5 => 33
  | 5, 6 => 10
  | 5, 7 => 11
  | 5, 8 => 18
  | 5, 9 => 18
  | 5, 10 => 19
  | 7, 3 => 51
  | 7, 4 => 42
  | 7, 5 => 11
  | 7, 6 => 12
  | 7, 7 => 10
  | 7, 8 => 11
  | 7, 9 => 12
  | 7, 10 => 16
  | _, _ => 0

private theorem polygonal_index_le_one (k x n : ℕ) (hk : 3 ≤ k) (hn : n < k)
    (h : Nat.polygonalNumber k x ≤ n) : x ≤ 1 := by
  by_contra hx
  have hx₂ : 2 ≤ x := by omega
  have hx₁ : 1 ≤ x - 1 := by omega
  have hmul : (k - 2) * 2 * 1 ≤ (k - 2) * x * (x - 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (k - 2) hx₂) hx₁
  unfold Nat.polygonalNumber at h
  omega

private theorem polygonal_eq_index (k x : ℕ) (hx : x ≤ 1) :
    Nat.polygonalNumber k x = x := by
  have h : x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl <;> simp

private theorem polygonal_index_le_ten (j x : ℕ) (hj : 3 ≤ j)
    (h : Nat.polygonalNumber j x ≤ 65) : x ≤ 10 := by
  by_contra hx
  have hx₁ : 11 ≤ x := by omega
  have hx₂ : 10 ≤ x - 1 := by omega
  have hj₁ : 1 ≤ j - 2 := by omega
  have hmul : 110 ≤ (j - 2) * x * (x - 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hj₁ hx₁) hx₂
  unfold Nat.polygonalNumber at h
  omega

private theorem generalized_index_bounds (m : ℕ) (z : ℤ) (hm : m = 5 ∨ m = 7)
    (h : Nat.generalizedPolygonalNumber m z ≤ 65) : -6 ≤ z ∧ z ≤ 6 := by
  rcases hm with rfl | rfl
  · norm_num [Nat.generalizedPolygonalNumber] at h
    have hb : 3 * z ^ 2 - z ≤ 131 := by omega
    constructor
    · by_contra hz
      have hz' : z ≤ -7 := by omega
      nlinarith [sq_nonneg (z + 7)]
    · by_contra hz
      have hz' : 7 ≤ z := by omega
      nlinarith [sq_nonneg (z - 7)]
  · norm_num [Nat.generalizedPolygonalNumber] at h
    have hb : 5 * z ^ 2 - 3 * z ≤ 131 := by omega
    constructor
    · by_contra hz
      have hz' : z ≤ -7 := by omega
      nlinarith [sq_nonneg (z + 7)]
    · by_contra hz
      have hz' : 7 ≤ z := by omega
      nlinarith [sq_nonneg (z - 7)]

private def shiftIndex (z : ℤ) (hz : -6 ≤ z ∧ z ≤ 6) : Fin 13 :=
  ⟨(z + 6).toNat, by omega⟩

private theorem shiftIndex_val (z : ℤ) (hz : -6 ≤ z ∧ z ≤ 6) :
    ((shiftIndex z hz).val : ℤ) - 6 = z := by
  change ((z + 6).toNat : ℤ) - 6 = z
  omega

private theorem gapBound_le (m j : ℕ) (hm : m = 5 ∨ m = 7)
    (hj : 3 ≤ j) (hj' : j ≤ 10) : gapBound m j ≤ 65 := by
  rcases hm with rfl | rfl <;> interval_cases j <;> decide

private theorem large_j_certificate (m : ℕ) (hm : m = 5 ∨ m = 7) :
    ∀ z : Fin 13, ∀ x y : Fin 2,
      Nat.generalizedPolygonalNumber m ((z.val : ℤ) - 6) + x.val + y.val ≠ 10 := by
  rcases hm with rfl | rfl <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gap_certificate (m j : ℕ) (hm : m = 5 ∨ m = 7)
    (hj : 3 ≤ j) (hj' : j ≤ 10) :
    ∀ z : Fin 13, ∀ x : Fin 11, ∀ y : Fin 2,
      Nat.generalizedPolygonalNumber m ((z.val : ℤ) - 6) +
        Nat.polygonalNumber j x.val + y.val ≠ gapBound m j := by
  rcases hm with rfl | rfl <;> interval_cases j <;> decide

private theorem universal_j_le_ten (m j k : ℕ) (hm : m = 5 ∨ m = 7)
    (hj : 3 ≤ j) (hjk : j ≤ k) (hu : ∀ n, IsSumOfGmPjPk m n j k) :
    j ≤ 10 := by
  by_contra hlarge
  obtain ⟨z, x, y, h⟩ := hu 10
  have hz := generalized_index_bounds m z hm (by omega)
  have hx := polygonal_index_le_one j x 10 hj (by omega) (by omega)
  have hy := polygonal_index_le_one k y 10 (by omega) (by omega) (by omega)
  have hc := large_j_certificate m hm (shiftIndex z hz)
    ⟨x, by omega⟩ ⟨y, by omega⟩
  change Nat.generalizedPolygonalNumber m (((shiftIndex z hz).val : ℤ) - 6) +
    x + y ≠ 10 at hc
  rw [shiftIndex_val z hz] at hc
  exact hc (by simpa only [polygonal_eq_index j x hx, polygonal_eq_index k y hy] using h)

/-- A universal pair for either of Sun's classifications has $3 \le j \le 10$ and
$k \le \operatorname{gapBound}(m,j) \le 65$. This reduces the search over polygonal
orders to a finite set, without bounding the represented integer. -/
@[category API, AMS 11]
theorem universal_index_bounds (m j k : ℕ) (hm : m = 5 ∨ m = 7)
    (hj : 3 ≤ j) (hjk : j ≤ k) (hu : ∀ n, IsSumOfGmPjPk m n j k) :
    j ≤ 10 ∧ k ≤ gapBound m j ∧ k ≤ 65 := by
  have hj' := universal_j_le_ten m j k hm hj hjk hu
  have hb := gapBound_le m j hm hj hj'
  have hk : k ≤ gapBound m j := by
    by_contra hlarge
    obtain ⟨z, x, y, h⟩ := hu (gapBound m j)
    have hz := generalized_index_bounds m z hm (by omega)
    have hx := polygonal_index_le_ten j x hj (by omega)
    have hy := polygonal_index_le_one k y (gapBound m j) (by omega) (by omega) (by omega)
    have hc := gap_certificate m j hm hj hj' (shiftIndex z hz)
      ⟨x, by omega⟩ ⟨y, by omega⟩
    change Nat.generalizedPolygonalNumber m (((shiftIndex z hz).val : ℤ) - 6) +
      Nat.polygonalNumber j x + y ≠ gapBound m j at hc
    rw [shiftIndex_val z hz] at hc
    exact hc (by simpa only [polygonal_eq_index k y hy] using h)
  exact ⟨hj', hk, by omega⟩

end OeisA255916
