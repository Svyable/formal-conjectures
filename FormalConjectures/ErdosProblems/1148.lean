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
# Erdős Problem 1148

*References:*
- [erdosproblems.com/1148](https://www.erdosproblems.com/1148)
- [Ch26] P. Chojecki, [Bounded Representations by $x^2 + y^2 - z^2$](https://www.ulam.ai/research/erdos1148-full.pdf) (2026)
- [Va99] Various, Some of Paul's favorite problems. Booklet produced for the conference "Paul Erdős
  and his mathematics", Budapest, July 1999 (1999).
-/

@[expose] public section

open Filter

namespace Erdos1148

/--
A natural number $n$ which can be written as $n$ if $n = x^2 + y^2 - z^2$ with $\max(x^2, y^2, z^2)
\leq n$.
-/
def Erdos1148Prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧ x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n

set_option linter.style.formal_proof_palomar false in
/--
Can every large integer $n$ be written as $n=x^2+y^2-z^2$ with $\max(x^2,y^2,z^2)\leq n$?

This was proved affirmatively by Chojecki [Ch26], using a Duke-type equidistribution theorem.
A Lean formalisation of the reduction (conditional on a Duke-type equidistribution theorem) exists;
see the [forum discussion](https://www.erdosproblems.com/forum/thread/1148#post-4849). The linked
formal proof (plby/lean-proofs) removes the Duke hypothesis; it is stated over `ℤ`, as
`∃ N, ∀ n ≥ N, ∃ x y z : ℤ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧ max (x ^ 2) (max (y ^ 2) (z ^ 2)) ≤ n`,
which gives the statement below by taking absolute values.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1148.lean#L238"]
theorem erdos_1148 : ∀ᶠ n in atTop, Erdos1148Prop n := by
  sorry

/--
The largest integer known which cannot be written this way is $6563$.
-/
private instance (n : ℕ) : Decidable (Erdos1148Prop n) :=
  decidable_of_iff
    (∃ x ∈ Finset.range (Nat.sqrt n + 1), ∃ y ∈ Finset.range (Nat.sqrt n + 1),
      ∃ z ∈ Finset.range (Nat.sqrt n + 1),
      n = x ^ 2 + y ^ 2 - z ^ 2 ∧ x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n)
    (by
      constructor
      · rintro ⟨x, -, y, -, z, -, h⟩; exact ⟨x, y, z, h⟩
      · rintro ⟨x, y, z, h1, h2, h3, h4⟩
        refine ⟨x, Finset.mem_range.mpr ?_, y, Finset.mem_range.mpr ?_,
                z, Finset.mem_range.mpr ?_, h1, h2, h3, h4⟩
        all_goals (simp only [Nat.lt_succ_iff]; exact Nat.le_sqrt'.mpr ‹_›))

/--
The integer $6563$ cannot be written as $x^2 + y^2 - z^2$ with $\max(x^2, y^2, z^2) \leq 6563$.
-/
@[category textbook, AMS 11]
theorem erdos_1148.variants.lower_bound : ¬ Erdos1148Prop 6563 := by
  decide +native

/--
The weaker property: $n = x^2 + y^2 - z^2$ such that $\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n

/--
[Va99] reports this is 'obvious' if we replace $\leq n$ with $\leq n+2\sqrt{n}$.

Proof: let $u = \lfloor\sqrt{n}\rfloor$ and $r = n - u^2 \in [0, 2u]$.
If $r = 0$, take $(u, 0, 0)$. If $r = 2k+1$ is odd, take $(u, k+1, k)$,
since $(k+1)^2 - k^2 = r$ and $k+1 \leq u$. If $r = 2k > 0$ is even,
take $(u+1, u-k, u-k+1)$: then $(u-k+1)^2 - (u-k)^2 = 2(u-k)+1 = (u+1)^2 - n$,
so $(u+1)^2 + (u-k)^2 - (u-k+1)^2 = n$, and $(u+1)^2 = n + (2(u-k)+1)
\leq n + 2\sqrt{n}$ since $2(u-k)+1 \leq 2u - 1 \leq 2\sqrt{n}$.
-/
@[category research solved, AMS 11]
theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  intro n
  -- Any natural square bounded by `n` satisfies the real bound.
  have hbound : ∀ a : ℕ, a ^ 2 ≤ n → ((a : ℝ) ^ 2) ≤ (n : ℝ) + 2 * Real.sqrt n := by
    intro a ha
    have h1 : (a : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ 2 * Real.sqrt n :=
      mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    exact le_trans h1 (le_add_of_nonneg_right h2)
  set u := Nat.sqrt n
  have hu2 : u ^ 2 ≤ n := Nat.sqrt_le' n
  have hlt : n < (u + 1) ^ 2 := Nat.lt_succ_sqrt n
  have hureal : (u : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg u) (Nat.cast_nonneg n)]
    exact_mod_cast hu2
  -- The remainder `r = n - u ^ 2` lies in `[0, 2 * u]`.
  have hr_le : n - u ^ 2 ≤ 2 * u := by
    have h1 : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    omega
  rcases Nat.even_or_odd (n - u ^ 2) with h | h
  · -- `r` even
    obtain ⟨k, hk⟩ := h
    by_cases hk0 : k = 0
    · -- `r = 0`: take `(u, 0, 0)`
      have hn : n = u ^ 2 := by omega
      refine ⟨u, 0, 0, ?_, ?_, ?_, ?_⟩
      · simpa using hn
      · simpa using hbound u hu2
      · have h0 : (0 : ℕ) ^ 2 ≤ n := by simp
        simpa using hbound 0 h0
      · have h0 : (0 : ℕ) ^ 2 ≤ n := by simp
        simpa using hbound 0 h0
    · -- `r = 2k > 0` even: take `(u + 1, u - k, u - k + 1)`
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_le : k ≤ u := by omega
      set m := u - k with hm
      have hmk : m + k = u := by omega
      have hm_le : m + 1 ≤ u := by omega
      have hsq1 : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
      have hsq2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have hnr : n = u ^ 2 + 2 * k := by omega
      refine ⟨u + 1, m, m + 1, ?_, ?_, ?_, ?_⟩
      · omega
      · -- real bound for `(u + 1) ^ 2`
        have hnat : (u + 1) ^ 2 = n + (2 * m + 1) := by omega
        have hcast : ((u + 1 : ℕ) : ℝ) ^ 2
            = (n : ℝ) + ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hd : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
          have h1 : (2 * m + 1 : ℕ) ≤ 2 * u := by omega
          have h2 : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * u : ℕ) : ℝ) := by exact_mod_cast h1
          have h3 : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
          rw [h3] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_left hureal zero_le_two)
        have hx : ((u + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) + 2 * Real.sqrt n := by
          rw [hcast]
          exact add_le_add_left hd _
        simpa using hx
      · simpa using hbound m
          (le_trans (Nat.pow_le_pow_left (by omega : m ≤ u) 2) hu2)
      · simpa using hbound (m + 1)
          (le_trans (Nat.pow_le_pow_left hm_le 2) hu2)
  · -- `r` odd: `r = 2k + 1`, take `(u, k + 1, k)`
    obtain ⟨k, hk⟩ := h
    have hk_le : k + 1 ≤ u := by omega
    have hsq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    have hnr : n = u ^ 2 + (2 * k + 1) := by omega
    refine ⟨u, k + 1, k, ?_, ?_, ?_, ?_⟩
    · omega
    · simpa using hbound u hu2
    · simpa using hbound (k + 1)
        (le_trans (Nat.pow_le_pow_left hk_le 2) hu2)
    · simpa using hbound k
        (le_trans (Nat.pow_le_pow_left (by omega : k ≤ u) 2) hu2)

end Erdos1148
