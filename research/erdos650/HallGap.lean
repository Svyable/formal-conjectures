import Init

set_option autoImplicit false

namespace Erdos650Three

/-- An arithmetic form of the provided Hall-pair estimate. -/
def PairBound (s g : Nat) : Prop := 6*s ≤ g*(g-1)+4

/-- The pair estimate proves Hall's condition for every subset of at most
    eight left vertices. -/
theorem proper_hall {s g : Nat} (hs : s ≤ 8)
    (hpair : PairBound s g) : s ≤ g := by
  unfold PairBound at hpair
  by_cases hsg : s ≤ g
  · exact hsg
  · have hg : g ≤ 7 := by omega
    have hmul : g*(g-1) ≤ 6*g := by
      calc
        g*(g-1) ≤ g*6 := Nat.mul_le_mul_left g (by omega)
        _ = 6*g := Nat.mul_comm g 6
    omega

/-- For a nine-element left set, the entire gap in the pair estimate
    is the single configuration with nine left vertices and eight neighbors. -/
theorem nine_pair_gap {s g : Nat} (hs : s ≤ 9)
    (hpair : PairBound s g) :
    s ≤ g ∨ (s = 9 ∧ g = 8) := by
  unfold PairBound at hpair
  by_cases hlarge : 8 ≤ g
  · by_cases hsg : s ≤ g
    · exact Or.inl hsg
    · exact Or.inr (by omega)
  · left
    have hmul : g*(g-1) ≤ 6*g := by
      calc
        g*(g-1) ≤ g*6 := Nat.mul_le_mul_left g (by omega)
        _ = 6*g := Nat.mul_comm g 6
    omega

/-- The arithmetic estimate alone cannot close the full Hall condition:
    nine left vertices and eight neighbors satisfy it. -/
theorem pair_gap_is_real : PairBound 9 8 ∧ ¬ (9 ≤ 8) := by
  unfold PairBound
  decide

/- CONDITIONAL MATCHING REDUCTION. No missing lemma is assumed as an axiom.

    BLOCKED: prove, for all N and all nine-element A ⊆ [1,N], and all
    real x ≥ 1, that the union of integer multiples of A in
    (x, x + 3*N) has at least nine elements. The supplied pair estimate
    only proves eight in the full-set case; `pair_gap_is_real` demonstrates
    that the pair estimate cannot on its own exclude the (9,8) obstruction.

    Also required for an exact f₃(9) statement: a matching upper bound
    or a complete nine-matching construction with correct quantifiers. -/

#print axioms proper_hall
#print axioms nine_pair_gap
#print axioms pair_gap_is_real

end Erdos650Three
