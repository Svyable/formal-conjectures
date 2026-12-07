import FormalConjecturesUtil

namespace SchrijverRainbowPath.Research

/-- Abstract induction isolates the exact extension step. P n means that
every instance of degree n+1 has the required rainbow path. -/
theorem degree_induction (P : ℕ → Prop) (base : P 0)
    (step : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact step n ih

/-- In a least failing degree, the preceding degree succeeds. -/
theorem predecessor_of_least_failure (P : ℕ → Prop) (n : ℕ)
    (h : ∀ j < n + 1, P j) : P n := by
  exact h n (Nat.lt_succ_self n)

/-- Two distinct released colors cannot both belong to a singleton set. -/
theorem two_released_colors {α : Type*} {a b c : α}
    (hab : a ≠ b) (ha : a = c) (hb : b = c) : False := by
  exact hab (ha.trans hb.symm)

end SchrijverRainbowPath.Research
