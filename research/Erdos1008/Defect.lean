import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
# Pair capacity and the defect of a finite incidence family

These identities apply to the labeled neighborhood model for oriented
`K₂,t`-free bipartite graphs. See the theorem and provenance in `README.md`.
-/

namespace Erdos1008Repair

open Finset

variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]

/-- The number of incidences in a family of columns. -/
def edgeCount (C : β → Finset α) : ℕ := ∑ b, (C b).card

/-- The number of occurrences of left-vertex pairs in all columns. -/
def pairIncidence (C : β → Finset α) : ℕ := ∑ b, (C b).card.choose 2

/-- The number of columns containing a specified pair. -/
def pairLoad (C : β → Finset α) (P : Finset α) : ℕ :=
  (univ.filter fun b => P ⊆ C b).card

/-- The number of empty columns. -/
def emptyCount (C : β → Finset α) : ℕ := (univ.filter fun b => C b = ∅).card

/-- The excess pair cost incurred by columns of degree at least three. -/
def curvature (C : β → Finset α) : ℕ := ∑ b, ((C b).card - 1).choose 2

/-- The number of incidences removed by trimming each column to degree at most two. -/
def trimCost (C : β → Finset α) : ℕ := ∑ b, ((C b).card - 2)

/-- The total number of available pair occurrences at capacity `lam`. -/
def pairCapacity (α : Type*) [Fintype α] (lam : ℕ) : ℕ :=
  lam * (Fintype.card α).choose 2

/-- Unused pair capacity. -/
def capacityDefect (C : β → Finset α) (lam : ℕ) : ℕ :=
  pairCapacity α lam - pairIncidence C

/-- Deficit from the unbalanced extremal edge count. -/
def deficit (C : β → Finset α) (lam : ℕ) : ℕ :=
  Fintype.card β + pairCapacity α lam - edgeCount C

/-- Pair incidences can be counted by columns or by left-vertex pairs. -/
theorem pair_incidence_eq_sum_load (C : β → Finset α) :
    pairIncidence C = ∑ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P := by
  have hp (b : β) :
      ((univ : Finset α).powersetCard 2).filter (fun P => P ⊆ C b) =
        (C b).powersetCard 2 := by
    ext P
    simp [mem_powersetCard, and_comm]
  unfold pairIncidence pairLoad
  simp_rw [← card_powersetCard 2, ← hp]
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- The oriented forbidden-subgraph condition bounds the total pair incidence count. -/
theorem pair_incidence_le_capacity (C : β → Finset α) (lam : ℕ)
    (hcap : ∀ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P ≤ lam) :
    pairIncidence C ≤ pairCapacity α lam := by
  rw [pair_incidence_eq_sum_load]
  calc
    (∑ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P) ≤
        ∑ _P ∈ (univ : Finset α).powersetCard 2, lam := sum_le_sum hcap
    _ = pairCapacity α lam := by
      simp [pairCapacity, card_powersetCard, Nat.mul_comm]

/-- A local version of the defect identity, including degree zero. -/
theorem degree_defect_identity (d : ℕ) :
    1 + d.choose 2 = d + (if d = 0 then 1 else 0) + (d - 1).choose 2 := by
  cases d with
  | zero => simp
  | succ d =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_zero, Nat.succ_sub_one]
      change 1 + (d.choose 1 + d.choose 2) = (d + 1) + d.choose 2
      rw [Nat.choose_one_right]
      omega

/-- Trimming a column to degree two costs no more than its curvature. -/
theorem degree_trim_le_curvature (d : ℕ) : d - 2 ≤ (d - 1).choose 2 := by
  cases d with
  | zero => simp
  | succ d =>
      simp only [Nat.add_sub_cancel]
      cases d with
      | zero => simp
      | succ d =>
          simp only [Nat.choose_succ_succ, Nat.choose_one_right]
          omega

omit [Fintype α] in
/-- Empty columns can be counted by an indicator sum over column labels. -/
theorem empty_count_eq_sum (C : β → Finset α) :
    emptyCount C = ∑ b, if (C b).card = 0 then 1 else 0 := by
  calc
    emptyCount C = ∑ b ∈ univ.filter (fun b => C b = ∅), 1 :=
      card_eq_sum_ones _
    _ = _ := by rw [sum_filter]; simp only [card_eq_zero]

omit [Fintype α] in
/-- The defect identity before unused pair capacity is added. -/
theorem column_defect_identity (C : β → Finset α) :
    Fintype.card β + pairIncidence C = edgeCount C + emptyCount C + curvature C := by
  have h := congrArg (fun f : β → ℕ => ∑ b, f b)
    (funext fun b => degree_defect_identity (C b).card)
  simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one,
    card_univ, ← empty_count_eq_sum C, edgeCount, pairIncidence, curvature] using h

omit [DecidableEq α] [Fintype α] in
/-- The cost of trimming all columns is bounded by the aggregate curvature. -/
theorem trim_deletions_le_curvature (C : β → Finset α) : trimCost C ≤ curvature C := by
  unfold trimCost curvature
  exact sum_le_sum fun b _ => degree_trim_le_curvature (C b).card

/-- The extremal deficit splits into empty columns, curvature and unused pair capacity. -/
theorem defect_decomposition (C : β → Finset α) (lam : ℕ)
    (hcap : ∀ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P ≤ lam) :
    deficit C lam = emptyCount C + curvature C + capacityDefect C lam := by
  have hc := pair_incidence_le_capacity C lam hcap
  have hi := column_defect_identity C
  unfold deficit capacityDefect
  omega

/-- At the maximum edge count every column has degree at most two. -/
theorem extremizer_card_le_two (C : β → Finset α) (lam : ℕ)
    (hcap : ∀ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P ≤ lam)
    (hext : edgeCount C = Fintype.card β + pairCapacity α lam) (b : β) :
    (C b).card ≤ 2 := by
  have hd : deficit C lam = 0 := by simp [deficit, hext]
  have hc := defect_decomposition C lam hcap
  have ht := trim_deletions_le_curvature C
  have hb : (C b).card - 2 ≤ trimCost C := by
    unfold trimCost
    exact single_le_sum (fun c _ => Nat.zero_le ((C c).card - 2)) (mem_univ b)
  omega

/-- At the maximum edge count every column is nonempty. -/
theorem extremizer_nonempty (C : β → Finset α) (lam : ℕ)
    (hcap : ∀ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P ≤ lam)
    (hext : edgeCount C = Fintype.card β + pairCapacity α lam) (b : β) :
    (C b).Nonempty := by
  have hd : deficit C lam = 0 := by simp [deficit, hext]
  have hc := defect_decomposition C lam hcap
  have hz : emptyCount C = 0 := by omega
  by_contra h
  have he : C b = ∅ := not_nonempty_iff_eq_empty.mp h
  have hb : 0 < emptyCount C := by
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, he⟩⟩
  omega

/-- At the threshold number of columns every extremal column is a pair. -/
theorem extremizer_card_eq_two (C : β → Finset α) (lam : ℕ)
    (hcap : ∀ P ∈ (univ : Finset α).powersetCard 2, pairLoad C P ≤ lam)
    (hext : edgeCount C = Fintype.card β + pairCapacity α lam)
    (hsize : Fintype.card β = pairCapacity α lam) (b : β) :
    (C b).card = 2 := by
  have hle := extremizer_card_le_two C lam hcap hext
  have hs : (∑ c, (2 - (C c).card)) = 0 := by
    rw [sum_tsub_distrib univ (fun c _ => hle c)]
    simp only [sum_const, card_univ, Nat.nsmul_eq_mul]
    change Fintype.card β * 2 - edgeCount C = 0
    rw [hext, ← hsize]
    omega
  have hb : 2 - (C b).card ≤ ∑ c, (2 - (C c).card) :=
    single_le_sum (fun c _ => Nat.zero_le (2 - (C c).card)) (mem_univ b)
  have hb' := hle b
  omega

end Erdos1008Repair
