import Lean.Elab.Tactic.Omega

/-! Arithmetic path rigidity for escaped seam ownership in an actual Sidon set.
Independent of Mathlib and of any admitted profile or inverse theorem. -/

namespace SeamPath

def Sidon (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Edge (A : List Nat) (N : Nat) where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  ha : a ∈ A
  hb : b ∈ A
  hx : x ∈ A
  hy : y ∈ A
  left : a < x
  step : x < y
  right : y < b
  seam : x + a + N = y + b

theorem gap_unique {A : List Nat} (hS : Sidon A)
    {x y u v : Nat} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hxy : x < y) (_huv : u < v) (h : y + u = v + x) :
    x = u ∧ y = v := by
  rcases hS y hy u hu v hv x hx h with h' | h'
  · exact ⟨h'.2.symm, h'.1⟩
  · omega

theorem same_labels {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (ha : e.a = f.a) (hb : e.b = f.b) :
    e.x = f.x ∧ e.y = f.y := by
  apply gap_unique hS e.hx e.hy f.hx f.hy e.step f.step
  have he := e.seam
  have hf := f.seam
  omega

theorem same_start_left {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (hx : e.x = f.x) (ha : e.a = f.a) :
    e.y = f.y := by
  have he := e.seam
  have hf := f.seam
  have hs : e.y + e.b = f.y + f.b := by omega
  rcases hS e.y e.hy e.b e.hb f.y f.hy f.b f.hb hs with h | h
  · exact h.1
  · have he' := e.right
    have hf' := f.right
    omega

theorem same_start_right {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (hx : e.x = f.x) (hb : e.b = f.b) :
    e.y = f.y := by
  have he := e.seam
  have hf := f.seam
  have hs : e.a + f.y = f.a + e.y := by omega
  rcases hS e.a e.ha f.y f.hy f.a f.ha e.y e.hy hs with h | h
  · exact h.2.symm
  · have he' := e.left
    have he'' := e.step
    omega

theorem same_owner {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (hx : e.x = f.x) (hy : e.y = f.y) :
    e.a = f.a ∧ e.b = f.b := by
  have he := e.seam
  have hf := f.seam
  have hs : e.a + f.b = f.a + e.b := by omega
  rcases hS e.a e.ha f.b f.hb f.a f.ha e.b e.hb hs with h | h
  · exact ⟨h.1, h.2.symm⟩
  · have hl := e.left
    have hm := e.step
    have hr := e.right
    omega

/-- For two paths, total seam length is determined by the two endpoint sums. -/
theorem equal_sums_equal_outer {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f g h : Edge A N) (hef : e.y = f.x) (hgh : g.y = h.x)
    (hL : e.a + f.a = g.a + h.a) (hR : e.b + f.b = g.b + h.b) :
    e.x = g.x ∧ f.y = h.y := by
  have h1 := e.seam
  have h2 := f.seam
  have h3 := g.seam
  have h4 := h.seam
  have s1 := e.step
  have s2 := f.step
  have s3 := g.step
  have s4 := h.step
  exact gap_unique hS e.hx f.hy g.hx h.hy (by omega) (by omega) (by omega)

/-- Two steps with the same left and right label sums cannot be reordered
or rematched to give a different middle vertex. -/
theorem equal_sums_equal_middle {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f g h : Edge A N) (hef : e.y = f.x) (hgh : g.y = h.x)
    (hL : e.a + f.a = g.a + h.a) (hR : e.b + f.b = g.b + h.b) :
    e.y = g.y := by
  obtain ⟨hx, hy⟩ := equal_sums_equal_outer hS e f g h hef hgh hL hR
  rcases hS e.a e.ha f.a f.ha g.a g.ha h.a h.ha hL with hl | hl
  · exact same_start_left hS e g hx hl.1
  · rcases hS e.b e.hb f.b f.hb g.b g.hb h.b h.hb hR with hr | hr
    · exact same_start_right hS e g hx hr.1
    · have hp := same_labels hS e h hl.1 hr.1
      have hs := f.step
      omega

/-- Global injectivity of the two-step signature (left sum, right sum).
No window scale restriction is used. -/
theorem two_step_signature {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f g h : Edge A N) (hef : e.y = f.x) (hgh : g.y = h.x)
    (hL : e.a + f.a = g.a + h.a) (hR : e.b + f.b = g.b + h.b) :
    (e.x = g.x ∧ e.y = g.y ∧ f.y = h.y) ∧
    (e.a = g.a ∧ e.b = g.b) ∧ (f.a = h.a ∧ f.b = h.b) := by
  obtain ⟨hx, hy⟩ := equal_sums_equal_outer hS e f g h hef hgh hL hR
  have hm := equal_sums_equal_middle hS e f g h hef hgh hL hR
  exact ⟨⟨hx, hm, hy⟩, same_owner hS e g hx hm,
    same_owner hS f h (by omega) hy⟩

/-- Even one side's label sum determines the path if its outer vertices
are fixed. In particular a genuine diamond requires distinct sums on BOTH sides. -/
theorem fixed_outer_left_sum {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f g h : Edge A N) (hef : e.y = f.x) (hgh : g.y = h.x)
    (hx : e.x = g.x) (hy : f.y = h.y)
    (hL : e.a + f.a = g.a + h.a) : e.y = g.y := by
  have h1 := e.seam
  have h2 := f.seam
  have h3 := g.seam
  have h4 := h.seam
  apply equal_sums_equal_middle hS e f g h hef hgh hL
  omega

theorem fixed_outer_right_sum {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f g h : Edge A N) (hef : e.y = f.x) (hgh : g.y = h.x)
    (hx : e.x = g.x) (hy : f.y = h.y)
    (hR : e.b + f.b = g.b + h.b) : e.y = g.y := by
  have h1 := e.seam
  have h2 := f.seam
  have h3 := g.seam
  have h4 := h.seam
  apply equal_sums_equal_middle hS e f g h hef hgh ?_ hR
  omega

#print axioms two_step_signature
#print axioms fixed_outer_left_sum
#print axioms fixed_outer_right_sum

theorem same_end_left {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (hy : e.y = f.y) (ha : e.a = f.a) :
    e.x = f.x := by
  have he := e.seam
  have hf := f.seam
  have hs : e.x + f.b = f.x + e.b := by omega
  rcases hS e.x e.hx f.b f.hb f.x f.hx e.b e.hb hs with h | h
  · exact h.1
  · have h1 := e.step
    have h2 := e.right
    omega

theorem same_end_right {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (hy : e.y = f.y) (hb : e.b = f.b) :
    e.x = f.x := by
  have he := e.seam
  have hf := f.seam
  have hs : e.x + e.a = f.x + f.a := by omega
  rcases hS e.x e.hx e.a e.ha f.x f.hx f.a f.ha hs with h | h
  · exact h.1
  · have h1 := e.left
    have h2 := f.left
    omega

/-- A labelled endpoint rectangle forces a genuinely nontrivial bulk four-sum
collision even when all four ownership edges are disjoint. In particular
the maximum positive-diagonal target is absent from the opposite sum. -/
theorem rectangle_four_sum {A : List Nat} {N : Nat} (hS : Sidon A)
    (e11 e12 e21 e22 : Edge A N)
    (ha1 : e11.a = e12.a) (ha2 : e21.a = e22.a)
    (hb1 : e11.b = e21.b) (hb2 : e12.b = e22.b)
    (ha : e11.a ≠ e21.a) (hb : e11.b ≠ e12.b) :
    (e11.y + e22.y + e12.x + e21.x =
      e12.y + e21.y + e11.x + e22.x) ∧
    ∃ t : Nat, (t = e11.y ∨ t = e22.y) ∧
      t ≠ e12.y ∧ t ≠ e21.y ∧ t ≠ e11.x ∧ t ≠ e22.x := by
  have h1 := e11.seam
  have h2 := e12.seam
  have h3 := e21.seam
  have h4 := e22.seam
  refine ⟨by omega, ?_⟩
  have n12 : e11.y ≠ e12.y := by
    intro h
    exact hb (same_owner hS e11 e12 (same_end_left hS e11 e12 h ha1) h).2
  have n13 : e11.y ≠ e21.y := by
    intro h
    exact ha (same_owner hS e11 e21 (same_end_right hS e11 e21 h hb1) h).1
  have n42 : e22.y ≠ e12.y := by
    intro h
    have h' := (same_owner hS e22 e12
      (same_end_right hS e22 e12 h hb2.symm) h).1
    exact ha (by omega)
  have n43 : e22.y ≠ e21.y := by
    intro h
    have h' := (same_owner hS e22 e21
      (same_end_left hS e22 e21 h ha2.symm) h).2
    exact hb (by omega)
  have s1 := e11.step
  have s4 := e22.step
  by_cases h : e22.y ≤ e11.y
  · exact ⟨e11.y, Or.inl rfl, n12, n13, by omega, by omega⟩
  · exact ⟨e22.y, Or.inr rfl, n42, n43, by omega, by omega⟩

/-- Opposite diagonal pairs of a labelled rectangle cannot both form
directed two-step paths (in the specified ordering). -/
theorem rectangle_no_double_path {A : List Nat} {N : Nat} (hS : Sidon A)
    (e11 e12 e21 e22 : Edge A N)
    (ha1 : e11.a = e12.a) (ha2 : e21.a = e22.a)
    (hb1 : e11.b = e21.b) (hb2 : e12.b = e22.b)
    (hb : e11.b ≠ e12.b) (hp : e11.y = e22.x) :
    e12.y ≠ e21.x := by
  intro hq
  have h := two_step_signature hS e11 e22 e12 e21 hp hq (by omega) (by omega)
  exact hb h.2.1.2

#print axioms rectangle_four_sum
#print axioms rectangle_no_double_path

/-- Distinct rows sharing one endpoint label cannot share a lower or upper owner. -/
theorem same_left_disjoint {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (ha : e.a = f.a) (hb : e.b ≠ f.b) :
    e.x ≠ f.x ∧ e.y ≠ f.y := by
  constructor
  · intro hx
    exact hb (same_owner hS e f hx (same_start_left hS e f hx ha)).2
  · intro hy
    exact hb (same_owner hS e f (same_end_left hS e f hy ha) hy).2

theorem same_right_disjoint {A : List Nat} {N : Nat} (hS : Sidon A)
    (e f : Edge A N) (ha : e.a ≠ f.a) (hb : e.b = f.b) :
    e.x ≠ f.x ∧ e.y ≠ f.y := by
  constructor
  · intro hx
    exact ha (same_owner hS e f hx (same_start_right hS e f hx hb)).1
  · intro hy
    exact ha (same_owner hS e f (same_end_right hS e f hy hb) hy).1

/-- A rectangle permits at most one cancellation between the two sides of
its four-sum equality: cross-diagonal same-coordinate matches are excluded
by the disjointness lemmas; the only remaining possibilities are internal
directed chains, which cannot occur on both diagonals in either order. -/
theorem rectangle_no_both_chains {A : List Nat} {N : Nat} (hS : Sidon A)
    (e11 e12 e21 e22 : Edge A N)
    (ha1 : e11.a = e12.a) (ha2 : e21.a = e22.a)
    (hb1 : e11.b = e21.b) (hb2 : e12.b = e22.b)
    (ha : e11.a ≠ e21.a) (hb : e11.b ≠ e12.b) :
    ¬ ((e11.y = e22.x ∨ e22.y = e11.x) ∧
      (e12.y = e21.x ∨ e21.y = e12.x)) := by
  rintro ⟨hp | hp, hq | hq⟩
  · exact rectangle_no_double_path hS e11 e12 e21 e22 ha1 ha2 hb1 hb2 hb hp hq
  · have h := two_step_signature hS e11 e22 e21 e12 hp hq (by omega) (by omega)
    exact ha h.2.1.1
  · have h := two_step_signature hS e22 e11 e12 e21 hp hq (by omega) (by omega)
    exact ha (by have hh := h.2.1.1; omega)
  · have h := two_step_signature hS e22 e11 e21 e12 hp hq (by omega) (by omega)
    exact hb (by have hh := h.2.1.2; omega)

#print axioms same_left_disjoint
#print axioms same_right_disjoint
#print axioms rectangle_no_both_chains

end SeamPath
