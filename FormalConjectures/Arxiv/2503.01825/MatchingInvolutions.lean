import FormalConjecturesUtil

namespace SchrijverRainbowPath.Research

variable {V C B : Type*}

/-- A symmetric relation with exactly one neighbor at each vertex
induces an involution, given a choice of its unique neighbor. -/
theorem matching_involution (R : V → V → Prop) (s : V → V)
    (sym : ∀ {v w}, R v w → R w v)
    (edge : ∀ v, R v (s v))
    (unique : ∀ v w, R v w → w = s v) :
    Function.Involutive s := by
  intro v
  exact (unique (s v) v (sym (edge v))).symm

/-- Looplessness makes the matching involution fixed-point-free. -/
theorem matching_no_fixed_point (R : V → V → Prop) (s : V → V)
    (edge : ∀ v, R v (s v)) (loopless : ∀ v, ¬ R v v) :
    ∀ v, s v ≠ v := by
  intro v h
  exact loopless v (h ▸ edge v)

/-- Restricting a family of matchings along an injective color map
preserves involutions, looplessness, and distinct neighbors. -/
theorem restrict_matching_colors (s : C → V → V) (e : B → C)
    (he : Function.Injective e)
    (hi : ∀ c, Function.Involutive (s c))
    (hf : ∀ c v, s c v ≠ v)
    (hd : ∀ v, Function.Injective (fun c => s c v)) :
    (∀ b, Function.Involutive (s (e b))) ∧
    (∀ b v, s (e b) v ≠ v) ∧
    (∀ v, Function.Injective (fun b => s (e b) v)) := by
  refine ⟨fun b => hi (e b), fun b v => hf (e b) v, ?_⟩
  intro v b₁ b₂ h
  exact he (hd v h)

/-- An injective relabeling preserves the distinctness of path colors. -/
theorem lift_path_colors {I : Type*} (p : I → B) (e : B → C)
    (hp : Function.Injective p) (he : Function.Injective e) :
    Function.Injective (e ∘ p) :=
  he.comp hp

end SchrijverRainbowPath.Research
