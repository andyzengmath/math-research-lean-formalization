import Hopf.Analysis

/-! # Naturality of the coordinate Lie bracket along a constraint set -/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A velocity realized at zero by a path contained in the constraint set. -/
def throughSet (s : Set X) (x v : X) : Prop :=
  ∃ a : ℝ → X, a 0 = x ∧ HasDerivAt a v 0 ∧ ∀ r, a r ∈ s

/-- The Lie bracket in linear coordinates. -/
def fieldBracket (U V : X → X) (x : X) : X :=
  fderiv ℝ V x (U x) - fderiv ℝ U x (V x)

/-- Differentiate a relation along a path on which it holds. -/
private theorem related_deriv {s : Set X} {x w : X} {f : X → Y} {V : X → X} {B : Y → Y}
    (hf : ContDiffAt ℝ ∞ f x) (hv : DifferentiableAt ℝ V x) (hb : DifferentiableAt ℝ B (f x))
    (tw : throughSet s x w) (eb : ∀ q ∈ s, B (f q) = fderiv ℝ f q (V q)) :
    fderiv ℝ B (f x) (fderiv ℝ f x w) =
      fderiv ℝ (fderiv ℝ f) x w (V x) + fderiv ℝ f x (fderiv ℝ V x w) := by
  obtain ⟨a, rfl, h, ha⟩ := tw
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (a 0) := hf.fderiv_right (by simp)
  have df := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h
  have lhs := hb.hasFDerivAt.comp_hasDerivAt 0 df
  have rhs := ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h).clm_apply
    (hv.hasFDerivAt.comp_hasDerivAt 0 h)
  have eqn : B ∘ (f ∘ a) = fun r ↦ fderiv ℝ f (a r) (V (a r)) :=
    funext fun r ↦ eb (a r) (ha r)
  rw [eqn] at lhs
  exact lhs.unique rhs

/-- Fields related on a set have related brackets at points with realized field velocities. -/
theorem naturality {s : Set X} {x : X} {f : X → Y} {U V : X → X} {A B : Y → Y}
    (hf : ContDiffAt ℝ ∞ f x) (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (ha : DifferentiableAt ℝ A (f x)) (hb : DifferentiableAt ℝ B (f x))
    (tu : throughSet s x (U x)) (tv : throughSet s x (V x))
    (ea : ∀ q ∈ s, A (f q) = fderiv ℝ f q (U q))
    (eb : ∀ q ∈ s, B (f q) = fderiv ℝ f q (V q)) :
    fieldBracket A B (f x) = fderiv ℝ f x (fieldBracket U V x) := by
  have hx : x ∈ s := by
    obtain ⟨a, rfl, _, hs⟩ := tu
    exact hs 0
  rw [fieldBracket, fieldBracket, ea x hx, eb x hx, related_deriv hf hv hb tu eb,
    related_deriv hf hu ha tv ea, hf.isSymmSndFDerivAt (by simp) (U x) (V x), map_sub,
    add_sub_add_left_eq_sub]

/-- The bracket along a set is independent of the chosen differentiable ambient extensions. -/
theorem fieldBracket_congr {s : Set X} {x : X} {U V A B : X → X}
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    (tu : throughSet s x (U x)) (tv : throughSet s x (V x))
    (ea : ∀ q ∈ s, A q = U q) (eb : ∀ q ∈ s, B q = V q) :
    fieldBracket A B x = fieldBracket U V x := by
  simpa using naturality (f := id) contDiffAt_id hu hv ha hb tu tv
    (by simpa using ea) (by simpa using eb)

end Hopf.Ambient.Cheeger.Parametric
