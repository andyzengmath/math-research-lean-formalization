import Hopf.RealMetric
import Hopf.Analysis

/-!
# Linear maps for metrics on a fixed real space

The metric is curried, so raising a covector is application of the inverse
linear map. In finite dimension strict positivity suffices for this inverse.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

abbrev Covector := E →L[ℝ] ℝ
abbrev Form := E →L[ℝ] Covector
abbrev Connection := E →L[ℝ] E →L[ℝ] E

/-- Bundle a symmetric family of linear functionals as a continuous bilinear form. -/
def bundle (f : E → E → ℝ) (hs : ∀ u v, f u v = f v u)
    (ha : ∀ u v w, f u (v + w) = f u v + f u w)
    (hm : ∀ u v (a : ℝ), f u (a • v) = a * f u v) : Form :=
  let b := LinearMap.mk₂ ℝ f
    (by intro u v w; rw [hs, ha, hs w u, hs w v])
    (by intro a u v; rw [hs, hm, hs v u, smul_eq_mul])
    ha (fun a u v ↦ hm u v a)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

def Symmetric (A : Form) : Prop := ∀ u v, A u v = A v u
def Positive (A : Form) : Prop := ∀ u, u ≠ 0 → 0 < A u u

theorem Positive.invertible {A : Form} (h : Positive A) : A.IsInvertible := by
  have hi : Function.Injective A := by
    intro u v huv
    by_contra hne
    have pos := h (u - v) (sub_ne_zero.mpr hne)
    rw [map_sub A, huv, sub_self] at pos
    exact lt_irrefl _ pos
  have hrank : Module.finrank ℝ E = Module.finrank ℝ Covector := by
    calc
      _ = Module.finrank ℝ (E →ₗ[ℝ] ℝ) := Subspace.dual_finrank_eq.symm
      _ = _ := LinearMap.toContinuousLinearMap.finrank_eq
  let e := LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi hrank
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem apply_inverse {A : Form} (h : A.IsInvertible) (b : Covector) : A (A.inverse b) = b := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

section Smooth
variable {X U V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] {x : X}

/-- Recover the family of linear maps by differentiating evaluation at zero. -/
theorem smooth_operator {F : X → U →L[ℝ] V}
    (h : ContDiffAt ℝ ∞ (fun z : X × U ↦ F z.1 z.2) (x, 0)) :
    ContDiffAt ℝ ∞ F x := by
  let f := fun y u ↦ F y u
  have he : ContDiffAt ℝ ∞ (Function.uncurry f) (x, 0) := h
  have hD := he.fderiv (g := fun _ ↦ (0 : U)) (m := ∞) contDiffAt_const (by simp)
  simpa only [f, ContinuousLinearMap.fderiv] using hD

end Smooth

def gForm (t r : ℝ) (p : E) : Form :=
  bundle (g t r p) (g_symm t r p) (g_add t r p) (g_smul t r p)

theorem gForm_apply (t r : ℝ) (p u v : E) : gForm t r p u v = g t r p u v := rfl

/-- A common parameter neighborhood in which all ambient forms are positive. -/
def Admissible (t r : ℝ) : Prop := ∀ p, unitSphereProduct p → Positive (gForm t r p)

theorem admissible_box :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| < δ → |r| < δ → Admissible t r :=
  g_uniform_positive

end Hopf.Ambient
