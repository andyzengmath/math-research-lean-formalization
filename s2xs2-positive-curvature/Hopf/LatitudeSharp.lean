import Hopf.LatitudeCoefficients

/-!
# The first two coefficients of the sheared sectional curvature
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Cheeger Deformation
open Normal (Motion point)

/-- Twice sectional curvature after applying the ambient plane shear. -/
def sharp (t : ℝ) (x : Param) (v : Motion) (r : ℝ) : ℝ :=
  sheared t r (graphCols x v) / 9

def first (t : ℝ) (x : Param) (v : Motion) : ℝ := deriv (sharp t x v) 0

def second (t : ℝ) (x : Param) (v : Motion) : ℝ := deriv (deriv (sharp t x v)) 0 / 2

attribute [local irreducible] sheared sec graphCols linearValue quadraticValue verticalSlope

theorem sharp_section (t : ℝ) {r : ℝ} (hr : |r| < 1) (x : Param) (v : Motion)
    (hn : Nonpolar (point x v)) :
    sharp t x v r = 2 * sec t r (phi r (frame x v hn)) := by
  rw [sharp, graphCols]
  change curve t (frame x v hn) r / 9 = _
  rw [curve_eq _ _ hr]
  ring

theorem first_eq (t : ℝ) (x : Param) :
    first t x = fun v ↦ linearValue t (graphCols x v) / 9 := by
  funext v
  unfold first sharp linearValue
  rw [deriv_div_const]

theorem second_eq (t : ℝ) (x : Param) :
    second t x = fun v ↦ quadraticValue t (graphCols x v) / 9 := by
  funext v
  let c := fun r ↦ sheared t r (graphCols x v)
  have eq : deriv (sharp t x v) = fun r ↦ deriv c r / 9 :=
    funext fun _ ↦ deriv_div_const (c := c) 9
  rw [second, eq, deriv_div_const, quadraticValue]
  change deriv (deriv c) 0 / 9 / 2 = deriv (deriv c) 0 / 2 / 9
  ring

theorem first_derivative {t : ℝ} (ht : Admissible t 0) (x : Param) (v : Motion) :
    fderiv ℝ (first t x) 0 v = verticalSlope (angularFrame x) (heightsMap v) t / 9 := by
  have h : ContDiffAt ℝ ∞ (linearValue t) (graphCols x 0) :=
    (graphCols_zero x).symm ▸ linear_smooth_at ht (angularFrame x)
  have he := (h.differentiableAt (by simp)).hasFDerivAt.comp 0
    ((smooth_graphCols x).differentiable (by simp) 0).hasFDerivAt
  rw [first_eq]
  simp only [div_eq_mul_inv]
  have eq := (he.mul_const (9 : ℝ)⁻¹).fderiv
  simp only [Function.comp_def] at eq
  have dv : fderiv ℝ (graphCols x) 0 v = liftHeights (heightsMap v) :=
    derivative_graphCols x v
  rw [eq, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, dv, graphCols_zero, mul_comm]
  rw [verticalSlope, shearSlope]

/-- Equation (sharp) on the whole product of equators in Section 6. -/
theorem sharp_coefficients :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : Param, first t x 0 = 0 ∧
      (∀ v, fderiv ℝ (first t x) 0 v = bStar t x v) ∧ second t x 0 = I t x := by
  filter_upwards [equatorial_linear, small_shear_window] with t hz ht
  intro x
  have he : heightSq (columns (angularFrame x)) = 0 := angular_height _ _ _ _
  refine ⟨?_, fun v ↦ ?_, ?_⟩
  · simp only [first_eq, graphCols_zero, hz _ he, zero_div]
  · rw [first_derivative ht.self_of_nhds, (coefficients ht x v).1]
    ring
  · simp only [second_eq, graphCols_zero, (coefficients ht x 0).2]
    ring

end Hopf.Ambient.Latitude
