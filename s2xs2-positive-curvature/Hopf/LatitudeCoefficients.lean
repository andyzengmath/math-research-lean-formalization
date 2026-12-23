import Hopf.LatitudeCurvature
import Hopf.LatitudeFrames
import Hopf.LatitudeNormalize
import Hopf.LatitudeParameters
import Hopf.LatitudePolarization
import Hopf.LatitudeTranslation

/-!
# The translated coefficients in the sheared plane coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Cheeger Deformation
open Normal (Motion point slope taylor)

attribute [local irreducible] sectionValue graphCols metric path bStar I

/-- Change the ordered generators of the sheared frame to the affine graph basis.
The surface test is normalized as eighteen times sectional curvature. -/
theorem shear_path {t : ℝ} (ht : ∀ᶠ q in 𝓝 (0 : Param), Admissible t q.2)
    (x : Param) (v : Motion) :
    shearedSurface t (baseCols x (Normal.affine x v)) =ᶠ[𝓝 0]
      fun q ↦ 9 * path t x (parameters x v q) := by
  filter_upwards [ht, regular_parameters x v] with q ha hn
  rw [shearedSurface, ← graphCols_ray, graphCols, shear_section t q.2 x _ hn.1 hn.2.1,
    path, Normal.path, varied_eq]
  have h := F_eq ha x (parameters x v q).1 hn.2.2
  rw [show (parameters x v q).2 = q.2 from rfl, h, ← mul_assoc]
  norm_num [parameters]

private theorem mixed {t : ℝ} (ht : Admissible t 0) (x : Param) (v : Motion) :
    taylor (path t x) (d eU (parameters x v) 0 + d eV (parameters x v) 0) -
      taylor (path t x) (d eU (parameters x v) 0) -
      taylor (path t x) (d eV (parameters x v) 0) = bStar t x v ∧
    taylor (path t x) (d eV (parameters x v) 0) = I t x := by
  have du : d eU (parameters x v) 0 = (v,0) := by simp [d_parameters, eU]
  have dv : d eV (parameters x v) 0 = (-slope (rotationField .first x),1) := by
    simp [d_parameters, eV]
  simp only [du, dv, Prod.mk_add_mk, zero_add, translated ht, one_smul, zero_smul,
    add_assoc, neg_add_cancel, add_zero, bStar_zero, map_zero]
  constructor <;> ring

/-- Identify the mixed derivative and half the pure second derivative with the
two coefficients in Proposition 5.1, for every transverse velocity. -/
theorem coefficients {t : ℝ} (ht : ∀ᶠ q in 𝓝 (0 : Param), Admissible t q.2)
    (x : Param) (v : Motion) :
    verticalSlope (angularFrame x) (heightsMap v) t = 9 * bStar t x v ∧
    quadraticValue t (columns (angularFrame x)) = 9 * I t x := by
  have ha : Admissible t 0 := ht.self_of_nhds
  obtain ⟨hs,hz,hc⟩ := critical ha x
  obtain ⟨a,b⟩ := polarization hs hz hc (smooth_parameters x v) (parameters_zero x v)
    (shear_path ht x v)
  have hn : columns (angularFrame x) ∈ normalFrames := angular_normal _ _ _ _
  have h₀ : baseCols x (Normal.affine x v) 0 = columns (angularFrame x) := baseCols_zero x _
  have hf := Normal.smooth_affine x v
  have sm := baseCols_smooth x hf
  have hd := deriv_baseCols x hf
  rw [← heights_jet, Normal.jet_affine] at hd
  rw [shearedSurface_mixed hn ha sm h₀ hd, (mixed ha x v).1] at a
  rw [shearedSurface_quadratic hn ha sm h₀, (mixed ha x v).2] at b
  exact ⟨a,b⟩

end Hopf.Ambient.Latitude
