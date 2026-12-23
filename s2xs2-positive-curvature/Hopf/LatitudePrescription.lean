import Hopf.LatitudeArrays
import Hopf.LatitudeEquator
import Hopf.SurfaceLoweredRate

/-!
# The angular coefficients of the prescribed shear
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Latitude
open Surface
open Normal (hor ver)

attribute [local irreducible] baseForm perturb initial lowerL

private theorem rotation_derivative (x i : Param) :
    vert (d i (rotationField .first) x) = L (d i belt x) := by
  have hd := ((smooth_rotationField .first x).differentiableAt (by simp)).hasFDerivAt
  have hv : d i (fun y ↦ vert (rotationField .first y)) x =
      vert (d i (rotationField .first) x) :=
    DFunLike.congr_fun ((hd.fst.smul_const eC).prodMk (hd.snd.smul_const eC)).fderiv i
  rw [← hv, show (fun y ↦ vert (rotationField .first y)) = orbitBelt from
    funext fun y ↦ (L_belt y).symm, d_orbit]

/-- The lowered covariant derivative of the first rotation in latitude coordinates. -/
theorem normalD_first (t : ℝ) (x i z : Param) :
    Normal.normalD (Normal.coeff (M t) x) i (rotationField .first x)
        (d i (rotationField .first) x) z =
      lowerL t (belt x) (d i belt x) (vert z) := by
  rw [Normal.normalD, add_apply, Normal.U_apply, M,
    pull_lower (smooth_base_at t (unit (hor x))) (base_symm t _),
    dd_mixed, chart_hor, d_hor, d_ver, d_ver, map_zero, zero_apply, zero_add]
  rw [← M, vertical_metric, rotation_derivative, lowerL_form t (belt_unit x), base_apply, L_belt]
  rfl

/-- Only the normal derivative of the perturbation contributes on the equator. -/
theorem shape_first (t : ℝ) (x i j z : Param) :
    Normal.shape (P t) x i j z =
      -fderiv ℝ (perturb t) (belt x) (vert z) (d i belt x) (d j belt x) / 2 := by
  have ha : ContDiffAt ℝ ∞ (perturb t) (chart (hor x)) :=
    smooth_perturb contDiffAt_const contDiffAt_id (unit _)
  have hz := perturb_zero t (zs_belt x) (zt_belt x)
  have hs : Symmetric (perturb t (chart (hor x))) := by
    rw [chart_hor, hz]
    intro a b
    rfl
  have h (k : Param) (a b : E) : fderiv ℝ (perturb t) (belt x) (d k belt x) a b = 0 := by
    rw [perturb_altitude t x (d k belt x)]
    have he : vert (altitude (d k belt x)) = 0 := by simp [d_belt, altitude, vert, zs, zt, eC, dot]
    rw [he, map_zero]
    rfl
  rw [Normal.shape, ContinuousLinearMap.comp_apply, P, pull_lower ha hs,
    chart_hor, d_hor, d_hor, d_ver, hz, lower_apply, h, h]
  simp

/-- The three first variation columns, including the angular correction. -/
theorem prescription (t : ℝ) :
    Normal.D (P t) = fun x ↦ Normal.T (Normal.coeff (M t)) (rotationField .first) x +
      t^2 • W x := by
  funext x
  have alt (z : Param) : altitude (vert z) = z := by
    simp [altitude, vert, zs, zt, eC, dot]
  refine Prod.ext (ContinuousLinearMap.ext fun z ↦ ?_)
    (Prod.ext (ContinuousLinearMap.ext fun z ↦ ?_) (ContinuousLinearMap.ext fun z ↦ ?_))
  all_goals
    simp only [Normal.D, Normal.columns, Normal.T, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, add_apply, smul_apply, smul_eq_mul, zero_apply, shape_first, normalD_first,
      W_uu, W_uv, W_vv]
  · have hu := loweredRate_uu t x (vert z)
    rw [loweredRate, alt] at hu
    simp only [show eU.1 = 1 from rfl] at hu
    linarith only [hu]
  · have hm := loweredRate_uv t x (vert z)
    rw [loweredRate, alt] at hm
    simp only [show eU.1 = 1 from rfl, show eV.1 = 0 from rfl] at hm
    linarith only [hm]
  · have hv := loweredRate_vv t x (vert z)
    rw [loweredRate, alt] at hv
    simp only [show eV.1 = 0 from rfl] at hv
    linarith only [hv]

/-- The complete tangential restriction of the quadratic perturbation on the equator. -/
theorem second_restriction (t : ℝ) (x : Param) :
    let f := rotationField .first x
    Normal.restriction (Q t) eU eU x = (Normal.coeff (M t) x).B f f - t^3 * Real.cos x.2^2 ∧
    Normal.restriction (Q t) eU eV x = 0 ∧ Normal.restriction (Q t) eV eV x = 0 := by
  dsimp only
  simp only [Normal.restriction, Q, pull_apply, chart_hor, d_hor, d_eU_belt, d_eV_belt,
    second_apply, vertical_metric]
  have h := qTerm_equator_entries t (belt x) (belt_unit x) (zs_belt x) (zt_belt x)
  have hc : dot eA (belt x).2 = Real.cos x.2 := by simp [eA, dot, belt]
  simpa only [L_belt, hc, rotationField, AngleRotation.value] using h

end Hopf.Ambient.Latitude
