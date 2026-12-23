import Hopf.SurfaceMixedCurl

/-!
# The quadratic shear coefficient at all angular frames
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] gForm baseForm perturb lieForm lowerL initial

theorem normal_first : normalField (rotationField .first) = orbitBelt := by
  funext y
  exact (L_belt y).symm

private theorem rate_smooth {N : Param → E} {A : E → Form} {x : Param}
    (hs : ContDiffAt ℝ ∞ A (belt x)) (hn : ContDiffAt ℝ ∞ N x) (i j : Param) :
    ContDiffAt ℝ ∞ (pullRate A N i j) x := by
  have hb := smooth_belt_at x
  have hg := hs.comp x hb
  have h := (hs.fderiv_right (m := ∞) (by simp)).comp x hb
  have u := smooth_d hb i
  have v := smooth_d hb j
  exact ((((h.clm_apply hn).clm_apply u).clm_apply v).add
    ((hg.clm_apply (smooth_d hn i)).clm_apply v)).add
    ((hg.clm_apply u).clm_apply (smooth_d hn j))

private theorem orbit_perturb_uv (t : ℝ) (y : Param) :
    pullRate (perturb t) orbitBelt eU eV y =
      -2 * (d eV (innerL t orbitBelt) y / 2 + t^2 * shapeY angleW (rotationField .first) y) := by
  rw [innerL_orbit, pullRate_perturb, ← normal_first]
  change fderiv ℝ (perturb t) (belt y) (vert (rotationField .first y)) _ _ = _
  rw [perturb_uv]
  unfold normalField
  ring

private theorem orbit_perturb_vv (t : ℝ) (y : Param) :
    pullRate (perturb t) orbitBelt eV eV y =
      -2 * (t^2 * shapeZ angleW (rotationField .first) y) := by
  rw [pullRate_perturb, ← normal_first]
  exact perturb_vv t (rotationField .first) y

private theorem orbit_pull_vv (t : ℝ) (y : Param) :
    pullRate (lieForm t) orbitBelt eV eV y =
      2 * d eV (crossEntry (lieForm t) orbitBelt eV) y -
        2 * normalShape t (rotationField .first) eV eV y := by
  rw [pullRate_eq ((smooth_lie_at t (belt y)).differentiableAt (by simp)) (lie_symmetric t)
    ((smooth_orbitBelt y).differentiableAt (by simp)), normalShape, normal_first, ← two_mul]

private theorem q_belt (t : ℝ) (y : Param) :
    qTerm t (belt y) (d eU belt y) (d eU belt y) =
      innerL t orbitBelt y - t^3 * Real.cos y.2 ^ 2 ∧
    qTerm t (belt y) (d eU belt y) (d eV belt y) = 0 ∧
    qTerm t (belt y) (d eV belt y) (d eV belt y) = 0 := by
  have h : dot eA (belt y).2 = Real.cos y.2 := by simp [dot, eA, belt]
  simp only [d_eU_belt, d_eV_belt, innerL, orbitBelt, base_apply, ← h]
  exact qTerm_equator_entries t _ (belt_unit y) (zs_belt y) (zt_belt y)

def shearFlux : Param → ℝ :=
  flux2 (shapeY angleW (rotationField .first)) (shapeZ angleW (rotationField .first))

/-- Half the second derivative. The remaining expression has no derivatives
of the lowered rotation field. -/
theorem quadratic_curl (t : ℝ) (x : Param) {w : Param → Param} (hw : ContDiff ℝ ∞ w) :
    curl eU eV (entryRate t (moving x w) eV eV) x / 2 =
      -2 * normalShape t (rotationField .first) eV eV x + 4 * t^2 * shearFlux x -
        t^3 * d eV (d eV (fun y : Param ↦ Real.cos y.2 ^ 2)) x := by
  have h := smooth_metricOn ((moving_smooth x hw).contDiffAt (x := (0,x))) (moving_zero x w) t
  have hs (i j : Param) : ContDiffAt ℝ ∞ (entryRate t (moving x w) eV eV i j) x :=
    fixed_parameter (smooth_dd_left (h i j) eV eV)
  have hf := smooth_rotationField .first x
  have ho := smooth_orbitBelt x
  have hl := smooth_lie_at t (belt x)
  have hr := rate_smooth hl ho
  have hc := smooth_crossEntry hl ho
  have hp := rate_smooth (show ContDiffAt ℝ ∞ (perturb t) (belt x) from
    smooth_perturb contDiffAt_const contDiffAt_id (belt_unit x)) ho eU eU
  have hP : ContDiffAt ℝ ∞ (fun y ↦ 2 * crossEntry (lieForm t) orbitBelt eU y -
      pullRate (perturb t) orbitBelt eU eU y) x := (contDiffAt_const.mul (hc eU)).sub hp
  have hV : ContDiffAt ℝ ∞ (fun y : Param ↦ Real.cos y.2 ^ 2) x := by fun_prop
  rw [curl_eq_angularCurl, div_eq_inv_mul, ← angularCurl_scale _ (hs eU eU) (hs eU eV) (hs eV eV)]
  refine Eq.trans ?_ (angularCurl_second t (hr eU eU) (hr eU eV) (hc eV) (smooth_innerL t ho)
    (smooth_shapeY_W hf) (smooth_shapeZ_W hf) (normalShape_smooth t hf eV eV) hP hV)
  congr 1
  · funext y
    rw [← div_eq_inv_mul, shear_entry t x hw, (q_belt t y).1, show eU.1 = 1 from rfl]
    ring
  · funext y
    rw [← div_eq_inv_mul, shear_entry t x hw, (q_belt t y).2.1, orbit_perturb_uv,
      show eU.1 = 1 from rfl, show eV.1 = 0 from rfl]
    ring
  · funext y
    rw [← div_eq_inv_mul, shear_entry t x hw, (q_belt t y).2.2, orbit_perturb_vv, orbit_pull_vv,
      show eV.1 = 0 from rfl]
    ring

end Hopf.Ambient.Surface
