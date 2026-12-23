import Hopf.SurfacePull
import Hopf.SurfaceFlux

/-!
# Vertical derivatives of the angular perturbation

At each point of the equatorial torus, the two normal heights pick out the components of
a vertical velocity. The angular entries then split into the lowered rotation derivative
and the corresponding column of the correction.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Surface

attribute [local irreducible] perturb lowerL baseForm

private theorem height_vert (a : Param) (u v : ℝ) :
    height (vert a) u v = a.1 * u + a.2 * v := by
  simp [height, vert, zs, zt, eC, dot]

private theorem lowerL_height (t : ℝ) (x a : Param) (u : E) :
    height (vert a) (lowerL t (belt x) u (Ns (belt x))) (lowerL t (belt x) u (Nt (belt x))) =
      lowerL t (belt x) u (vert a) := by
  have hv : vert a = a.1 • Ns (belt x) + a.2 • Nt (belt x) := by
    ext <;> simp [vert, Ns, Nt, sub3, scale3, zero3, eC]
  rw [height_vert, hv]
  simp only [lowerL_form t (belt_unit x), map_add, map_smul, smul_eq_mul]
  ring

private theorem correction_columns (x : Param) :
    let c := correction (belt x)
    let a := angleW (x.2 - x.1)
    (c.xs.v = 4 * a.xs.v ∧ c.xt.v = 4 * a.xt.v) ∧
      (c.ys.v = 4 * a.ys.v ∧ c.yt.v = 4 * a.yt.v) ∧
      (c.zs.v = 4 * a.zs.v ∧ c.zt.v = 4 * a.zt.v) := by
  have h := angleW_values (x.2 - x.1)
  simp only [angleColumnValues, Prod.mk.injEq] at h
  obtain ⟨⟨hxs, hxt⟩, ⟨hys, hyt⟩, hzs, hzt⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [correction, dot_belt, cross_belt, Rotation.fourW, Rotation.constant,
      Rotation.jet_mul, Rotation.jet_sub, Rotation.jet_neg, Rotation.jet_num, Rotation.jet_add,
      hxs, hxt, hys, hyt, hzs, hzt] <;> ring

private theorem perturb_moving (t : ℝ) (x : Param) {U V : E → E}
    (hU : ContDiffAt ℝ ∞ U (belt x)) (hV : ContDiffAt ℝ ∞ V (belt x)) (n : E) :
    fderiv ℝ (perturb t) (belt x) n (U (belt x)) (V (belt x)) =
      fderiv ℝ (fun y ↦ pTensor t y (U y) (V y)) (belt x) n := by
  have ha : ContDiffAt ℝ ∞ (perturb t) (belt x) :=
    smooth_perturb contDiffAt_const contDiffAt_id (belt_unit x)
  rw [pTensor_moving t (belt_unit x) (zs_belt x) (zt_belt x) hU hV,
    ← form_derivative (ha.differentiableAt (by simp))]
  simp only [perturb_apply]

theorem perturb_uu (t : ℝ) (w : Param → Param) (x : Param) :
    fderiv ℝ (perturb t) (belt x) (vert (w x)) (d eU belt x) (d eU belt x) =
      -2 * (2 * lowerL t (belt x) (d eU belt x) (vert (w x)) + t^2 * shapeX angleW w x) := by
  have hu := (koszul_fields_smooth (belt x)).1
  obtain ⟨hs, ht⟩ := (correction_columns x).1
  rw [d_eU_belt, perturb_moving t x hu hu, fderiv_pTensor_uu t _ _ (belt_unit x)
    (zs_belt x) (zt_belt x), lowerL_height, height_vert, hs, ht, shapeX]
  ring

theorem perturb_uv (t : ℝ) (w : Param → Param) (x : Param) :
    fderiv ℝ (perturb t) (belt x) (vert (w x)) (d eU belt x) (d eV belt x) =
      -2 * (lowerL t (belt x) (d eV belt x) (vert (w x)) + t^2 * shapeY angleW w x) := by
  obtain ⟨hu, hv, _⟩ := koszul_fields_smooth (belt x)
  obtain ⟨hs, ht⟩ := (correction_columns x).2.1
  rw [d_eU_belt, d_eV_belt, perturb_moving t x hu hv, fderiv_pTensor_uv t _ _ (belt_unit x)
    (zs_belt x) (zt_belt x), lowerL_height, height_vert, hs, ht, shapeY]
  ring

theorem perturb_vv (t : ℝ) (w : Param → Param) (x : Param) :
    fderiv ℝ (perturb t) (belt x) (vert (w x)) (d eV belt x) (d eV belt x) =
      -2 * (t^2 * shapeZ angleW w x) := by
  have hv := (koszul_fields_smooth (belt x)).2.1
  obtain ⟨hs, ht⟩ := (correction_columns x).2.2
  rw [d_eV_belt, perturb_moving t x hv hv, fderiv_pTensor_vv t _ _ (belt_unit x)
    (zs_belt x) (zt_belt x), height_vert, hs, ht, shapeZ]
  ring

end Hopf.Ambient.Surface
