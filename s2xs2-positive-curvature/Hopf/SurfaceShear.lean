import Hopf.SurfaceRegularity
import Hopf.SurfaceTurn

/-!
# Shear derivative of the surface acceleration at the center

On the shear axis the center stays fixed. The acceleration is tangent there for
all sufficiently small shears, and its pairing can be differentiated in the ambient space.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] g gForm chartMetric baseForm perturb

private theorem shear_interval :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 (0 : ℝ), Admissible t r := by
  obtain ⟨δ, hd, h⟩ := admissible_box
  have hu := Metric.ball_mem_nhds (0 : ℝ) hd
  filter_upwards [hu] with t ht
  filter_upwards [hu] with r hr
  exact h t r (by simpa [Metric.mem_ball] using ht) (by simpa [Metric.mem_ball] using hr)

private theorem shear_center (x : Param) (w : Param → Param) (r : ℝ) :
    moving x w (0,r) x = belt x := by simp [displaced]

private theorem shear_derivative {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Param → Y} (h : DifferentiableAt ℝ F 0) :
    HasDerivAt (fun r : ℝ ↦ F (0,r)) (d eV F 0) 0 :=
  (h.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_right (0 : ℝ) 0)).hasDerivAt

private theorem shear_covariant {w : Param → Param} (hw : ContDiff ℝ ∞ w) (x i j : Param)
    {t : ℝ} (ht : Admissible t 0) :
    HasDerivAt (fun r : ℝ ↦ covariant t r (moving x w (0,r)) x i j)
      (speed t (moving x w) x eV i j) 0 :=
  shear_derivative ((smooth_covariant ht (moving_smooth x hw).contDiffAt
    (moving_zero x w) i j).differentiableAt (by simp))

theorem speed_shear_tangent {w : Param → Param} (hw : ContDiff ℝ ∞ w) (x i j : Param) :
    ∀ᶠ t in 𝓝 (0 : ℝ), tangentAt (belt x) (speed t (moving x w) x eV i j) := by
  filter_upwards [shear_interval] with t ht
  have hv := shear_covariant hw x i j ht.self_of_nhds
  have h := (radial (belt x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  apply tangent_of_radial_zero (belt_unit x)
  apply h.unique
  apply (hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq
  filter_upwards [ht] with r hr
  have htan := covariant_tangent hr (moving_unit x w (0,r)) x i j
  rw [shear_center] at htan
  exact radial_zero htan

private theorem shear_column {w : Param → Param} (hw : ContDiff ℝ ∞ w) (x i : Param) :
    HasDerivAt (fun r : ℝ ↦ d i (moving x w (0,r)) x) ((-i.1) • L (belt x)) 0 := by
  have hs := (moving_smooth x hw).contDiffAt (x := (0,x))
  have h := shear_derivative ((fixed_angle (smooth_d_right hs i)).differentiableAt (by simp))
  have he : (fun y ↦ d eV (fun q ↦ moving x w q y) 0) = rotationSpeed x belt :=
    funext (d_eV_moving_external x w)
  rw [d_swap hs, he, d_rotationSpeed ((smooth_belt_at x).differentiableAt (by simp))] at h
  simpa [offset] using h

private theorem shear_hessian {w : Param → Param} (hw : ContDiff ℝ ∞ w) (x i j : Param) :
    HasDerivAt (fun r : ℝ ↦ d i (d j (moving x w (0,r))) x)
      ((-i.1) • L (d j belt x) + (-j.1) • L (d i belt x)) 0 := by
  have hs := (moving_smooth x hw).contDiffAt (x := (0,x))
  have h := shear_derivative ((fixed_angle (smooth_dd_right hs i j)).differentiableAt (by simp))
  have he : (fun y ↦ d eV (fun q ↦ moving x w q y) 0) = rotationSpeed x belt :=
    funext (d_eV_moving_external x w)
  rwa [d_dd_swap hs, he, dd_rotation_center] at h

private def shearSquare (t : ℝ) (p : E) : Form := gForm t 1 p - baseForm t p - perturb t p

private theorem shear_polynomial (t r : ℝ) :
    gForm t r = fun p ↦ baseForm t p + r • perturb t p + r ^ 2 • shearSquare t p := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [shearSquare, add_apply, smul_apply, sub_apply, base_apply, perturb_apply,
    gForm_apply, smul_eq_mul, g, deformed, pTensor]
  ring

private theorem shear_quadratic_rate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b c : Y) :
    HasDerivAt (fun r : ℝ ↦ a + r • b + r ^ 2 • c) b 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const b)).fun_add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).smul_const c)
  simpa using h

private theorem shear_metric (t : ℝ) (p : E) :
    HasDerivAt (fun r ↦ gForm t r p) (perturb t p) 0 := by
  simp_rw [shear_polynomial t]
  exact shear_quadratic_rate _ _ _

private theorem shear_metric_fderiv (t : ℝ) {p : E} (hp : unitSphereProduct p) :
    HasDerivAt (fun r ↦ fderiv ℝ (gForm t r) p) (fderiv ℝ (perturb t) p) 0 := by
  have ha := ((smooth_base_at t hp).differentiableAt (by simp)).hasFDerivAt
  have hb : DifferentiableAt ℝ (perturb t) p :=
    (smooth_perturb contDiffAt_const contDiffAt_id hp).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (gForm t 1) p :=
    (smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id hp).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (shearSquare t) p := (hd.sub ha.differentiableAt).sub hb
  have eq (r : ℝ) : fderiv ℝ (gForm t r) p =
      fderiv ℝ (baseForm t) p + r • fderiv ℝ (perturb t) p + r^2 • fderiv ℝ (shearSquare t) p := by
    rw [shear_polynomial]
    exact ((ha.add (hb.hasFDerivAt.const_smul r)).add (hc.hasFDerivAt.const_smul (r^2))).fderiv
  simp_rw [eq]
  exact shear_quadratic_rate _ _ _

private theorem shear_lower_rate {C : ℝ → MetricDerivative} {A : MetricDerivative}
    {u v : ℝ → E} {b c : E} (hC : HasDerivAt C A 0) (hu : HasDerivAt u b 0)
    (hv : HasDerivAt v c 0) (n : E) :
    HasDerivAt (fun r ↦ lower (C r) (u r) (v r) n)
      (lower A (u 0) (v 0) n + lower (C 0) b (v 0) n + lower (C 0) (u 0) c n) 0 := by
  simp only [lower_apply]
  have hn := hasDerivAt_const (0 : ℝ) n
  have h₁ := ((hC.clm_apply hu).clm_apply hv).clm_apply hn
  have h₂ := ((hC.clm_apply hv).clm_apply hu).clm_apply hn
  have h₃ := ((hC.clm_apply hn).clm_apply hu).clm_apply hv
  apply (((h₁.add h₂).sub h₃).div_const 2).congr_deriv
  simp only [add_apply, map_zero, add_zero]
  ring

private theorem belt_perturb_rate (t : ℝ) (x i : Param) (u v : E) :
    fderiv ℝ (perturb t) (belt x) (d i belt x) u v = 0 := by
  have ha : DifferentiableAt ℝ (perturb t) (belt x) :=
    (smooth_perturb contDiffAt_const contDiffAt_id (belt_unit x)).differentiableAt (by simp)
  rw [← form_derivative ha]
  simp only [perturb_apply]
  apply pTensor_equator_tangent t (belt_unit x) (zs_belt x) (zt_belt x)
  · simp [d_belt, zs, dot, eC]
  · simp [d_belt, zt, dot, eC]

private theorem shear_pair {t : ℝ} {x : Param} {U : ℝ → E} {b : E}
    (hu : HasDerivAt U b 0) (n : E) :
    HasDerivAt (fun r ↦ gForm t r (belt x) (U r) n) (gForm t 0 (belt x) b n) 0 := by
  have h := (((shear_metric t (belt x)).clm_apply hu).clm_apply (hasDerivAt_const (0 : ℝ) n))
  simpa only [perturb_zero t (zs_belt x) (zt_belt x), zero_apply, map_zero, add_zero, zero_add,
    add_apply] using h

private theorem shear_contraction (t : ℝ) (x i j : Param) (n : E) :
    baseForm t (belt x) ((-i.1) • L (d j belt x) + (-j.1) • L (d i belt x)) n +
      (lower (fderiv ℝ (perturb t) (belt x)) (d i belt x) (d j belt x) n +
        lower (fderiv ℝ (baseForm t) (belt x)) ((-i.1) • L (belt x)) (d j belt x) n +
        lower (fderiv ℝ (baseForm t) (belt x)) (d i belt x) ((-j.1) • L (belt x)) n) =
      -i.1 * lowerL t (belt x) (d j belt x) n -
        j.1 * lowerL t (belt x) (d i belt x) n -
        fderiv ℝ (perturb t) (belt x) n (d i belt x) (d j belt x) / 2 := by
  have h := derivative_symm ((smooth_base_at t (belt_unit x)).differentiableAt (by simp))
    (base_symm t)
  simp only [lowerL_form t (belt_unit x), lower_apply, map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul, belt_perturb_rate, h n (L (belt x)) (d j belt x)]
  ring

theorem speed_shear_lower {w : Param → Param} (hw : ContDiff ℝ ∞ w) (x i j : Param)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (n : E), tangentAt (belt x) n →
      gForm t 0 (belt x) (speed t (moving x w) x eV i j) n =
        -i.1 * lowerL t (belt x) (d j belt x) n -
        j.1 * lowerL t (belt x) (d i belt x) n -
        fderiv ℝ (perturb t) (belt x) n (d i belt x) (d j belt x) / 2 := by
  filter_upwards [shear_interval] with t ht
  intro n hn
  have hcov := shear_covariant hw x i j ht.self_of_nhds
  have h₁ := (((shear_metric t (belt x)).clm_apply hcov).clm_apply (hasDerivAt_const (0 : ℝ) n))
  simp only [show ((0,0) : Param) = 0 from rfl, moving_zero,
    covariant_belt ht.self_of_nhds x i j hi hj, map_zero, add_zero, zero_add] at h₁
  have h₂ := shear_pair (t := t) (x := x) (shear_hessian hw x i j) n
  have h₃ := shear_lower_rate (shear_metric_fderiv t (belt_unit x))
    (shear_column hw x i) (shear_column hw x j) n
  apply Eq.trans (h₁.unique ((h₂.fun_add h₃).congr_of_eventuallyEq ?_))
  · simpa only [show ((0,0) : Param) = 0 from rfl, moving_zero, baseForm] using
      shear_contraction t x i j n
  filter_upwards [ht] with r hr
  have hnr : tangentAt (moving x w (0,r) x) n := (shear_center x w r).symm ▸ hn
  simpa only [covariant, shear_center] using
    accel_lower hr (moving_slice_smooth x hw (0,r)) (moving_unit x w (0,r)) x i j hnr

end Hopf.Ambient.Surface
