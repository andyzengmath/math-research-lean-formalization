import Hopf.CheegerMetric
import Hopf.Section

/-!
# The centered chart for the whole Cheeger family

The constant radial term has coefficient 2/3 so that the chart at parameter 1/2
scales to the chart for the background metric, including its two radial entries.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

def centered (t : ℝ) (p z : E) : Form :=
  (metric t (position p z)).bilinearComp (velocity p z) (velocity p z) +
    (2/3 : ℝ) • euclidean.bilinearComp (radial p) (radial p)

theorem centered_apply (t : ℝ) (p z u v : E) :
    centered t p z u v = metric t (position p z) (velocity p z u) (velocity p z v) +
      2/3 * dot6 (radial p u) (radial p v) := rfl

theorem centered_symm {t : ℝ} (ht : 0 ≤ t) (p z : E) : Symmetric (centered t p z) := by
  intro u v
  rw [centered_apply, metric_symm ht, dot6_comm, centered_apply]

theorem centered_tangent (t : ℝ) {p z u v : E} (hz : tangentAt p z)
    (hu : tangentAt p u) (hv : tangentAt p v) :
    centered t p z u v =
      metric t (chart p z) (fderiv ℝ (chart p) z u) (fderiv ℝ (chart p) z v) := by
  simp only [centered_apply, position, velocity, ContinuousLinearMap.comp_apply,
    proj_eq hz, proj_eq hu, proj_eq hv, radial_zero hu]
  simp [dot6, dot]

theorem centered_zero (t : ℝ) (p u v : E) :
    centered t p 0 u v =
      metric t p (proj p u) (proj p v) + 2/3 * dot6 (radial p u) (radial p v) := by
  simp only [centered_apply, position, velocity, ContinuousLinearMap.comp_apply, map_zero,
    chart_zero, chart_fderiv_zero]

theorem centered_at (t : ℝ) {p u v : E} (hu : tangentAt p u) (hv : tangentAt p v) :
    centered t p 0 u v = metric t p u v := by
  rw [centered_zero, proj_eq hu, proj_eq hv, radial_zero hu]
  simp [dot6, dot]

theorem centered_pos {t : ℝ} (ht : 0 ≤ t) (p : E) : Positive (centered t p 0) := by
  intro u hu
  rw [centered_zero]
  by_cases hr : radial p u = 0
  · simpa [proj_apply, hr, dot6, dot] using metric_pos ht p u hu
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos (by norm_num) (dot6_self_pos _ hr))
  by_cases hv : proj p u = 0
  · simp [hv]
  exact (metric_pos ht _ _ hv).le

theorem smooth_centered {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {t : X → ℝ} {p z : X → E} (ht : ContDiffAt ℝ ∞ t x)
    (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x) (hx : 0 ≤ t x) :
    ContDiffAt ℝ ∞ (fun y ↦ centered (t y) (p y) (z y)) x := by
  have hq := smooth_chart hp (smooth_proj hp hz)
  have hm := smooth_metric ht hq hx
  apply smooth_operator
  apply smooth_operator
  simp only [centered_apply]
  have hs := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (x, (0 : E)))
  have hv := smooth_velocity hp.fst' hz.fst' hs
  have h₁ := (smooth_radial hp.fst' hs).fst' (y := (0 : E))
  have h₂ := smooth_radial hp.fst'.fst' (contDiffAt_snd (p := ((x, (0 : E)), (0 : E))))
  exact ((hm.fst'.fst'.clm_apply hv.fst').clm_apply
    (smooth_velocity hp.fst'.fst' hz.fst'.fst' contDiffAt_snd)).add
    (contDiffAt_const.mul
      ((smooth_dot h₁.fst h₂.fst).add (smooth_dot h₁.snd h₂.snd)))

theorem centered_smooth {t : ℝ} (ht : 0 ≤ t) (p : E) : ContDiff ℝ ∞ (centered t p) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    smooth_centered contDiffAt_const contDiffAt_const contDiffAt_id ht

theorem centered_radial (t : ℝ) {p : E} (hp : unitSphereProduct p) (z u v : E) :
    centered t p z u (radial p v) = 2/3 * dot6 (radial p u) (radial p v) := by
  rw [centered_apply, radial_radial hp, velocity, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, proj_radial hp, map_zero, map_zero, zero_add]

theorem centered_connection {t : ℝ} (ht : 0 ≤ t) {p : E} (hp : unitSphereProduct p)
    (z u v : E) (hi : (centered t p z).IsInvertible) :
    tangentAt p (gamma (centered t p) z u v) := by
  let H := centered t p
  let G := gamma H z u v
  have hd := (centered_smooth ht p).differentiable (by simp)
  have slot (w a : E) : fderiv ℝ H z w a (radial p G) = 0 := by
    rw [← form_derivative (hd z)]
    simp_rw [centered_radial t hp]
    rw [fderiv_const_apply, zero_apply]
  have constant : H ∘ proj p = H := by
    funext y
    simp only [Function.comp_apply, H, centered, position, velocity, proj_eq (proj_tangent hp y)]
  have dir : fderiv ℝ H z (radial p G) = 0 := by
    have h := (hd (proj p z)).hasFDerivAt.comp z (proj p).hasFDerivAt
    rw [constant] at h
    rw [h.fderiv, ContinuousLinearMap.comp_apply, proj_radial hp, map_zero]
  have hv : H z G (radial p G) = 0 := by
    change H z (christoffel (H z) (fderiv ℝ H z) u v) (radial p G) = 0
    rw [christoffel_lower hi, lower_apply, slot, slot, dir, zero_apply, zero_apply]
    norm_num
  rw [centered_radial t hp] at hv
  apply tangent_of_radial_zero hp
  by_contra hn
  exact (mul_pos (by norm_num : (0 : ℝ) < 2/3) (dot6_self_pos _ hn)).ne' hv

end Hopf.Ambient.Cheeger.Parametric
