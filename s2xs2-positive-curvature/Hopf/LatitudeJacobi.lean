import Hopf.LatitudeAdapted
import Hopf.LatitudeCovariant
import Hopf.NormalImmersion
import Hopf.SurfaceMoving

/-!
# The Jacobi array and the speed of angular acceleration
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (hor ver immersion)

attribute [local irreducible] metric M gForm chartMetric covariant

variable {t : ℝ} {f : Param → Param}

@[simp] theorem immersion_zero (f : Param → Param) : immersion f 0 = hor := by
  funext y
  simp [immersion]

theorem immersion_smooth (hf : ContDiff ℝ ∞ f) (s : ℝ) : ContDiff ℝ ∞ (immersion f s) :=
  hor.contDiff.add (ver.contDiff.comp (hf.const_smul s))

theorem chart_immersion (f : Param → Param) (s : ℝ) :
    chart ∘ immersion f s = displaced f (s, 0) := by
  funext y
  simp [chart, immersion, hor, ver, displaced]

theorem quiet_shear (x : Param) (f : Param → Param) (s : ℝ) :
    moving x f (s, 0) = chart ∘ immersion f s := by
  rw [chart_immersion]
  funext y
  simp [moving, phase]

private theorem speed_graph (ht : Admissible t 0) (hf : ContDiff ℝ ∞ f) (x i j : Param) :
    HasDerivAt (fun s ↦ covariant t 0 (chart ∘ immersion f s) x i j)
      (speed t (moving x f) x eU i j) 0 := by
  have h := smooth_covariant ht (moving_smooth x hf).contDiffAt (moving_zero x f) i j
    (x := x)
  have hd := ((h.differentiableAt (by simp)).hasFDerivAt.comp (f := fun s : ℝ ↦ (s, (0 : ℝ)))
    0 (hasFDerivAt_prodMk_left 0 0)).hasDerivAt
  change HasDerivAt (fun s : ℝ ↦ covariant t 0 (moving x f (s,0)) x i j)
    (speed t (moving x f) x eU i j) 0 at hd
  simpa only [quiet_shear] using hd

/-- First angular acceleration with the last index lowered on the equatorial torus. -/
theorem jacobi_speed (ht : Admissible t 0) (hf : ContDiff ℝ ∞ f) (x i j z : Param) :
    Normal.jacobi (Normal.coeff (M t)) f x i j z =
      gForm t 0 (belt x) (speed t (moving x f) x eU i j) (vert z) := by
  have hg : ContDiffAt ℝ ∞ (fun s ↦ immersion f s x) 0 := by
    unfold immersion
    fun_prop
  have hA : ContDiffAt ℝ ∞ (fun s ↦ gForm t 0 (chart (immersion f s x))) 0 :=
    smooth_gForm contDiffAt_const contDiffAt_const ((smooth_chart _).comp 0 hg) (unit _)
  have hn : ContDiffAt ℝ ∞ (fun s ↦ d (ver z) chart (immersion f s x)) 0 :=
    (smooth_d (smooth_chart (immersion f 0 x)) (ver z)).comp (g := d (ver z) chart) (0 : ℝ) hg
  have h := (((hA.differentiableAt (by simp)).hasDerivAt.clm_apply
    (speed_graph ht hf x i j)).clm_apply (hn.differentiableAt (by simp)).hasDerivAt)
  have hc : chart ∘ hor = belt := funext chart_hor
  simp only [immersion_zero, hc, chart_hor,
    acceleration_zero ht, d_ver, map_zero, zero_apply, add_zero, zero_add] at h
  have hv := (adapted ht x).hasDerivAt_lowerGraph
    (Eventually.of_forall fun y ↦ hf.contDiffAt (x := y)) i j z
    (differentiableAt_const (ver z)) rfl
  refine hv.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
  dsimp only [Normal.lowerGraph]
  rw [M, baseForm, ← metric]
  exact (covariant_lower ht (immersion_smooth hf s) x i j (ver z)).symm

end Hopf.Ambient.Latitude
