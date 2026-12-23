import Hopf.NormalChart
import Hopf.SurfaceLatitude

/-!
# The longitude and latitude map on the product of spheres
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space hor ver)

def chart (y : Space) : E := latitude y.1 y.2

@[simp]
theorem chart_hor (x : Param) : chart (hor x) = belt x := latitude_zero x

theorem unit (y : Space) : unitSphereProduct (chart y) := latitude_unit _ _

theorem smooth_chart (y : Space) : ContDiffAt ℝ ∞ chart y :=
  smooth_latitude contDiffAt_fst contDiffAt_snd

theorem d_hor (x i : Param) : d (hor i) chart (hor x) = d i belt x := by
  have h := ((smooth_chart (hor x)).differentiableAt (by simp)).hasFDerivAt.comp x
    hor.hasFDerivAt
  rw [show chart ∘ hor = belt from funext chart_hor] at h
  exact (DFunLike.congr_fun h.fderiv i).symm

theorem d_ver (x z : Param) : d (ver z) chart (hor x) = vert z := by
  have h := ((smooth_chart (hor x)).differentiableAt (by simp)).hasFDerivAt.comp 0
    (hasFDerivAt_prodMk_right x (0 : Param))
  change HasFDerivAt (latitude x) _ (0 : Param) at h
  exact (DFunLike.congr_fun h.fderiv z).symm.trans (d_latitude_zero x z)

theorem dd_hor (x i j : Param) :
    d (hor i) (d (hor j) chart) (hor x) = d i (d j belt) x := by
  have h := ((smooth_d (smooth_chart (hor x)) (hor j)).differentiableAt
    (by simp)).hasFDerivAt.comp x hor.hasFDerivAt
  rw [show d (hor j) chart ∘ hor = d j belt from funext fun y ↦ d_hor y j] at h
  exact (DFunLike.congr_fun h.fderiv i).symm

theorem dd_mixed (x i z : Param) : d (hor i) (d (ver z) chart) (hor x) = 0 := by
  have h := ((smooth_d (smooth_chart (hor x)) (ver z)).differentiableAt
    (by simp)).hasFDerivAt.comp x hor.hasFDerivAt
  rw [show d (ver z) chart ∘ hor = fun _ ↦ vert z from funext fun y ↦ d_ver y z] at h
  exact (DFunLike.congr_fun h.fderiv i).symm.trans (by simp)

end Hopf.Ambient.Latitude
