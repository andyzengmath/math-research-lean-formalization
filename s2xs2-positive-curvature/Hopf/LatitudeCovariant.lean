import Hopf.LatitudeBasis
import Hopf.LatitudeMetric
import Hopf.SurfaceRegularity

/-!
# Lowering accelerations in the two coordinate systems
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space)

attribute [local irreducible] gForm chartMetric

theorem smooth_comp {Y : Param → Space} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (chart ∘ Y) :=
  (contDiff_iff_contDiffAt.mpr smooth_chart).comp hy

theorem column_comp {Y : Param → Space} (hy : ContDiff ℝ ∞ Y) (x i : Param) :
    d i (chart ∘ Y) x = d (d i Y x) chart (Y x) :=
  d_chain ((smooth_chart _).differentiableAt (by simp)) (hy.differentiable (by simp) x) i

/-- The normal and tangential slots agree before imposing a graph condition on Y. -/
theorem covariant_lower {t r : ℝ} (ht : Admissible t r) {Y : Param → Space}
    (hy : ContDiff ℝ ∞ Y) (x i j : Param) (n : Space) :
    gForm t r (chart (Y x)) (covariant t r (chart ∘ Y) x i j) (d n chart (Y x)) =
      metric t r (Y x) (d i (d j Y) x) n +
      Normal.lowered (d i Y x) (d j Y x) (fderiv ℝ (metric t r) (Y x)) n := by
  have h := accel_lower ht (smooth_comp hy) (fun y ↦ unit (Y y)) x i j (tangent (Y x) n)
  have hg : ContDiffAt ℝ ∞ (gForm t r) (chart (Y x)) :=
    smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id (unit _)
  have hs : Symmetric (gForm t r (chart (Y x))) := by
    intro u v
    rw [gForm_apply, gForm_apply, g_symm]
  refine h.trans ?_
  rw [column_comp hy, column_comp hy,
    dd_chain (smooth_chart _) hy.contDiffAt, metric, pull_lower hg hs, pull_apply,
    d_d (smooth_chart _), map_add, add_apply, Function.comp_apply]
  rw [add_assoc, add_left_comm]
  rfl

end Hopf.Ambient.Latitude
