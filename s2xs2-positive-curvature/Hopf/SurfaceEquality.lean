import Hopf.SurfaceMoving
import Hopf.SurfaceVariation
import Hopf.SurfaceSlope

/-!
# The derivatives in the rotation criterion

The motion of the surface realizes the whole sheared frame at its
center. The computation uses one parameter interval on both sides
of zero, with no restriction on the longitude pair.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

open Cheeger Deformation

def angularFrame (x : Param) : Frame ℝ :=
  equatorFrame (belt x) (belt_unit x) (zs_belt x) (zt_belt x)

def variation (t : ℝ) (P : Family) (x a b : Param) : ℝ :=
  16 * (-curl eU eV (entryRate t P a b) x / 2 +
    speedPair (gForm t 0 (belt x)) (speed t P x a) (speed t P x b))

attribute [local irreducible] gForm sectionValue

variable {w : Param → Param}

theorem sheared_eq_moving (x : Param) (hw : ContDiff ℝ ∞ w)
    (t : ℝ) (q : Param) (ht : Admissible t q.2) :
    shearedSurface t (baseCols x w) q =
      18 * (surfaceNum t q.2 (moving x w q) x / surfaceArea t q.2 (moving x w q) x) := by
  rw [← surface_section ht (moving_slice_smooth x hw q) (moving_unit x w q),
    moving_center, d_eU_moving_center x hw, d_eV_moving_center x hw]
  rfl

theorem small_shear_window :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ q in 𝓝 (0 : Param), Admissible t q.2 := by
  obtain ⟨δ,hd,h⟩ := admissible_box
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
  have hn : ContinuousAt (fun q : Param ↦ |q.2|) 0 := continuousAt_snd.abs
  filter_upwards [hn.eventually_lt continuousAt_const (by simpa using hd)] with q hq
  exact h t q.2 (by simpa [Metric.mem_ball] using ht) hq

/-- The angular slopes and quadratic coefficient of the actual sheared section. -/
theorem variation_coefficients :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : Param) {w : Param → Param}, ContDiff ℝ ∞ w →
      verticalSlope (angularFrame x) (liftData w x) t =
        variation t (moving x w) x eU eV ∧
      quadraticValue t (columns (angularFrame x)) =
        variation t (moving x w) x eV eV / 2 := by
  filter_upwards [small_shear_window, shearedSurface_stationary] with t h st
  intro x w hw
  have ht : Admissible t 0 := h.self_of_nhds
  have hn : columns (angularFrame x) ∈ normalFrames :=
    angular_normal _ (belt_unit x) (zs_belt x) (zt_belt x)
  have hz : heightSq (columns (angularFrame x)) = 0 :=
    angular_height _ (belt_unit x) (zs_belt x) (zt_belt x)
  have b : baseCols x w 0 = columns (angularFrame x) := baseCols_zero x w
  have sm := baseCols_smooth x hw
  obtain ⟨h0,hu,hv⟩ := st hn hz sm b (baseCols_frames x hw)
  have hP := (moving_smooth x hw).contDiffAt (x := (0,x))
  have eq := dd_section ht hP (moving_zero x w) (shearedSurface_smooth hn ht sm b)
    (h.mono fun q ha ↦ sheared_eq_moving x hw t q ha)
  rw [← shearedSurface_mixed hn ht sm b (deriv_baseCols x hw),
    ← shearedSurface_quadratic hn ht sm b]
  exact ⟨eq eU eV h0 hu hv, congrArg (· / 2) (eq eV eV h0 hv hv)⟩

end Hopf.Ambient.Surface
