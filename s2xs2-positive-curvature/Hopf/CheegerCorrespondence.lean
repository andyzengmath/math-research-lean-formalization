import Hopf.CheegerTorus
import Hopf.CheegerTransport
import Hopf.TorusTangent

/-!
# Transport of common-axis tori and their tangent vectors
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {t s : ℝ}

private theorem transport_flat (ht : 0 ≤ t) (hs : 0 ≤ s) {x : Frame ℝ} (h : OnTorus x) :
    OnTorus (transport ht hs x) := by
  obtain ⟨m, hm, hp, hu, hv⟩ := h
  exact ⟨m, hm, hp, down_aligned s hp (primal_aligned ht hp hu),
    down_aligned s hp (primal_aligned ht hp hv)⟩

theorem transported_torus (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Frame ℝ) :
    OnTorus (transport ht hs x) ↔ OnTorus x := by
  refine ⟨fun h ↦ ?_, transport_flat ht hs⟩
  simpa only [transport_inv] using transport_flat hs ht h

private theorem transport_flat_velocity (ht : 0 ≤ t) (hs : 0 ≤ s)
    {x : ℝ → Frame ℝ} (hx : FrameCurve x) (h : torusVelocity (x 0) (frameSpeed x)) :
    torusVelocity (transport ht hs (x 0)) (frameSpeed (fun r ↦ transport ht hs (x r))) := by
  obtain ⟨y, hy, hz, he, hf⟩ := h
  exact ⟨_, transport_curve ht hs hy, congrArg _ hz, transport_speed ht hs hy hx hz he,
    fun r ↦ transport_flat ht hs (hf r)⟩

theorem transported_velocity (ht : 0 ≤ t) (hs : 0 ≤ s) {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    torusVelocity (transport ht hs (x 0)) (frameSpeed (fun r ↦ transport ht hs (x r))) ↔
      torusVelocity (x 0) (frameSpeed x) := by
  refine ⟨fun h ↦ ?_, transport_flat_velocity ht hs hx⟩
  simpa only [transport_inv] using transport_flat_velocity hs ht (transport_curve ht hs hx) h

def reference {t : ℝ} (ht : 0 ≤ t) : Frame ℝ → Frame ℝ :=
  transport ht (s := 1/2) (by norm_num)

theorem reference_curve (ht : 0 ≤ t) {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    FrameCurve (fun r ↦ reference ht (x r)) :=
  transport_curve ht _ hx

theorem reference_flat (ht : 0 ≤ t) (x : Frame ℝ) : OnTorus (reference ht x) ↔ OnTorus x :=
  transported_torus ht _ x

theorem reference_area_speed (ht : 0 ≤ t) {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    areaSpeed (fun r ↦ reference ht (x r)) = 0 ↔ torusVelocity (x 0) (frameSpeed x) :=
  (areaSpeed_zero_iff_torusVelocity (reference_curve ht hx) ((reference_flat ht _).mpr hz)).trans
    (transported_velocity ht _ hx)

end Hopf.Ambient.Cheeger.Parametric
