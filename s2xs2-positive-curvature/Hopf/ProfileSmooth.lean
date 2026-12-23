import Hopf.ProfileLocal

/-!
# Smoothness in a neighborhood of the zero section
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

variable {L : Lifts} {b : ℝ} {e : OpenPartialHomeomorph Axes Four} {x : Four}

/-- The normalized plane map is smooth on a neighborhood in all eight parameters. -/
theorem normalized_smooth (h : NormalDirections L) (hb : Window L b)
    (he : AxisChart e) (hx : x ∈ e.target) {l : Probe}
    (hl : calibrates l (center (e.symm x).val (e.symm x).property)) :
    Tube.SmoothNear (coordinates l ∘ (project hb ∘ locate e)) (x,0) := by
  let g := displaced L ∘ locate e
  have hw : ∀ᶠ p : Parameters in 𝓝 (x,0), ‖p.2‖ < b :=
    continuousAt_snd.norm.eventually (Iio_mem_nhds (by simpa using hb.size))
  have eq : localColumns hb e =ᶠ[𝓝 (x,(0 : Four))] g := hw.mono
    (fun p hp ↦ frame_eq hb (p := locate e p) hp)
  have heq := (local_coordinates h hb hx hl).trans (eq.fun_comp (normalize l))
  have hm : minor l (g (x,0)) ≠ 0 := by
    rw [← eq.eq_of_nhds,local_zero]
    exact ne_zero_of_eq_one (calibrated_minor hl)
  have hc := (local_smooth h hb he hx).continuousAt.congr eq
  have hn := ((minor_smooth l).continuous.continuousAt.comp hc).eventually_ne hm
  filter_upwards [continuousAt_fst.eventually (e.open_target.eventually_mem hx), hw, hn,
    heq.eventuallyEq_nhds] with p hp hw' hn' heq'
  have hs : ContDiffAt ℝ ∞ (fun q : Parameters ↦ (e.symm q.1).val) p :=
    (he.1 p.1 hp).comp p contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ g p := h.shift_smooth hs contDiffAt_snd (e.symm p.1).property
    (hb.valid _ _ hw')
  exact ((normalize_smooth hn').comp p hg).congr_of_eventuallyEq heq'

end Hopf.Ambient.Reduction
