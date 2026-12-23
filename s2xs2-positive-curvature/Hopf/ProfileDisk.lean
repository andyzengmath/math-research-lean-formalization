import Hopf.ProfilePatch
import Hopf.ProfileLocalInverse
import Hopf.ProfileTube
import Hopf.ProfileEstimates

/-!
# A two-sided smooth tube at all common axes
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube Cheeger.Parametric

variable {L : Lifts} {b : ℝ}

/-- Every oriented base chart gives smooth coordinates for the total plane space at zero. -/
theorem recover_center (h : NormalDirections L) (hb : Window L b)
    {e : OpenPartialHomeomorph Axes Four} (he : AxisChart e) {x : Four} (hx : x ∈ e.target) :
    ∃ l R, Recovered (project hb ∘ locate e) (x,0) l R := by
  let f := project hb ∘ locate e
  obtain ⟨l,hl⟩ := exists_probe (center (e.symm x).val (e.symm x).property)
  have hs := normalized_smooth h hb he hx hl
  have hi := (local_regular h hb he hx hl).2
  have dim : Module.finrank ℝ Parameters = 8 := by
    norm_num [Parameters,Four,Module.finrank_prod]
  have ho := (plane_local hl dim f (x,0) (project_zero _ _) (local_continuous h hb hx)
    hs.self_of_nhds hi).2.self_of_nhds
  obtain ⟨R,hR,hr,hf⟩ := smooth_recovery hs hi ho
  refine ⟨l,R,?_,hs,hR,hr,hf⟩
  change project hb (e.symm x,0) ∈ domain l
  rw [project_zero]
  exact center_domain hl

/-- The tube, including both collinear fibers, is covered by smooth normal charts. -/
theorem disk_radius (h : NormalDirections L) (hb : Window L b) :
    ∃ w : ℝ, 0 < w ∧ ∀ p : Points, ‖p.2‖ < w → ChartAt hb p := by
  apply chart_radius h
  intro z
  obtain ⟨e,hz,he⟩ := axis_chart z
  exact ⟨e,he,hz,recover_center h hb he (e.map_source hz)⟩

structure NormalDisk (hb : Window directions b) (r : ℝ) : Prop where
  size : 0 < r
  bound : r ≤ b
  charts : ∀ p : Points, ‖p.2‖ < r → ChartAt hb p
  open_image : IsOpen (domainTube hb r)
  covers : ∀ P, Flat P → P ∈ domainTube hb r
  fibers : ∀ p q : Points, ‖p.2‖ < r → ‖q.2‖ < r → project hb p = project hb q →
    p = q ∨ p = reversal q

/-- Work with one section on a common disk where all the chart conclusions hold. -/
theorem common_disk (hb : Window directions b) :
    ∃ r d s, NormalDisk hb r ∧ Minimizer (data directions_normal hb) r d s := by
  let : CompactSpace Axes := axes_compact
  obtain ⟨r,d,s,hm⟩ := (data directions_normal hb).minimizing_section
  obtain ⟨w,hw,hc⟩ := disk_radius directions_normal hb
  obtain ⟨a,ha,ho,hi⟩ := normal_tube hb
  let ρ := min (min r b) (min w a)
  have hρ : 0 < ρ := lt_min (lt_min (hm.time.trans_le hm.size) hb.size) (lt_min hw ha)
  have hr : ρ ≤ r ∧ ρ ≤ b := le_min_iff.mp (min_le_left _ _)
  have hv : ρ ≤ w ∧ ρ ≤ a := le_min_iff.mp (min_le_right _ _)
  obtain ⟨δ,_,hm'⟩ := restrict_radius hm hρ hr.1
  refine ⟨ρ,δ,s,⟨hρ,hr.2,fun p hp ↦ hc p (hp.trans_le hv.1),ho ρ hv.2,
    fun _ ↦ flat_inside hb hρ,?_⟩,hm'⟩
  exact fun p q hp hq ↦ hi p q (hp.trans_le hv.2) (hq.trans_le hv.2)

end Hopf.Ambient.Reduction
