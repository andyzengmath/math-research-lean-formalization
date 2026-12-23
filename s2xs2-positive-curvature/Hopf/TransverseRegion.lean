import Hopf.AngularWindow
import Hopf.DirectionalLimit
import Hopf.SlopeRegion

/-!
# Parameters for the full scaled comparison

The flat frame includes an ordered angular basis. Keep the same two rows
of angular coefficients when moving the anchor to zero tilt. The rows,
the scaled displacement and time, and the two intermediate parameters
can all range independently over compact sets.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

abbrev TubeData := Anchor × Columns × Four × ℝ × ℝ × ℝ

def tubeRegion : Set TubeData :=
  anchors ×ˢ closedBall (0 : Columns) 1 ×ˢ angularWindow ×ˢ closedBall (0 : ℝ) 1 ×ˢ timeSquare

def tubeWeight (p : TubeData) : ℝ := tiltSq p.1 + ‖p.2.1‖^2

def tubeExcess (h : ℝ) (p : TubeData) : ℝ :=
  movingExcess (angularData p.1 p.2.2.1) h p.2.2.2.1 p.2.1 p.2.2.2.2

theorem compact_tubeRegion : IsCompact tubeRegion :=
  compact_anchors.prod ((isCompact_closedBall (0 : Columns) 1).prod
    (compact_angularWindow.prod
      ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_Icc.prod isCompact_Icc))))

theorem continuous_tubeWeight : Continuous tubeWeight := by
  have h : Continuous tiltSq :=
    continuous_iff_continuousAt.mpr fun z ↦ (tilt_smooth z).continuousAt
  exact (h.comp continuous_fst).add (continuous_snd.fst.norm.pow 2)

theorem tube_near (p : TubeData) (hp : p ∈ tubeRegion) :
    ∃ q ∈ tubeRegion, tubeWeight q = 0 ∧ ‖p - q‖^2 ≤ 4 * tubeWeight p := by
  rcases p with ⟨z,b,r⟩
  obtain ⟨a, ha, e, d⟩ := equator_anchor (z := z) hp.1
  refine ⟨(a,0,r), ⟨ha, mem_closedBall_self zero_le_one, hp.2.2⟩, ?_, ?_⟩
  · simp [tubeWeight, e]
  · have h : (z,b,r) - (a,(0 : Columns),r) = (z-a,b,(0 : Four × ℝ × ℝ × ℝ)) := by simp
    rw [h, Prod.norm_def, max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
    change max (‖z-a‖^2) (‖(b,(0 : Four × ℝ × ℝ × ℝ))‖^2) ≤ 4 * (tiltSq z + ‖b‖^2)
    rw [Prod.norm_def (b,(0 : Four × ℝ × ℝ × ℝ)), norm_zero, max_eq_left (norm_nonneg b)]
    exact max_le (by linarith [sq_nonneg ‖b‖]) (by linarith [tilt_nonneg z, sq_nonneg ‖b‖])

theorem angular_usable {z : Anchor} (hz : z ∈ anchors) {a : Four} (ha : a ∈ angularWindow) :
    usable (angularData z a) 0 := by
  obtain ⟨x, h, _⟩ := angularData_frame hz ha
  rw [h]
  exact center_usable x

theorem segment_uniform :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ anchors, ∀ a ∈ angularWindow, ∀ w : Columns,
      ‖w‖ < d → goodSegment (angularData z a) w := by
  have k := compact_anchors.prod compact_angularWindow
  have near : ∀ᶠ w in 𝓝 (0 : Columns), ∀ p ∈ anchors ×ˢ angularWindow,
      goodSegment (angularData p.1 p.2) w := by
    apply k.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨x, h, _⟩ := angularData_frame hp.1 hp.2
    let f := fun y : Columns × Anchor × Four ↦ (angularData y.2.1 y.2.2,y.1)
    have c : ContinuousAt f (0,p) :=
      (((smooth_angularData p).comp ((0 : Columns),p) (f := Prod.snd)
        contDiffAt_snd).prodMk contDiffAt_fst).continuousAt
    have e : f (0,p) = (columns x,0) := Prod.ext h rfl
    have m := segment_near x
    rw [← e] at m
    exact c.eventually m
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp near
  exact ⟨d, hd, fun z hz a ha w hw ↦ h (by rwa [dist_zero_right]) (z,a) ⟨hz,ha⟩⟩

end Hopf.Ambient.Deformation
