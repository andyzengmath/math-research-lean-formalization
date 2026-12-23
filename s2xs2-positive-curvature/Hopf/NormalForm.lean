import Hopf.SectionSecond

/-!
# The normal form on the six height coordinates

Every vertical lift is an actual frame velocity. The differential
vanishes along equatorial displacements, so symmetry recovers the
full ambient Hessian from its restriction to these six directions.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

/-- The Hessian of sectional curvature on the vertical lifts of the six coordinates. -/
def normalForm (t : ℝ) (z : Frame ℝ) : Form :=
  let L := liftHeights.toContinuousLinearMap
  (((sectionHessian t z).comp L).flip.comp L).flip

attribute [local irreducible] sec heightSq sectionHessian frameMass

theorem normalForm_apply (t : ℝ) (z : Frame ℝ) (u v : E) :
    normalForm t z u v = sectionHessian t z (liftHeights u) (liftHeights v) := rfl

theorem normalForm_symm {t : ℝ} (ht : Admissible t 0) (z : Frame ℝ) :
    Symmetric (normalForm t z) :=
  fun u v ↦ sectionHessian_symm ht z (liftHeights u) (liftHeights v)

theorem hessian_factors {t : ℝ} (ht : Admissible t 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (u v : Columns) :
    sectionHessian t z u v = normalForm t z (heights u) (heights v) := by
  have e (w : Columns) : sectionHessian t z w = sectionHessian t z (liftHeights (heights w)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hessian_fixed ht hn hz
    rw [← heights_zero, map_sub, heights_lift, sub_self]
  rw [normalForm_apply, e u, sectionHessian_symm ht z _ v, e v, sectionHessian_symm ht]

theorem normalForm_lower {t β : ℝ} (ht : Admissible t 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) (hb : 0 < β)
    (h : ∀ x : Frame ℝ, columns x ∈ normalFrames → heightBound t β x)
    {z : Frame ℝ} (hz : heightSq (columns z) = 0) (v : E) :
    β * t^4 * (2 * dot6 v v) ≤ (frameMass (columns z) + 1) * 18 * normalForm t z v v := by
  have k := hessian_lower ht hn hb h hz (lift_in_frame hz v)
  rw [heightSq_eq, heights_lift] at k
  exact k

theorem normalForm_pos {t β : ℝ} (ht : Admissible t 0) (ht₀ : t ≠ 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) (hb : 0 < β)
    (h : ∀ x : Frame ℝ, columns x ∈ normalFrames → heightBound t β x)
    {z : Frame ℝ} (hz : heightSq (columns z) = 0) : Positive (normalForm t z) := by
  intro v hv
  have pv := dot6_self_pos v hv
  have hm := frameMass_pos (columns z)
  have bound := normalForm_lower ht hn hb h hz v
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) bound) (by positivity)

theorem equatorSpace_iff {z : Frame ℝ} (hz : heightSq (columns z) = 0) (w : Columns) :
    w ∈ equatorSpace z ↔ equatorVelocity z w := by
  rw [equatorVelocity_iff hz, equatorSpace, Submodule.mem_inf, LinearMap.mem_ker, heights_zero]

theorem normal_quotient {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    ∀ w ∈ frameSpace z, ∃! v : E, w - liftHeights v ∈ equatorSpace z := by
  intro w hw
  refine ⟨heights w, ⟨(frameSpace z).sub_mem hw (lift_in_frame hz _), ?_⟩, ?_⟩
  · apply LinearMap.mem_ker.mpr
    rw [map_sub, heights_lift, sub_self]
  · intro v hv
    have e := LinearMap.mem_ker.mp hv.2
    rw [map_sub, heights_lift] at e
    exact (sub_eq_zero.mp e).symm

/-- The normal form is evaluated on the actual height velocities of the curve. -/
theorem second_normal {t : ℝ} (ht : Admissible t 0)
    (hn : ∀ z : Frame ℝ, 0 ≤ sec t 0 z) {x : ℝ → Frame ℝ}
    (hx : FrameCurve x) (hz : heightSq (columns (x 0)) = 0) :
    let f := fun s ↦ sec t 0 (x s)
    let v := heights (frameSpeed x)
    deriv f 0 = 0 ∧ deriv (deriv f) 0 = normalForm t (x 0) v v := by
  obtain ⟨e, d⟩ := frame_second ht hn hx hz
  exact ⟨e, d.trans (hessian_factors ht hn hz _ _)⟩

end Hopf.Ambient.Deformation
