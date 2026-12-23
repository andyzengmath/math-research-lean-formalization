import Hopf.NormalForm

/-!
# Rank and kernel of the first-deformation Hessian

The six height coordinates give a quotient of the space of frame
velocities. Positivity of the induced form characterizes the velocities
of curves in the zero set, even when the base points are collinear.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

def NormalHessian (t : ℝ) (z : Frame ℝ) : Prop :=
  Symmetric (normalForm t z) ∧ Positive (normalForm t z) ∧
  (∀ u v : Columns, sectionHessian t z u v = normalForm t z (heights u) (heights v)) ∧
  Module.finrank ℝ (frameSpace z) = 12 ∧ Module.finrank ℝ (equatorSpace z) = 6 ∧
  (∀ v : E, liftHeights v ∈ frameSpace z) ∧
  (∀ w ∈ frameSpace z, ∃! v : E, w - liftHeights v ∈ equatorSpace z) ∧
  (∀ w, w ∈ equatorSpace z ↔ equatorVelocity z w) ∧
  (∀ w ∈ frameSpace z, sectionHessian t z w w = 0 ↔ w ∈ equatorSpace z)

attribute [local irreducible] sec sectionHessian normalForm heights heightSq

theorem normalHessian_of_comparison {t β : ℝ} (ht : Admissible t 0) (ht₀ : t ≠ 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) (hb : 0 < β)
    (h : ∀ x : Frame ℝ, columns x ∈ normalFrames → heightBound t β x)
    {z : Frame ℝ} (hz : heightSq (columns z) = 0) : NormalHessian t z := by
  have pos := normalForm_pos ht ht₀ hn hb h hz
  have eq := hessian_factors ht hn hz
  refine ⟨normalForm_symm ht z, pos, eq, finrank_frameSpace z, equator_dimension hz,
    lift_in_frame hz, normal_quotient hz, equatorSpace_iff hz, ?_⟩
  intro w hw
  rw [eq, equatorSpace, Submodule.mem_inf, LinearMap.mem_ker, and_iff_right hw]
  constructor
  · intro e
    by_contra ne
    exact (pos _ ne).ne' e
  · intro e
    rw [e, map_zero]

theorem normal_second_positive {t : ℝ} (ht : Admissible t 0)
    (hn : ∀ z : Frame ℝ, 0 ≤ sec t 0 z) {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : heightSq (columns (x 0)) = 0) (h : NormalHessian t (x 0)) :
    0 < deriv (deriv (fun s ↦ sec t 0 (x s))) 0 ↔
      ¬ equatorVelocity (x 0) (frameSpeed x) := by
  have hw : frameSpeed x ∈ frameSpace (x 0) := mem_frameSpace.mpr ⟨x,hx,rfl,rfl⟩
  rw [(second_normal ht hn hx hz).2, equatorVelocity_iff hz, and_iff_right hw, ← heights_zero]
  refine ⟨fun hp e ↦ ?_, h.2.1 _⟩
  rw [e, map_zero] at hp
  exact (lt_irrefl _ hp)

/-- One time radius and one quantitative lower bound for every equatorial frame. -/
theorem normal_hessian :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ ∀ t : ℝ, |t| < δ → t ≠ 0 → Admissible t 0 ∧
      ∀ z : Frame ℝ, heightSq (columns z) = 0 → NormalHessian t z ∧
        ∀ v : E, β * t^4 * (2 * dot6 v v) ≤
          (frameMass (columns z) + 1) * 18 * normalForm t z v v := by
  obtain ⟨β,d,hb,hd,A⟩ := global_height
  obtain ⟨r,hr,B⟩ := first_deformation
  refine ⟨β, min d r, hb, lt_min hd hr, fun t ht ne ↦ ?_⟩
  obtain ⟨sd,sr⟩ := lt_min_iff.mp ht
  obtain ⟨ha,h⟩ := A t sd
  have hn (x : Frame ℝ) : 0 ≤ sec t 0 x := ((B t sr).2 x).2.1
  exact ⟨ha, fun _ hz ↦ ⟨normalHessian_of_comparison ha ne hn hb h hz,
    normalForm_lower ha hn hb h hz⟩⟩

end Hopf.Ambient.Deformation
