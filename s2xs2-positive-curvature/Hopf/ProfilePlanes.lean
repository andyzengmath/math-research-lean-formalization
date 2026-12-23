import Hopf.ProfileData
import Hopf.CheegerFamily

/-!
# Common axes of unoriented flat tangent planes
-/

noncomputable section

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Cheeger.Parametric

/-- The unoriented plane of the angular difference and sum at an anchor. -/
def anchorPlane (z : ↥anchors) : Plane := plane (center z.val z.property)

private theorem plane_angular {x : Frame ℝ} {m : Vec} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v) :
    plane x = plane (angularFrame (x.p, m) ⟨x.hp, hm, hp⟩) := by
  obtain ⟨a, b, c, d, he, hf, hd⟩ := angular_basis hm hp hu hv
  exact plane_eq_iff.mpr ⟨rfl, a, b, c, d, hd, he, hf⟩

private theorem anchorPlane_angular (z : ↥anchors) :
    anchorPlane z = plane (angularFrame z.val z.property) :=
  plane_angular (x := center z.val z.property) z.property.2.1 z.property.2.2
    (center_aligned z.property).1 (center_aligned z.property).2

theorem anchorPlane_iff (P : Plane) : Flat P ↔ ∃ z : ↥anchors, anchorPlane z = P := by
  obtain ⟨x, rfl⟩ := plane_surjective P
  constructor
  · intro h
    obtain ⟨m, hm, hp, hu, hv⟩ := (flat_iff x).mp h
    let z : ↥anchors := ⟨(x.p, m), x.hp, hm, hp⟩
    exact ⟨z, (anchorPlane_angular z).trans (plane_angular hm hp hu hv).symm⟩
  · rintro ⟨z, h⟩
    rw [← h]
    exact (flat_iff _).mpr (center_flat z.property)

private theorem angular_axes {p : E} {m n : Vec}
    (hm : (p, m) ∈ anchors) (hn : (p, n) ∈ anchors) :
    plane (angularFrame (p, m) hm) = plane (angularFrame (p, n) hn) ↔
      m = n ∨ m = -n := by
  constructor
  · intro h
    obtain ⟨_, a, b, _, _, _, hu, _⟩ := plane_eq_iff.mp h.symm
    have hcross : cross n p.1 = a • cross m p.1 := by
      have e := congrArg Prod.fst hu
      change cross n p.1 = a • cross m p.1 + b • (0 : Vec) at e
      simpa using e
    have ho : dot (cross p.1 n) m = 0 := calc
      dot (cross p.1 n) m = -dot m (cross n p.1) := by simp only [cross, dot]; ring
      _ = 0 := by rw [hcross]; simp [dot, cross]; ring
    let k := dot n m
    have hs : k • n = m := by
      have e := orthogonal_expansion hm.1.1 hn.2.1
        ((dot_comm _ _).trans hn.2.2.1) ((dot_comm _ _).trans hm.2.2.1)
      simpa only [ho, zero_smul, add_zero] using e
    have d (v w : Vec) : dot v (k • w) = k * dot v w := dot_scale_right _ _ _
    have hk : k^2 = 1 := calc
      k^2 = dot (k • n) (k • n) := by
        rw [d, dot_comm (k • n) n, d, hn.2.1]
        ring
      _ = 1 := by rw [hs]; exact hm.2.1
    rcases sq_eq_one_iff.mp hk with h | h
    · left
      simpa [h] using hs.symm
    · right
      simpa [h] using hs.symm
  · rintro (rfl | rfl)
    · rfl
    · refine plane_eq_iff.mpr ⟨rfl, -1, 0, 0, -1, by norm_num, ?_, ?_⟩
      all_goals
        ext <;> simp [angularFrame, torusFrame, torusU, torusV, cross, zero3] <;> ring

/-- Reversing the common unit axis gives the only ambiguity at a fixed base point. -/
theorem anchorPlane_eq (z w : ↥anchors) :
    anchorPlane z = anchorPlane w ↔
      z.val.1 = w.val.1 ∧ (z.val.2 = w.val.2 ∨ z.val.2 = -w.val.2) := by
  obtain ⟨⟨p, m⟩, hm⟩ := z
  obtain ⟨⟨q, n⟩, hn⟩ := w
  rw [anchorPlane_angular, anchorPlane_angular]
  change plane (angularFrame (p, m) hm) = plane (angularFrame (q, n) hn) ↔
    p = q ∧ (m = n ∨ m = -n)
  constructor
  · intro h
    have hp : p = q := congrArg Plane.p h
    subst q
    exact ⟨rfl, (angular_axes hm hn).mp h⟩
  · rintro ⟨rfl, h⟩
    exact (angular_axes hm hn).mpr h

theorem anchorPlane_continuous : Continuous anchorPlane := by
  apply plane_continuous.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun z : ↥anchors ↦ origin z.val)
  exact (continuous_iff_continuousAt.mpr fun z ↦ (origin_smooth z).continuousAt).comp
    continuous_subtypeVal

end Hopf.Ambient.Reduction
