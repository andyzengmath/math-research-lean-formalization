import Hopf.TorusBound
import Hopf.AreaRank

/-!
# Common axes at noncollinear sphere pairs

At a noncollinear unit pair the normalized cross product supplies a common axis.
Every unit anchor there determines the same orthogonal plane.
-/

namespace Hopf.Ambient.Deformation

open Cheeger

private theorem dot_smul_axis_right (a : ℝ) (u v : Vec) : dot u (a • v) = a * dot u v :=
  dot_scale_right a u v

private theorem dot_scaled_axis (a : ℝ) (u v : Vec) : dot (a • u) v = a * dot u v := by
  rw [dot_comm, dot_smul_axis_right, dot_comm v u]

/-- Normalize the cross product of the two sphere points to obtain a unit anchor. -/
theorem interior_anchor {p : E} (hp : unitSphereProduct p) (hc : |dot p.1 p.2| < 1) :
    ∃ m : Vec, (p, m) ∈ anchors := by
  let c := cross p.1 p.2
  have hpos : 0 < dot c c := calc
    0 < 1 - (dot p.1 p.2) ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hc)
    _ = dot p.1 p.1 * dot p.2 p.2 - (dot p.1 p.2) ^ 2 := by rw [hp.1, hp.2, one_mul]
    _ = dot c c := by dsimp [c, dot, cross]; ring
  have hs := Real.sqrt_pos.mpr hpos
  have hx : dot c p.1 = 0 := by dsimp [c, dot, cross]; ring
  have hy : dot c p.2 = 0 := by dsimp [c, dot, cross]; ring
  refine ⟨(Real.sqrt (dot c c))⁻¹ • c, hp, ?_, ?_, ?_⟩
  · change dot (_ • c) (_ • c) = 1
    rw [dot_scaled_axis, dot_smul_axis_right]
    field_simp [hs.ne']
    nlinarith only [Real.sq_sqrt hpos.le]
  · rw [dot_scaled_axis, hx, mul_zero]
  · rw [dot_scaled_axis, hy, mul_zero]

theorem cross_along_anchor {p : E} {m : Vec} (hm : dot m m = 1) (ha : aligned m p) :
    cross p.1 p.2 = dot m (cross p.1 p.2) • m := by
  have h : dot m m • cross p.1 p.2 =
      dot m (cross p.1 p.2) • m + dot m p.1 • cross m p.2 + dot m p.2 • cross p.1 m := by
    ext <;> simp [cross, dot] <;> ring
  simpa only [hm, ha.1, ha.2, one_smul, zero_smul, add_zero] using h

/-- Each generator of a torus frame is aligned with any anchor over its noncollinear base. -/
theorem aligned_of_interior {x : Frame ℝ} {m : Vec} (hz : (x.p, m) ∈ anchors)
    (hc : |dot x.p.1 x.p.2| < 1) (ht : OnTorus x) :
    aligned m x.u ∧ aligned m x.v := by
  obtain ⟨n, hn, hnp, hnu, hnv⟩ := ht
  have hm := cross_along_anchor hz.2.1 hz.2.2
  have he := hm.symm.trans (cross_along_anchor hn hnp)
  have hphase := phase_unit x.hp hz.2.1 hz.2.2.1 hz.2.2.2
  have hne : dot m (cross x.p.1 x.p.2) ≠ 0 := by
    intro h
    rw [h] at hphase
    nlinarith only [hphase, (sq_lt_one_iff_abs_lt_one _).mpr hc]
  have transfer {w : Vec} (hw : dot n w = 0) : dot m w = 0 := by
    have h := congrArg (fun v : Vec ↦ dot v w) he
    simp only [dot_scaled_axis, hw, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hne
  exact ⟨⟨transfer hnu.1, transfer hnu.2⟩, ⟨transfer hnv.1, transfer hnv.2⟩⟩

end Hopf.Ambient.Deformation
