import Hopf.Lift

/-!
# Horizontal lifts in the centered Cheeger chart

The lifted pairing recovers the Cheeger metric with scale factor `3/2`. Pulling it
back along the projected chart gives the background chart metric after adding the
constant radial pairing.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

private theorem lift_proj (q u : E) :
    (lift q u).1 + orbit q (lift q u).2 = u :=
  sub_add_cancel _ _

/-- The angular component solves the horizontal moment equation. -/
theorem lift_moment {q : E} (hq : unitSphereProduct q) (u : E) :
    orbitAdj q (lift q u).1 = (2 : ℝ) • (lift q u).2 := by
  have sub (x y : E) : orbitAdj q (x - y) = orbitAdj q x - orbitAdj q y := by
    ext <;> simp only [orbitAdj, add3, cross, Prod.fst_sub, Prod.snd_sub] <;> ring
  change orbitAdj q (u - orbit q (solve3 q (orbitAdj q u))) = _
  rw [sub]
  exact solve3_spec q hq (orbitAdj q u)

theorem lift_tangent {q u : E} (hu : tangentAt q u) : tangentAt q (lift q u).1 := by
  have sub (x y z : Vec) : dot x (y - z) = dot x y - dot x z := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  let a := (lift q u).2
  have ha := orbit_tangent q a
  change dot q.1 (u.1 - (orbit q a).1) = 0 ∧ dot q.2 (u.2 - (orbit q a).2) = 0
  simp only [sub, hu.1, hu.2, ha.1, ha.2, sub_self, and_self]

/-- The ambient primal metric is the weighted pairing of the two horizontal lifts. -/
theorem lift_metric {q : E} (hq : unitSphereProduct q) (u v : E) :
    star q u v = 3/2 * pair (lift q u) (lift q v) := by
  have hor : dot6 (lift q u).1 (orbit q (lift q v).2) =
      2 * dot (lift q u).2 (lift q v).2 := by
    rw [dot6_comm, orbit_adjoint, lift_moment hq]
    change dot (lift q v).2 (scale3 2 (lift q u).2) = _
    rw [dot_scale_right, dot_comm (lift q v).2]
  calc
    star q u v = 3/2 * dot6 (lift q u).1 v := by
      change dot6 (scale6 (3/2) (lift q u).1) v = _
      rw [dot6_comm, dot6_scale_right, dot6_comm v]
    _ = _ := by
      apply congrArg (fun t : ℝ ↦ 3/2 * t)
      calc
        dot6 (lift q u).1 v =
            dot6 (lift q u).1 (add6 (lift q v).1 (orbit q (lift q v).2)) :=
          congrArg (dot6 (lift q u).1) (lift_proj q v).symm
        _ = _ := by rw [dot6_add_right, hor, pair]

private theorem position_unit {p : E} (hp : unitSphereProduct p) (z : E) :
    unitSphereProduct (position p z) :=
  chart_unit p _ hp (proj_tangent hp z)

theorem position_smooth (p : E) : ContDiff ℝ ∞ (position p) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_chart contDiffAt_const (proj p).contDiff.contDiffAt

theorem field_smooth {p : E} (hp : unitSphereProduct p) (u : E) : ContDiff ℝ ∞ (field p u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hq := (position_smooth p).contDiffAt (x := z)
  have hv : ContDiffAt ℝ ∞ (fun y ↦ velocity p y u) z :=
    smooth_velocity contDiffAt_const contDiffAt_id contDiffAt_const
  have ha := smooth_solve3 hq
    (smooth_add3 (smooth_cross hq.fst hv.fst) (smooth_cross hq.snd hv.snd))
    (denominator_pos _ (position_unit hp z)).ne'
  exact (hv.sub (smooth_orbit hq ha)).prodMk ha

/-- Projecting the lifted field recovers the derivative of the actual chart position. -/
theorem field_proj (p u z : E) :
    (field p u z).1 + orbit (position p z) (field p u z).2 = fderiv ℝ (position p) z u := by
  have hs : ContDiffAt ℝ ∞ (chart p) (proj p z) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun y ↦ y) contDiffAt_id
  have hd : HasFDerivAt (position p) (velocity p z) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp z (proj p).hasFDerivAt
  rw [hd.fderiv]
  exact lift_proj _ _

theorem field_perp {p : E} (hp : unitSphereProduct p) (u z : E) :
    tangentAt (position p z) (field p u z).1 :=
  lift_tangent (velocity_tangent hp z u)

theorem field_moment {p : E} (hp : unitSphereProduct p) (u z : E) :
    orbitAdj (position p z) (field p u z).1 = (2 : ℝ) • (field p u z).2 :=
  lift_moment (position_unit hp z) _

theorem field_center {p u : E} (hu : tangentAt p u) : field p u 0 = lift p u := by
  simp only [field, position, velocity, map_zero, chart_zero, ContinuousLinearMap.comp_apply,
    chart_fderiv_zero, proj_eq hu]

theorem field_metric {p : E} (hp : unitSphereProduct p) (z u v : E) :
    chartMetric 0 0 p z u v =
      3/2 * pair (field p u z) (field p v z) + dot6 (radial p u) (radial p v) := by
  rw [chartMetric_apply, chartPair, g_origin]
  exact congrArg (· + dot6 (radial p u) (radial p v)) (lift_metric (position_unit hp z) _ _)

end Hopf.Ambient.Cheeger
