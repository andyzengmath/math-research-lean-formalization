import Hopf.StereographicJet
import Hopf.FlagDifferential
import Hopf.LiftNormal
import Hopf.FlagCoordinates

/-!
# Projection of the background connection

Pair the centered chart connection with a tangent vector by differentiating
the projection of the horizontal lift along a straight coordinate line.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger

private def projectTotal (p : E) (Z : Total) : E := Z.1 + orbit p Z.2

private theorem project_lift (p w : E) : projectTotal p (lift p w) = w :=
  sub_add_cancel _ _

private theorem pair_project {p : E} (hp : unitSphereProduct p) (Z : Total) (n : E) :
    pair Z (lift p (down p n)) = dot6 (projectTotal p Z) n := by
  have hm := lift_moment hp (down p n)
  rw [lift_down hp] at hm
  have add (x y : E) : dot6 (x + y) n = dot6 x n + dot6 y n := by
    rw [dot6_comm _ n, dot6_comm x n, dot6_comm y n]
    exact dot6_add_right _ _ _
  rw [pair, lift_down hp, projectTotal, add, orbit_adjoint, hm]
  change _ = _ + dot Z.2 (scale3 2 _)
  rw [dot_scale_right]

private theorem deriv_orbit {q : ℝ → E} {b : ℝ → Vec} {dq : E} {db : Vec}
    (hq : HasDerivAt q dq 0) (hb : HasDerivAt b db 0) :
    HasDerivAt (fun s ↦ orbit (q s) (b s)) (orbit (q 0) db + orbit dq (b 0)) 0 :=
  (derivCross hb (derivFst hq)).prodMk (derivCross hb (derivSnd hq))

attribute [local irreducible] chartMetric field lift position

private theorem project_field_derivative {p u v : E} (hp : unitSphereProduct p)
    (hu : tangentAt p u) (hv : tangentAt p v) :
    projectTotal p (fderiv ℝ (field p v) 0 u) =
      acceleration p u v - orbit u (lift p v).2 := by
  let Q := fderiv ℝ (field p v) 0 u
  have line : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hY : HasDerivAt (fun s : ℝ ↦ field p v (s • u)) Q 0 :=
    ((field_smooth hp v).differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 line
      (by simp)
  have hq : HasDerivAt (fun s : ℝ ↦ position p (s • u)) u 0 := by
    simpa only [position, proj_eq hu] using chart_center p u
  have he (z : E) : (field p v z).1 + orbit (position p z) (field p v z).2 = velocity p z v := by
    unfold field
    exact project_lift _ _
  have hd := (derivFst hY).fun_add (deriv_orbit hq (derivSnd hY))
  simp only [he, zero_smul, position_center, field_center hv] at hd
  have hvel := velocity_derivative p u v
  rw [proj_eq hu, proj_eq hv] at hvel
  apply eq_sub_of_add_eq
  simpa only [projectTotal, add_assoc] using hd.unique hvel

private theorem project_second {p u v : E} (hp : unitSphereProduct p) (hu : tangentAt p u)
    (hv : tangentAt p v) :
    projectTotal p (second (field p) u v 0) =
      acceleration p u v - (orbit u (lift p v).2 + orbit (lift p v).1 (lift p u).2 +
        orbit p ((1/2 : ℝ) • cross (lift p u).2 (lift p v).2)) := by
  have sub (X Y : Total) : projectTotal p (X - Y) = projectTotal p X - projectTotal p Y := by
    have h (x y : Vec) : orbit p (x - y) = orbit p x - orbit p y := by
      ext <;> simp [orbit, cross] <;> ring
    change (X.1 - Y.1) + orbit p (X.2 - Y.2) = (X.1 + orbit p X.2) - (Y.1 + orbit p Y.2)
    rw [h]
    simp only [sub_eq_add_neg, neg_add_rev]
    ac_rfl
  rw [second, D, sub, project_field_derivative hp hu hv, omega, field_center hu, field_center hv]
  simp only [projectTotal, spin]
  rw [sub_sub, add_assoc]

/-- Tangent pairing of the Christoffel symbol in the centered Cheeger chart. -/
theorem connection_projection {p u v n : E} (hp : unitSphereProduct p) (hu : tangentAt p u)
    (hv : tangentAt p v) (hn : tangentAt p n) :
    let a := (lift p u).2
    let b := (lift p v).2
    let Y := (lift p v).1
    dot6 (gamma (chartMetric 0 0 p) 0 u v) n =
      -dot6 (orbit u b + orbit Y a + orbit p ((1/2 : ℝ) • cross a b)) n := by
  have ht : tangentAt p (connection p u v) :=
    chart_christoffel_tangent 0 0 hp 0 u v ((chartMetric_positive admissible_zero hp).invertible)
  have hd : tangentAt p (down p n) := by
    let b := (1/2 : ℝ) • orbitAdj p n
    have hb := orbit_tangent p b
    change tangentAt p (add6 n (orbit p b))
    simp only [tangentAt, add6, dot_add_right, hn.1, hn.2, hb.1, hb.2, add_zero, and_self]
  have h := residual_orthogonal hp u v (down p n)
  rw [Cheeger.residual, pair_sub, field_center hd, pair_project hp, pair_project hp,
    field_center ht, project_lift] at h
  have hr : dot6 (acceleration p u v) n = 0 := by
    have scale (t : ℝ) (x y : Vec) : dot (t • x) y = t * dot x y := by
      rw [dot_comm _ y, dot_comm x y]
      exact dot_scale_right _ _ _
    simp only [acceleration, dot6, scale, hn.1, hn.2, mul_zero, add_zero]
  dsimp only
  rw [← sub_eq_zero.mp h, project_second hp hu hv]
  exact (dot6_sub_left _ _ _).trans (by rw [hr, zero_sub])

end Hopf.Ambient.Deformation
