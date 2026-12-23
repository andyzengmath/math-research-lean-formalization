import Hopf.CheegerRotation

/-!
# Differential of the action and isometry on horizontal vectors

At (p,R) the angular speed is in left coordinates. The fiber action by S takes
(p,R) to (Sp,RS⁻¹), hence acts by the same rotation on each velocity component.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {R S : End3} {t : ℝ} {p : E}

def actionDerivative (R : End3) (p : E) (X : Total) : E := turn R (projection p X)

def rightLift (t : ℝ) (R : End3) (p u : E) : Total := horizontal t p (turn R.inverse u)

theorem action_derivative {A : ℝ → End3} {w : Vec} {c : ℝ → E} {v : E}
    (ha : angularPath A R w) (hc : HasDerivAt c v 0) :
    HasDerivAt (fun s ↦ turn (A s) (c s)) (actionDerivative R (c 0) (v, w)) 0 := by
  have dx := (ContinuousLinearMap.fst ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt 0 hc
  have dy := (ContinuousLinearMap.snd ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt 0 hc
  have component {f : ℝ → Vec} {u : Vec} (h : HasDerivAt f u 0) :
      HasDerivAt (fun s ↦ A s (f s)) (R (u + cross w (f 0))) 0 := by
    apply (ha.2.2.clm_apply h).congr_deriv
    rw [ha.2.1, map_add, add_comm]
    rfl
  exact (component dx).prodMk (component dy)

theorem action_derivative_tangent (hR : Rotation3 R) {X : Total} (hu : tangentAt p X.1) :
    tangentAt (turn R p) (actionDerivative R p X) := by
  have ho := orbit_tangent p X.2
  exact turn_tangent hR ⟨(dot_add_right _ _ _).trans (by rw [hu.1, ho.1, add_zero]),
    (dot_add_right _ _ _).trans (by rw [hu.2, ho.2, add_zero])⟩

theorem kernel_action (hR : Rotation3 R) (p : E) (X : Total) :
    actionDerivative R p X = 0 ↔ ∃ w, X = vertical p w := by
  rw [← projection_kernel, actionDerivative]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e, map_zero]⟩
  simpa only [turn_left hR, map_zero] using congrArg (turn R.inverse) e

theorem action_rightLift (hR : Rotation3 R) (ht : 0 ≤ t) (p u : E) :
    actionDerivative R p (rightLift t R p u) = u := by
  rw [actionDerivative, rightLift, projection_horizontal ht, turn_right hR]

theorem rightLift_tangent (hR : Rotation3 R) (ht : 0 ≤ t) {u : E}
    (hu : tangentAt (turn R p) u) : tangentAt p (rightLift t R p u).1 := by
  have h := turn_tangent (rotation_inverse hR) hu
  rw [turn_left hR] at h
  exact primal_tangent ht h

theorem rightLift_horizontal (ht : 0 < t) (R : End3) (p u : E) (w : Vec) :
    upstairs t (rightLift t R p u) (vertical p w) = 0 :=
  (horizontal_iff ht _ _).mpr rfl w

theorem rightLift_isometry (hR : Rotation3 R) (ht : 0 < t) (p u v : E) :
    upstairs t (rightLift t R p u) (rightLift t R p v) = metric t (turn R p) u v := by
  rw [rightLift, rightLift, horizontal_metric ht]
  have h := turn_metric (rotation_inverse hR) ht.le (turn R p) u v
  rwa [turn_left hR] at h

theorem rightLift_unique (hR : Rotation3 R) (ht : 0 < t) {u : E} {X : Total}
    (hh : ∀ b, upstairs t X (vertical p b) = 0) (he : actionDerivative R p X = u) :
    X = rightLift t R p u := by
  apply horizontal_unique ht hh
  rw [← he, actionDerivative, turn_left hR]

theorem left_translation {A : ℝ → End3} {w : Vec} (hS : Rotation3 S) (ha : angularPath A R w) :
    angularPath (fun s ↦ S.comp (A s)) (S.comp R) w := by
  refine ⟨fun s ↦ rotation_comp hS (ha.1 s), by simp only [ha.2.1], ?_⟩
  have h := (hasDerivAt_const (0 : ℝ) S).clm_comp ha.2.2
  exact h.congr_deriv (by ext <;> simp)

theorem right_translation {A : ℝ → End3} {w : Vec} (hS : Rotation3 S) (ha : angularPath A R w) :
    angularPath (fun s ↦ (A s).comp S.inverse) (R.comp S.inverse) (S w) := by
  refine ⟨fun s ↦ rotation_comp (ha.1 s) (rotation_inverse hS), by simp only [ha.2.1], ?_⟩
  apply (ha.2.2.clm_comp (hasDerivAt_const (0 : ℝ) S.inverse)).congr_deriv
  apply ContinuousLinearMap.ext
  intro x
  simp
  change R (cross w (S.inverse x)) = R (S.inverse (cross (S w) x))
  rw [← (rotation_inverse hS).oriented, (rotation_invertible hS).inverse_apply_self]

theorem fiber_action (hS : Rotation3 S) (R : End3) (p : E) :
    turn (R.comp S.inverse) (turn S p) = turn R p :=
  congrArg (turn R) (turn_left hS p)

theorem fiber_transitive (hR : Rotation3 R) (hS : Rotation3 S) {q : E}
    (e : turn R p = turn S q) :
    ∃ T : End3, Rotation3 T ∧ q = turn T p ∧ S = R.comp T.inverse := by
  let T := S.inverse.comp R
  have ht := rotation_comp (rotation_inverse hS) hR
  refine ⟨T, ht, (turn_left hS q).symm.trans (congrArg (turn S.inverse) e.symm), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have h : S (T (T.inverse x)) = R (T.inverse x) := rotation_right hS _
  rw [rotation_right ht] at h
  exact h

theorem fiber_isometry (hS : Rotation3 S) (t : ℝ) (X Y : Total) :
    upstairs t (turn S X.1, S X.2) (turn S Y.1, S Y.2) = upstairs t X Y := by
  rw [upstairs, turn_inner hS, hS.isometry, upstairs]

end Hopf.Ambient.Cheeger.Parametric
