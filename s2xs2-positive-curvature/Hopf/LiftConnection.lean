import Hopf.Constraints
import Hopf.LiftMetric
import Hopf.LiftSplitting
import Hopf.Moving
import Hopf.Sheared

/-!
# The tangential part of the moving derivative

The lift represents the chart metric up to a constant radial summand.
Its skew derivative is vertical. Pairing the moving derivative with a
lift therefore gives the Christoffel symbol of the first kind.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

attribute [local irreducible] chartMetric gForm field position

abbrev connection (p : E) := gamma (chartMetric 0 0 p) 0

def residual (p u v : E) : Total :=
  second (field p) u v 0 - field p (connection p u v) 0

theorem field_derivatives {p : E} (hp : unitSphereProduct p) (u v z : E) :
    let X := field p u z
    let W := field p v z
    let B := second (field p) u v z
    B - second (field p) v u z =
      vertical (position p z) (twist (omega (field p) u) (omega (field p) v) u v z) ∧
    (∀ a : Vec, pair B (vertical (position p z) a) = dot (defect X W) a) ∧
    dot (position p z).1 B.1.1 = -dot X.1.1 W.1.1 ∧
    dot (position p z).2 B.1.2 = -dot X.1.2 W.1.2 :=
  lift_derivatives (position p) (field p) (position_smooth p) (field_smooth hp)
    (field_proj p) (field_perp hp) (field_moment hp) u v z

private theorem symmetric_pair {p : E} (hp : unitSphereProduct p) (u v w z : E) :
    pair (second (field p) u v z) (field p w z) =
      pair (second (field p) v u z) (field p w z) := by
  rw [← sub_eq_zero, ← pair_sub, (field_derivatives hp u v z).1, pair_symm]
  exact horizontal_orthogonal (field_moment hp w z) _

private theorem weighted_derivative {X Y : E → Total} {z : E}
    (hx : ContDiffAt ℝ ∞ X z) (hy : ContDiffAt ℝ ∞ Y z) (a : E → Vec) (u : E)
    (k : E → ℝ) (c : ℝ) (hk : ∀ y, k y = 3/2 * pair (X y) (Y y) + c) :
    fderiv ℝ k z u =
      3/2 * (pair (D a X u z) (Y z) + pair (X z) (D a Y u z)) := by
  have h : ContDiffAt ℝ ∞ (fun y ↦ pair (X y) (Y y)) z :=
    ((smooth_dot hx.fst.fst hy.fst.fst).add (smooth_dot hx.fst.snd hy.fst.snd)).add
      (contDiffAt_const.mul (smooth_dot hx.snd hy.snd))
  have hd := ((h.differentiableAt (by simp)).hasFDerivAt.const_mul (3/2 : ℝ)).add_const c
  rw [funext hk, hd.fderiv, ← pair_derivative hx hy a]
  simp

private theorem first_metric {p : E} (hp : unitSphereProduct p) (z a v w : E) :
    fderiv ℝ (chartMetric 0 0 p) z a v w =
      3/2 * (pair (second (field p) a v z) (field p w z) +
        pair (second (field p) a w z) (field p v z)) := by
  rw [← form_derivative ((chartMetric_smooth 0 0 hp).differentiable (by simp) z),
    pair_symm (second (field p) a w z)]
  exact weighted_derivative (field_smooth hp v).contDiffAt (field_smooth hp w).contDiffAt
    (omega (field p) a) a _ _ (fun y ↦ field_metric hp y v w)

theorem lift_lower {p : E} (hp : unitSphereProduct p) (z u v w : E) :
    lower (fderiv ℝ (chartMetric 0 0 p) z) u v w =
      3/2 * pair (second (field p) u v z) (field p w z) := by
  rw [lower_apply, first_metric hp, first_metric hp, first_metric hp,
    symmetric_pair hp v u w z, symmetric_pair hp w u v z, symmetric_pair hp w v u z]
  ring

theorem lift_lower_d {p : E} (hp : unitSphereProduct p) (z a u v w : E) :
    lower (fderiv ℝ (fderiv ℝ (chartMetric 0 0 p)) z a) u v w =
      3/2 * (pair (D (omega (field p) a) (second (field p) u v) a z) (field p w z) +
        pair (second (field p) u v z) (second (field p) a w z)) := by
  have hb : ContDiffAt ℝ ∞ (second (field p) u v) z :=
    D_smooth (field_smooth hp u).contDiffAt.snd (field_smooth hp v).contDiffAt u
  rw [← fderiv_lower (chartMetric_smooth 0 0 hp).contDiffAt]
  exact weighted_derivative hb (field_smooth hp w).contDiffAt (omega (field p) a) a _ 0
    (fun y ↦ (lift_lower hp y u v w).trans (add_zero _).symm)

theorem connection_symm {p : E} (hp : unitSphereProduct p) (u v : E) :
    connection p u v = connection p v u := by
  have hd := (chartMetric_smooth 0 0 hp).differentiable (by simp) 0
  exact christoffel_symm _ (derivative_symm hd (chartMetric_symm 0 0 p)) u v

theorem tangent_pair {p : E} (hp : unitSphereProduct p) (u v w : E) :
    chartMetric 0 0 p 0 (connection p u v) w =
      3/2 * pair (field p (connection p u v) 0) (field p w 0) := by
  have hi := (@chartMetric_positive 0 0 admissible_zero p hp).invertible
  have ht : tangentAt p (connection p u v) :=
    chart_christoffel_tangent 0 0 hp 0 u v hi
  rw [field_metric hp, radial_zero ht]
  simp [dot6, dot]

theorem residual_orthogonal {p : E} (hp : unitSphereProduct p) (u v w : E) :
    pair (residual p u v) (field p w 0) = 0 := by
  have hi := (@chartMetric_positive 0 0 admissible_zero p hp).invertible
  have h := tangent_pair hp u v w
  rw [connection, gamma, christoffel_lower hi, lift_lower hp] at h
  rw [residual, pair_sub]
  unfold connection gamma
  linarith only [h]

/-- Orthogonal decomposition of a pairing of two derivatives. -/
theorem residual_pair {p : E} (hp : unitSphereProduct p) (u v a b : E) :
    3/2 * pair (second (field p) u v 0) (second (field p) a b 0) =
      3/2 * pair (residual p u v) (residual p a b) +
        chartMetric 0 0 p 0 (connection p u v) (connection p a b) := by
  have split (x y : E) :
      second (field p) x y 0 = residual p x y + field p (connection p x y) 0 :=
    (sub_add_cancel _ _).symm
  rw [tangent_pair hp, split u v, split a b, pair_add, pair_add_right, pair_add_right,
    residual_orthogonal hp, pair_symm (field p _ _) (residual p a b),
    residual_orthogonal hp]
  ring

end Hopf.Ambient.Cheeger
