import Hopf.CheegerAction
import Hopf.CheegerFields

/-!
# Product coordinates adapted to the submersion

Write the rotation in the source as S⁻¹. In these coordinates the
submersion simply forgets S. The angular part of the horizontal field is
the negative of the rotation component used in the moving derivative.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {A : ℝ → End3} {S : End3} {w : Vec}

theorem angular_inverse (h : angularPath A S w) :
    angularPath (fun s ↦ (A s).inverse) S.inverse (-(S w)) := by
  have hS : Rotation3 S := h.2.1 ▸ h.1 0
  have hi := (rotation_invertible (h.1 0)).contDiffAt_map_inverse (n := ∞)
  have hd : DifferentiableAt ℝ (fun s ↦ (A s).inverse) 0 :=
    (hi.differentiableAt (by simp)).comp 0 h.2.2.differentiableAt
  let B := fun s ↦ (A s).inverse
  have inv : (fun s ↦ (A s).comp (B s)) = fun _ ↦ ContinuousLinearMap.id ℝ Vec :=
    funext fun s ↦ ContinuousLinearMap.ext (rotation_right (h.1 s))
  have zero := h.2.2.clm_comp hd.hasDerivAt
  change HasDerivAt (fun s ↦ (A s).comp (B s)) _ 0 at zero
  rw [inv] at zero
  have d := zero.unique (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ Vec))
  have e : B 0 = S.inverse := by simp only [B, h.2.1]
  refine ⟨fun s ↦ rotation_inverse (h.1 s), e, hd.hasDerivAt.congr_deriv ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply (rotation_invertible hS).injective
  have eq : S (cross w (B 0 x)) + A 0 (deriv B 0 x) = 0 := DFunLike.congr_fun d x
  rw [h.2.1, e, ← hS.oriented, rotation_right hS] at eq
  change S (deriv B 0 x) = S (S.inverse (cross (-(S w)) x))
  rw [rotation_right hS, eq_neg_of_add_eq_zero_right eq]
  ext <;> simp [cross] <;> ring

private theorem orbit_negative (q : E) (b : Vec) : orbit q (-b) = -orbit q b := by
  ext <;> simp [orbit, cross] <;> ring

/-- In the coordinates (z,S) the source point is (S q(z), S⁻¹), where q is the chart. -/
def sourceVelocity (p z : E) (S : End3) (u : E) (w : Vec) : Total :=
  (turn S (velocity p z u + orbit (position p z) w), -(S w))

theorem source_derivative {c : ℝ → E} {u : E} (p : E)
    (hc : HasDerivAt c u 0) (h : angularPath A S w) :
    let X := sourceVelocity p (c 0) S u w
    HasDerivAt (fun s ↦ turn (A s) (position p (c s))) X.1 0 ∧
      angularPath (fun s ↦ (A s).inverse) S.inverse X.2 := by
  have hs : ContDiffAt ℝ ∞ (chart p) (proj p (c 0)) :=
    smooth_chart contDiffAt_const contDiffAt_id
  have hd : HasFDerivAt (position p) (velocity p (c 0)) (c 0) :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp _ (proj p).hasFDerivAt
  exact ⟨action_derivative h (hd.comp_hasDerivAt 0 hc), angular_inverse h⟩

theorem source_projects (hS : Rotation3 S) (p z : E) (u : E) (w : Vec) :
    actionDerivative S.inverse (turn S (position p z)) (sourceVelocity p z S u w) =
      velocity p z u := by
  simp only [actionDerivative, projection, sourceVelocity, orbit_negative, turn_orbit hS,
    map_add, add_neg_cancel_right, turn_left hS]

theorem source_horizontal {t : ℝ} (ht : 0 < t) (hS : Rotation3 S) (p z u : E) :
    sourceVelocity p z S u (-omega (lifted t p) u z) =
      rightLift t S.inverse (turn S (position p z)) (velocity p z u) := by
  apply rightLift_unique (rotation_inverse hS) ht _ (source_projects hS _ _ _ _)
  let q := position p z
  let Y := horizontal t q (velocity p z u)
  have h : projection q Y = velocity p z u := projection_horizontal ht.le _ _
  have he : sourceVelocity p z S u (-omega (lifted t p) u z) = (turn S Y.1, S Y.2) := by
    change (turn S (velocity p z u + orbit q (-Y.2)), -S (-Y.2)) = _
    rw [← h, projection, orbit_negative, add_neg_cancel_right, map_neg, neg_neg]
  rw [he, horizontal_iff ht, turn_moment hS, ← map_smul]
  rfl

theorem source_vertical (p : E) (w : Vec) :
    sourceVelocity p 0 (ContinuousLinearMap.id ℝ Vec) 0 (-w) = vertical p w := by
  simp [sourceVelocity, position, chart_zero, turn, orbit_negative, vertical]

end Hopf.Ambient.Cheeger.Parametric
