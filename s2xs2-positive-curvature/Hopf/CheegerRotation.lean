import Hopf.CheegerHorizontal

/-!
# The rotation action in Euclidean coordinates

The angular velocity w at R is left trivialized. Its derivative as a linear map
takes x to R(w × x). The metric on the base is invariant under the whole action.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

abbrev End3 := Vec →L[ℝ] Vec

/-- A rotation preserves the Euclidean inner product and the oriented vector product. -/
structure Rotation3 (R : End3) : Prop where
  isometry : ∀ x y, dot (R x) (R y) = dot x y
  oriented : ∀ x y, cross (R x) (R y) = R (cross x y)

def turn (R : End3) : E →L[ℝ] E := R.prodMap R

def infinitesimal (w : Vec) : End3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ cross w v
    map_add' := by intro v z; ext <;> simp [cross] <;> ring
    map_smul' := by intro a v; ext <;> simp [cross, smul_eq_mul] <;> ring }

def angularPath (A : ℝ → End3) (R : End3) (w : Vec) : Prop :=
  (∀ s, Rotation3 (A s)) ∧ A 0 = R ∧ HasDerivAt A (R.comp (infinitesimal w)) 0

theorem rotation_id : Rotation3 (ContinuousLinearMap.id ℝ Vec) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem rotation_comp {R S : End3} (hR : Rotation3 R) (hS : Rotation3 S) :
    Rotation3 (R.comp S) := by
  constructor
  · intro x y
    simp only [ContinuousLinearMap.comp_apply, hR.isometry, hS.isometry]
  · intro x y
    simp only [ContinuousLinearMap.comp_apply, hR.oriented, hS.oriented]

theorem rotation_invertible {R : End3} (h : Rotation3 R) : R.IsInvertible := by
  have hi : Function.Injective R := by
    intro u v he
    apply sub_eq_zero.mp
    apply (dot_zero_iff _).mp
    rw [← h.isometry, map_sub, he, sub_self]
    simp [dot]
  let e := LinearEquiv.ofInjectiveOfFinrankEq R.toLinearMap hi rfl
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem rotation_right {R : End3} (h : Rotation3 R) (x : Vec) : R (R.inverse x) = x :=
  ((rotation_invertible h).inverse_apply_eq.mp rfl).symm

theorem rotation_inverse {R : End3} (h : Rotation3 R) : Rotation3 R.inverse := by
  constructor
  · intro x y
    rw [← h.isometry, rotation_right h, rotation_right h]
  · intro x y
    apply (rotation_invertible h).injective
    rw [← h.oriented, rotation_right h, rotation_right h, rotation_right h]

theorem turn_unit {R : End3} (h : Rotation3 R) {p : E} (hp : unitSphereProduct p) :
    unitSphereProduct (turn R p) :=
  ⟨(h.isometry _ _).trans hp.1, (h.isometry _ _).trans hp.2⟩

theorem turn_tangent {R : End3} (h : Rotation3 R) {p u : E} (hu : tangentAt p u) :
    tangentAt (turn R p) (turn R u) :=
  ⟨(h.isometry _ _).trans hu.1, (h.isometry _ _).trans hu.2⟩

theorem turn_left {R : End3} (h : Rotation3 R) (p : E) : turn R.inverse (turn R p) = p :=
  Prod.ext ((rotation_invertible h).inverse_apply_self _)
    ((rotation_invertible h).inverse_apply_self _)

theorem turn_right {R : End3} (h : Rotation3 R) (p : E) : turn R (turn R.inverse p) = p :=
  Prod.ext (rotation_right h _) (rotation_right h _)

theorem turn_inner {R : End3} (h : Rotation3 R) (p u : E) :
    dot6 (turn R p) (turn R u) = dot6 p u :=
  congrArg₂ (· + ·) (h.isometry _ _) (h.isometry _ _)

theorem turn_orbit {R : End3} (h : Rotation3 R) (p : E) (b : Vec) :
    orbit (turn R p) (R b) = turn R (orbit p b) :=
  Prod.ext (h.oriented _ _) (h.oriented _ _)

theorem turn_moment {R : End3} (h : Rotation3 R) (p u : E) :
    orbitAdj (turn R p) (turn R u) = R (orbitAdj p u) := by
  change cross (R p.1) (R u.1) + cross (R p.2) (R u.2) = R (cross p.1 u.1 + cross p.2 u.2)
  rw [h.oriented, h.oriented, map_add]

theorem turn_metric {R : End3} (h : Rotation3 R) {t : ℝ} (ht : 0 ≤ t) (p u v : E) :
    metric t (turn R p) (turn R u) (turn R v) = metric t p u v := by
  have e : primal t (turn R p) (turn R u) = turn R (primal t p u) := by
    apply (downMap_invertible ht _).inverse_apply_eq.mpr
    rw [downMap_apply, turn_moment h, ← map_smul, turn_orbit h, ← map_add, ← downMap_apply,
      down_primal ht]
  rw [metric_apply, metric_apply, e, turn_inner h]

end Hopf.Ambient.Cheeger.Parametric
