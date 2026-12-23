import Hopf.ProfileNormal

/-!
# Theorem II by normal minimization and the reduced profile
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

/-- The profile proof uses one interval for all planes and both signs of time.
In the Hessian estimate we take F = twice sectional curvature. -/
theorem theoremII_reduced :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → t ≠ 0 →
      Admissible t 0 ∧
      (∀ p : E, unitSphereProduct p → aligned eC p → FlatGeodesic t p) ∧
      (∀ P : Plane, 0 ≤ familySection t 0 P ∧ (familySection t 0 P = 0 ↔ Equatorial P)) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ P : Plane, Equatorial P →
        ∃ (u v : ℝ) (f : Parameters → Plane) (l : Probe) (R : Columns → Parameters),
          let a : Parameters := ((u,v,0,0),0)
          let F := fun q ↦ 2 * familySection t 0 (f q)
          f a = P ∧ Recovered f a l R ∧ ContDiffAt ℝ ∞ F a ∧ fderiv ℝ F a = 0 ∧
          ∀ w : Parameters, 2*k * sixSquares w ≤ hess F a w w ∧
            (hess F a w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0) := by
  obtain ⟨_,b,hb,r,δ,C,s,h,_⟩ := proposition31
  refine ⟨δ,h.time,fun t ht hne ↦ ?_⟩
  have ha := (h.bounds t ht).metric
  refine ⟨ha,fun _ ↦ flat_geodesic ha,?_,h.hessian ht hne⟩
  intro P
  have he := h.global ht hne P
  simpa only [curvature, mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num),
    mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)] using he

end Hopf.Ambient.Reduction
