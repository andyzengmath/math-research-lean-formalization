import Hopf.BackgroundCurvature
import Hopf.Flags
import Hopf.FlatLift

/-!
# Zero planes of the Cheeger metric

The sphere components of two horizontal lifts remain independent. If
all three cross products vanish, the two great-circle axes coincide.
Projection preserves the resulting plane.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] sec chartMetric

theorem down_lift {p : E} (hp : unitSphereProduct p) (u : E) :
    down p (lift p u).1 = u := by
  rw [down, lift_moment hp, smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]
  exact sub_add_cancel _ _

theorem independent_lifts (x : Frame ℝ) :
    Independent (lift x.p x.u).1 (lift x.p x.v).1 := by
  have linear (p u v : E) (a b : ℝ) :
      down p (a • u + b • v) = a • down p u + b • down p v := by
    ext <;> simp [down, orbit, orbitAdj, add3, cross, smul_eq_mul] <;> ring
  intro a b hab
  apply x.independent
  change a • (lift x.p x.u).1 + b • (lift x.p x.v).1 = (0 : E) at hab
  change a • x.u + b • x.v = (0 : E)
  have h := congrArg (down x.p) hab
  rw [linear, down_lift x.hp, down_lift x.hp] at h
  refine h.trans ?_
  ext <;> simp [down, orbit, orbitAdj, add3, cross]

private theorem lifted_axes {p : E} (hp : unitSphereProduct p) (u v : E)
    (hz : cross (lift p u).2 (lift p v).2 = 0) :
    cross (orbitAdj p (lift p u).1) (orbitAdj p (lift p v).1) = 0 := by
  have e (r : ℝ) (a b : Vec) : cross (r • a) (r • b) = (r^2) • cross a b := by
    ext <;> simp [cross, smul_eq_mul] <;> ring
  rw [lift_moment hp, lift_moment hp, e, hz, smul_zero]

theorem torus_of_zero (x : Frame ℝ) (hz : sec 0 0 x = 0) : OnTorus x := by
  obtain ⟨a, b, c⟩ := (background_zero_iff_cross x).mp hz
  obtain ⟨m, hm, hmp, hmu, hmv⟩ :=
    common_normal x.p _ _ x.hp (lift_tangent x.hu) (lift_tangent x.hv)
      (independent_lifts x) a b (lifted_axes x.hp x.u x.v c)
  refine ⟨m, hm, hmp, ?_, ?_⟩
  · simpa only [down_lift x.hp] using aligned_down hm hmp hmu
  · simpa only [down_lift x.hp] using aligned_down hm hmp hmv

/-- The zero set includes both collinear loci with the same characterization. -/
theorem background_zero_iff_torus (x : Frame ℝ) : sec 0 0 x = 0 ↔ OnTorus x :=
  ⟨torus_of_zero x, fun h ↦ (background_zero_iff_cross x).mpr (zero_of_torus x h)⟩

theorem background_positive_iff (x : Frame ℝ) : 0 < sec 0 0 x ↔ ¬ OnTorus x := by
  rw [← background_zero_iff_torus]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (background_nonneg x) (Ne.symm h)⟩

end Hopf.Ambient.Cheeger
