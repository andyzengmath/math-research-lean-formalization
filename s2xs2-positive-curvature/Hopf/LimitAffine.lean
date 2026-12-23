import Hopf.LimitExponential
import Hopf.CheegerTorus

/-!
# Straight angular lines on the Cheeger tori

On a pair of unit spheres perpendicular to a common axis, the radial exponential
rotates each factor at its prescribed angular speed for every nonnegative Cheeger parameter.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Rotate the two factors about the same axis at angular speeds `a` and `b`. -/
def angularLine (p : E) (m : Vec) (a b s : ℝ) : E :=
  (spin m (s * a) p.1, spin m (s * b) p.2)

theorem angular_tangent (p : E) (m : Vec) (a b : ℝ) : tangentAt p (torusVector p m a b) := by
  have ho := orbit_tangent p m
  change dot p.1 (cross m p.1) = 0 ∧ dot p.2 (cross m p.2) = 0 at ho
  simp [tangentAt, torusVector, dot_scale_right, ho.1, ho.2]

theorem angular_zero (p : E) (m : Vec) (a b : ℝ) : angularLine p m a b 0 = p := by
  simp [angularLine, spin_zero]

theorem angular_smooth (p : E) (m : Vec) (a b : ℝ) : ContDiff ℝ ∞ (angularLine p m a b) := by
  have factor (x : Vec) (v : ℝ) : ContDiff ℝ ∞ (fun r : ℝ ↦ spin m (r * v) x) := by
    have arg : ContDiff ℝ ∞ (fun r : ℝ ↦ (m, r * v)) :=
      contDiff_const.prodMk (contDiff_id.mul contDiff_const)
    exact (spin_smooth.comp arg).clm_apply contDiff_const
  exact (factor p.1 a).prodMk (factor p.2 b)

theorem angular_deriv (p : E) (m : Vec) (a b s : ℝ) :
    HasDerivAt (angularLine p m a b) (torusVector (angularLine p m a b s) m a b) s := by
  have factor (x : Vec) (v : ℝ) : HasDerivAt (fun r : ℝ ↦ spin m (r * v) x)
      (v • cross m (spin m (s * v) x)) s := by
    have h : HasDerivAt (fun r : ℝ ↦ spin m r x) (cross m (spin m (s * v) x)) (s * v) := by
      simpa [infinitesimal] using (spin_deriv' m (s * v)).clm_apply (hasDerivAt_const (s * v) x)
    simpa [Function.comp_def] using h.scomp s ((hasDerivAt_id' s).mul_const v)
  exact (factor p.1 a).prodMk (factor p.2 b)

theorem angular_shift (p : E) (m : Vec) (a b s u : ℝ) :
    angularLine p m a b (s + u) = angularLine (angularLine p m a b s) m a b u := by
  rw [add_comm s u]
  simp only [angularLine, add_mul, spin_add, ContinuousLinearMap.comp_apply]

theorem angular_valid {p : E} {m : Vec} (hp : unitSphereProduct p) (ha : aligned m p)
    (a b s : ℝ) :
    unitSphereProduct (angularLine p m a b s) ∧ aligned m (angularLine p m a b s) := by
  have fixed (x : Vec) (r : ℝ) : dot m (spin m r x) = dot m x := by
    simpa only [spin_axis] using (spin_rotation m r).isometry m x
  exact ⟨⟨((spin_rotation m _).isometry p.1 p.1).trans hp.1,
    ((spin_rotation m _).isometry p.2 p.2).trans hp.2⟩,
    ⟨(fixed _ _).trans ha.1, (fixed _ _).trans ha.2⟩⟩

theorem angular_shoot {t : ℝ} (ht : 0 ≤ t) {p : E} {m : Vec} (hp : unitSphereProduct p)
    (ha : aligned m p) (a b s : ℝ) :
    shoot t p (s • torusVector p m a b) = angularLine p m a b s := by
  let k := t * (a + b) / (1 + 2 * t)
  have hk : t * ((a - k) + (b - k)) = k := by
    have hd : 1 + 2 * t ≠ 0 := by positivity
    dsimp [k]
    field_simp
    ring
  have factor (x : Vec) (hx : dot x x = 1) (hmx : dot m x = 0) (v : ℝ) :
      spin (k • m) s (spin (cross x (scale3 (v - k) (cross m x))) s x) = spin m (s * v) x := by
    have h := orbitAdj_torusVector (p := (x, x)) ⟨hx, hx⟩ ⟨hmx, hmx⟩ (v - k) 0
    change cross x (scale3 (v - k) (cross m x)) + infinitesimal x ((0 : ℝ) • cross m x) = _ at h
    simp only [zero_smul, map_zero, add_zero] at h
    rw [h, spin_smul, spin_smul]
    change (spin m (s * k)).comp (spin m (s * (v - k))) x = _
    rw [← spin_add, show s * k + s * (v - k) = s * v by ring]
  rw [shoot_tangent ht (angular_tangent p m a b), primal_torusVector ht hp ha]
  change flow t p (torusVector p m (a - k) (b - k)) s p = _
  unfold flow
  rw [orbitAdj_torusVector hp ha, smul_smul, hk]
  exact Prod.ext (factor p.1 hp.1 ha.1 a) (factor p.2 hp.2 ha.2 b)

end Hopf.Ambient.Cheeger.Parametric.Comparison
