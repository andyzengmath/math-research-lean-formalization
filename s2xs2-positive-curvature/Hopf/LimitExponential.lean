import Hopf.LimitVelocity
import Hopf.Pullback

/-!
# The smooth radial map at every Cheeger parameter
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Cheeger exponential in physical initial velocities. On the two radial lines we
vary the lengths of the outputs, making the full ambient differential invertible. -/
def shoot (t : ℝ) (p u : E) : E :=
  let w := primal t p u
  flow t p w 1 (p + radial p w)

variable {t : ℝ} {p u : E}

theorem shoot_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {P U : X → E} (ht : 0 ≤ t) (hp : ContDiffAt ℝ ∞ P x)
    (hu : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun z ↦ shoot t (P z) (U z)) x := by
  have hw := (smooth_primal contDiffAt_const hp ht).clm_apply hu
  exact flow_smooth t hp hw contDiffAt_const (hp.add (smooth_radial hp hw))

theorem shoot_line (t : ℝ) (p u : E) (s : ℝ) :
    shoot t p (s • u) =
      flow t p (primal t p u) s (p + s • radial p (primal t p u)) := by
  simp only [shoot, map_smul, flow_smul, one_mul]

@[simp] theorem shoot_zero (t : ℝ) (p : E) : shoot t p 0 = p := by
  simpa using shoot_line t p 0 0

theorem shoot_tangent (ht : 0 ≤ t) (hu : tangentAt p u) (s : ℝ) :
    shoot t p (s • u) = flow t p (primal t p u) s p := by
  rw [shoot_line, radial_zero (primal_tangent ht hu), smul_zero, add_zero]

theorem shoot_unit (ht : 0 ≤ t) (hp : unitSphereProduct p) (hu : tangentAt p u) :
    unitSphereProduct (shoot t p u) := by
  have e := shoot_tangent ht hu 1
  rw [one_smul] at e
  rw [e]
  exact flow_unit _ _ _ _ hp

theorem shoot_deriv_zero (ht : 0 ≤ t) (hp : unitSphereProduct p) :
    fderiv ℝ (shoot t p) 0 = ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro v
  have h : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hs : ContDiffAt ℝ ∞ (shoot t p) 0 := shoot_smooth ht contDiffAt_const contDiffAt_id
  have d : HasDerivAt (fun s : ℝ ↦ shoot t p (s • v)) (fderiv ℝ (shoot t p) 0 v) 0 :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  simp_rw [shoot_line] at d
  let w := primal t p v
  have e : w + orbit p (t • orbitAdj p w) = v := down_primal ht p v
  change _ = v
  refine (d.unique (flow_initial t hp (radial p w))).trans ?_
  change w - radial p w + orbit p (t • orbitAdj p w) + radial p w = v
  exact (by rw [add_right_comm, sub_add_cancel, e])

private theorem unit_radial {x y : Vec} (hx : dot x x = 1)
    (hz : dot (x + dot x y • x) (x + dot x y • x) = 1) (hy : 0 < 1 + dot x y) :
    dot x y = 0 := by
  have h : ∀ a : ℝ, dot (a • x) (a • x) = a^2 * dot x x := by
    intro a
    simp [dot]
    ring
  rw [show x + dot x y • x = (1 + dot x y) • x by rw [add_smul,one_smul],
    h, hx, mul_one] at hz
  nlinarith

theorem shoot_detects (ht : 0 ≤ t) (p : E) :
    ∀ᶠ z : E × E in 𝓝 (p,0), unitSphereProduct z.1 →
      unitSphereProduct (shoot t z.1 z.2) → tangentAt z.1 z.2 := by
  let w (z : E × E) := primal t z.1 z.2
  have hw : ContDiffAt ℝ ∞ w (p,0) :=
    (smooth_primal contDiffAt_const contDiffAt_fst ht).clm_apply contDiffAt_snd
  have h₁ := (smooth_dot contDiffAt_fst.fst hw.fst).continuousAt
  have h₂ := (smooth_dot contDiffAt_fst.snd hw.snd).continuousAt
  have zero (v : Vec) : dot v 0 = 0 := by simp [dot]
  filter_upwards [continuousAt_const.eventually_lt (continuousAt_const.add h₁)
    (show (0 : ℝ) < 1 + dot p.1 (w (p,0)).1 by simp [w, zero]),
    continuousAt_const.eventually_lt (continuousAt_const.add h₂)
    (show (0 : ℝ) < 1 + dot p.2 (w (p,0)).2 by simp [w, zero])] with z ha hb
  intro hp hz
  have e := flow_dots t z.1 (w z) 1 (z.1 + radial z.1 (w z))
  have hw : tangentAt z.1 (w z) :=
    ⟨unit_radial hp.1 (e.1.symm.trans hz.1) ha,
      unit_radial hp.2 (e.2.symm.trans hz.2) hb⟩
  have h := down_tangent t hw
  simpa only [w, down_primal ht] using h

end Hopf.Ambient.Cheeger.Parametric.Comparison
