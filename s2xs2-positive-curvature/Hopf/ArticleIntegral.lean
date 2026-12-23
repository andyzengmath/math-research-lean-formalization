import Hopf.LimitArea
import Hopf.LimitMarks
import Hopf.TubeCalculus

/-! # Length and area integrals in angular coordinates -/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Two independent angular coordinates on the torus through `p`. -/
def torusAngles (p : E) (m : Vec) (a b : ℝ) : E := angularLine p m a b 1

/-- The coordinate velocities at the point parametrized by `(a, b)`. -/
theorem torusAngles_partials (p : E) (m : Vec) (a b : ℝ) :
    HasDerivAt (fun u ↦ torusAngles p m u b) (torusVector (torusAngles p m a b) m 1 0) a ∧
    HasDerivAt (torusAngles p m a) (torusVector (torusAngles p m a b) m 0 1) b := by
  constructor
  · have du := angular_deriv (p.1, spin m b p.2) m 1 0 a
    unfold angularLine at du
    simpa [torusAngles, angularLine, spin_zero] using du
  · change HasDerivAt (fun v ↦ torusAngles p m a v) _ b
    have dv := angular_deriv (spin m a p.1, p.2) m 0 1 b
    unfold angularLine at dv
    simpa [torusAngles, angularLine, spin_zero] using dv

/-- Integrate the metric speed for one turn of the common angular motion. -/
def markedLengthIntegral (G : E → Form) (p : E) (m : Vec) : ℝ :=
  let γ := angularLine p m 1 1
  ∫ s in 0..2 * Real.pi, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s))

/-- Integrate the metric area density over one angular period in each coordinate. -/
def angularAreaIntegral (G : E → Form) (p : E) (m : Vec) : ℝ :=
  let F := torusAngles p m
  ∫ a in 0..2 * Real.pi, ∫ b in 0..2 * Real.pi,
    Real.sqrt (areaSq (G (F a b)) (deriv (fun u ↦ F u b) a) (deriv (F a) b))

theorem markedLengthIntegral_eq {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t)
    (hm : dot m m = 1) (hp : p ∈ torus m) :
    markedLengthIntegral (α • metric t) p m = markedLength (α • metric t) p m := by
  let γ := angularLine p m 1 1
  let v := torusVector p m 1 1
  have speed (s : ℝ) :
      (α • metric t) (γ s) (deriv γ s) (deriv γ s) = (α • metric t) p v v := by
    obtain ⟨hu, ha⟩ := angular_valid hp.1 hp.2 1 1 s
    dsimp only [γ, v]
    rw [(angular_deriv p m 1 1 s).deriv]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul, metric_torusVector ht hu hm ha,
      metric_torusVector ht hp.1 hm hp.2]
  unfold markedLengthIntegral markedLength
  simp only [speed, intervalIntegral.integral_const, sub_zero, smul_eq_mul, γ, v]

theorem angularAreaIntegral_eq {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t)
    (hm : dot m m = 1) (hp : p ∈ torus m) :
    angularAreaIntegral (α • metric t) p m = angularArea (α • metric t) p m := by
  let F := torusAngles p m
  have gram (a b : ℝ) :
      areaSq ((α • metric t) (F a b)) (deriv (fun u ↦ F u b) a) (deriv (F a) b) =
        α ^ 2 / (1 + 2 * t) := by
    obtain ⟨hu, ha⟩ := angular_valid hp.1 hp.2 a b 1
    obtain ⟨du, dv⟩ := torusAngles_partials p m a b
    rw [du.deriv, dv.deriv]
    exact angular_areaSq ht hu hm ha
  unfold angularAreaIntegral angularArea
  dsimp only [F] at gram
  simp only [gram, angular_areaSq ht hp.1 hm hp.2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, sq, mul_assoc]

/-- Angular coverage, periods, and the coordinate integrals for one turn in each angle. -/
theorem torus_coordinate_integrals {p : E} {m : Vec} {α t : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hm : dot m m = 1) (hp : p ∈ torus m) :
    Set.range (fun z : ℝ × ℝ ↦ torusAngles p m z.1 z.2) = torus m ∧
    {d | Function.Periodic (fun z : ℝ × ℝ ↦ torusAngles p m z.1 z.2) d} =
        anglePeriods ×ˢ anglePeriods ∧
    IsLeast {s : ℝ | 0 < s ∧ Function.Periodic (angularLine p m 1 1) s} (2 * Real.pi) ∧
    markedLengthIntegral (α • metric t) p m = 2 * Real.pi * Real.sqrt (2 * α / (1 + 2 * t)) ∧
    angularAreaIntegral (α • metric t) p m = (2 * Real.pi) ^ 2 * (α / Real.sqrt (1 + 2 * t)) ∧
    markedLengthIntegral (α • metric t) p m ^ 2 / angularAreaIntegral (α • metric t) p m =
      2 / Real.sqrt (1 + 2 * t) := by
  rw [markedLengthIntegral_eq ht hm hp, angularAreaIntegral_eq ht hm hp]
  exact ⟨torus_range hm hp, torus_period_lattice hm hp, common_speed_primitive_period hm hp,
    markedLength_metric ht hp.1 hm hp.2, angularArea_metric ht hα hp.1 hm hp.2,
    marked_ratio ht hα hp.1 hm hp.2⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
