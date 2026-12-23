import Hopf.MixedColumn
import Hopf.SlopeHessian

/-!
# The mixed coefficient of the sectional curvature

For F = 18 sec at metric time t and slope scale s, compute the s
derivative at zero of the second t derivative at zero. Together with
the two pure coefficients this yields a joint lower bound on the
weighted Taylor terms at every common great-circle anchor.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger Slope

attribute [local irreducible] chartMetric sectionValue timeNumerator timeArea

private theorem quotient_rate {n f a b : ℝ → ℝ} {L : ℝ}
    (hn : HasDerivAt n (L / 4) 0) (hf : HasDerivAt f 0 0) (hf₀ : f 0 = 0)
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0) (ha₀ : a 0 = 9/8)
    (hz : 2 * (18 * (n 0 - f 0 * b 0) / a 0) = 0) :
    HasDerivAt (fun s ↦ 18 * (n s - f s * b s) / a s) (4*L) 0 := by
  rw [ha₀, hf₀] at hz
  have e : n 0 = 0 := by linarith only [hz]
  have h := (hn.sub (hf.mul hb.hasDerivAt)).const_mul 18
  apply (h.div ha.hasDerivAt (by rw [ha₀]; norm_num)).congr_deriv
  simp only [ha₀, e, hf₀, Pi.sub_apply, Pi.mul_apply]
  ring

private theorem angular_time {z : Anchor} (hz : z ∈ anchors) :
    let x := angularFrame z hz
    let f := fun t ↦ 18 * sec t 0 x
    sec 0 0 x = 0 ∧ iteratedDeriv 2 f 0 = 0 ∧
      iteratedDeriv 4 f 0 = 24 * fixedCoefficient z := by
  have hu : aligned z.2 (torusU z.1 z.2) := by
    simp [aligned, torusU, cross, zero3, dot]
    ring
  have hv : aligned z.2 (torusV z.1 z.2) := by
    simp [aligned, torusV, cross, zero3, dot]
    ring
  have h := torus_time_derivatives (x := angularFrame z hz) hz.2.1 hz.2.2 hu hv
  exact ⟨(mul_eq_zero.mp h.1).resolve_left (by norm_num), h.2.2.1, h.2.2.2.2⟩

/-- First slope derivative of the extended quadratic time factor at any angular frame. -/
theorem slope_response {z : Anchor} (hz : z ∈ anchors)
    {x : ℝ → Frame ℝ} (hx : FrameCurve x) (he : x 0 = angularFrame z hz) {L : ℝ}
    (hn : HasDerivAt (fun s ↦ timeNumerator 0 (x s).p (x s).u (x s).v) (L/4) 0) :
    HasDerivAt (fun s ↦ response 0 (x s).p (x s).u (x s).v) (4*L) 0 := by
  have hf : ContDiffAt ℝ ∞ (fun s ↦ sec 0 0 (x s)) 0 :=
    smooth_sectionValue (t := fun _ ↦ 0) (r := fun _ ↦ 0)
      contDiffAt_const contDiffAt_const hx.1 hx.2.1 hx.2.2
      admissible_zero (x 0).hp (x 0).independent
  have hf₀ : sec 0 0 (x 0) = 0 := he ▸ (angular_time hz).1
  have hd := (hf.differentiableAt (by simp)).hasDerivAt
  rw [(background_second hx (torus_of_zero _ hf₀)).1] at hd
  have hb := smooth_timeArea (t := fun _ ↦ 0) contDiffAt_const hx.1 hx.2.1 hx.2.2 (x 0).hp
  have ha : ContDiffAt ℝ ∞
      (fun s ↦ areaSq (chartMetric 0 0 (x s).p 0) (x s).u (x s).v) 0 := by
    have hg := smooth_chartMetric (t := fun _ ↦ 0) (r := fun _ ↦ 0) (z := fun _ ↦ 0)
      contDiffAt_const contDiffAt_const hx.1 contDiffAt_const (x 0).hp
    obtain ⟨_, hu, hv⟩ := hx
    unfold areaSq
    fun_prop
  have ha₀ : areaSq (chartMetric 0 0 (x 0).p 0) (x 0).u (x 0).v = 9/8 := by
    rw [he]
    exact torusArea_zero hz
  have h : 2 * response 0 (x 0).p (x 0).u (x 0).v = 0 := by
    rw [← (second_time (x 0)).2, he]
    exact (angular_time hz).2.1
  exact quotient_rate hn hd hf₀ (ha.differentiableAt (by simp))
    (hb.differentiableAt (by simp)) ha₀ h

/-- The actual second-time, first-slope derivative, with both signs fixed by the axis. -/
theorem mixed_coefficient {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    let S := dot z.2 (cross z.1.1 z.1.2)
    let F := fun t s : ℝ ↦ 18 * sec t 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ))
    deriv (fun s ↦ iteratedDeriv 2 (fun t ↦ F t s) 0) 0 =
      8 * mixed C S (dot eA z.2) (dot eB z.2) α β γ δ := by
  let x := angleGraph z hz α β γ δ
  have h := slope_response hz (angleGraph_curve hz α β γ δ) (angleGraph_zero hz α β γ δ)
    (timeNumerator_deriv hz α β γ δ)
  have e (s : ℝ) :
      iteratedDeriv 2 (fun t ↦ 18 * sec t 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ))) 0 =
        2 * response 0 (x s).p (x s).u (x s).v := by
    simp_rw [angleGraph_sec hz α β γ δ s]
    exact (second_time (x s)).2
  dsimp only
  rw [funext e, (h.const_mul 2).deriv]
  ring

/-- The three partial derivatives give a uniform margin for the weighted fourth-order terms. -/
theorem joint_margin {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    let F := fun t s : ℝ ↦ 18 * sec t 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ))
    quadratic C α β γ δ / 128 + 4/7 * tiltSq z ≤
      iteratedDeriv 2 (F 0) 0 / 2 +
      deriv (fun s ↦ iteratedDeriv 2 (fun t ↦ F t s) 0) 0 / 2 +
      iteratedDeriv 4 (fun t ↦ F t 0) 0 / 24 := by
  have h (t : ℝ) : sec t 0 (graph z hz (0*α) (0*β) (0*γ) (0*δ)) =
      sec t 0 (angularFrame z hz) := by
    rw [angleGraph_sec hz α β γ δ 0, angleGraph_zero]
  dsimp only
  rw [(graph_second hz α β γ δ).2.2, mixed_coefficient hz α β γ δ]
  simp_rw [h]
  rw [(angular_time hz).2.2]
  linarith only [slope_margin hz α β γ δ]

end Hopf.Ambient.Deformation
