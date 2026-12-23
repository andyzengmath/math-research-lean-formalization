import Hopf.FlagCurves

/-!
# Acceleration of the centered sphere coordinates

At the center the chart differential is the identity and its derivative
in two directions is a multiple of the radius on each factor.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

private def step (x z u : Vec) : Vec :=
  (1+dot z z/4)⁻¹ • ((-(dot z u/2)) • x + u) +
    (-(dot z u/2)/(1+dot z z/4)^2) • ((1-dot z z/4) • x + z)

private theorem step_value (x z u : Vec) :
    HasDerivAt (fun s : ℝ ↦ chart3 x (z + s • u)) (step x z u) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hq : HasDerivAt (fun s : ℝ ↦ dot (z + s • u) (z + s • u)/4) (dot z u/2) 0 := by
    apply ((derivDot hl hl).div_const 4).congr_deriv
    simp only [zero_smul, add_zero, dot_comm u z]
    ring
  have hd : 1 + dot z z / 4 ≠ 0 := by
    have h := dot_self_nonneg z
    positivity
  have one := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hi := (one.add hq).inv (by simpa using hd)
  apply (hi.smul (((one.sub hq).smul_const x).add hl)).congr_deriv
  simp [step]

private theorem step_zero (x w u : Vec) :
    HasDerivAt (fun s : ℝ ↦ step x (s • w) u) ((-dot w u) • x) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hq : HasDerivAt (fun s : ℝ ↦ dot (s • w) (s • w)/4) 0 0 := by
    apply ((derivDot hl hl).div_const 4).congr_deriv
    simp [dot]
  have hr : HasDerivAt (fun s : ℝ ↦ -(dot (s • w) u/2)) (-(dot w u/2)) 0 := by
    apply ((derivDot hl (hasDerivAt_const 0 u)).div_const 2).neg.congr_deriv
    simp [dot]
  have one := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have h := one.add hq
  have hn : (1 : ℝ) + dot ((0 : ℝ) • w) ((0 : ℝ) • w)/4 ≠ 0 := by simp [dot]
  have a := (h.inv hn).smul ((hr.smul_const x).add_const u)
  have b := (hr.div (h.pow 2) (pow_ne_zero _ hn)).smul (((one.sub hq).smul_const x).add hl)
  apply (a.add b).congr_deriv
  simp [dot]
  module

private theorem chart_step (p z u : E) :
    fderiv ℝ (chart p) z u = (step p.1 z.1 u.1, step p.2 z.2 u.2) := by
  have hl : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hs : ContDiffAt ℝ ∞ (chart p) z :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun y ↦ y) contDiffAt_id
  have h := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact Prod.ext ((derivFst h).unique (step_value _ _ _))
    ((derivSnd h).unique (step_value _ _ _))

def acceleration (p w u : E) : E := ((-dot w.1 u.1) • p.1, (-dot w.2 u.2) • p.2)

theorem chart_acceleration (p w u : E) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (chart p) (s • w) u) (acceleration p w u) 0 := by
  simp only [chart_step, Prod.smul_fst, Prod.smul_snd]
  exact (step_zero _ _ _).prodMk (step_zero _ _ _)

theorem velocity_derivative (p w u : E) :
    HasDerivAt (fun s : ℝ ↦ velocity p (s • w) u)
      (acceleration p (proj p w) (proj p u)) 0 := by
  simp only [velocity, ContinuousLinearMap.comp_apply, map_smul]
  exact chart_acceleration _ _ _

theorem chart_center (p w : E) :
    HasDerivAt (fun s : ℝ ↦ chart p (proj p (s • w))) (proj p w) 0 := by
  have hs : ContDiffAt ℝ ∞ (chart p) 0 :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun y ↦ y) contDiffAt_id
  have hl : HasDerivAt (fun s : ℝ ↦ s • proj p w) (proj p w) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (proj p w)
  have h := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  simpa only [Function.comp_def, chart_fderiv_zero, map_smul] using h

end Hopf.Ambient.Deformation
