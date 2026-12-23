import Hopf.CriticalCurves
import Hopf.TubeBasic

/-! # Hessian estimates along affine lines -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {x : X}

/-- A local quadratic lower bound on a line bounds the Hessian in its direction. -/
theorem line_lower (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMin f x) (he : f x = 0)
    (v : X) (k : ℝ) (hl : ∀ᶠ a : ℝ in 𝓝 0, k * a^2 ≤ f (x + a • v)) :
    2*k ≤ Tube.hess f x v v := by
  let g := fun a : ℝ ↦ f (x + a • v)
  have ht : ContDiffAt ℝ ∞ (fun y : X ↦ f (x + y)) 0 := by
    apply ContDiffAt.comp _ _ (contDiffAt_const.add contDiffAt_id)
    simpa using hf
  have hv : ContDiffAt ℝ ∞ (fun a : ℝ ↦ a • v) 0 := contDiffAt_id.smul contDiffAt_const
  have hg : ContDiffAt ℝ ∞ g 0 := by
    apply ContDiffAt.comp 0 _ (contDiffAt_const.add hv)
    simpa using hf
  have hgrad : fderiv ℝ (fun y : X ↦ f (x + y)) = fun y ↦ fderiv ℝ f (x + y) :=
    funext fun _ ↦ fderiv_comp_add_left _
  have hcrit : fderiv ℝ (fun y : X ↦ f (x + y)) 0 = 0 := by
    simpa only [hgrad, add_zero] using hm.fderiv_eq_zero
  have dv : HasDerivAt (fun a : ℝ ↦ a • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hess : deriv (deriv g) 0 = Tube.hess f x v v := by
    simpa only [g, hgrad, fderiv_comp_add_left, add_zero, dv.deriv, Tube.hess] using
      Deformation.critical_curve_second ht hcrit hv (zero_smul ℝ v)
  have hm' : IsLocalMin (fun a : ℝ ↦ g a - k * a^2) 0 := by
    filter_upwards [hl] with a ha
    simpa [g, he] using sub_nonneg.mpr ha
  have hq : ContDiffAt ℝ ∞ (fun a : ℝ ↦ k * a^2) 0 := by fun_prop
  have hn := Deformation.second_nonneg_min (hg.sub hq) hm'
  have two (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have le₂ : (2 : ℕ∞ω) ≤ ∞ := by simp
  rw [← two, iteratedDeriv_fun_sub (hg.of_le le₂) (hq.of_le le₂),
    iteratedDeriv_const_mul_field k (fun a : ℝ ↦ a^2), iteratedDeriv_fun_pow_zero,
    two, hess] at hn
  simpa [Nat.factorial, mul_comm] using sub_nonneg.mp hn

/-- A line of local minima gives a direction in the kernel of the full Hessian. -/
theorem line_kernel (hf : ContDiffAt ℝ ∞ f x) (v : X)
    (hl : ∀ᶠ a : ℝ in 𝓝 0, IsLocalMin f (x + a • v)) :
    Tube.hess f x v = 0 := by
  have hline : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  let G := fderiv ℝ f
  have hzero : (G ∘ fun a : ℝ ↦ x + a • v) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hl] with a ha
    exact ha.fderiv_eq_zero
  have hg : DifferentiableAt ℝ G x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hd := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : Tube.Dual X)).congr_of_eventuallyEq hzero)

end Hopf.Ambient.Reduction
