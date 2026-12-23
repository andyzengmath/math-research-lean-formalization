import Hopf.SurfaceChain

/-!
# Scalar differentiation for the two external parameters
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

variable {x : Param} {f g : Param → ℝ}

theorem d_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Param) :
    d a (fun q ↦ f q + g q) x = d a f x + d a g x :=
  DFunLike.congr_fun (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv a

theorem d_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Param) :
    d a (fun q ↦ f q - g q) x = d a f x - d a g x :=
  DFunLike.congr_fun (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv a

theorem d_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Param) :
    d a (fun q ↦ f q * g q) x = f x * d a g x + g x * d a f x :=
  DFunLike.congr_fun (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv a

theorem d_scale (hf : DifferentiableAt ℝ f x) (k : ℝ) (a : Param) :
    d a (fun q ↦ k * f q) x = k * d a f x := by
  rw [d_mul (differentiableAt_const k) hf]
  simp [d]

theorem dd_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (a b : Param) :
    d a (d b (fun q ↦ f q + g q)) x = d a (d b f) x + d a (d b g) x := by
  have he : d b (fun q ↦ f q + g q) =ᶠ[𝓝 x] fun q ↦ d b f q + d b g q :=
    ((eventually_diff hf).and (eventually_diff hg)).mono fun _ h ↦ d_add h.1 h.2 b
  rw [d_congr he, d_add ((smooth_d hf b).differentiableAt (by simp))
    ((smooth_d hg b).differentiableAt (by simp))]

theorem dd_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (a b : Param) :
    d a (d b (fun q ↦ f q - g q)) x = d a (d b f) x - d a (d b g) x := by
  have he : d b (fun q ↦ f q - g q) =ᶠ[𝓝 x] fun q ↦ d b f q - d b g q :=
    ((eventually_diff hf).and (eventually_diff hg)).mono fun _ h ↦ d_sub h.1 h.2 b
  rw [d_congr he, d_sub ((smooth_d hf b).differentiableAt (by simp))
    ((smooth_d hg b).differentiableAt (by simp))]

theorem dd_scale (hf : ContDiffAt ℝ ∞ f x) (k : ℝ) (a b : Param) :
    d a (d b (fun q ↦ k * f q)) x = k * d a (d b f) x := by
  have he : d b (fun q ↦ k * f q) =ᶠ[𝓝 x] fun q ↦ k * d b f q :=
    (eventually_diff hf).mono fun _ h ↦ d_scale h k b
  rw [d_congr he, d_scale ((smooth_d hf b).differentiableAt (by simp))]

theorem dd_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (a b : Param) :
    d a (d b (fun q ↦ f q * g q)) x =
      f x * d a (d b g) x + d b g x * d a f x +
        (g x * d a (d b f) x + d b f x * d a g x) := by
  have he : d b (fun q ↦ f q * g q) =ᶠ[𝓝 x] fun q ↦ f q * d b g q + g q * d b f q :=
    ((eventually_diff hf).and (eventually_diff hg)).mono fun _ h ↦ d_mul h.1 h.2 b
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  have hdf := (smooth_d hf b).differentiableAt (by simp)
  have hdg := (smooth_d hg b).differentiableAt (by simp)
  rw [d_congr he, d_add (hf'.fun_mul hdg) (hg'.fun_mul hdf), d_mul hf' hdg, d_mul hg' hdf]

end Hopf.Ambient.Surface
