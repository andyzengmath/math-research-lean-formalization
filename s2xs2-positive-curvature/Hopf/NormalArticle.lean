import Hopf.NormalGeometric
import Hopf.NormalPrescription

/-!
# Normal variation and the rotation commutator for twice sectional curvature
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P Q : Tensor} {x : Param}

theorem path_critical (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x) :
    ContDiffAt ℝ ∞ (path M P Q x) 0 ∧ path M P Q x 0 = 0 ∧
      fderiv ℝ (path M P Q x) 0 = 0 := by
  have he := path_eq h hp.toRegular hq
  refine ⟨(smooth_curvature h hp hq).congr_of_eventuallyEq he,
    he.eq_of_nhds.trans (h.curvature_zero P Q), ?_⟩
  rw [he.fderiv_eq]
  exact ContinuousLinearMap.ext fun a ↦ curvature_stationary h hp hq a

/-- The covector L is the spatial derivative of the first metric derivative. -/
theorem transverse_differential (h : Adapted M x) (hp : TangentZero P x)
    (hq : Regular Q x) (v : Motion) :
    d (v,0) (d (0,1) (path M P Q x)) 0 = L (coeff M x) (D P) x v := by
  rw [dd_congr (path_eq h hp.toRegular hq), d_d (smooth_curvature h hp hq),
    full_hessian h hp hq]
  simp

/-- Lemma 4.1. Both the curvature on the left and the unperturbed Hessian
on the right use the curvature commutator of the metric connection. -/
theorem normal_variation (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    (v : Motion) (r : ℝ) :
    taylor (path M P Q x) (v,r) =
      1/2 * planeHessian M x v v + r * L (coeff M x) (D P) x v +
        r^2 * (G (coeff M x) (D P x) - κ/2 * curlQ Q x) := by
  rw [taylor_germ (path_eq h hp.toRegular hq), h.planeHessian_eq, variation h hp hq]

/-- Lemma 4.2 for every locally smooth normal field. -/
theorem normal_naturality (h : Adapted M x) {f : Param → Param}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (v : Motion) :
    L (coeff M x) (J (coeff M) f) x v = planeHessian M x v (jet f x) := by
  rw [h.planeHessian_eq, naturality h hf]

/-- Proposition 5.1. Translation in the first slope cancels the commutator. -/
theorem rotation_translation (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    {f : Param → Param} {w : Param → Columns} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hw : ContDiffAt ℝ ∞ w x) (hd : D P =ᶠ[𝓝 x] fun y ↦ T (coeff M) f y + w y)
    (v : Motion) (r : ℝ) :
    let z := v + r • slope (f x)
    taylor (path M P Q x) (v,r) =
      1/2 * planeHessian M x z z + r * (L (coeff M x) w x z - comm (J (coeff M) f) x z) +
        r^2 * translationConstant (coeff M) f w x (curlQ Q x) := by
  rw [taylor_germ (path_eq h hp.toRegular hq), h.planeHessian_eq]
  exact translated_variation h hp hq hf hw hd v r

/-- A tensor realizing the prescription at every point sufficiently close to x. -/
theorem realizes_jet {W : Param → Columns} {χ : Param → ℝ}
    (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ W y)
    (hc : ∀ᶠ z in 𝓝 (0 : Param), ContDiffAt ℝ ∞ χ z) (hz : χ 0 = 1) :
    TangentZero (prescribe W χ) x ∧ D (prescribe W χ) =ᶠ[𝓝 x] W :=
  ⟨tangentZero_prescribe hw hc, hw.mono fun _ h ↦ D_prescribe h hc.self_of_nhds hz⟩

/-- The arbitrary-array identity for any infinitesimal motion with zero Jacobi array. -/
theorem tilt_identity (h : Adapted M x) {f : Param → Param} {W : Param → Columns}
    (hf : ContDiffAt ℝ ∞ f x) (hw : ContDiffAt ℝ ∞ W x) (hj : J (coeff M) f x = 0) :
    L (coeff M x) W x (jet f x) = κ * contraction f W x :=
  L_jet_of_J_eq_zero (coeff M) h.B_invertible h.B_symmetric hf hw hj

end Hopf.Ambient.Normal
