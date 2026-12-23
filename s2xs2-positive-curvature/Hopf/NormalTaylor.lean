import Hopf.NormalNaturality
import Hopf.NormalTranslation
import Hopf.NormalBlocks

/-!
# The general normal-variation and translation formulas
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P Q : Tensor} {x : Param}

/-- The ordinary Taylor polynomial of order two in all seven variables. -/
def taylor (F : Change → ℝ) (s : Change) : ℝ :=
  F 0 + fderiv ℝ F 0 s + (1/2) * fderiv ℝ (fderiv ℝ F) 0 s s

/-- The first variation of the lowered second fundamental form under the metric
perturbation. Any differentiable variation of the normal test vector gives the same value. -/
theorem metric_variation (h : Adapted M x) (hp : Regular P x) (hq : Regular Q x)
    (i j z : Param) {n : ℝ → Space}
    (hn : DifferentiableAt ℝ n 0) (hz : n 0 = ver z) :
    HasDerivAt (fun r ↦ acceleration M P Q x i j (0,r) (n r)) (shape P x i j z) 0 := by
  have hr : HasDerivAt (fun r : ℝ ↦ ((0 : Motion),r)) (0,1) 0 :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const (0 : ℝ) (0 : Motion)) (hasDerivAt_id' 0)
  have hd := (smooth_acceleration h.toRegular hp hq i j).differentiableAt (by simp)
  have ha := hd.hasFDerivAt.comp_hasDerivAt 0 hr
  have hu : d ((0,1) : Change) (acceleration M P Q x i j) 0 (ver z) =
      shape P x i j z := by
    rw [acceleration, diff_polynomial (h.smooth_christ i j) (hp.smooth_christ i j)
      (hq.smooth_christ i j)]
    simp [d, christ, shape]
  convert ha.clm_apply hn.hasDerivAt using 1
  · rfl
  · change _ = d (0,1) (acceleration M P Q x i j) 0 (n 0) +
      acceleration M P Q x i j 0 (deriv n 0)
    rw [hz, h.acceleration_zero, hu]
    simp

/-- The spatial Hessian in the variation is that of the unperturbed curvature. -/
theorem full_hessian (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    (a b : Change) :
    fderiv ℝ (fderiv ℝ (curvature M P Q x)) 0 a b =
      H M x a.1 b.1 + a.2 * L (coeff M x) (D P) x b.1 + b.2 * L (coeff M x) (D P) x a.1 +
      2*a.2*b.2 * (G (coeff M x) (D P x) - κ/2 * curlQ Q x) := by
  rw [← d_d (smooth_curvature h hp hq), mixed_curvature h hp hq, h.H_affine]

/-- Lemma 4.1 for an arbitrary symmetric perturbation with zero angular part
and an arbitrary second-order tensor. -/
theorem variation (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    (v : Motion) (r : ℝ) :
    taylor (curvature M P Q x) (v,r) =
      1/2 * H M x v v + r * L (coeff M x) (D P) x v +
        r^2 * (G (coeff M x) (D P x) - κ/2 * curlQ Q x) := by
  have dz : fderiv ℝ (curvature M P Q x) 0 (v,r) = 0 := curvature_stationary h hp hq _
  rw [taylor, h.curvature_zero, dz, full_hessian h hp hq]
  dsimp only
  ring

/-- Proposition 5.1. Agreement with the prescription is needed only as a germ. -/
theorem translated_variation (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    {f : Param → Param} {w : Param → Columns} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hw : ContDiffAt ℝ ∞ w x) (hd : D P =ᶠ[𝓝 x] fun y ↦ T (coeff M) f y + w y)
    (v : Motion) (r : ℝ) :
    let z := v + r • slope (f x)
    taylor (curvature M P Q x) (v,r) =
      1/2 * H M x z z + r * (L (coeff M x) w x z - comm (J (coeff M) f) x z) +
        r^2 * translationConstant (coeff M) f w x (curlQ Q x) := by
  have ht := h.smooth_T hf.self_of_nhds
  have he := (h.near.and hf).mono fun _ hy ↦ hy.1.energy hy.2
  rw [variation h hp hq, L_congr (coeff M x) hd, L_add _ ht hw, hd.eq_of_nhds]
  exact translate_quadratic (coeff M) (H M x) h.H_symmetric h.B_invertible h.B_symmetric
    hf.self_of_nhds hw ht (commutator h hf) he (curlQ Q x) v r

end Hopf.Ambient.Normal
