import Hopf.NormalFields
import Hopf.NormalQuotient

/-!
# Polarization of the two acceleration products
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P Q : Tensor} {x : Param} (h : Adapted M x) (hp : TangentZero P x)
  (hq : Regular Q x)

include h hp hq

theorem smooth_productTerm (i j k l : Param) :
    ContDiffAt ℝ ∞ (productTerm M P Q x i j k l) 0 :=
  ((h.smooth_raised hp.toRegular hq).clm_apply
    (smooth_acceleration h.toRegular hp.toRegular hq i j)).clm_apply
      (smooth_acceleration h.toRegular hp.toRegular hq k l)

theorem diff_productTerm (i j k l : Param) (a : Change) :
    d a (productTerm M P Q x i j k l) 0 = 0 :=
  first_zero_product (h.smooth_raised hp.toRegular hq)
    (smooth_acceleration h.toRegular hp.toRegular hq i j)
    (smooth_acceleration h.toRegular hp.toRegular hq k l)
    (h.acceleration_zero _ _ _ _) (h.acceleration_zero _ _ _ _) a

theorem mixed_productTerm (i j k l : Param) (a b : Change) :
    d a (d b (productTerm M P Q x i j k l)) 0 =
      columnRate M P x a i j ((coeff M x).B.inverse (columnRate M P x b k l)) +
      columnRate M P x b i j ((coeff M x).B.inverse (columnRate M P x a k l)) := by
  apply (second_zero_product (h.smooth_raised hp.toRegular hq)
    (smooth_acceleration h.toRegular hp.toRegular hq i j)
    (smooth_acceleration h.toRegular hp.toRegular hq k l)
    (h.acceleration_zero _ _ _ _) (h.acceleration_zero _ _ _ _) a b).trans
  rw [h.raised_zero P Q _ _ (h.acceleration_horizontal hp hq b k l),
    h.raised_zero P Q _ _ (h.acceleration_horizontal hp hq a k l)]
  simp only [h.acceleration_vertical hp.toRegular hq]

theorem smooth_correction : ContDiffAt ℝ ∞ (correction M P Q x) 0 :=
  (smooth_productTerm h hp hq _ _ _ _).sub (smooth_productTerm h hp hq _ _ _ _)

theorem diff_correction (a : Change) : d a (correction M P Q x) 0 = 0 := by
  have hv (i j k l : Param) :=
    (smooth_productTerm h hp hq i j k l).differentiableAt (by simp)
  have he := (hv eU eV eU eV).hasFDerivAt.sub (hv eU eU eV eV).hasFDerivAt
  exact (DFunLike.congr_fun he.fderiv a).trans (by
    change d a (productTerm _ _ _ _ _ _ _ _) 0 - d a (productTerm _ _ _ _ _ _ _ _) 0 = _
    rw [diff_productTerm h hp hq, diff_productTerm h hp hq, sub_zero])

omit h hp hq in
theorem second_sub {f g : Change → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (a b : Change) :
    d a (d b (fun s ↦ f s - g s)) 0 = d a (d b f) 0 - d a (d b g) 0 := by
  have he : d b (fun s ↦ f s - g s) =ᶠ[𝓝 0] fun s ↦ d b f s - d b g s := by
    filter_upwards [eventually_diff hf, eventually_diff hg] with y hy hz
    exact DFunLike.congr_fun (hy.hasFDerivAt.sub hz.hasFDerivAt).fderiv b
  rw [d_congr he]
  exact DFunLike.congr_fun (((smooth_d hf b).differentiableAt (by simp)).hasFDerivAt.sub
    ((smooth_d hg b).differentiableAt (by simp)).hasFDerivAt).fderiv a

theorem mixed_correction (a b : Change) :
    κ * d a (d b (correction M P Q x)) 0 =
      crossG (coeff M x) (J (coeff M) (affine x a.1) x + a.2 • D P x)
        (J (coeff M) (affine x b.1) x + b.2 • D P x) := by
  rw [← columnRate_eq M P x a, ← columnRate_eq M P x b, crossG_expand]
  unfold correction
  rw [second_sub (smooth_productTerm h hp hq eU eV eU eV) (smooth_productTerm h hp hq eU eU eV eV),
    mixed_productTerm h hp hq, mixed_productTerm h hp hq]
  simp only [columns]
  ring

theorem smooth_numerator : ContDiffAt ℝ ∞ (numerator M P Q x) 0 :=
  (smooth_correction h hp hq).sub
    (contDiffAt_const.mul (smooth_angular h.toRegular hp.toRegular hq))

theorem diff_numerator (a : Change) : d a (numerator M P Q x) 0 = 0 := by
  have h₁ := (smooth_correction h hp hq).differentiableAt (by simp)
  have h₂ := (smooth_angular h.toRegular hp.toRegular hq).differentiableAt (by simp)
  apply (DFunLike.congr_fun (h₁.hasFDerivAt.sub (h₂.hasFDerivAt.const_mul (1/2))).fderiv a).trans
  change d a (correction M P Q x) 0 - 1/2 * d a (angular M P Q x) 0 = 0
  rw [diff_correction h hp hq, h.diff_angular hp hq, mul_zero, sub_zero]

omit hp hq in
theorem Adapted.numerator_zero (P Q : Tensor) : numerator M P Q x 0 = 0 := by
  simp [numerator, correction, productTerm, h.angular_origin, h.acceleration_zero]

end Hopf.Ambient.Normal
