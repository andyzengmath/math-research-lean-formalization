import Hopf.NormalProducts

/-!
# The full Hessian of the perturbed curvature
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P Q : Tensor} {x : Param}

theorem smooth_curvature (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x) :
    ContDiffAt ℝ ∞ (curvature M P Q x) 0 := by
  have nz : determinant M P Q x 0 ≠ 0 := by rw [h.determinant_zero]; norm_num
  exact (contDiffAt_const.mul (smooth_numerator h hp hq)).div
    (smooth_determinant h.toRegular hp.toRegular hq) nz

theorem Adapted.curvature_zero (h : Adapted M x) (P Q : Tensor) :
    curvature M P Q x 0 = 0 := by simp [curvature, h.numerator_zero]

theorem curvature_stationary (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    (a : Change) : d a (curvature M P Q x) 0 = 0 :=
  first_normalized (smooth_numerator h hp hq) (smooth_determinant h.toRegular hp.toRegular hq)
    (h.numerator_zero _ _) (diff_numerator h hp hq) (h.determinant_zero _ _) a

private theorem second_half {A : Change → ℝ} (ha : ContDiffAt ℝ ∞ A 0) (a b : Change) :
    d a (d b (fun s ↦ 1/2 * A s)) 0 = 1/2 * d a (d b A) 0 := by
  have he : d b (fun s ↦ 1/2 * A s) =ᶠ[𝓝 0] fun s ↦ 1/2 * d b A s := by
    filter_upwards [eventually_diff ha] with s hs
    exact DFunLike.congr_fun (hs.hasFDerivAt.const_mul _).fderiv b
  rw [d_congr he]
  exact DFunLike.congr_fun
    (((smooth_d ha b).differentiableAt (by simp)).hasFDerivAt.const_mul _).fderiv a

private theorem crossG_split (g : Data) (A B D : Columns) (r s : ℝ) :
    crossG g (A + r • D) (B + s • D) =
      crossG g A B + r * crossG g B D + s * crossG g A D + 2*r*s * G g D := by
  have diag : crossG g D D = 2 * G g D := by rw [crossG_expand, G]; ring
  rw [crossG_comm, crossG_right_add, crossG_right_smul, crossG_comm g _ A,
    crossG_comm g _ D, crossG_right_add, crossG_right_smul, crossG_right_add,
    crossG_right_smul, diag, crossG_comm g D B]
  ring

theorem mixed_curvature (h : Adapted M x) (hp : TangentZero P x) (hq : Regular Q x)
    (a b : Change) :
    d a (d b (curvature M P Q x)) 0 =
      L (coeff M x) (J (coeff M) (affine x b.1)) x a.1 +
      a.2 * L (coeff M x) (D P) x b.1 + b.2 * L (coeff M x) (D P) x a.1 +
      2*a.2*b.2 * (G (coeff M x) (D P x) - κ/2 * curlQ Q x) := by
  have he := mixed_normalized (smooth_numerator h hp hq)
    (smooth_determinant h.toRegular hp.toRegular hq)
    (h.numerator_zero _ _) (diff_numerator h hp hq) (h.determinant_zero _ _) a b
  apply he.trans
  have hu := smooth_angular h.toRegular hp.toRegular hq
  unfold numerator
  rw [second_sub (smooth_correction h hp hq) (contDiffAt_const.mul hu),
    second_half hu, mul_sub, mixed_correction h hp hq, crossG_split,
    angular, mixed_polynomial h.smooth_angularTerm hp.smooth_angularTerm hq.smooth_angularTerm,
    h.angular_mixed, hp.toRegular.angular_first, hp.toRegular.angular_first, angularTerm_zero]
  have pair (v : Motion) {C : Param → Columns} (hc : ContDiffAt ℝ ∞ C x) :
      L (coeff M x) C x v = κ * contraction (affine x v) C x +
        crossG (coeff M x) (J (coeff M) (affine x v) x) (C x) := by
    simpa only [jet_affine] using L_jet (coeff M) h.B_invertible h.B_symmetric
      (smooth_affine x v).contDiffAt hc
  rw [pair _ (h.smooth_J (smooth_affine _ _).contDiffAt), pair _ hp.smooth_D,
    pair _ hp.smooth_D]
  ring

end Hopf.Ambient.Normal
