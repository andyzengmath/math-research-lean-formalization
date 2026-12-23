import Hopf.NormalSecond

/-!
# Naturality of the transverse differential
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def along (M : Tensor) (x : Param) (v : Motion) : ℝ := curvature M 0 0 x (v,0)

/-- The Hessian with respect to latitude and plane only, with the metric fixed. -/
def H (M : Tensor) (x : Param) : Hessian := fderiv ℝ (fderiv ℝ (along M x)) 0

theorem tangentZero_zero (x : Param) : TangentZero 0 x where
  smooth := .of_forall fun _ ↦ contDiffAt_const
  symmetric := .of_forall fun _ _ _ ↦ rfl
  vanish := .of_forall fun _ _ _ ↦ rfl

variable {M : Tensor} {x : Param}

private def freeze : Motion →L[ℝ] Change := ContinuousLinearMap.inl ℝ Motion ℝ

theorem Adapted.smooth_along (h : Adapted M x) : ContDiffAt ℝ ∞ (along M x) 0 :=
  (smooth_curvature h (tangentZero_zero x) (tangentZero_zero x).toRegular).comp 0
    (f := freeze) freeze.contDiff.contDiffAt

theorem Adapted.H_symmetric (h : Adapted M x) (a b : Motion) : H M x a b = H M x b a :=
  h.smooth_along.isSymmSndFDerivAt (by simp) a b

theorem Adapted.H_affine (h : Adapted M x) (a b : Motion) :
    H M x a b = L (coeff M x) (J (coeff M) (affine x b)) x a := by
  have ht := tangentZero_zero x
  have hF := smooth_curvature h ht ht.toRegular
  have mixed := mixed_curvature h ht ht.toRegular (a,0) (b,0)
  have dg (v : Motion) : d v freeze = fun _ ↦ freeze v := by
    funext z
    simp [d]
  rw [H, ← d_d h.smooth_along]
  change d a (d b (curvature M 0 0 x ∘ freeze)) 0 = _
  have hh : ContDiffAt ℝ ∞ (curvature M 0 0 x) (freeze 0) := hF
  rw [dd_chain hh freeze.contDiff.contDiffAt, dg, dg]
  have zero : d a (fun _ : Motion ↦ freeze b) 0 = 0 := by simp [d]
  rw [zero, map_zero, map_zero, add_zero, ← d_d hF]
  change d (a,0) (d (b,0) (curvature M 0 0 x)) 0 = _
  simpa only [zero_mul, mul_zero, add_zero] using mixed

/-- Lemma 4.2. The field may be defined locally. Its first jet alone determines
the result of applying the second-order operator L to the Jacobi array. -/
theorem naturality (h : Adapted M x) {f : Param → Param}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (v : Motion) :
    L (coeff M x) (J (coeff M) f) x v = H M x v (jet f x) := by
  have ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (affine x v) y :=
    .of_forall fun _ ↦ (smooth_affine x v).contDiffAt
  rw [h.H_symmetric, h.H_affine, ← h.L_J_symm ha hf, jet_affine]

/-- The full commutator law, with the geometric Hessian in the slope direction. -/
theorem commutator (h : Adapted M x) {f : Param → Param}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (v : Motion) :
    L (coeff M x) (T (coeff M) f) x v =
      H M x v (slope (f x)) - comm (J (coeff M) f) x v := by
  exact L_T_of_naturality (coeff M) hf (h.smooth_J hf.self_of_nhds)
    (h.smooth_T hf.self_of_nhds) (H M x) v (naturality h hf v)
    (naturality h (hf.mono fun _ hy ↦ contDiffAt_fst.smul hy) v)

end Hopf.Ambient.Normal
