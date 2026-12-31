module

public import GlobalResolutions.CETensorPair
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Pointwise evaluation of a tensor of one-forms

The two evaluations use the same scalar values, so the rank-one
operator on pure tensors descends to the balanced tensor product.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A G M U V : Type*} [CommRing A]
    [AddCommGroup G] [Module A G] [AddCommGroup M] [Module A M]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (φ : A → ℝ) (e : G →+ V) (w : M →+ (U →ₗ[ℝ] ℝ))
    (he : ∀ (a : A) x, e (a • x) = φ a • e x)
    (hw : ∀ (a : A) y u, w (a • y) u = φ a * w y u)

def sample : (G ⊗[A] M) →+ (U →ₗ[ℝ] V) := by
  let rankOne : (U →ₗ[ℝ] ℝ) →+ V →+ (U →ₗ[ℝ] V) :=
    LinearMap.toAddMonoidHom'.comp LinearMap.smulRightₗ.toAddMonoidHom
  refine TensorProduct.liftAddHom (R := A) ((rankOne.comp w).flip.comp e) ?_
  intro a x y
  apply LinearMap.ext
  intro u
  change w y u • e (a • x) = w (a • y) u • e x
  rw [he, hw, smul_smul, mul_comm]

theorem sample_tmul (x : G) (y : M) (u : U) :
    sample φ e w he hw (x ⊗ₜ[A] y) u = w y u • e x := rfl

variable [Module.Finite A G] [Module.Projective A G]

theorem sample_pair (t : G ⊗[A] M) (l : G →ₗ[A] A) (L : V →ₗ[ℝ] ℝ)
    (hl : ∀ x, φ (l x) = L (e x)) (u : U) :
    w (tensorPair A G M t l) u = L (sample φ e w he hw t u) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensorPair_tmul, hw, hl, sample_tmul, map_smul, smul_eq_mul, mul_comm]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

end GlobalResolutions.Kernel.CE
