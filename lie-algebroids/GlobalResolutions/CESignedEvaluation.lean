module

public import GlobalResolutions.CECoproductWords
public import GlobalResolutions.CEGradedSwap
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

/-!
# Evaluation of the two tensor factors
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [Ring A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Evaluate a pair of real cochains with the graded tensor sign. -/
def signedEval (f g : Split ℝ G →ₗ[ℝ] A) : Split ℝ G ⊗[ℝ] Split ℝ G →ₗ[ℝ] A :=
  (LinearMap.mul' ℝ A).comp ((TensorProduct.map f g).comp (signTensor G))

theorem signedEval_tmul (f g : Split ℝ G →ₗ[ℝ] A) {p q : ℤ} {x y : Split ℝ G}
    (hx : Homogeneous ℝ G p x) (hy : Homogeneous ℝ G q y) :
    signedEval A G f g (x ⊗ₜ[ℝ] y) = koszul (p * q) • (f x * g y) := by
  rw [signedEval, LinearMap.comp_apply, LinearMap.comp_apply, signTensor_tmul G hx hy,
    map_zsmul, TensorProduct.map_tmul, map_zsmul, LinearMap.mul'_apply]

/-- For a right cochain of weight q, only the left factor crosses that degree. -/
theorem signedEval_weight_right (f g : Split ℝ G →ₗ[ℝ] A) (q : ℤ)
    (hg : ∀ {d y}, Homogeneous ℝ G d y → q ≠ d → g y = 0)
    {p : ℤ} {x : Split ℝ G} (hx : Homogeneous ℝ G p x) (y : Split ℝ G) :
    signedEval A G f g (x ⊗ₜ[ℝ] y) = koszul (q * p) • (f x * g y) := by
  induction y using (grading ℝ G).grade.induction with
  | add u v hu hv => rw [TensorProduct.tmul_add, map_add, hu, hv, map_add, mul_add, zsmul_add]
  | hom d y hy =>
    have h := (mem_grading ℝ G).mp hy
    rw [signedEval_tmul A G f g hx h]
    by_cases e : q = d
    · rw [e, mul_comm p]
    · rw [hg h e, mul_zero, smul_zero, smul_zero]

/-- Convolution is a linear cochain on the whole real suspension. -/
def signedConvolution (f g : Split ℝ G →ₗ[ℝ] A) : Split ℝ G →ₗ[ℝ] A :=
  (signedEval A G f g).comp (coproduct G)

theorem signedConvolution_weight (f g : Split ℝ G →ₗ[ℝ] A) (q : ℤ)
    (hg : ∀ {d y}, Homogeneous ℝ G d y → q ≠ d → g y = 0) (z : Split ℝ G) :
    signedConvolution A G f g z =
      LinearMap.mul' ℝ A (TensorProduct.map (f.comp (weightSign G q)) g (coproduct G z)) := by
  change signedEval A G f g (coproduct G z) = _
  induction coproduct G z using gradedTensor_induction with
  | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]
  | tmul p _ x y hx _ =>
    rw [signedEval_weight_right A G f g q hg hx y, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.comp_apply, weightSign_apply G _ hx, map_zsmul,
      smul_mul_assoc]

end GlobalResolutions.Kernel.CE
