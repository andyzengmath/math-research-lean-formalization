module

public import GlobalResolutions.SectionFiber
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

@[expose] public section

/-!
# Evaluation of balanced tensors as alternating maps

Scalar forms and sections are evaluated at the same point. The resulting
alternating maps take values in the real tensor fiber at that point.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE.Fiber

variable {A G M U : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [AddCommGroup M] [Module A M] [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ}
    (χ : A →+* ℝ) (w : M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ (a : A) m v, w (a • m) v = χ a * w m v)

/-- Pointwise evaluation in the fiber, balanced over the coefficient ring. -/
def sample : (G ⊗[A] M) →+ (U [⋀^Fin k]→ₗ[ℝ] Fiber χ G) := by
  let rankOne (g : G) : M →+ (U [⋀^Fin k]→ₗ[ℝ] Fiber χ G) := by
    refine AddMonoidHom.mk' (fun m => (w m).toAlternatingMap.smulRight (sectionValue χ g)) ?_
    intro m n
    apply AlternatingMap.ext
    intro v
    change w (m + n) v • sectionValue χ g = w m v • sectionValue χ g + w n v • sectionValue χ g
    rw [map_add, add_apply, add_smul]
  have hadd (g h : G) : rankOne (g + h) = rankOne g + rankOne h := by
    apply AddMonoidHom.ext
    intro m
    apply AlternatingMap.ext
    intro v
    change w m v • sectionValue χ (g + h) = w m v • sectionValue χ g + w m v • sectionValue χ h
    rw [map_add, smul_add]
  refine TensorProduct.liftAddHom (R := A) (AddMonoidHom.mk' rankOne hadd) ?_
  intro a g m
  apply AlternatingMap.ext
  intro v
  change w m v • sectionValue χ (a • g) = w (a • m) v • sectionValue χ g
  rw [sectionValue_smul, hw, smul_smul, mul_comm]

theorem sample_tmul (g : G) (m : M) (v : Fin k → U) :
    sample χ w hw (g ⊗ₜ[A] m) v = w m v • sectionValue χ g := rfl

variable [Module.Finite A G] [Module.Projective A G]

/-- Pairing with a global dual section agrees with evaluating the scalar contraction. -/
theorem sample_test (t : G ⊗[A] M) (l : G →ₗ[A] A) (v : Fin k → U) :
    test χ l (sample χ w hw t v) = w (tensorPair A G M t l) v := by
  induction t using TensorProduct.inductionOn with
  | tmul g m =>
    rw [sample_tmul, map_smul, test_sectionValue, smul_eq_mul, tensorPair_tmul, hw, mul_comm]
  | add x y hx hy =>
    simp only [map_add, add_apply, LinearMap.add_apply, hx, hy]

end GlobalResolutions.Kernel.CE.Fiber
