module

public import GlobalResolutions.SectionFiber

@[expose] public section

/-!
# Duals of real tensor fibers

For finite projective modules the fiber of the dual identifies with the
dual of the fiber. At a surjective character every fiber value comes
from a section.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE.Fiber

variable {A : Type*} [CommRing A] (χ : A →+* ℝ)
    {G : Type*} [AddCommGroup G] [Module A G]

theorem sectionValue_surjective (hχ : Function.Surjective χ) :
    Function.Surjective (sectionValue χ (G := G)) := by
  let : Algebra A ℝ := χ.toAlgebra
  exact TensorProduct.mk_surjective A G ℝ hχ

variable [Module.Finite A G] [Module.Projective A G]

variable (G) in
/-- Scalar extension of the dual along a point evaluation. -/
def dualEquiv : Fiber χ (G →ₗ[A] A) ≃ₗ[ℝ] (Fiber χ G →ₗ[ℝ] ℝ) := by
  let : Algebra A ℝ := χ.toAlgebra
  let f := LinearMap.liftBaseChange ℝ ((Algebra.linearMap A ℝ).compRight A (M := G))
  let e := (TensorProduct.comm A ℝ (G →ₗ[A] A)).trans (dualTensorHomEquiv A G ℝ)
  have h : ⇑f = ⇑e := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul t l =>
      apply LinearMap.ext
      intro g
      change t * χ (l g) = χ (l g) * t
      exact mul_comm _ _
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hf : Function.Bijective f := by
    rw [h]
    exact e.bijective
  exact (LinearEquiv.ofBijective f hf).trans (LinearMap.liftBaseChangeEquiv ℝ)

theorem dualEquiv_sectionValue (l : G →ₗ[A] A) :
    dualEquiv χ G (sectionValue χ l) = test χ l := by
  apply covector_ext
  intro g
  rw [test_sectionValue]
  change 1 * (1 * χ (l g)) = χ (l g)
  rw [one_mul, one_mul]

end GlobalResolutions.Kernel.CE.Fiber
