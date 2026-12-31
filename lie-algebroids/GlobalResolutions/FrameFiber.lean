module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

/-!
# Fibers of a finite free splitting

After scalar extension to the reals, the two maps of the splitting
identify the fiber with the image of the evaluated matrix idempotent.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}

/-- Matrix of the endomorphism of the ambient finite free module. -/
def projection (i : M →ₗ[A] Fin n → A) (r : (Fin n → A) →ₗ[A] M) :
    Matrix (Fin n) (Fin n) A :=
  LinearMap.toMatrix' (i.comp r)

variable {i : M →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] M}

theorem projection_mul (h : r.comp i = LinearMap.id) :
    projection i r * projection i r = projection i r := by
  rw [projection, ← LinearMap.toMatrix'_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc r i r, h, LinearMap.id_comp]

/-- The fiber inclusion sends a section to its evaluated coordinates. -/
theorem fiber_split [Algebra A ℝ] (h : r.comp i = LinearMap.id) :
    ∃ (I : (ℝ ⊗[A] M) →ₗ[ℝ] Fin n → ℝ) (R : (Fin n → ℝ) →ₗ[ℝ] ℝ ⊗[A] M),
      R.comp I = LinearMap.id ∧
      I.comp R = Matrix.toLin' ((algebraMap A ℝ).mapMatrix (projection i r)) ∧
      ∀ v, I (1 ⊗ₜ[A] v) = algebraMap A ℝ ∘ i v := by
  let e := ((Pi.basisFun A (Fin n)).baseChange ℝ).equivFun
  have eval (v : Fin n → A) : e (1 ⊗ₜ[A] v) = algebraMap A ℝ ∘ v := by
    funext j
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one]
    simp only [e, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Pi.basisFun_repr]
  have col (j : Fin n) :
      e.symm (Pi.single j 1) = (1 : ℝ) ⊗ₜ[A] (Pi.single j (1 : A)) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, eval]
    funext k
    simp [Pi.single_apply]
  refine ⟨e.toLinearMap.comp (i.baseChange ℝ), (r.baseChange ℝ).comp e.symm.toLinearMap,
    ?_, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ e.toLinearMap e.symm.toLinearMap,
      LinearEquiv.symm_comp, LinearMap.id_comp, ← LinearMap.baseChange_comp, h,
      LinearMap.baseChange_id]
  · apply LinearMap.toMatrix'.injective
    rw [Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]
    ext j k
    simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      col, LinearMap.baseChange_tmul, eval, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, projection]
  · intro v
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    exact eval (i v)

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
