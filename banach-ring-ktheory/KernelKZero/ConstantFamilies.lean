module

public import KernelKZero.FiniteRankApproximation
public import KernelKZero.QuasiInverse

/-!
# Constant families of kernels and the values of a family

A kernel on the line defines a constant family of kernels (`constFamily`), and a family of kernels
has a value at every point of the base (`evalFamily`). Both maps are homomorphisms, and the
composition `evalFamily x ∘ constFamily` is the identity. So the theorem on small matrices
of families is also true for kernels on the line (`isQuasiregular_lineKernels`): a square matrix `S`
of such kernels is quasi-regular, so `1 + S` is invertible, if the entries of `S` vanish outside a
given square of the plane and are small enough.
-/

@[expose] public section

open SmoothKernels
open scoped ContDiff

namespace KernelKZero

section Families

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {Γ : AddSubgroup B}

variable (Γ) in
/-- The constant family of kernels. -/
def constFamily : lineKernels →ₙₐ[ℂ] kernelFamilies Γ where
  toFun K := ⟨fun p ↦ K.1 p.2, K.2.1.comp contDiff_snd, by
    obtain ⟨R, hR⟩ := lineKernels.exists_bound K
    exact ⟨R, fun _ u v h ↦ hR u v h⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem constFamily_apply (K : lineKernels) (p : (B ⧸ Γ) × ℝ × ℝ) :
    (constFamily Γ K).1 p = K.1 p.2 := rfl

/-- The value of a family of kernels at a point, as a homomorphism. -/
def evalFamily (x : B ⧸ Γ) : kernelFamilies Γ →ₙₐ[ℂ] lineKernels where
  toFun := kernelFamilies.eval x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem evalFamily_apply (x : B ⧸ Γ) (K : kernelFamilies Γ) (p : ℝ × ℝ) :
    (evalFamily x K).1 p = K.1 (x, p) := rfl

theorem evalFamily_constFamily (x : B ⧸ Γ) (K : lineKernels) :
    evalFamily x (constFamily Γ K) = K := rfl

end Families

/-- **Small matrices of kernels are quasi-regular.** For given `n` and `R` there is a constant
`δ > 0` such that an `n × n` matrix of smooth kernels with support in `[-R, R] × [-R, R]` is
quasi-regular if the absolute values of its entries are at most `δ`. -/
theorem isQuasiregular_lineKernels (n : ℕ) (R : ℝ) :
    ∃ δ > 0, ∀ S : Matrix (Fin n) (Fin n) lineKernels,
      (∀ k l u v, R < |u| ∨ R < |v| → (S k l).1 (u, v) = 0) → (∀ k l p, ‖(S k l).1 p‖ ≤ δ) →
        IsQuasiregular S := by
  obtain ⟨δ, hδ, h⟩ := isQuasiregular_kernelFamilies n R
  refine ⟨δ, hδ, fun S hS hSδ ↦ ?_⟩
  have h₁ : IsQuasiregular (S.map (constFamily (⊥ : AddSubgroup ℝ))) :=
    h _ (fun k l _ u v huv ↦ hS k l u v huv) fun k l p ↦ hSδ k l p.2
  exact isQuasiregular_map (evalFamily (0 : ℝ ⧸ (⊥ : AddSubgroup ℝ)) :
    kernelFamilies (⊥ : AddSubgroup ℝ) →ₙ+* lineKernels) h₁

end KernelKZero
