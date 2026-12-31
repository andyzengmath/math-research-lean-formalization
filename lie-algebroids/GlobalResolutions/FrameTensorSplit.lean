module

public import GlobalResolutions.FrameFiber
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# The combined splitting on the real tensor fibers

The free coordinates are indexed by degree and then by the basis within that degree.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {G : Type*} [Fintype G] [DecidableEq G] {a : G → ℕ}

private theorem block_mulVec (P : ∀ g, Matrix (Fin (a g)) (Fin (a g)) ℝ)
    (z : (Σ g, Fin (a g)) → ℝ) (g : G) (b : Fin (a g)) :
    (Matrix.blockDiagonal' P).mulVec z ⟨g, b⟩ =
      (P g).mulVec (fun j => z ⟨g, j⟩) b := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single g]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k hk
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]

variable {A : Type*} [CommRing A] [Algebra A ℝ] {M : G → Type*}
    [∀ g, AddCommGroup (M g)] [∀ g, Module A (M g)]
    {i : ∀ g, M g →ₗ[A] Fin (a g) → A} {r : ∀ g, (Fin (a g) → A) →ₗ[A] M g}

/-- Assemble the tensor splittings so that the composite on the free coordinates
is the evaluated block diagonal projection. -/
theorem graded_fiber_split (h : ∀ g, (r g).comp (i g) = LinearMap.id) :
    ∃ (I : (∀ g, ℝ ⊗[A] M g) →ₗ[ℝ] (Σ g, Fin (a g)) → ℝ)
      (R : ((Σ g, Fin (a g)) → ℝ) →ₗ[ℝ] ∀ g, ℝ ⊗[A] M g),
      R.comp I = LinearMap.id ∧
      I.comp R = (Matrix.blockDiagonal' fun g =>
        (algebraMap A ℝ).mapMatrix (projection (i g) (r g))).mulVecLin ∧
      ∀ v : ∀ g, M g, I (fun g => 1 ⊗ₜ[A] v g) =
        fun b => algebraMap A ℝ (i b.1 (v b.1) b.2) := by
  choose I R hRI hIR hI using fun g => fiber_split (h g)
  let E := LinearEquiv.piCurry ℝ (fun g (_ : Fin (a g)) => ℝ)
  refine ⟨E.symm.toLinearMap.comp (LinearMap.piMap I),
    (LinearMap.piMap R).comp E.toLinearMap, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    funext g
    exact LinearMap.congr_fun (hRI g) (v g)
  · apply LinearMap.ext
    intro z
    funext ⟨g, b⟩
    rw [Matrix.mulVecLin_apply, block_mulVec]
    have ht := LinearMap.congr_fun (hIR g) (fun j => z ⟨g, j⟩)
    rw [Matrix.toLin'_apply'] at ht
    exact congrFun ht b
  · intro v
    funext ⟨g, b⟩
    exact congrFun (hI g (v g)) b

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
