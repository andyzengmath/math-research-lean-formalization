module

public import GlobalResolutions.FrameEmbedding
public import GlobalResolutions.FrameTensorSplit
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

/-!
# Tensor fibers as the range of the padded projection

The ambient vector comes from the inclusions of the free summands.
-/

open scoped DirectSum Matrix TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem pad_range {V b : Type*} [AddCommGroup V] [Module ℝ V] [Fintype b]
    [DecidableEq b] {P : Matrix b b ℝ} {I : V →ₗ[ℝ] b → ℝ} {R : (b → ℝ) →ₗ[ℝ] V}
    (hRI : R.comp I = LinearMap.id) (hIR : I.comp R = P.mulVecLin) (e : b ↪ n) :
    ∃ F : V ≃ₗ[ℝ] LinearMap.range (pad e e P).mulVecLin,
      ∀ v, (F v).val = (inclusion e).mulVec (I v) := by
  let J := (inclusion e).mulVecLin.comp I
  let S := R.comp (inclusion e)ᵀ.mulVecLin
  have hSJ : S.comp J = LinearMap.id := by
    dsimp only [J, S]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (inclusion e).mulVecLin,
      ← Matrix.mulVecLin_mul, transpose_inclusion_mul, Matrix.mulVecLin_one,
      LinearMap.id_comp, hRI]
  have hJS : J.comp S = (pad e e P).mulVecLin := by
    dsimp only [J, S]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ R I, hIR, pad,
      Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc]
  have hinv : Function.LeftInverse S J := fun v => LinearMap.congr_fun hSJ v
  have he : LinearMap.range J = LinearMap.range (pad e e P).mulVecLin := by
    rw [← hJS, LinearMap.range_comp_of_range_eq_top J
      (LinearMap.range_eq_top.mpr hinv.surjective)]
  exact ⟨(LinearEquiv.ofInjective J hinv.injective).trans (LinearEquiv.ofEq _ _ he),
    fun _ => rfl⟩

variable {G : Type*} [Fintype G] [DecidableEq G] {a : G → ℕ}
    {A : Type*} [CommRing A] [Algebra A ℝ] {M : G → Type*}
    [∀ g, AddCommGroup (M g)] [∀ g, Module A (M g)]
    {i : ∀ g, M g →ₗ[A] Fin (a g) → A} {r : ∀ g, (Fin (a g) → A) →ₗ[A] M g}

/-- The embedded fiber of a family of graded splittings, on all evaluated sections. -/
theorem tensor_range (h : ∀ g, (r g).comp (i g) = LinearMap.id)
    (e : (Σ g, Fin (a g)) ↪ n) :
    ∃ F : (∀ g, ℝ ⊗[A] M g) ≃ₗ[ℝ] LinearMap.range
        (pad e e (Matrix.blockDiagonal' fun g =>
          (algebraMap A ℝ).mapMatrix (projection (i g) (r g)))).mulVecLin,
      ∀ v : ∀ g, M g, (F (fun g => 1 ⊗ₜ[A] v g)).val =
        (inclusion e).mulVec (fun b => algebraMap A ℝ (i b.1 (v b.1) b.2)) := by
  obtain ⟨I, R, hRI, hIR, hI⟩ := graded_fiber_split h
  obtain ⟨F, hF⟩ := pad_range hRI hIR e
  refine ⟨F, fun v => ?_⟩
  rw [hF, hI]

/-- On a homogeneous generator the other degrees contribute zero to the ambient vector. -/
theorem tensor_sum_range (h : ∀ g, (r g).comp (i g) = LinearMap.id)
    (e : (Σ g, Fin (a g)) ↪ n) :
    ∃ F : (⨁ g, ℝ ⊗[A] M g) ≃ₗ[ℝ] LinearMap.range
        (pad e e (Matrix.blockDiagonal' fun g =>
          (algebraMap A ℝ).mapMatrix (projection (i g) (r g)))).mulVecLin,
      ∀ (g : G) (v : M g),
        (F (DirectSum.lof ℝ G (fun j => ℝ ⊗[A] M j) g (1 ⊗ₜ[A] v))).val =
          (inclusion e).mulVec
            (fun b => algebraMap A ℝ (i b.1 (Pi.single g v b.1) b.2)) := by
  obtain ⟨F, hF⟩ := tensor_range h e
  refine ⟨(DirectSum.linearEquivFunOnFintype ℝ G _).trans F, fun g v => ?_⟩
  rw [LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_lof]
  have hs : Pi.single (M := fun j => ℝ ⊗[A] M j) g (1 ⊗ₜ[A] v) =
      fun j => (1 : ℝ) ⊗ₜ[A] (Pi.single (M := M) g v j) := by
    funext j
    by_cases hj : j = g
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, TensorProduct.tmul_zero]
  rw [hs, hF]

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
