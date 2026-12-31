module

public import GlobalResolutions.OrderedProduct
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# The product rule in a real normed algebra

Each term evaluates the derivative between the factors that precede
and follow it. These surrounding factors give a continuous linear map.
-/

noncomputable section

namespace GlobalResolutions.Kernel

variable {A V I : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}

/-- Multiplication by the factors on each side of the selected position. -/
def productAt (b : Fin N → A) (i : Fin N) : A →L[ℝ] A :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ N A).toContinuousLinearMap b i

theorem productAt_apply (b : Fin N → A) (i : Fin N) (a : A) :
    productAt b i a = (List.ofFn (Function.update b i a)).prod :=
  rfl

theorem productAt_self (b : Fin N → A) (i : Fin N) :
    productAt b i (b i) = (List.ofFn b).prod := by
  rw [productAt_apply, Function.update_eq_self]

theorem productAt_congr {b c : Fin N → A} {i : Fin N} (h : ∀ j, j ≠ i → b j = c j) :
    productAt b i = productAt c i := by
  ext a
  rw [productAt_apply, productAt_apply]
  have hupdate : Function.update b i a = Function.update c i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, h j hj]
  rw [hupdate]

/-- Differentiate a finite weighted sum of products without moving the varied factor. -/
theorem fderivWithin_sum_orderedProduct [Fintype I] (c : I → ℝ)
    {f : I → Fin N → V → A} {S : Set V} {w : V}
    (hf : ∀ a i, DifferentiableWithinAt ℝ (f a i) S w)
    (hs : UniqueDiffWithinAt ℝ S w) (v : V) :
    fderivWithin ℝ (fun z => ∑ a, c a • orderedProduct (f a) z) S w v =
      ∑ a, c a • ∑ i, productAt (fun j => f a j w) i (fderivWithin ℝ (f a i) S w v) := by
  have h := HasFDerivWithinAt.fun_sum (u := Finset.univ) (fun a _ =>
    (HasFDerivWithinAt.multilinear_comp (ContinuousMultilinearMap.mkPiAlgebraFin ℝ N A)
      (fun i => (hf a i).hasFDerivWithinAt)).const_smul (c a))
  exact (congrArg (fun p : V →L[ℝ] A => p v) (h.fderivWithin hs)).trans (by simp [productAt])

end GlobalResolutions.Kernel
