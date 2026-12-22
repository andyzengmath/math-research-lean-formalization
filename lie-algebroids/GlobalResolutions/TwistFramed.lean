module

public import GlobalResolutions.TwistEstimates
public import GlobalResolutions.TwistGrading

@[expose] public section

/-!
# The framed Taylor series in the graded matrix algebra

Linear projections carry normal convergence to individual entries. The
matrix estimate and the support calculation apply to exactly the same
series, with the operator norm from the supremum norm on the frame.
-/

open Filter Set
open scoped ContDiff Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- A fixed continuous linear map acts on the output of each derivative,
including derivatives within the parameter set at its faces. -/
theorem Normal.map {A B J : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {u : J → E → A} {v : E → A}
    (h : Normal P u v) (hP : UniqueDiffOn ℝ P) (L : A →L[ℝ] B) :
    Normal P (fun j => L ∘ u j) (L ∘ v) := by
  refine ⟨fun j => (h.term_smooth j).continuousLinearMap_comp L,
    h.smooth.continuousLinearMap_comp L, ?_, ?_⟩
  · intro K hKP hK a
    refine Summable.of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      ?_ ((h.summable_sup_norm K hKP hK a).mul_left ‖L‖)
    intro j
    refine Real.iSup_le (fun x => ?_)
      (mul_nonneg (norm_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
    have hc := (h.term_smooth j).continuousOn_iteratedFDerivWithin (m := a) (by simp) hP
    rw [L.iteratedFDerivWithin_comp_left (h.term_smooth j x (hKP x.property)) hP
      (hKP x.property) (by simp)]
    refine (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    let := isCompact_iff_compactSpace.mp hK
    exact le_ciSup (isCompact_range (hc.norm.mono hKP).domRestrict).bddAbove x
  · intro K hKP hK a
    let D := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin a => E) A B L
    have ht := D.uniformContinuous.comp_tendstoUniformlyOn (h.uniform K hKP hK a)
    refine (ht.congr_right ?_).congr (Eventually.of_forall ?_)
    · intro x hx
      exact (L.iteratedFDerivWithin_comp_left (h.smooth x (hKP hx)) hP
        (hKP hx) (by simp)).symm
    · intro t x hx
      dsimp only [Function.comp_apply]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (L.iteratedFDerivWithin_comp_left (h.term_smooth j x (hKP hx)) hP
          (hKP hx) (by simp)).symm

/-- The ordered block series converges normally in the operator norm and
entrywise. It takes values in the (k, 0) block of the required internal
degree. At arity zero this is the series before adding the identity edge. -/
theorem matrix_taylor {n : Type*} [Fintype n] [DecidableEq n] [FiniteDimensional ℝ E]
    {k d : ℕ} (obj : n → Fin (k + 1)) (grade : n → ℤ) (m : Fin k → ℤ)
    (f : Components (Input k) E (Matrix n n ℝ) d) (hf : SmoothPositive P f)
    (hP : UniqueDiffOn ℝ P) (hs : ∀ x ∈ P, Grading.InputSupport obj grade m f x) :
    Normal P (blockTerm m f) (taylor m f) ∧
    (∀ r c, Normal P (fun j x => blockTerm m f j x r c) (fun x => taylor m f x r c)) ∧
    ∀ x ∈ P, ∀ r c, taylor m f x r c ≠ 0 →
      obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = (∑ i, m i) - k - d := by
  have hn := normal_taylor m f hf hP
  refine ⟨hn, ?_, fun x hx => Grading.block_support (hs x hx)⟩
  intro r c
  exact hn.map hP (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ r c))

end GlobalResolutions.Kernel.Twist
