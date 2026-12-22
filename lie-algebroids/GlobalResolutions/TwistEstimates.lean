module

public import GlobalResolutions.TwistSmooth
public import GlobalResolutions.TwistRegroup
public import GlobalResolutions.TwistNormalProduct

@[expose] public section

/-!
# Normal convergence of the framed Taylor expansions

The tuples of insertion counts, with the signed, unsuspended integrals of
the manuscript, now index the series. Equality with the analytic model is
proved on the parameter set. Normal convergence there includes all within
derivatives on every compact set and arbitrary finite partial sums.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {d k d' k' : ℕ} {P : Set E}
    (m : Fin k → ℤ) (f : Components (Input k) E A d) (hf : SmoothPositive P f)
    (m' : Fin k' → ℤ) (g : Components (Input k') E A d') (hg : SmoothPositive P g)
    (hP : UniqueDiffOn ℝ P)

include hf hP

/-- The estimate (9.9) with the grouping taken directly on homogeneous
insertion histories. The same constant works at every connection count. -/
theorem factorial_estimate {K : Set E} (hKP : K ⊆ P) (hK : IsCompact K) (a : ℕ) :
    ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
      (⨆ x : K, ‖iteratedFDerivWithin ℝ a (connectionGroup m f n) P x‖) ≤
        C * (1 + (n : ℝ)) ^ B * C ^ n / n.factorial := by
  simp only [connectionGroup_eq]
  exact ((histories d m).series (.inl 0)).factorial_estimate_within
    (coefficient (positiveForm f)) (local_coefficient (positiveForm f) hf) hP hKP hK a

/-- Arbitrary finite sums over the individual homogeneous histories. -/
theorem normal_terms :
    Normal P (term m f) (taylor m f) := by
  have hn := normal_of_equiv ((histories d m).series (.inl 0)) (coefficient (positiveForm f))
    (local_coefficient (positiveForm f) hf) hP (historyEquiv d m) (term m f)
    (term_eq_selected m f)
  apply hn.congr_total
  simpa only [connectionGroup_eq] using (taylor_eq_grouped m f hf).symm

/-- The original unsuspended series, including every tuple of insertion
counts. The arity-zero case gives the object series before its edge unit. -/
theorem normal_taylor :
    Normal P (blockTerm m f) (taylor m f) := by
  have hn := (normal_terms m f hf hP).regroup hP
  have he : blockTerm m f = fun j x =>
      ∑ r : Profile d (blocks j).length, term m f ⟨j, r⟩ x :=
    funext fun j => funext (blockTerm_eq m f j)
  rw [he]
  exact hn

include hg

/-- Two independent choices of simplex dimensions, arities, block lengths
and components. The front factor always multiplies on the left. -/
theorem normal_pairs :
    Normal P (fun p : History d k × History d' k' =>
      fun x => term m f p.1 x * term m' g p.2 x)
      (fun x => taylor m f x * taylor m' g x) :=
  (normal_terms m f hf hP).mul (normal_terms m' g hg hP) hP

/-- Ordered pairs of the complete Taylor words, grouped separately on
both sides of a cut. -/
theorem normal_taylor_product :
    Normal P (fun p : (Fin (k + 1) → ℕ) × (Fin (k' + 1) → ℕ) =>
      fun x => blockTerm m f p.1 x * blockTerm m' g p.2 x)
      (fun x => taylor m f x * taylor m' g x) :=
  (normal_taylor m f hf hP).mul (normal_taylor m' g hg hP) hP

end GlobalResolutions.Kernel.Twist
