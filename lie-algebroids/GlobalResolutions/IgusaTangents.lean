module

public import GlobalResolutions.IgusaSmooth
public import GlobalResolutions.IgusaStability

@[expose] public section

/-!
# Jets of the substituted Chen–Igusa paths

The derivative in a jet is always taken on the source of the affine
substitution. On a crease, the ambient derivative of the clipped map
can lose the tangent along the crease.
-/

open Filter MeasureTheory
open scoped Topology NNReal ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Differentiate the smooth path after making the affine substitution. -/
theorem smoothTheta_affine_fderiv (n : ℕ) (b : ℝ × Times d)
    (L : E →L[ℝ] (ℝ × Times d)) (x : E) :
    fderiv ℝ (fun y => smoothTheta n (b + L y)) x =
      (fderiv ℝ (smoothTheta n) (b + L x)).comp L := by
  have h := ((contDiff_smoothTheta d n).differentiable (by simp) (b + L x)).hasFDerivAt
  exact (h.comp x (L.hasFDerivAt.const_add b)).fderiv

/-- This bound is uniform in the substitution's offset and in the index. -/
theorem smoothTheta_affine_bound (d : ℕ) :
    ∃ C : ℝ≥0, ∀ n (b : ℝ × Times d) (L : E →L[ℝ] (ℝ × Times d)) (x : E),
      ‖fderiv ℝ (fun y => smoothTheta n (b + L y)) x‖ ≤ (C : ℝ) * ‖L‖ := by
  obtain ⟨C, hC⟩ := bounded_fderiv_smoothTheta d
  refine ⟨C, fun n b L x => ?_⟩
  rw [smoothTheta_affine_fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC n _) (norm_nonneg L))

variable {ι : Type*}

/-- A family of values and first derivatives with the same source space. -/
abbrev TangentJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :=
  Times (d + 1) × (E →L[ℝ] Times (d + 1))

/-- Take the value and derivative of each substituted path. -/
def affineSamples (p : ℝ × Times d → Times (d + 1)) (b : ι → ℝ × Times d)
    (L : ι → E →L[ℝ] (ℝ × Times d)) (x : E) (i : ι) : TangentJet E d :=
  (p (b i + L i x), fderiv ℝ (fun y => p (b i + L i y)) x)

theorem continuous_affineSamples (n : ℕ) (b : ι → ℝ × Times d)
    (L : ι → E →L[ℝ] (ℝ × Times d)) :
    Continuous (affineSamples (smoothTheta n) b L) := by
  refine continuous_pi fun i => ?_
  have h := (contDiff_smoothTheta d n).comp
    ((contDiff_const (c := b i)).add (L i).contDiff)
  exact h.continuous.prodMk (h.continuous_fderiv (by simp))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The limiting derivative is computed on the affine parameter space,
even for a substitution contained in a locus of nondifferentiability. -/
theorem smoothTheta_tangent (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : ℝ × Times d) (L : E →L[ℝ] (ℝ × Times d)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      smoothTheta n (b + L x) = theta (b + L x) ∧
      HasFDerivAt (fun y => theta (b + L y))
        ((fderiv ℝ (smoothTheta n) (b + L x)).comp L) x := by
  filter_upwards [smoothTheta_germ μ b L] with x hx
  filter_upwards [hx] with n hn
  have h := ((contDiff_smoothTheta d n).differentiable (by simp) (b + L x)).hasFDerivAt
  have hs := h.comp x (L.hasFDerivAt.const_add b)
  exact ⟨hn.eq_of_nhds, hn.hasFDerivAt_iff.mp hs⟩

/-- All entries stabilize together after finitely many affine substitutions. -/
theorem smoothTheta_samples [Finite ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : ι → ℝ × Times d) (L : ι → E →L[ℝ] (ℝ × Times d)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, affineSamples (smoothTheta n) b L x = affineSamples theta b L x := by
  filter_upwards [ae_all_iff.mpr fun i => smoothTheta_germ μ (b i) (L i)] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  exact funext fun i => Prod.ext (hn i).eq_of_nhds (hn i).fderiv_eq

end GlobalResolutions.Kernel
