module

public import GlobalResolutions.StokesWordTraces

@[expose] public section

/-!
# The limit of the integrated coordinate derivative

Use the smooth identity first, then take the limit on each face. This
uses only the first derivatives of the substituted paths.
-/

open Set MeasureTheory Filter GlobalResolutions.Kernel.Stokes
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r : ℕ)

private theorem time_heights (k : Fin (n + 2)) (w : Times n × Times (m + 1))
    (hw : w ∈ domain n (m + 1)) :
    (timeFace (m + 1) k 0 + timeTangent (m + 1) k w).2 ∈ cube (m + 1) := by
  rw [← timeFace_affine]
  exact hw.2

private theorem height_heights (j : Fin (m + 1)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (w : Times (n + 1) × Times m) (hw : w ∈ domain (n + 1) m) :
    (heightFace (n + 1) j c 0 + heightTangent (n + 1) j w).2 ∈ cube (m + 1) := by
  rw [← heightFace_affine]
  exact (mapsTo_heightFace (n + 1) j hc hw).2

private theorem volume_prod_haar (N d : ℕ) :
    (volume : Measure (Times N × Times d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

include hf hx

theorem integrable_timeTop (k : Fin (n + 2)) :
    (∀ l, Integrable (timeTop (smoothTheta l) f r x k) (measure n (m + 1))) ∧
      Integrable (timeTop theta f r x k) (measure n (m + 1)) := by
  have := volume_prod_haar n (m + 1)
  exact integrableOn_restrictedTop (μ := volume) hf hx r (timeAxes n m ∘ finSumFinEquiv)
    _ _ (isCompact_domain n (m + 1)) (time_heights k)

theorem integrable_heightTop (j : Fin (m + 1)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (∀ l, Integrable (heightTop (smoothTheta l) f r x j c) (measure (n + 1) m)) ∧
      Integrable (heightTop theta f r x j c) (measure (n + 1) m) := by
  have := volume_prod_haar (n + 1) m
  exact integrableOn_restrictedTop (μ := volume) hf hx r direction _ _
    (isCompact_domain (n + 1) m) (height_heights j hc)

variable [CompleteSpace A]

theorem tendsto_integral_timeTop (k : Fin (n + 2)) :
    Tendsto (fun l => ∫ w, timeTop (smoothTheta l) f r x k w ∂measure n (m + 1))
      atTop (𝓝 (∫ w, timeTop theta f r x k w ∂measure n (m + 1))) := by
  have := volume_prod_haar n (m + 1)
  exact tendsto_integral_restrictedTop (μ := volume) hf hx r (timeAxes n m ∘ finSumFinEquiv)
    _ _ (isCompact_domain n (m + 1)) (time_heights k)

theorem tendsto_integral_heightTop (j : Fin (m + 1)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun l => ∫ w, heightTop (smoothTheta l) f r x j c w ∂measure (n + 1) m)
      atTop (𝓝 (∫ w, heightTop theta f r x j c w ∂measure (n + 1) m)) := by
  have := volume_prod_haar (n + 1) m
  exact tendsto_integral_restrictedTop (μ := volume) hf hx r direction _ _
    (isCompact_domain (n + 1) m) (height_heights j hc)

/-- Convergence of the finite sum of oriented face integrals. -/
theorem tendsto_wordBoundary :
    Tendsto (fun l => wordBoundary (smoothTheta l) f r x) atTop
      (𝓝 (wordBoundary theta f r x)) := by
  unfold wordBoundary
  refine Tendsto.add (tendsto_finsetSum _ fun k _ => ?_) (tendsto_finsetSum _ fun j _ => ?_)
  · exact (tendsto_integral_timeTop hf hx r k).const_smul _
  · exact ((tendsto_integral_heightTop hf hx r j (right_mem_Icc.mpr zero_le_one)).sub
      (tendsto_integral_heightTop hf hx r j (left_mem_Icc.mpr zero_le_one))).const_smul _

/-- The integrated coordinate derivative of the smooth word tends to the
clipped boundary sum. Convergence is taken on each face after restriction. -/
theorem tendsto_integral_smoothWord :
    Tendsto (fun l => ∫ w, coordinateDerivative (smoothWord l f r x) w
        ∂measure (n + 1) (m + 1)) atTop (𝓝 (wordBoundary theta f r x)) := by
  simp only [integral_smoothWord hf hx]
  exact tendsto_wordBoundary hf hx r

end GlobalResolutions.Kernel.TimeShuffle.Raw
