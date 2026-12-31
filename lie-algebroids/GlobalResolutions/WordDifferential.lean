module

public import GlobalResolutions.SmoothWordDerivative
public import GlobalResolutions.StokesWordLimit
public import GlobalResolutions.StokesEndpoints

@[expose] public section

/-!
# Interior and boundary integrals for the clipped path

The two limits concern the same sequence of integrals. Neither
limit uses a bound on second derivatives of the regularized paths.
-/

open Set Filter MeasureTheory GlobalResolutions.Kernel.Stokes
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N n d m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

theorem integrable_topValue {q : Fin N → ℕ} {f : ∀ i, Coefficient E A d (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r : ℕ) :
    Integrable (topValue f r x) (measure N d) := by
  have : (volume : Measure (Times N × Times d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← pathTop_theta]
  refine (integrableOn_jetTop (μ := volume) hf hx r direction 0 (sampleTimeL d)
    (isCompact_domain N d) ?_).2
  intro w hw i
  rw [Pi.zero_apply, zero_add]
  exact hw.2

variable [CompleteSpace A]

/-- Interior limit, computed from the derivatives of individual letters. -/
theorem tendsto_integral_differentiated {q : Fin N → ℕ}
    {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r : ℕ) :
    Tendsto (fun l => ∫ w, coordinateDerivative (smoothWord l f r x) w
        ∂measure N (m + 1)) atTop
      (𝓝 (∑ i, (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
        ∫ w, topValue (differentiated f i) r x w ∂measure N (m + 1))) := by
  simp only [integral_coordinateDerivative_smoothWord hf hx]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_integral_pathTop (smoothForm_differentiated hf i) hx r).const_smul _

variable {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r : ℕ)

include hf hx

/-- The clipped identity uses the path derivative on each face source. -/
theorem sum_differentiated_eq_wordBoundary :
    (∑ i, (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
      ∫ w, topValue (differentiated f i) r x w ∂measure (n + 1) (m + 1)) =
      wordBoundary theta f r x :=
  tendsto_nhds_unique (tendsto_integral_differentiated hf hx r)
    (tendsto_integral_smoothWord hf hx r)

/-- A zero-form can contribute to the interior sum only through its own derivative. -/
theorem differentiated_function_eq_wordBoundary (i : Fin (n + 1)) (hi : q i = 0) :
    (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
      (∫ w, topValue (differentiated f i) r x w ∂measure (n + 1) (m + 1)) =
      wordBoundary theta f r x := by
  rw [← sum_differentiated_eq_wordBoundary hf hx r]
  symm
  refine Fintype.sum_eq_single i fun j hj => ?_
  rw [integral_topValue_zero _ i ((raised_ne q (Ne.symm hj)).trans hi), smul_zero]

/-- With positive endpoint degrees, the only time terms are collisions. -/
theorem sum_differentiated_eq_faces (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    (∑ i, (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
      ∫ w, topValue (differentiated f i) r x w ∂measure (n + 1) (m + 1)) =
      (∑ k : Fin n, (-1 : ℝ) ^ (k.val + 1) •
        ∫ w, timeTop theta f r x k.succ.castSucc w ∂measure n (m + 1)) +
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ (n + 1 + j.val) •
        ((∫ w, heightTop theta f r x j 1 w ∂measure (n + 1) m) -
          ∫ w, heightTop theta f r x j 0 w ∂measure (n + 1) m) := by
  rw [sum_differentiated_eq_wordBoundary hf hx r, wordBoundary, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ, integral_timeTop_last_zero f r x h₁, Fin.castSucc_zero,
    integral_timeTop_first_zero f r x h₀, smul_zero, smul_zero, zero_add, add_zero]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
