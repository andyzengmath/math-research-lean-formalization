module

public import GlobalResolutions.MarkedDerivative
public import GlobalResolutions.InsertedSum

@[expose] public section

/-!
# The exterior derivative of the regularized word

First group the sum by the differentiated slot. The inserted
argument gives that letter's exterior derivative on the full box.
-/

open Set MeasureTheory GlobalResolutions.Kernel.Stokes
open scoped Classical

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin N → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r l : ℕ)

include hf hx

/-- The ordinary prefix degree is the exterior Leibniz sign. -/
theorem coordinateDerivative_smoothWord {w : Times N × Times (m + 1)}
    (hw : w ∈ cube N ×ˢ cube (m + 1)) :
    coordinateDerivative (smoothWord l f r x) w =
      ∑ i, (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
        pathTop (smoothTheta l) (differentiated f i) r x w := by
  rw [coordinateDerivative_factors hf hx r l hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := axes N (m + 1)
  have he := sum_inserted (q := q) (m := m) i r
    (fun a e => varyFactor l f x w i (a.removeNth v) e (v a))
    (markedDerivative l f x w v i)
    (fun _ _ _ _ ins => ins.varyFactor_eq l f x w v)
  rw [he, pathTop_sorted]
  simp only [sum_markedDerivative l f w v i (hf i) hx hw]
  rfl

/-- The integrated derivative at each approximation index. -/
theorem integral_coordinateDerivative_smoothWord :
    (∫ w, coordinateDerivative (smoothWord l f r x) w ∂measure N (m + 1)) =
      ∑ i, (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
        ∫ w, pathTop (smoothTheta l) (differentiated f i) r x w ∂measure N (m + 1) := by
  have h (i : Fin N) := integrable_pathTop (smoothForm_differentiated hf i) hx r l
  simp only [← integral_smul]
  refine Eq.trans ?_ (integral_finsetSum Finset.univ (fun i _ => (h i).smul
    ((-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j))))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (isCompact_domain N (m + 1)).measurableSet] with w hw
  exact coordinateDerivative_smoothWord hf hx r l ⟨hw.1.1, hw.2⟩

end GlobalResolutions.Kernel.TimeShuffle.Raw
