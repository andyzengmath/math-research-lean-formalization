module

public import GlobalResolutions.BarSeriesGrading
public import GlobalResolutions.MatrixCoeff

@[expose] public section

/-!
# The internal grading of the Taylor series

Forgetting the object displacement leaves the same grading and parity
used in Alexander–Whitney convolution. The width of the finite set of
weights therefore bounds the simplex degrees of the series.
-/

open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open GlobalResolutions.Raw (matrixCoeff matrixWidth)
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {n : Type*} [Fintype n] [DecidableEq n] {grade : n → ℤ}
    {M : Matrix n n ℝ} {s t : ℤ} {p k l : ℕ} {obj : n → Fin (l + 1)}

theorem mem_matrixCoeff_iff :
    M ∈ (matrixCoeff ℝ grade).grade t ↔ ∀ r c, M r c ≠ 0 → grade r - grade c = t := by
  constructor
  · intro h r c hrc
    by_contra hn
    exact hrc (h r c hn)
  · intro h r c hrc
    by_contra hn
    exact hrc (h r c hn)

theorem mem_matrixCoeff_of_shift (h : M ∈ shift obj grade s t) :
    M ∈ (matrixCoeff ℝ grade).grade t :=
  mem_matrixCoeff_iff.mpr fun r c hrc => (h r c hrc).2

variable {E : Type*} {m step : Fin k → ℤ} {x : E}
    {f : Input k → Forms E (Matrix n n ℝ) p}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) step i) (inputDegree m i) (f i) x)

include hf

/-- This also covers a vertex and a word whose marked letters skip or repeat objects. -/
theorem series_mem_matrixCoeff :
    series m f x ∈ (matrixCoeff ℝ grade).grade (outputDegree m - p) :=
  mem_matrixCoeff_of_shift (series_mem_shift hf)

theorem series_zero_of_matrixWidth (hp : outputDegree m + matrixWidth grade < (p : ℤ)) :
    series m f x = 0 :=
  (matrixCoeff ℝ grade).below (by rw [GlobalResolutions.Raw.matrixCoeff_width]; omega)
    (series_mem_matrixCoeff hf)

end GlobalResolutions.Kernel.Bar
