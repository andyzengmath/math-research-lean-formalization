module

public import GlobalResolutions.HeightOrientation
public import GlobalResolutions.LowerHeightIntegral
public import GlobalResolutions.OuterTraces

@[expose] public section

/-!
# Inner faces of the simplicial coboundary

With the common Stokes phase, every lower trace is an omitted-vertex
term. This leaves the upper traces in increasing height order.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m N d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The top integral with the suspended word sign on a positive-dimensional simplex. -/
def wordIntegral {q : Fin N → ℕ} (f : ∀ i, Coefficient E A d (q i)) (x : E) : A :=
  (-1 : ℝ) ^ wordExponent q • ∫ w, topValue f 0 x w ∂measure N d

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

/-- Inner faces of the simplicial coboundary, in vertex order. -/
def innerFaces : A :=
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.val + 1) •
    wordIntegral (fun i => (Bar.Face.omitVertex j.castSucc.succ).pullForm (f i)) x

/-- Upper faces with both the word and the boundary signs included. -/
def upperTraces : A :=
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q •
    ∫ w, heightTop theta f 0 x j 1 w ∂measure (n + 1) m

/-- The negative lower term carries precisely the sign of the omitted inner vertex. -/
theorem signed_lower_height (j : Fin (m + 1)) :
    -((-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) •
      (-1 : ℝ) ^ (n + 1 + j.val) •
        (∫ w, heightTop theta f 0 x j 0 w ∂measure (n + 1) m)) =
    (-1 : ℝ) ^ (j.val + 1) •
      wordIntegral (fun i => (Bar.Face.omitVertex j.castSucc.succ).pullForm (f i)) x := by
  rw [wordIntegral, integral_lower_height, smul_smul, ← neg_smul, wordSign_lowerHeight,
    mul_smul]

theorem heightBoundary_eq_inner_add_upper :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • heightBoundary theta f 0 x =
      innerFaces f x + upperTraces f x := by
  rw [heightBoundary, Finset.smul_sum, innerFaces, upperTraces, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub, smul_sub, sub_eq_add_neg, add_comm, signed_lower_height, smul_smul,
    wordSign_upperHeight, mul_smul]

end GlobalResolutions.Kernel.TimeShuffle.Raw
