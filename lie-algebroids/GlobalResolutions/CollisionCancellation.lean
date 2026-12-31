module

public import GlobalResolutions.CollisionIntegral
public import GlobalResolutions.MergedExponent
public import GlobalResolutions.OuterTraces
public import GlobalResolutions.SuspendedWordDerivative

@[expose] public section

/-!
# Cancellation of the adjacent mergers

The scalar equation uses integer exponents of the suspended word.
The collision of letters i and i+1 has ordinal i+1 in the boundary sum.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- The two source sums of the suspended scalar equation in Section 9,
evaluated on the simplex of dimension `m + 2`. -/
def sourceBarSum (f : ∀ j, Coefficient E A (m + 1) (q j)) (x : E) : A :=
  (∑ j, (-1 : ℝ) ^ suspendedPrefix q j •
    (-1 : ℝ) ^ wordExponent (raised q j) •
      ∫ w, topValue (differentiated f j) 0 x w ∂measure (n + 1) (m + 1)) +
  ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ •
    (-1 : ℝ) ^ wordExponent (mergedDegree q i) •
      ∫ w, topValue (mergedWord f i) 0 x w ∂measure n (m + 1)

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} {f : ∀ j, Coefficient E A (m + 1) (q j)}
    (hf : ∀ j, Bar.SmoothForm P (f j)) (hx : x ∈ P)

include hf hx

/-- The common Stokes phase and the time-face orientation give the negative
of the suspended merger term, even if the suspended prefix is negative. -/
theorem signed_collision (i : Fin n) :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) •
      (-1 : ℝ) ^ (i.val + 1) •
        (∫ w, timeTop theta f 0 x i.castSucc.succ w ∂measure n (m + 1)) =
    -((-1 : ℝ) ^ suspendedPrefix q i.succ •
      (-1 : ℝ) ^ wordExponent (mergedDegree q i) •
        ∫ w, topValue (mergedWord f i) 0 x w ∂measure n (m + 1)) := by
  rw [integral_timeTop_merge hf hx, smul_smul, wordSign_merged, neg_smul, mul_smul]

/-- All collisions cancel. The two endpoints and the height faces remain. -/
theorem sourceBarSum_eq_outerBoundary :
    sourceBarSum f x =
      (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • outerBoundary theta f 0 x := by
  rw [sourceBarSum, sum_suspended_differentiated hf hx, wordBoundary_split, smul_add,
    Finset.smul_sum]
  simp_rw [signed_collision hf hx]
  rw [Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]

/-- For positive endpoint degrees only the height faces contribute. -/
theorem sourceBarSum_eq_heightBoundary (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    sourceBarSum f x =
      (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • heightBoundary theta f 0 x := by
  rw [sourceBarSum_eq_outerBoundary hf hx, outerBoundary_theta f 0 x h₀ h₁]

end GlobalResolutions.Kernel.TimeShuffle.Raw
