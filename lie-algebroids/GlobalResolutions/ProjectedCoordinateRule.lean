module

public import GlobalResolutions.ProjectedRightRule
public import GlobalResolutions.FrameZeroForm
public import GlobalResolutions.ProjectedPartial

@[expose] public section

/-!
# Decomposition of the relative differential

Each coordinate differential acts by a scalar on its chosen vector.
Moving it past an input picks up the input's total degree.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

open ProjectiveFrame

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- A coordinate function with values in the scalar multiples of the unit. -/
def coordinate (i : Fin p) : Forms E R p :=
  asForm (fun z => z.2 i • (1 : R))

/-- The coordinate one-form with scalar coefficients is graded central. -/
def dx (i : Fin p) : Forms E R p := differential (coordinate i)

private theorem coordinate_derivative (i : Fin p) (x : E) {t : Times p} (ht : t ∈ ordered p)
    (w : Times p) :
    fderivWithin ℝ (fun s => coordinate i 0 (x, s) ![]) (ordered p) t w =
      w i • (1 : R) := by
  let L := (ContinuousLinearMap.proj i : Times p →L[ℝ] ℝ).smulRight (1 : R)
  change fderivWithin ℝ L (ordered p) t w = L w
  rw [L.fderivWithin (uniqueDiffOn_ordered p t ht)]

private theorem dx_left (i : Fin p) (U : Forms E R p) (x : E)
    (a : Fin p) {t : Times p} (ht : t ∈ ordered p) (v : Fin (a.val + 1) → Times p) :
    product 1 (dx i) U a.succ (x, t) v =
      ∑ j : Fin (a.val + 1), (-1 : ℝ) ^ j.val •
        (v j i • U a.castSucc (x, t) (j.removeNth v)) := by
  have hz : ZeroFormAt (coordinate (R := R) i) x := asForm_zeroFormAt _ _
  rw [dx, hz.product_differential_left U a ht]
  simp only [coordinate_derivative i x ht, smul_mul_assoc, one_mul]

theorem dx_commute (i : Fin p) (x : E) (U : Forms E R p) (m : ℤ) :
    EqOnSlice x (product 1 (dx i) U) ((-1 : ℝ) ^ m • product m U (dx i)) := by
  have hz : ZeroFormAt (coordinate (R := R) i) x := asForm_zeroFormAt _ _
  intro d t ht
  rw [dx, signed_product_differential_right hz U m d t ht]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Pi.neg_apply, Pi.neg_apply, neg_apply]
  cases d using Fin.cases with
  | zero =>
    erw [product_zero_apply, product_zero_apply]
    change (0 : R) * _ = -(_ * 0)
    rw [zero_mul, mul_zero, neg_zero]
  | succ a =>
    rw [hz.product_differential_left U a ht, hz.product_differential_right U a ht, neg_neg]
    simp only [coordinate_derivative i x ht, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

private theorem expand_linear {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Times p →L[ℝ] Y) (w : Times p) :
    L w = ∑ i : Fin p, w i • L (Pi.single i (1 : ℝ)) := by
  simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

/-- Expand each differentiated argument in the coordinate basis. -/
theorem differential_coordinates (x : E) (U : Forms E R p) :
    EqOnSlice x (differential U) (∑ i : Fin p, product 1 (dx i) (partialForm i U)) := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Finset.sum_apply, Finset.sum_apply, sum_apply]
  cases d using Fin.cases with
  | zero =>
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    erw [product_zero_apply]
    exact zero_mul _
  | succ a =>
    rw [differential_succ, exteriorDerivative, extDerivWithin,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp only [dx_left _ _ _ _ ht, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expand_linear _ (v j), sum_apply, Finset.smul_sum]
    rfl

end GlobalResolutions.Kernel.Bar.Projected
