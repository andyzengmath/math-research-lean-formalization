module

public import GlobalResolutions.ClosedSlotProduct
public import GlobalResolutions.GaugeSlice
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# The Grassmann differential on a closed edge

In degree one the crossing of the right one-form cancels the Leibniz sign.
The projection acts on the left after differentiation.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Project the relative differential onto the image of a zero-form. -/
def grassmann {p : ℕ} (P U : Forms E R p) : Forms E R p :=
  product 0 P (differential U)

variable {x : E} {P U V : Forms E R 1} {t : Times 1}

theorem product_one (m : ℤ) (U V : Forms E R 1) (y : E × Times 1)
    (v : Fin 1 → Times 1) :
    product m U V 1 y v = U 1 y v * V 0 y ![] + (-1 : ℝ) ^ m • (U 0 y ![] * V 1 y v) := by
  have hs : (Finset.univ.filter fun s : Fin 2 × Fin 2 => s.1.val + s.2.val = (1 : Fin 2).val) =
      {(1, 0), (0, 1)} := by decide
  rw [product_apply, hs, Finset.sum_pair (by decide), Pi.add_apply,
    add_apply, productPiece_zero_right, productPiece_zero_left,
    show m * ((1 : Fin (1 + 1)).val : ℤ) = m by simp,
    Subsingleton.elim (0 : Fin 0 → Times 1) ![]]

private theorem differential_one (U : Forms E R 1) (ht : t ∈ ordered 1)
    (v : Fin 1 → Times 1) :
    differential U 1 (x, t) v =
      fderivWithin ℝ (fun s => U 0 (x, s) ![]) (ordered 1) t (v 0) := by
  change exteriorDerivative (U 0) (x, t) v = _
  rw [exteriorDerivative_zero_form _ _ ht]
  rfl

private theorem derivative_one (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x)
    (m : ℤ) (ht : t ∈ ordered 1) (v : Fin 1 → Times 1) :
    differential (product m U V) 1 (x, t) v =
      differential U 1 (x, t) v * V 0 (x, t) ![] +
        U 0 (x, t) ![] * differential V 1 (x, t) v := by
  simp only [differential_one _ ht, product_zero_apply]
  rw [fderivWithin_fun_mul' (uniqueDiffOn_ordered 1 t ht)
    ((hu.differentiableWithinAt 0 ht).continuousAlternatingMap_apply_const ![])
    ((hv.differentiableWithinAt 0 ht).continuousAlternatingMap_apply_const ![])]
  exact add_comm _ _

private theorem grassmann_zero (P U : Forms E R 1) : grassmann P U 0 = 0 := by
  ext y v
  rw [grassmann]
  erw [product_zero_apply]
  simp

/-- The graded Leibniz rule for a form fixed by the projection on the closed edge. -/
theorem grassmann_leibniz (hz : ZeroFormAt P x) (hu : SmoothSliceAt U x)
    (hv : SmoothSliceAt V x)
    (hfix : ∀ d t, t ∈ ordered 1 → ∀ v, P 0 (x, t) ![] * U d (x, t) v = U d (x, t) v)
    (m : ℤ) (d : Fin (1 + 1)) {t : Times 1} (ht : t ∈ ordered 1) :
    grassmann P (product m U V) d (x, t) =
      (product (m + 1) (grassmann P U) V + (-1 : ℝ) ^ m • product m U (differential V))
        d (x, t) := by
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by simp), ← two_mul, (even_two_mul m).neg_one_zpow]
  cases d using Fin.cases with
  | zero =>
    ext v
    rw [grassmann_zero, Pi.add_apply, Pi.add_apply, add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_apply]
    erw [product_zero_apply (m + 1) (grassmann P U) V, product_zero_apply m U (differential V)]
    simp [grassmann_zero]
  | succ i =>
    rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [Pi.add_apply, Pi.add_apply, add_apply, Pi.smul_apply, Pi.smul_apply, smul_apply]
    erw [product_one (m + 1) (grassmann P U) V (x, t) v, product_one m U (differential V) (x, t) v]
    simp only [grassmann_zero, differential_zero, Pi.zero_apply, zero_apply,
      mul_zero, zero_mul, smul_zero, add_zero, zero_add, smul_smul, hsign, one_smul]
    rw [grassmann, hz.product_left _ _ ht, grassmann, hz.product_left _ _ ht]
    erw [derivative_one hu hv m ht]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hfix 0 t ht]

/-- On the edge a second projected differentiation has no remaining form degree. -/
theorem grassmann_square (P U : Forms E R 1) (d : Fin (1 + 1)) {t : Times 1} (ht : t ∈ ordered 1) :
    grassmann P (grassmann P U) d (x, t) = 0 := by
  have hd : differential (grassmann P U) 1 (x, t) = 0 := by
    ext v
    rw [differential_one _ ht]
    simp [grassmann_zero]
  cases d using Fin.cases with
  | zero =>
    rw [grassmann_zero]
    rfl
  | succ i =>
    rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one]
    ext v
    rw [grassmann]
    erw [product_one]
    simp [hd]

end GlobalResolutions.Kernel.Bar.Projected
