module

public import GlobalResolutions.CutBlockIntegral
public import GlobalResolutions.UpperBlockIntegral
public import GlobalResolutions.UpperBoundary

@[expose] public section

/-!
# The upper traces as ordered products

The integral on each product domain is a product of two word integrals.
The exponent for each original height and the exponent for crossing
the two middle groups of axes are kept separate.
-/

open Set MeasureTheory Filter GlobalResolutions.Kernel.Upper
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- The term at a height and a time cut, with the crossing sign. -/
def upperProduct (f : ∀ i, Coefficient E A (m + 1) (q i))
    (s : ℕ) (x : E) (j : Fin (m + 1)) (k : Fin (n + 2)) : A :=
  Cut.productOfEq (split_length k) (split_length j) f s x

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A (m + 1) (q i)} (hf : ∀ i, Bar.SmoothForm P (f i))
    (hx : x ∈ P) (s : ℕ) (j : Fin (m + 1))

include hf hx

theorem upperCut_eq_product (k : Fin (n + 2)) :
    upperCut theta f s x j k = upperProduct f s x j k :=
  (upperCut_eq_blocks f s x j k).trans
    (integral_blockTop_of_eq (split_length k) (split_length j) hf hx s)

theorem integral_upper_products :
    (∫ w, heightTop theta f s x j 1 w ∂measure (n + 1) m) =
      ∑ k : Fin (n + 2), upperProduct f s x j k := by
  simp only [integral_upper_height hf hx, upperCut_eq_product hf hx]

theorem tendsto_upper_product (k : Fin (n + 2)) :
    Tendsto (fun h => upperCut (smoothTheta h) f s x j k) atTop
      (𝓝 (upperProduct f s x j k)) := by
  rw [← upperCut_eq_product hf hx]
  exact tendsto_upperCut hf hx s j k

theorem tendsto_upper_products :
    Tendsto (fun h => ∫ w, heightTop (smoothTheta h) f s x j 1 w ∂measure (n + 1) m)
      atTop (𝓝 (∑ k : Fin (n + 2), upperProduct f s x j k)) := by
  simp only [← upperCut_eq_product hf hx]
  exact tendsto_upper_height hf hx s j

/-- The original word sign and the upper orientation precede the cut sum. -/
theorem upperCuts_eq_products :
    upperCuts f x = ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q •
      ∑ k : Fin (n + 2), upperProduct f 0 x j k := by
  simp only [upperCuts, upperCut_eq_product hf hx]

theorem sourceBarSum_eq_inner_add_products (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    sourceBarSum f x = innerFaces f x +
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q •
        ∑ k : Fin (n + 2), upperProduct f 0 x j k := by
  rw [sourceBarSum_eq_inner_add_cuts hf hx h₀ h₁, upperCuts_eq_products hf hx]

end GlobalResolutions.Kernel.TimeShuffle.Raw
