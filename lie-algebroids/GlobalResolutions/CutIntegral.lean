module

public import GlobalResolutions.CutProduct
public import GlobalResolutions.WordDifferential
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Integrating the two shorter words

Smooth extensions restrict along the two affine embeddings.
Multiplication is continuous bilinear over the reals, so the product
integral has the front coefficient on the left for any Banach algebra.
-/

open Set MeasureTheory GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (l + r) → ℕ} {f : ∀ i, Coefficient E A (a + b + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf

theorem smooth_front (i : Fin l) : Bar.SmoothForm P (frontForms a b f i) :=
  (hf (i.castAdd r)).pull (frontFace a b)

theorem smooth_back (i : Fin r) : Bar.SmoothForm P (backForms a b f i) :=
  (hf (i.natAdd l)).pull (backFace a b)

include hx

theorem integrable_front (s : ℕ) :
    Integrable (topValue (frontForms a b f) s x) (measure l a) :=
  integrable_topValue (smooth_front hf) hx s

theorem integrable_back (s : ℕ) :
    Integrable (topValue (backForms a b f) s x) (measure r b) :=
  integrable_topValue (smooth_back hf) hx s

/-- The two inputs to multiplication may occur in any degrees. -/
theorem integral_pair [CompleteSpace A] (s t : ℕ) :
    (∫ w, topValue (frontForms a b f) s x w.1 * topValue (backForms a b f) t x w.2
      ∂(measure l a).prod (measure r b)) =
      (∫ u, topValue (frontForms a b f) s x u ∂measure l a) *
        (∫ v, topValue (backForms a b f) t x v ∂measure r b) :=
  integral_prod_bilin (ContinuousLinearMap.mul ℝ A)
    (integrable_front hf hx s) (integrable_back hf hx t)

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
