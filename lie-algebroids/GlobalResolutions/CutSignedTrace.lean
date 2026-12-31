module

public import GlobalResolutions.CutWordSign
public import GlobalResolutions.CutFaceProduct

@[expose] public section

/-!
# Signs of the actual upper cuts

The crossing sign is absorbed by the two shorter word signs. The
remaining scalar is the sign of the suspended prefix, even at a cut
whose block degrees force the product to vanish.
-/

open Set Filter GlobalResolutions.Kernel.Upper
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

namespace Cut

variable {N m l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ} (hn : l + r = N) (hm : a + b = m)
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

theorem signed_productOfEq :
    (-1 : ℝ) ^ wordExponent q • productOfEq hn hm f 0 x =
      wordIntegral (frontFormsOfEq hn hm f) x * wordIntegral (backFormsOfEq hn hm f) x := by
  subst N m
  exact signed_product f x

theorem signed_height_productOfEq :
    (-1 : ℝ) ^ a • (-1 : ℝ) ^ wordExponent q • productOfEq hn hm f 0 x =
      (-1 : ℝ) ^ prefixSurplus q l •
        (wordIntegral (frontFormsOfEq hn hm f) x * wordIntegral (backFormsOfEq hn hm f) x) := by
  subst N m
  rw [prefixSurplus, ← surplus_front q]
  exact signed_height_product f x

end Cut

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i))
    (x : E) (j : Fin (m + 1)) (k : Fin (n + 2))

theorem wordSign_upperProduct :
    (-1 : ℝ) ^ wordExponent q • upperProduct f 0 x j k = faceProduct f x j k :=
  signed_productOfEq (split_length k) (split_length j) f x

theorem signed_upperProduct :
    (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q • upperProduct f 0 x j k =
      (-1 : ℝ) ^ prefixSurplus q k.val • faceProduct f x j k :=
  signed_height_productOfEq (split_length k) (split_length j) f x

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {f x}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

theorem signed_upperCut :
    (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q • upperCut theta f 0 x j k =
      (-1 : ℝ) ^ prefixSurplus q k.val • faceProduct f x j k := by
  rw [upperCut_eq_product hf hx, signed_upperProduct]

theorem tendsto_signed_upperCut :
    Tendsto (fun h => (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q •
      upperCut (smoothTheta h) f 0 x j k) atTop
        (𝓝 ((-1 : ℝ) ^ prefixSurplus q k.val • faceProduct f x j k)) := by
  rw [← signed_upperProduct]
  exact ((tendsto_upper_product hf hx 0 j k).const_smul _).const_smul _

end GlobalResolutions.Kernel.TimeShuffle.Raw
