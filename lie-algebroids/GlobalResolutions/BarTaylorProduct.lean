module

public import GlobalResolutions.BarFaceSeries
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# Taylor products at every cut

Collect each interior word cut with all simplex splits before
separating the two endpoint products. Arity zero has just one
product, even though both sides contain only insertions.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain signedProduct)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- One ordinary product of Taylor cochains, with the remaining bar sign. -/
def taylorProduct (a : Fin (k + 1)) : Cochain (Δ[p] : SSet.{0}) A :=
  koszul (cutExponent m a) • signedProduct (outputDegree (frontDegrees m a))
    (frontSeries m f x a) (backSeries m f x a)

theorem taylorProduct_top (a : Fin (k + 1)) :
    (taylorProduct m f x a).val p (Face.top p) =
      ∑ r : Fin (p + 1), (-1 : ℝ) ^ cutExponent m a •
        splitProduct m f x a r.val (p - r.val) (by omega) := by
  rw [taylorProduct, Raw.Cochain.smul_val, koszul_smul_real, signedProduct]
  dsimp only
  rw [Raw.splits_eq_sum, Finset.smul_sum]
  rfl

theorem cutAtSplit_neg (r s : ℕ) (h : r + s = p) :
    -cutAtSplit m f r s h x = ∑ a : Fin (k + 1),
      (-1 : ℝ) ^ cutExponent m a • splitProduct m f x a r s h := by
  subst p
  change -cuts r s m f x = _
  rw [cuts, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← neg_smul, cutSign_normalized, splitProduct_eq, smul_smul]

theorem allCuts_neg :
    -allCuts m f x =
      ∑ a : Fin (k + 1), (taylorProduct m f x a).val p (Face.top p) := by
  rw [allCuts, ← Finset.sum_neg_distrib]
  simp_rw [cutAtSplit_neg, taylorProduct_top]
  exact Finset.sum_comm

theorem outputSum_eq :
    outputSum m f x = (Raw.full (faceSeries m f x)).val p (Face.top p) +
      ∑ a : Fin (k + 1), (taylorProduct m f x a).val p (Face.top p) := by
  rw [outputSum, fullFaces_eq, sub_eq_add_neg, allCuts_neg]

end GlobalResolutions.Kernel.Bar
