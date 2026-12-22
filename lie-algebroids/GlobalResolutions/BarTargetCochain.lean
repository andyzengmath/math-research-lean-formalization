module

public import GlobalResolutions.BarAlgebraOutput
public import GlobalResolutions.BarFaceNormalized
public import GlobalResolutions.BarFaceComposition
public import GlobalResolutions.BarInputCochainSum

@[expose] public section

/-!
# The full target equation on faces

The target uses one differential and one product for each cut of the
morphism list. Its evaluation on any injective simplex agrees with the
two series formed directly on that face, with the original parameter.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain signedProduct)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- Full coboundary with all arity splits, each in the unsuspended convention. -/
def targetCochain : Cochain (Δ[p] : SSet.{0}) A :=
  Raw.full (faceSeries m f x) + ∑ a, taylorProduct m f x a

theorem faceSeries_normalized : (faceSeries m f x).Normalized :=
  Face.onFaces_normalized _

theorem targetCochain_normalized : (targetCochain m f x).Normalized := by
  refine (faceSeries_normalized m f x).full.add (Raw.Cochain.Normalized.sum _ _ ?_)
  intro a _
  unfold taylorProduct frontSeries backSeries
  exact ((faceSeries_normalized _ _ _).signedProduct (faceSeries_normalized _ _ _) _).zsmul _

theorem Face.inclusion_top (e : Face p q) :
    e.inclusion.app _ (Face.top q) = e.simplex := rfl

theorem full_faceSeries_apply (e : Face p q) :
    (Raw.full (faceSeries m f x)).val q e.simplex =
      fullFaces m (fun i => e.pull (f i)) x := by
  rw [fullFaces_eq, ← e.inclusion_top]
  cases q with
  | zero => rfl
  | succ q => simp only [Raw.full, ← SSet.δ_naturality_apply, Face.faceSeries_inclusion]

theorem taylorProduct_apply (a : Fin (k + 1)) (e : Face p q) :
    (taylorProduct m f x a).val q e.simplex =
      (taylorProduct m (fun i => e.pull (f i)) x a).val q (Face.top q) := by
  rw [← e.inclusion_top]
  simp only [taylorProduct, Raw.Cochain.smul_val, signedProduct, frontSeries, backSeries,
    Prism.cochainProduct, Prism.slice_naturality, Face.faceSeries_inclusion]

theorem targetCochain_apply (e : Face p q) :
    (targetCochain m f x).val q e.simplex =
      outputSum m (fun i => e.pull (f i)) x := by
  rw [targetCochain, Raw.Cochain.add_val, Raw.Cochain.sum_val, full_faceSeries_apply, outputSum_eq,
    fullFaces_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => taylorProduct_apply m f x a e)

theorem targetCochain_object (m : Fin 0 → ℤ) (f : Input 0 → Forms E A p) :
    let v := faceSeries m f x
    targetCochain m f x = Raw.full v + signedProduct 1 v v := by
  have h : outputDegree m = 1 := by simp [outputDegree]
  dsimp only
  rw [targetCochain, Fin.sum_univ_one, taylorProduct_source, objectFaceSeries_zero,
    h, koszul_one, neg_neg, one_smul]

theorem targetCochain_positive (m : Fin (k + 1) → ℤ) (f : Input (k + 1) → Forms E A p) :
    targetCochain m f x = twistedTarget m f x +
      ∑ i : Fin k, taylorProduct m f x i.succ.castSucc := by
  rw [targetCochain, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero,
    taylorProduct_source, taylorProduct_target, neg_zsmul]
  simp only [twistedTarget, sub_eq_add_neg]
  ac_rfl

end GlobalResolutions.Kernel.Bar
