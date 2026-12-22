module

public import GlobalResolutions.BarTaylorProduct

@[expose] public section

/-!
# Endpoint terms of the bar equation

The source end has no morphisms on the right, and the target end
has none on the left. In arity zero these are the same cut.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain signedProduct)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

section Endpoints

variable {k p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- The series of nonempty structure words at object a, on all faces. -/
def objectFaceSeries (a : Fin (k + 1)) : Cochain (Δ[p] : SSet.{0}) A :=
  faceSeries (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x

private theorem arity_zero (h : k = 0) (u : Forms E A p) (hu : ∀ i, f i = u) :
    faceSeries m f x = faceSeries (Fin.elim0 : Fin 0 → ℤ) (fun _ => u) x := by
  subst k
  exact congrArg₂ (fun m f => faceSeries m f x) (Subsingleton.elim m _) (funext hu)

theorem objectFaceSeries_zero (m : Fin 0 → ℤ) (f : Input 0 → Forms E A p) (x : E) :
    objectFaceSeries f x 0 = faceSeries m f x := by
  symm
  refine arity_zero m f x rfl _ ?_
  rintro (i | i)
  · change Fin 1 at i
    rw [Subsingleton.elim i 0]
  · exact Fin.elim0 i

theorem frontSeries_source :
    frontSeries m f x 0 = faceSeries m f x := by
  have h : (fun i : Input k => f (frontInput (0 : Fin (k + 1)) i)) = f := by
    funext i
    cases i <;> rfl
  exact congrArg (fun g => faceSeries m g x) h

theorem backSeries_source :
    backSeries m f x 0 = objectFaceSeries f x 0 := by
  refine arity_zero _ _ _ rfl _ ?_
  rintro (i | i)
  · change Fin 1 at i
    rw [Subsingleton.elim i 0]
    rfl
  · exact Fin.elim0 i

theorem frontSeries_target :
    frontSeries m f x (Fin.last k) = objectFaceSeries f x (Fin.last k) := by
  refine arity_zero _ _ _ (Nat.sub_self k) _ ?_
  rintro (i | i)
  · apply congrArg f
    apply congrArg Sum.inl
    apply Fin.ext
    change i.val + k = k
    have hi : i.val < k - k + 1 := i.isLt
    omega
  · have hi := i.isLt
    simp at hi

theorem backSeries_target :
    backSeries m f x (Fin.last k) = faceSeries m f x := by
  have h : (fun i : Input k => f (backInput (Fin.last k) i)) = f := by
    funext i
    cases i <;> rfl
  exact congrArg (fun g => faceSeries m g x) h

theorem taylorProduct_source :
    taylorProduct m f x 0 = -koszul (outputDegree m) •
      signedProduct (outputDegree m) (faceSeries m f x) (objectFaceSeries f x 0) := by
  rw [taylorProduct, cutExponent_source, koszul_sub_one, frontSeries_source, backSeries_source]
  rfl

theorem taylorProduct_target :
    taylorProduct m f x (Fin.last k) =
      signedProduct 1 (objectFaceSeries f x (Fin.last k)) (faceSeries m f x) := by
  have h : outputDegree (frontDegrees m (Fin.last k)) = 1 := by simp [outputDegree]
  rw [taylorProduct, cutExponent_target, koszul_zero, one_smul, h,
    frontSeries_target, backSeries_target]

end Endpoints

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- In arity zero the one cut supplies the entire square. -/
theorem outputSum_object (m : Fin 0 → ℤ) (f : Input 0 → Forms E A p) (x : E) :
    let v := faceSeries m f x
    outputSum m f x = (Raw.full v + signedProduct 1 v v).val p (Face.top p) := by
  have h : outputDegree m = 1 := by simp [outputDegree]
  dsimp only
  rw [outputSum_eq, Fin.sum_univ_one, taylorProduct_source, objectFaceSeries_zero,
    h, koszul_one, neg_neg, one_smul, Raw.Cochain.add_val]

variable (m : Fin (k + 1) → ℤ) (f : Input (k + 1) → Forms E A p) (x : E)

/-- The full differential twisted by the nonempty target and source series. -/
def twistedTarget : Cochain (Δ[p] : SSet.{0}) A :=
  let v := faceSeries m f x
  Raw.full v + signedProduct 1 (objectFaceSeries f x (Fin.last _)) v -
    koszul (outputDegree m) • signedProduct (outputDegree m) v (objectFaceSeries f x 0)

/-- The cut with i+1 morphisms on the right has k−i on the left. -/
def interiorProducts : A :=
  ∑ i : Fin k, (taylorProduct m f x i.succ.castSucc).val p (Face.top p)

theorem interiorProducts_one (m : Fin 1 → ℤ) (f : Input 1 → Forms E A p) :
    interiorProducts m f x = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem outputSum_positive :
    outputSum m f x = (twistedTarget m f x).val p (Face.top p) + interiorProducts m f x := by
  rw [outputSum_eq, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero,
    taylorProduct_source, taylorProduct_target]
  simp only [twistedTarget, Raw.Cochain.sub_val, Raw.Cochain.add_val, Raw.Cochain.smul_val,
    Raw.Cochain.neg_val, neg_zsmul, interiorProducts]
  abel

end GlobalResolutions.Kernel.Bar
