module

public import GlobalResolutions.BarAlgebraInputForms
public import GlobalResolutions.BarChangeSigns
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# The source terms of the twisted bar equation

A structure differential pairs with a structure merger at the same object.
A morphism differential combines with the two adjacent structure products.
The other mergers are exactly the ordered compositions of two morphisms.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open Change

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {p k : ℕ}
    (m : Fin k → ℤ) (f : Input k → Forms E R p)

/-- The overall minus of the normalized equation is included in each scalar. -/
private def unaryPart (x : E) (c : Change k 0) : R :=
  -((-1 : ℝ) ^ Operation.unary.sign m c) •
    series (c.degrees m (inputDegree m (c.operand 0) + 1))
      (c.replace f (differential (f (c.operand 0)))) x

private def binaryPart (x : E) (c : Change k 1) : R :=
  -((-1 : ℝ) ^ Operation.binary.sign m c) •
    series (c.degrees m (inputDegree m (c.operand 0) + inputDegree m (c.operand 1)))
      (c.replace f (product (inputDegree m (c.operand 0)) (f (c.operand 0)) (f (c.operand 1)))) x

private theorem inputSum_parts (x : E) :
    inputSum m f x = (∑ c, unaryPart m f x c) + ∑ c, binaryPart m f x c := by
  simp only [inputSum, Operation.total, neg_add, unaryPart, binaryPart, neg_smul,
    Finset.sum_neg_distrib]
  rfl

private theorem compositionTerm_eq (x : E) (a : Fin (k - 1)) :
    compositionTerm m f a x = binaryPart m f x (mapPair (k := k) a) := by
  simp only [compositionTerm, binaryPart, mapPair_sign, mapPair_operand_zero,
    mapPair_operand_one, inputDegree, Sum.elim_inr]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace R]
    {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) {x : E}

include hf hP

private theorem curvatureTerm_eq (hx : x ∈ P) (a : Fin (k + 1)) :
    curvatureTerm m f a x =
      unaryPart m f x (dStruct a) + binaryPart m f x (structPair a) := by
  have hA := hf (.inl a)
  rw [curvatureTerm, curvature, (dStruct a).series_add _ f hf hA.differential
    (hA.product hA 1) hP hx, smul_add]
  simp only [unaryPart, binaryPart, dStruct_sign, structPair_sign, dStruct_operand,
    structPair_operand_zero, structPair_operand_one, inputDegree, Sum.elim_inl]
  rfl

private theorem homTerm_eq (hx : x ∈ P) (a : Fin k) :
    homTerm m f a x = unaryPart m f x (dMap a) + binaryPart m f x (leftStruct a) +
      binaryPart m f x (rightStruct a) := by
  have hd := (hf (.inr a)).differential
  have hl := (hf (.inl a.succ)).product (hf (.inr a)) 1
  have hr := (hf (.inr a)).product (hf (.inl a.castSucc)) (m a)
  rw [homTerm, homDifferential, sub_eq_add_neg,
    ← neg_smul ((-1 : ℝ) ^ m a) (product (m a) (f (.inr a)) (f (.inl a.castSucc))),
    (dMap a).series_add _ f hf (hd.add hl) (hr.smul _) hP hx,
    (dMap a).series_add _ f hf hd hl hP hx, (dMap a).series_smul, smul_add, smul_add,
    smul_smul]
  simp only [unaryPart, binaryPart, dMap_sign, leftStruct_sign, rightStruct_sign, dMap_operand,
    leftStruct_operand_zero, leftStruct_operand_one, rightStruct_operand_zero,
    rightStruct_operand_one, inputDegree, Sum.elim_inl, Sum.elim_inr]
  rw [add_comm (1 : ℤ) (m a), zpow_add₀ (by simp : (-1 : ℝ) ≠ 0) _ (m a),
    zpow_add₀ (by simp : (-1 : ℝ) ≠ 0) _ (1 : ℤ), zpow_one, mul_neg_one, neg_mul, mul_neg]
  rfl

/-- The three source expressions before imposing the flatness equations. -/
theorem inputSum_eq (hx : x ∈ P) :
    inputSum m f x = curvatureTerms m f x + homTerms m f x + compositionTerms m f x := by
  rw [inputSum_parts, sum_unary, sum_binary]
  simp only [curvatureTerms, homTerms, compositionTerms, curvatureTerm_eq m f hf hP hx,
    homTerm_eq m f hf hP hx, compositionTerm_eq, Finset.sum_add_distrib]
  ac_rfl

/-- Flatness cancels the structure terms on this simplex. -/
theorem inputSum_of_flat (hx : x ∈ P) (hflat : FlatAt f x) :
    inputSum m f x = homTerms m f x + compositionTerms m f x := by
  rw [inputSum_eq m f hf hP hx, curvatureTerms_zero m f hflat, zero_add]

end GlobalResolutions.Kernel.Bar
