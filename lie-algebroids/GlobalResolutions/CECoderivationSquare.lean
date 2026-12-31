module

public import GlobalResolutions.CECoderivation

@[expose] public section

/-!
# The square of an odd coderivation on the real suspension
-/

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem weightSign_add (p q : ℤ) (z : Split ℝ G) :
    weightSign G (p + q) z = weightSign G p (weightSign G q z) := by
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | hom d x hx =>
    have h := (mem_grading ℝ G).mp hx
    rw [weightSign_apply G (p + q) h, weightSign_apply G q h, map_zsmul,
      weightSign_apply G p h, add_mul, koszul_add, mul_smul, smul_comm]

variable {G} {a : ℤ} {D : Module.End ℝ (Split ℝ G)}

theorem HasWeightShift.square (hD : HasWeightShift G a D) :
    HasWeightShift G (a + a) (D.comp D) := by
  intro d z hz
  rw [LinearMap.comp_apply, ← add_assoc]
  exact hD (hD hz)

/-- An odd weight shift anticommutes with its Koszul sign. -/
theorem HasWeightShift.weightSign_odd (hD : HasWeightShift G a D) (ha : Odd a)
    (z : Split ℝ G) : weightSign G a (D z) = -D (weightSign G a z) := by
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | hom d x hx =>
    have h := (mem_grading ℝ G).mp hx
    have hsign : koszul (a * a) = -1 := by
      rw [koszul, Int.odd_iff.mp (ha.mul ha), ite_eq_right one_ne_zero]
    rw [weightSign_apply G a (hD h), weightSign_apply G a h, map_zsmul,
      mul_add, koszul_add, hsign, mul_neg_one, neg_zsmul]

/-- The mixed terms in the square cancel on the entire tensor product. -/
theorem coderivationTensor_square (hD : HasWeightShift G a D) (ha : Odd a) :
    (coderivationTensor G a D).comp (coderivationTensor G a D) =
      coderivationTensor G (a + a) (D.comp D) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, coderivationTensor_tmul, map_add]
  rw [hD.weightSign_odd ha, weightSign_add, add_assoc]
  congr 1
  rw [← add_assoc, TensorProduct.neg_tmul, TensorProduct.neg_add_cancel, zero_add]

theorem CoderivationLaw.square (h : CoderivationLaw G a D) (hD : HasWeightShift G a D)
    (ha : Odd a) : CoderivationLaw G (a + a) (D.comp D) := by
  intro z
  rw [LinearMap.comp_apply, h, h, ← coderivationTensor_square hD ha, LinearMap.comp_apply]

end GlobalResolutions.Kernel.CE
