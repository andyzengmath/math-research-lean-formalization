module

public import GlobalResolutions.CECoproductGrading

@[expose] public section

/-!
# Weight signs on the two output factors
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem tensor_weightSign (p : ℤ) {d : ℤ} {t : Split ℝ G ⊗[ℝ] Split ℝ G}
    (ht : t ∈ tensorPart G d) :
    TensorProduct.map (weightSign G p) (weightSign G p) t = koszul (p * d) • t := by
  refine tensorPart_induction (P := fun s =>
    TensorProduct.map (weightSign G p) (weightSign G p) s = koszul (p * d) • s) ht ?_ ?_
  · intro i j x y hx hy he
    rw [TensorProduct.map_tmul, weightSign_apply G _ hx, weightSign_apply G _ hy,
      zsmul_left_tensor, zsmul_right_tensor, ← he, mul_add, koszul_add]
    exact (mul_smul (koszul (p * i)) (koszul (p * j)) _).symm
  · intro u v hu hv
    rw [map_add, hu, hv, zsmul_tensor_add]

theorem coproduct_weightSign (p : ℤ) (z : Split ℝ G) :
    coproduct G (weightSign G p z) =
      TensorProduct.map (weightSign G p) (weightSign G p) (coproduct G z) := by
  induction z using (grading ℝ G).grade.induction with
  | add u v hu hv => simp only [map_add, hu, hv]
  | hom d x hx =>
    have h := (mem_grading ℝ G).mp hx
    rw [weightSign_apply G p h, map_zsmul, tensor_weightSign G p (coproduct_mem_tensorPart h)]

end GlobalResolutions.Kernel.CE
