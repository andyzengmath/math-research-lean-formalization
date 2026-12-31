module

public import GlobalResolutions.CEGradedComm
public import GlobalResolutions.CEWordInduction

@[expose] public section

/-!
# The Koszul action on the real suspension
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- A factor of weight `p` crosses an arbitrary sum of homogeneous terms. -/
def weightSign (p : ℤ) : Module.End ℝ (Split ℝ G) :=
  (grading ℝ G).grade.liftPieces fun d => koszul (p * d) • LinearMap.id

theorem weightSign_apply (p : ℤ) {d : ℤ} {z : Split ℝ G} (hz : Homogeneous ℝ G d z) :
    weightSign G p z = koszul (p * d) • z := by
  rw [weightSign, Balanced.Grading.liftPieces_of_mem _ _ ((mem_grading ℝ G).mpr hz)]
  rfl

theorem weightSign_one (p : ℤ) : weightSign G p 1 = 1 := by
  rw [weightSign_apply G p homogeneous_one, mul_zero, koszul_zero, one_smul]

theorem weightSign_mul (p : ℤ) (u v : Split ℝ G) :
    weightSign G p (u * v) = weightSign G p u * weightSign G p v := by
  induction u using (grading ℝ G).grade.induction with
  | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
  | hom d x hx =>
    induction v using (grading ℝ G).grade.induction with
    | add u v hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
    | hom e y hy =>
      have h := (mem_grading ℝ G).mp hx
      have k := (mem_grading ℝ G).mp hy
      rw [weightSign_apply G p (h.mul k), weightSign_apply G p h, weightSign_apply G p k,
        smul_mul_assoc, mul_smul_comm, mul_add, koszul_add, mul_smul]

theorem weightSign_comm (p q : ℤ) (z : Split ℝ G) :
    weightSign G p (weightSign G q z) = weightSign G q (weightSign G p z) := by
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | hom d x hx =>
    have h := (mem_grading ℝ G).mp hx
    rw [weightSign_apply G p h, weightSign_apply G q h, map_zsmul, map_zsmul,
      weightSign_apply G p h, weightSign_apply G q h, smul_comm]

theorem weightSign_symbol (p : ℤ) (i : ℕ) (x : G i) :
    weightSign G p (symbol ℝ G i x) = koszul (p * degree i) • symbol ℝ G i x :=
  weightSign_apply G p (.gen i x)

theorem symbol_mul_weightSign (i : ℕ) (x : G i) (z : Split ℝ G) :
    symbol ℝ G i x * z = weightSign G (degree i) z * symbol ℝ G i x := by
  induction z using (grading ℝ G).grade.induction with
  | add u v hu hv => rw [mul_add, map_add, add_mul, hu, hv]
  | hom d y hy =>
    have h := (mem_grading ℝ G).mp hy
    rw [weightSign_apply G _ h, smul_mul_assoc, symbol_comm ℝ G i x h]

end GlobalResolutions.Kernel.CE
