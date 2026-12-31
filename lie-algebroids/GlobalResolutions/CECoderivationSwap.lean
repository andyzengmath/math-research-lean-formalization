module

public import GlobalResolutions.CECoderivation
public import GlobalResolutions.CEGradedCocomm

@[expose] public section

/-!
# The two terms of a coderivation on a graded symmetric input

The two actions of a homogeneous map on a cocommutative coproduct
are graded swaps of each other. This lets us cut after multiplication
by a sum of letters even when their weights differ.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem gradedSwap_rTensor {a : ℤ} {D : Module.End ℝ (Split ℝ G)}
    (hD : HasWeightShift G a D) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    gradedSwap G (D.rTensor (Split ℝ G) t) =
      TensorProduct.map (weightSign G a) D (gradedSwap G t) := by
  induction t using gradedTensor_induction with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul p q x y hx hy =>
    rw [LinearMap.rTensor_tmul, gradedSwap_tmul G (hD hx) hy, gradedSwap_tmul G hx hy,
      map_zsmul, TensorProduct.map_tmul, weightSign_apply G _ hy, zsmul_left_tensor,
      add_mul, koszul_add]
    exact mul_smul (koszul (p * q)) (koszul (a * q)) (y ⊗ₜ[ℝ] D x)

theorem coderivationTensor_coproduct {a : ℤ} {D : Module.End ℝ (Split ℝ G)}
    (hD : HasWeightShift G a D) (z : Split ℝ G) :
    coderivationTensor G a D (coproduct G z) =
      D.rTensor (Split ℝ G) (coproduct G z) +
        gradedSwap G (D.rTensor (Split ℝ G) (coproduct G z)) := by
  rw [gradedSwap_rTensor G hD, gradedSwap_coproduct]
  rfl

theorem coproduct_linearPart_mul (v : ⨁ i, G i) (z : Split ℝ G) :
    coproduct G (linearPart ℝ G v * z) =
      let L := LinearMap.mul ℝ (Split ℝ G) (linearPart ℝ G v)
      L.rTensor (Split ℝ G) (coproduct G z) +
        gradedSwap G (L.rTensor (Split ℝ G) (coproduct G z)) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    have h : HasWeightShift G (degree i) (LinearMap.mul ℝ (Split ℝ G) (symbol ℝ G i x)) := by
      intro d y hy
      rw [add_comm d (degree i)]
      exact (Homogeneous.gen i x).mul hy
    dsimp only
    rw [linearPart_of, coproduct_cons, ← coderivationTensor_coproduct G h]
    rfl
  | add x y hx hy =>
    dsimp only at hx hy ⊢
    rw [map_add, add_mul, map_add, hx, hy, map_add, LinearMap.rTensor_add, LinearMap.add_apply,
      map_add]
    exact add_add_add_comm _ _ _ _

end GlobalResolutions.Kernel.CE
