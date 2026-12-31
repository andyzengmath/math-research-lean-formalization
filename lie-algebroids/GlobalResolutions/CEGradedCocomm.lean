module

public import GlobalResolutions.CECoproduct
public import GlobalResolutions.CEGradedSwap

@[expose] public section

/-!
# Graded cocommutativity of the real coproduct
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

private theorem koszul_add_tensor (p q : ℤ) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    koszul (p + q) • t = koszul p • koszul q • t := by
  rw [koszul_add]
  exact mul_smul (koszul p) (koszul q) t

private theorem gradedSwap_cutAction_tmul (i : ℕ) (x : G i) {p q : ℤ} {u v : Split ℝ G}
    (hu : Homogeneous ℝ G p u) (hv : Homogeneous ℝ G q v) :
    gradedSwap G (cutAction G i x (u ⊗ₜ[ℝ] v)) =
      cutAction G i x (gradedSwap G (u ⊗ₜ[ℝ] v)) := by
  have hx := Homogeneous.gen (A := ℝ) (E := G) i x
  rw [gradedSwap_tmul G hu hv, map_zsmul]
  simp only [cutAction_tmul, weightSign_apply G _ hu, weightSign_apply G _ hv,
    zsmul_left_tensor, map_add, map_zsmul, gradedSwap_tmul G (hx.mul hu) hv,
    gradedSwap_tmul G hu (hx.mul hv), zsmul_tensor_add]
  rw [add_mul, add_comm (degree i * q), mul_add, mul_comm p (degree i),
    koszul_add_tensor, koszul_add_tensor, koszul_tensor_twice, add_comm]

theorem gradedSwap_cutAction (i : ℕ) (x : G i) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    gradedSwap G (cutAction G i x t) = cutAction G i x (gradedSwap G t) := by
  induction t using gradedTensor_induction with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p q u v hu hv => exact gradedSwap_cutAction_tmul G i x hu hv

theorem gradedSwap_coproduct (z : Split ℝ G) :
    gradedSwap G (coproduct G z) = coproduct G z := by
  induction z using cons_induction ℝ G with
  | one =>
    rw [coproduct_one, gradedSwap_tmul G homogeneous_one homogeneous_one, zero_mul,
      koszul_zero]
    exact one_smul ℤ _
  | smul a z hz => rw [map_smul, map_smul, hz]
  | gen_mul i x z hz => rw [coproduct_cons, gradedSwap_cutAction, hz]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

end GlobalResolutions.Kernel.CE
