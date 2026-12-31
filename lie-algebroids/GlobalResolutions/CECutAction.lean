module

public import GlobalResolutions.CEWeightSign
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section

/-!
# Prepending a letter to a signed cut
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Send the new first input to the left or across the left subword to the right. -/
def cutAction (i : ℕ) : G i →ₗ[ℝ] Module.End ℝ (Split ℝ G ⊗[ℝ] Split ℝ G) where
  toFun x :=
    let f := LinearMap.mul ℝ (Split ℝ G) (symbol ℝ G i x)
    TensorProduct.map f LinearMap.id + TensorProduct.map (weightSign G (degree i)) f
  map_add' x y := by
    simp only [map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]
    exact add_add_add_comm _ _ _ _
  map_smul' a x := by
    simp only [map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      RingHom.id_apply, smul_add]

theorem cutAction_tmul (i : ℕ) (x : G i) (u v : Split ℝ G) :
    cutAction G i x (u ⊗ₜ[ℝ] v) =
      (symbol ℝ G i x * u) ⊗ₜ[ℝ] v +
        weightSign G (degree i) u ⊗ₜ[ℝ] (symbol ℝ G i x * v) := rfl

theorem zsmul_left_tensor (k : ℤ) (u v : Split ℝ G) :
    (k • u) ⊗ₜ[ℝ] v = k • (u ⊗ₜ[ℝ] v) := by
  rw [TensorProduct.smul_tmul']

theorem zsmul_right_tensor (k : ℤ) (u v : Split ℝ G) :
    u ⊗ₜ[ℝ] (k • v) = k • (u ⊗ₜ[ℝ] v) :=
  map_zsmul (TensorProduct.mk ℝ _ _ u) k v

theorem zsmul_tensor_add (k : ℤ) (u v : Split ℝ G ⊗[ℝ] Split ℝ G) :
    k • (u + v) = k • u + k • v :=
  zsmul_add u v k

theorem koszul_tensor_twice (d : ℤ) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    koszul d • koszul d • t = t :=
  (smul_smul (koszul d) (koszul d) t).trans
    ((congrArg (· • t) (koszul_sq d)).trans (one_smul ℤ t))

/-- The two choices for each of two letters satisfy the signed interchange relation. -/
theorem cutAction_signed (i j : ℕ) (x : G i) (y : G j)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    cutAction G i x (cutAction G j y t) =
      koszul (degree i * degree j) • cutAction G j y (cutAction G i x t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, zsmul_tensor_add]
  | tmul u v =>
    simp only [cutAction_tmul, map_add,
      weightSign_mul, weightSign_symbol, smul_mul_assoc, zsmul_tensor_add, ← mul_assoc]
    rw [symbol_mul ℝ G i j x y, weightSign_comm G (degree i) (degree j),
      mul_comm (degree j) (degree i)]
    simp only [smul_mul_assoc, zsmul_left_tensor, zsmul_right_tensor, koszul_tensor_twice]
    exact add_add_add_comm _ _ _ _

end GlobalResolutions.Kernel.CE
