module

public import GlobalResolutions.CECochainAction

@[expose] public section

/-!
# The derivation law for the action
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {A : Type*} [CommRing A] [Algebra ℝ A]
    {T : Split ℝ G →ₗ[ℝ] Module.End ℝ A}

/-- Crossing a cochain of derivations over the first coefficient gives
exactly the parity of that coefficient. No support bound on f or g is needed. -/
theorem CochainDegree.action_leibniz (hT : CochainDegree G 1 T)
    (hDer : ∀ t a b, T t (a * b) = T t a * b + a * T t b)
    (f g : Split ℝ G →ₗ[ℝ] A) :
    cochainAction G T (signedConvolution A G f g) =
      signedConvolution A G (cochainAction G T f) g +
      signedConvolution A G (f.comp (weightSign G (-1))) (cochainAction G T g) := by
  apply LinearMap.ext
  intro z
  have hc : (coproduct G).rTensor (Split ℝ G) (coproduct G z) =
      (TensorProduct.assoc ℝ _ _ _).symm
        ((coproduct G).lTensor (Split ℝ G) (coproduct G z)) := by
    rw [← coproduct_coassoc, LinearEquiv.symm_apply_apply]
  rw [LinearMap.add_apply, cochainAction_eq, cochainAction_eq, cochainAction_eq,
    ← signedCup_mul, ← signedCup_mul, ← signedCup_mul, signedCup_right_nested,
    signedCup_left_nested, signedCup_right_nested, hc]
  induction coproduct G z using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    exact add_add_add_comm _ _ _ _
  | tmul x t =>
    rw [LinearMap.lTensor_tmul]
    conv_rhs =>
      rhs
      rw [← gradedSwap_coproduct G t]
    induction coproduct G t using gradedTensor_induction with
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add, hu, hv]
      exact add_add_add_comm _ _ _ _
    | tmul i j y w hy hw =>
      rw [gradedSwap_tmul G hy hw, TensorProduct.smul_tmul']
      simp only [TensorProduct.assoc_symm_tmul, reversedEval_tmul, LinearMap.id_apply,
        LinearMap.mul_apply', LinearMap.comp_apply, weightSign_apply G _ hy, neg_one_mul,
        koszul_neg, map_zsmul, LinearMap.smul_apply, hDer]
      by_cases hj : 1 = j
      · rw [← hj, mul_one, smul_smul, koszul_sq, one_smul]
      · simp only [hT hw hj, LinearMap.zero_apply, smul_zero, mul_zero]

end GlobalResolutions.Kernel.CE
