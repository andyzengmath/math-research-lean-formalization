module

public import GlobalResolutions.CEAnchorCochain
public import GlobalResolutions.CESignedCup
public import GlobalResolutions.CEPrimitives
public import GlobalResolutions.CEWordBounds

@[expose] public section

/-!
# The commutator sign of the anchor convolution
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)

theorem anchorCochain_other (w : List (Σ i, G i)) (hw : ∀ x : G 0, w ≠ [⟨0, x⟩]) :
    anchorCochain G ρ (wordValue ℝ w) = 0 := by
  apply anchorCochain_degree G ρ (wordValue_homogeneous ℝ w)
  have h := inputWeight_ge_length w
  rcases w with _ | ⟨⟨i, x⟩, _ | ⟨y, w⟩⟩
  · simp [inputWeight]
  · simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, degree]
    intro e
    have hi : i = 0 := by omega
    subst i
    exact hw x rfl
  · simp only [List.length_cons] at h
    omega

theorem anchor_square_linearPart (x : ⨁ i, G i) :
    signedConvolution (Module.End ℝ A) G (anchorCochain G ρ) (anchorCochain G ρ)
      (linearPart ℝ G x) = 0 := by
  rw [← signedCup_mul, signedCup_apply, coproduct_linearPart, map_add,
    reversedEval_tmul, reversedEval_tmul, LinearMap.mul_apply', LinearMap.mul_apply',
    anchorCochain_one, zero_mul, mul_zero, add_zero]

/-- On two suspended degree-zero letters, the convolution square is
the negative commutator. -/
theorem anchor_square_pair (x y : G 0) :
    signedConvolution (Module.End ℝ A) G (anchorCochain G ρ) (anchorCochain G ρ)
      (symbol ℝ G 0 x * symbol ℝ G 0 y) =
        (ρ y).toLinearMap * (ρ x).toLinearMap - (ρ x).toLinearMap * (ρ y).toLinearMap := by
  rw [← signedCup_mul, signedCup_apply, coproduct_cons, coproduct_symbol, map_add,
    cutAction_tmul, cutAction_tmul, weightSign_symbol, show degree 0 = 1 by rfl, one_mul,
    koszul_one, neg_one_smul]
  simp only [map_add, reversedEval_tmul, LinearMap.mul_apply', mul_one, weightSign_one,
    anchorCochain_one, zero_mul, mul_zero, zero_add, add_zero, map_neg, anchorCochain_symbol,
    sub_eq_add_neg]
  exact add_comm _ _

end GlobalResolutions.Kernel.CE
