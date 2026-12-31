module

public import GlobalResolutions.CEAnchorComposition
public import GlobalResolutions.CECochainOperator
public import GlobalResolutions.CEBracketDifferential
public import GlobalResolutions.CECochainWeightTwo

@[expose] public section

/-!
# Unary and binary components of the anchor curvature
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)
variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- The unary convention makes this component minus the anchor of the differential. -/
theorem BracketLaw.curvature_unary (h : BracketLaw G l)
    (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x) (x : ⨁ i, G i) :
    cochainCurvature G h.coderivation (anchorCochain G ρ) (linearPart ℝ G x) =
      -anchorEnd G ρ (d x) := by
  rw [(anchorCochain_degree G ρ).curvature_eq h.coderivation_degree, LinearMap.add_apply,
    anchor_square_linearPart, add_zero, LinearMap.comp_apply, h.coderivation_unary d hu,
    map_neg, anchorCochain_linearPart]

theorem BracketLaw.curvature_binary (h : BracketLaw G l) (x y : G 0) :
    cochainCurvature G h.coderivation (anchorCochain G ρ)
        (symbol ℝ G 0 x * symbol ℝ G 0 y) =
      anchorEnd G ρ (l [DirectSum.of G 0 x, DirectSum.of G 0 y]) -
        ((ρ x).toLinearMap * (ρ y).toLinearMap - (ρ y).toLinearMap * (ρ x).toLinearMap) := by
  have he := h.component_slots [⟨0, x⟩, ⟨0, y⟩]
  simp only [wordValue_cons, wordValue_nil, mul_one, slotDegrees, List.map_cons, List.map_nil,
    Nat.cast_zero, decalage, mul_zero, add_zero, koszul_zero, one_smul, slotInputs] at he
  rw [(anchorCochain_degree G ρ).curvature_eq h.coderivation_degree, LinearMap.add_apply,
    anchor_square_pair, LinearMap.comp_apply, anchorCochain, LinearMap.comp_apply,
    h.coderivation_projection, he, sub_eq_add_neg _ (_ - _), neg_sub]

theorem BracketLaw.curvature_eq_zero_iff (h : BracketLaw G l)
    (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x) :
    cochainCurvature G h.coderivation (anchorCochain G ρ) = 0 ↔
      (∀ x, anchorEnd G ρ (d x) = 0) ∧
      ∀ x y : G 0, anchorEnd G ρ (l [DirectSum.of G 0 x, DirectSum.of G 0 y]) =
        (ρ x).toLinearMap * (ρ y).toLinearMap - (ρ y).toLinearMap * (ρ x).toLinearMap := by
  rw [((anchorCochain_degree G ρ).curvature h.coderivation_degree).two_eq_zero]
  simp only [h.curvature_unary ρ d hu, h.curvature_binary ρ, neg_eq_zero, sub_eq_zero]

end GlobalResolutions.Kernel.CE
