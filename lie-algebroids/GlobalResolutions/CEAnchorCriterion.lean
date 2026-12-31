module

public import GlobalResolutions.CEAnchorBracket
public import GlobalResolutions.CEAnchorCurvature
public import GlobalResolutions.CECochainFunctionTest

@[expose] public section

/-!
# Detection of the anchor identities on functions
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)

/-- The chain and binary conditions use the extension by zero to the
whole original direct sum. Multiplication here is composition. -/
def AnchorIdentities (d : Module.End ℝ (⨁ i, G i))
    (l : List (⨁ i, G i) → ⨁ i, G i) : Prop :=
  (∀ x, anchorEnd G ρ (d x) = 0) ∧
    ∀ x y, anchorEnd G ρ (l [x, y]) =
      anchorEnd G ρ x * anchorEnd G ρ y - anchorEnd G ρ y * anchorEnd G ρ x

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}
    (h : BracketLaw G l) (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x)

include hu in
theorem BracketLaw.anchor_curvature_iff :
    cochainCurvature G h.coderivation (anchorCochain G ρ) = 0 ↔ AnchorIdentities G ρ d l := by
  rw [h.curvature_eq_zero_iff ρ d hu, AnchorIdentities, h.anchor_bracket_iff ρ]

include hu in
/-- The square on functions tests both anchor identities without
using the Jacobi identities or the unary square. -/
theorem BracketLaw.anchor_functions_iff :
    (∀ a, ceOperator G h.coderivation (anchorCochain G ρ)
      (ceOperator G h.coderivation (anchorCochain G ρ) (functionCochain G a)) = 0) ↔
      AnchorIdentities G ρ d l :=
  (h.coderivation_law.sq_functions_iff h.coderivation_degree
    (anchorCochain_degree G ρ)).trans (h.anchor_curvature_iff ρ d hu)

include hu in
theorem BracketLaw.ceOperator_square (ha : AnchorIdentities G ρ d l)
    (f : Split ℝ G →ₗ[ℝ] A) :
    ceOperator G h.coderivation (anchorCochain G ρ)
        (ceOperator G h.coderivation (anchorCochain G ρ) f) =
      -(f.comp (h.coderivation ^ 2)) := by
  rw [h.coderivation_law.ceOperator_sq h.coderivation_degree (anchorCochain_degree G ρ),
    (h.anchor_curvature_iff ρ d hu).mpr ha, map_zero, LinearMap.zero_apply, add_zero]

end GlobalResolutions.Kernel.CE
