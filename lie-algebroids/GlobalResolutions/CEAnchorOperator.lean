module

public import GlobalResolutions.CEAnchorCriterion
public import GlobalResolutions.CECochainProduct
public import GlobalResolutions.CEDecalageJacobi

@[expose] public section

/-!
# The CE operator on real cochains of a bracket family
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- On functions the operator is precisely evaluation by the anchor
of the slot-zero part of the letter projection. -/
theorem BracketLaw.ceOperator_coeff (h : BracketLaw G l) (a : A) (z : Split ℝ G) :
    ceOperator G h.coderivation (anchorCochain G ρ) (functionCochain G a) z =
      ρ (cogeneratorProjection ℝ G z 0) a :=
  h.coderivation_law.ceOperator_function h.coderivation_degree (anchorCochain G ρ) a z

/-- Section 2 on real cochains, before imposing the anchor identities.
The formula for the product requires homogeneity only in the first factor. -/
theorem BracketLaw.ceOperator_derivation (h : BracketLaw G l)
    {p : ℤ} {f : Split ℝ G →ₗ[ℝ] A} (hf : CochainDegree G p f) :
    let T := anchorCochain G ρ
    let Q := ceOperator G h.coderivation T
    CochainDegree G (p + 1) (Q f) ∧
      Q f = koszul (p + 1) • f.comp h.coderivation + cochainAction G T f ∧
      ∀ g, Q (signedConvolution A G f g) =
        signedConvolution A G (Q f) g + koszul p • signedConvolution A G f (Q g) :=
  ⟨hf.ceOperator (anchorCochain_degree G ρ) h.coderivation_degree,
    hf.ceOperator_eq h.coderivation_degree _,
    h.coderivation_law.ceOperator_leibniz_degree (anchorCochain_degree G ρ)
      (anchorCochain_leibniz G ρ) hf⟩

/-- The bracket and anchor equations make the CE operator square to
zero on the whole space of real cochains. -/
theorem BracketLaw.ceOperator_sq_zero (h : BracketLaw G l)
    (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x)
    (ha : AnchorIdentities G ρ d l) (hd : d ^ 2 = 0) (hj : JacobiIdentities G l) :
    ceOperator G h.coderivation (anchorCochain G ρ) ^ 2 = 0 := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := decalage_jacobi G l h d hu
  have hb : h.coderivation ^ 2 = 0 := hs.mpr ⟨hd, hj⟩
  apply LinearMap.ext
  intro f
  rw [pow_two, mul_apply_eq_comp, h.ceOperator_square ρ d hu ha, hb,
    LinearMap.comp_zero, neg_zero, LinearMap.zero_apply]

end GlobalResolutions.Kernel.CE
