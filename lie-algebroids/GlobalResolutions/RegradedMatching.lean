module

public import GlobalResolutions.FormMatching
public import GlobalResolutions.FormRegrading

@[expose] public section

/-!
# Matching restriction for regraded forms

Transport the extension property for each form degree to the corresponding
nonpositive chain degree. Positive chain degrees have a unique filler.
-/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace GlobalResolutions.Poly

variable (D : SimplicialObject (CochainComplex (ModuleCat.{0} ℝ) ℕ))

/-- The underlying simplicial set in form degree `p`. -/
abbrev degreeValues (p : ℕ) : SSet.{0} :=
  D ⋙ HomologicalComplex.eval (ModuleCat.{0} ℝ) (.up ℕ) p ⋙ forget (ModuleCat.{0} ℝ)

/-- The identification of degree `-p` with the `p`-forms respects every simplicial operator. -/
def degreeValuesIso (p : ℕ) : formValues (D ⋙ regrade) (-(p : ℤ)) ≅ degreeValues D p :=
  NatIso.ofComponents (fun i => (forget (ModuleCat.{0} ℝ)).mapIso (regradeXIso (D.obj i) p))
    (by
      intro i j f
      let U := forget (ModuleCat.{0} ℝ)
      change U.map ((regrade.map (D.map f)).f (-(p : ℤ))) ≫ U.map (regradeXIso (D.obj j) p).hom =
        U.map (regradeXIso (D.obj i) p).hom ≫ U.map ((D.map f).f p)
      rw [← U.map_comp, ← U.map_comp, regrade_map_f, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

/-- Extension in all form degrees gives an epimorphism onto the strict matching complex. -/
theorem regraded_restrictAt_epi (n : ℕ)
    (extend : ∀ p : ℕ, ∀ b : (∂Δ[n] : SSet.{0}) ⟶ degreeValues D p,
      ∃ a : Δ[n] ⟶ degreeValues D p, ∂Δ[n].ι ≫ a = b) :
    Epi (Frame.restrictAt (∂Δ[n] : SSet.{0}) (D ⋙ regrade) n ∂Δ[n].ι) := by
  apply restrictAt_epi
  intro i b
  by_cases hi : 0 < i
  · refine ⟨SSet.yonedaEquiv.symm (0 : (regrade.obj (D.obj (op ⦋n⦌))).X i), ?_⟩
    ext j x
    exact (ModuleCat.subsingleton_of_isZero (isZero_regrade_X (D.obj j) i hi)).elim _ _
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -(p : ℤ) := ⟨(-i).toNat, by omega⟩
    let e := degreeValuesIso D p
    obtain ⟨a, ha⟩ := extend p (b ≫ e.hom)
    refine ⟨a ≫ e.inv, ?_⟩
    rw [← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end GlobalResolutions.Poly
