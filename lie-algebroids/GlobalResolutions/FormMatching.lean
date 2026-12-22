module

public import GlobalResolutions.Matching
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Degreewise extension and the matching restriction

The matching diagram includes all simplices of the boundary. Evaluation in
a chain degree followed by the forgetful functor preserves its limit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace GlobalResolutions.Poly

variable (D : SimplicialObject (ChainComplex (ModuleCat.{0} ℝ) ℤ))

/-- The simplicial set of elements of the form complexes in chain degree `p`. -/
abbrev formValues (p : ℤ) : SSet.{0} :=
  D ⋙ HomologicalComplex.eval (ModuleCat.{0} ℝ) (.down ℤ) p ⋙ forget (ModuleCat.{0} ℝ)

/-- A compatible family indexed by all simplices of `K` is a simplicial map. -/
private def sectionToMap {K X : SSet.{0}} (s : (Functor.Elements.π K ⋙ X).sections) :
    K ⟶ X where
  app i := ↾fun x => s.val (K.elementsMk i x)
  naturality i j θ := by
    ext x
    let e := K.elementsMk i x
    let e' := K.elementsMk j (K.map θ x)
    let f : e ⟶ e' := Functor.Elements.homMk θ rfl
    exact (s.property f).symm

/-- Degreewise extension across the boundary makes the restriction to the
strict matching object epic, including in dimension zero. -/
theorem restrictAt_epi (n : ℕ)
    (extend : ∀ p : ℤ, ∀ b : (∂Δ[n] : SSet.{0}) ⟶ formValues D p,
      ∃ a : Δ[n] ⟶ formValues D p, ∂Δ[n].ι ≫ a = b) :
    Epi (Frame.restrictAt (∂Δ[n] : SSet.{0}) D n ∂Δ[n].ι) := by
  refine HomologicalComplex.epi_of_epi_f _ fun p => ?_
  apply ConcreteCategory.epi_of_surjective
  intro y
  let K := (∂Δ[n] : SSet.{0})
  let F := HomologicalComplex.eval (ModuleCat.{0} ℝ) (.down ℤ) p ⋙ forget (ModuleCat.{0} ℝ)
  let E := Types.isLimitEquivSections
    (isLimitOfPreserves F (limit.isLimit (Frame.testDiagram K D)))
  obtain ⟨a, ha⟩ := extend p (sectionToMap (E y))
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  refine ⟨x, E.injective ?_⟩
  apply Subtype.ext
  funext e
  have h := congr($(Frame.restrictAt_π K D n ∂Δ[n].ι e).f p x)
  exact h.trans congr($(ha).app e.obj e.val)

end GlobalResolutions.Poly
