module

public import GlobalResolutions.AnchoredLimit
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

@[expose] public section

/-!
# Identification of the polynomial matching functor

The comparison with the chosen limit is natural in the anchored complex
and sends the matching restriction to the given coefficient restriction.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable (T : ChainComplex (ModuleCat.{0} ℝ) ℤ) (n : ℕ)

attribute [local implicit_reducible] boundaryCone

/-- The comparison at one object of the slice. -/
def matchingComponent (X : Over T) :
    (Frame.matchingFor (diagram T) (∂Δ[n] : SSet.{0})).obj X ≅ (boundary T n).obj X :=
  limit.isoLimitCone ⟨boundaryCone n X, boundaryConeIsLimit n X⟩

theorem matchingComponent_π (X : Over T) (e : (∂Δ[n] : SSet.{0}).Elements) :
    (matchingComponent T n X).hom ≫ (boundaryCone n X).π.app e =
      limit.π (Frame.testDiagram (∂Δ[n] : SSet.{0}) ((diagram T).obj X)) e :=
  limit.isoLimitCone_hom_π ⟨boundaryCone n X, boundaryConeIsLimit n X⟩ e

/-- The chosen matching object is naturally the cotensor by compatible forms. -/
def matchingIso :
    Frame.matchingFor (diagram T) (∂Δ[n] : SSet.{0}) ≅ boundary T n := by
  refine NatIso.ofComponents (matchingComponent T n) ?_
  intro X Y p
  apply (boundaryConeIsLimit n Y).hom_ext
  intro e
  rw [Category.assoc, matchingComponent_π, Frame.matchingFor_map_π,
    Category.assoc, boundaryCone_naturality, ← Category.assoc, matchingComponent_π]

@[reassoc]
theorem matchingIso_π (X : Over T) (e : (∂Δ[n] : SSet.{0}).Elements) :
    (matchingIso T n).hom.app X ≫ (boundaryCone n X).π.app e =
      limit.π (Frame.testDiagram (∂Δ[n] : SSet.{0}) ((diagram T).obj X)) e :=
  matchingComponent_π T n X e

/-- Restriction from the cell agrees on every boundary simplex. -/
@[reassoc]
theorem matchingIso_restrict (X : Over T) :
    (Frame.restrictAlong (diagram T) (∂Δ[n] : SSet.{0}) n ∂Δ[n].ι).app X ≫
      (matchingIso T n).hom.app X = (toBoundary T n).app X := by
  apply (boundaryConeIsLimit n X).hom_ext
  intro e
  rw [Category.assoc, matchingIso_π]
  exact (Frame.restrictAt_π _ _ n ∂Δ[n].ι e).trans (toBoundary_π n X e).symm

end GlobalResolutions.Poly
