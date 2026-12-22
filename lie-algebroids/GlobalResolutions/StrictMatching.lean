module

public import GlobalResolutions.CellIdentification
public import GlobalResolutions.MatchingTransfer
public import GlobalResolutions.PolynomialSquares

@[expose] public section

/-!
# Polynomial matching from the strict cells

Finite limits in the strict category suffice for the frame. If the
functor to anchored complexes preserves finite limits, the pullbacks
for the cells and their simplicial operators determine the boundary
squares and the comparison with restriction.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

attribute [local instance] hasLimit_boundary preserves_boundary
attribute [local implicit_reducible] boundaryCone

variable {C : Type*} [Category.{0} C] [HasFiniteLimits C]
  {T : ChainComplex (ModuleCat.{0} ℝ) ℤ} {D : C ⥤ SimplicialObject C}

/-- Use the boundary limits supplied by finite reduction. -/
abbrev strictFrame (Q : C) (D : C ⥤ SimplicialObject C) (c : 𝟭 C ⟶ Frame.evalCell D 0) :=
  Frame.ofDiagram Q D c

section Transfer

variable {U : C ⥤ Over T} [PreservesFiniteLimits U]
  (h : Frame.DiagramIso U D (diagram T))

/-- The underlying strict boundary object, naturally in the strict target. -/
def strictMatching (n : ℕ) :
    Frame.matchingFor D (∂Δ[n] : SSet.{0}) ⋙ U ≅ U ⋙ boundary T n :=
  h.matching (∂Δ[n] : SSet.{0}) ≪≫ Functor.isoWhiskerLeft U (matchingIso T n)

/-- Evaluate the strict matching identification on a boundary simplex. -/
theorem strictMatching_π (n : ℕ) (X : C) (e : (∂Δ[n] : SSet.{0}).Elements) :
    (strictMatching h n).hom.app X ≫ (boundaryCone n (U.obj X)).π.app e =
      U.map (limit.π (Frame.testDiagram (∂Δ[n] : SSet.{0}) (D.obj X)) e) ≫
        (h.hom.app X).app e.obj := by
  change ((h.matching (∂Δ[n] : SSet.{0})).hom.app X ≫ (matchingIso T n).hom.app (U.obj X)) ≫
    (boundaryCone n (U.obj X)).π.app e = _
  rw [Category.assoc, matchingIso_π]
  exact h.matching_π _ _ _

/-- The restriction on a strict diagram agrees with the tensor restriction. -/
theorem strictMatching_restrict (n : ℕ) (X : C) :
    U.map ((Frame.restrictAlong D (∂Δ[n] : SSet.{0}) n ∂Δ[n].ι).app X) ≫
      (strictMatching h n).hom.app X =
      (h.cell n).hom.app X ≫ (toBoundary T n).app (U.obj X) := by
  let K := (∂Δ[n] : SSet.{0})
  change U.map ((Frame.restrictAlong D K n ∂Δ[n].ι).app X) ≫
    (h.matching K).hom.app X ≫ (matchingIso T n).hom.app (U.obj X) = _
  rw [← Category.assoc, h.restrict, Category.assoc, matchingIso_restrict]

end Transfer

/-- The strict comparison requires only the simplicial cells, given
preservation of finite limits in the slice over the anchor. -/
def CellData.squares {S : C ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ}
    {ρ : S ⟶ (Functor.const C).obj T} [PreservesFiniteLimits (Over.lift S ρ)]
    (cells : CellData S ρ D) (Q : C) (c : 𝟭 C ⟶ Frame.evalCell D 0) :
    Squares S ρ (strictFrame Q D c) :=
  let h : Frame.DiagramIso (Over.lift S ρ) D (diagram T) := cells.iso
  squaresOfIso (Over.lift S ρ) (strictFrame Q D c) h.cell (strictMatching h)
    (strictMatching_restrict h)

end GlobalResolutions.Poly
