module

public import GlobalResolutions.FormMatching
public import GlobalResolutions.PolynomialDiagram
public import GlobalResolutions.RegradedMatching

@[expose] public section

/-!
# Polynomial forms on the full simplicial boundary

The boundary complex is the strict limit over all boundary simplices.
It is zero for the empty boundary. Each vertex of a positive-dimensional
simplex gives a projection to the forms on a point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace GlobalResolutions.Poly

/-- Compatible forms on every simplex of the boundary. -/
abbrev boundaryForms (n : ℕ) :=
  limit (Frame.testDiagram (∂Δ[n] : SSet.{0}) simplexForms)

/-- Restriction of forms to the boundary. -/
def restriction (n : ℕ) : simplexForms.obj (op ⦋n⦌) ⟶ boundaryForms n :=
  Frame.restrictAt (∂Δ[n] : SSet.{0}) simplexForms n ∂Δ[n].ι

/-- The empty boundary has terminal, hence zero, complex of forms. -/
theorem boundary_zero : IsZero (boundaryForms 0) := by
  have h : IsTerminal (boundaryForms 0) := by
    refine IsTerminal.ofUniqueHom (fun _ => 0) ?_
    intro X f
    apply (Frame.testEquiv X (∂Δ[0] : SSet.{0}) simplexForms).symm.injective
    exact SSet.boundary.hom_ext₀
  exact (IsZero.iff_id_eq_zero _).mpr (h.hom_ext _ _)

/-- Projection of a matching family to its component at vertex `i`. -/
def boundaryVertex (n : ℕ) (i : Fin (n + 2)) :
    boundaryForms (n + 1) ⟶ simplexForms.obj (op ⦋0⦌) :=
  limit.π (Frame.testDiagram (∂Δ[n + 1] : SSet.{0}) simplexForms)
    ((∂Δ[n + 1] : SSet.{0}).elementsMk (op ⦋0⦌)
      ⟨SSet.stdSimplex.obj₀Equiv.symm i, by simp [SSet.boundary_obj_eq_univ 0 (n + 1)]⟩)

@[reassoc, simp] theorem boundaryVertex_unit (n : ℕ) (i : Fin (n + 2)) :
    unit ⦋n + 1⦌ ≫ restriction (n + 1) ≫ boundaryVertex n i = unit ⦋0⦌ := by
  unfold restriction boundaryVertex
  rw [Frame.restrictAt_π]
  exact unit_natural _

end GlobalResolutions.Poly
