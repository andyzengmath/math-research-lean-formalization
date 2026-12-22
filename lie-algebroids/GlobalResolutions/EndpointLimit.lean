module

public import GlobalResolutions.Matching
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

@[expose] public section

/-!
# The limit over the two endpoints of the interval

Every simplex in the boundary of the standard interval is constant. A pair
of arrows to the degree-zero object therefore extends uniquely to a cone
over all boundary simplices. In a slice category the resulting product
gives a pullback over the common target.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v

namespace GlobalResolutions.Frame

variable {C : Type u} [Category.{v} C]

/-- Vertex `i` as an object of the category of boundary simplices. -/
abbrev endpointElement (i : Fin 2) : (∂Δ[1] : SSet.{v}).Elements :=
  (∂Δ[1] : SSet.{v}).elementsMk (op ⦋0⦌)
    ⟨SSet.stdSimplex.obj₀Equiv.symm i, by simp [SSet.boundary_obj_eq_univ 0 1]⟩

/-- The vertex at which a boundary simplex is constant. -/
def endpointOf (e : (∂Δ[1] : SSet.{v}).Elements) : Fin 2 :=
  SSet.stdSimplex.asOrderHom e.val.val 0

private theorem constant_simplex (e : (∂Δ[1] : SSet.{v}).Elements) (i : Fin (e.obj.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom e.val.val i = endpointOf e := by
  by_contra h
  apply e.val.property
  intro j
  by_cases hj : j = endpointOf e
  · exact ⟨0, hj.symm⟩
  · exact ⟨i, by omega⟩

private theorem endpointOf_eq {e e' : (∂Δ[1] : SSet.{v}).Elements} (f : e ⟶ e') :
    endpointOf e = endpointOf e' := by
  unfold endpointOf
  rw [← f.map_val]
  exact (constant_simplex e (f.hom.unop.toOrderHom 0)).symm

variable (A : SimplicialObject C)

/-- Extend a pair of arrows by the degeneracy from each vertex. -/
@[implicit_reducible] def endpointCone (s : BinaryFan (A.obj (op ⦋0⦌)) (A.obj (op ⦋0⦌))) :
    Cone (testDiagram (∂Δ[1] : SSet.{v}) A) where
  pt := s.pt
  π :=
    { app := fun e => (if endpointOf e = 0 then s.fst else s.snd) ≫
        A.map (SimplexCategory.const e.obj.unop ⦋0⦌ 0).op
      naturality := by
        intro e e' f
        change 𝟙 _ ≫ _ = (_ ≫ A.map _) ≫ A.map f.hom
        rw [Category.id_comp, Category.assoc, ← A.map_comp, endpointOf_eq f]
        rfl }

variable [HasLimit (testDiagram (∂Δ[1] : SSet.{v}) A)]

/-- Evaluate the chosen boundary limit at vertex `i`. -/
def endpointProjection (i : Fin 2) :
    limit (testDiagram (∂Δ[1] : SSet.{v}) A) ⟶ A.obj (op ⦋0⦌) :=
  limit.π (testDiagram (∂Δ[1] : SSet.{v}) A) (endpointElement i)

/-- Every boundary projection factors through the projection at its vertex. -/
theorem endpointProjection_map (e : (∂Δ[1] : SSet.{v}).Elements) :
    endpointProjection A (endpointOf e) ≫ A.map (SimplexCategory.const e.obj.unop ⦋0⦌ 0).op =
      limit.π (testDiagram (∂Δ[1] : SSet.{v}) A) e := by
  let f : endpointElement (endpointOf e) ⟶ e :=
    Functor.Elements.homMk (SimplexCategory.const e.obj.unop ⦋0⦌ 0).op (by
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      exact (constant_simplex e i).symm)
  exact limit.w _ f

/-- The two vertex projections exhibit the interval boundary limit as a binary product. -/
def endpointIsLimit : IsLimit (BinaryFan.mk (endpointProjection A 0) (endpointProjection A 1)) := by
  refine BinaryFan.isLimitMk (fun s => limit.lift _ (endpointCone A s)) ?_ ?_ ?_
  · intro s
    rw [endpointProjection, limit.lift_π]
    change s.fst ≫ A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = _
    simp
  · intro s
    rw [endpointProjection, limit.lift_π]
    change s.snd ≫ A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = _
    simp
  · intro s f h₀ h₁
    apply limit.hom_ext
    intro e
    rw [limit.lift_π, ← endpointProjection_map, ← Category.assoc]
    dsimp only [endpointCone]
    by_cases h : endpointOf e = 0
    · rw [h, ite_eq_left rfl, h₀]
    · rw [ite_eq_right h, Fin.eq_one_of_ne_zero _ h, h₁]

/-- In the slice, the underlying endpoint projections form a pullback over the anchor. -/
theorem endpointIsPullback {T : C} (B : SimplicialObject (Over T))
    [HasLimit (testDiagram (∂Δ[1] : SSet.{v}) B)] :
    IsPullback (endpointProjection B 0).left (endpointProjection B 1).left
      (B.obj (op ⦋0⦌)).hom (B.obj (op ⦋0⦌)).hom :=
  IsPullback.of_isLimit (endpointIsLimit B).pullbackConeEquivBinaryFanInverse

end GlobalResolutions.Frame
