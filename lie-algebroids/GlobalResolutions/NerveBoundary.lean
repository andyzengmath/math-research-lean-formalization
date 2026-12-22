module

public import GlobalResolutions.NerveFaces

@[expose] public section

/-!
# From nonsurjective self-maps to the entire boundary

Any proper simplex factors through a nonsurjective endomorphism fixing
its image. Agreement with the faces at these endomorphisms therefore
gives equality on all simplices of the boundary, including degeneracies.
-/

open CategoryTheory CategoryTheory.SimplicialThickening SSet
open scoped Simplicial

namespace GlobalResolutions.Coherent

universe v u

abbrev Vertices (n : ℕ) := ULift.{v} (Fin (n + 1))

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : ℕ}

def simplexEnd (a : Vertices.{v} n →o Vertices n) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun i := (a ⟨i⟩).down
      monotone' := fun _ _ h => a.monotone (show ULift.up _ ≤ ULift.up _ from h) }

def faceSimplex (a : Vertices.{v} n →o Vertices n) (ha : ¬Function.Surjective a) :
    (∂Δ[n] : SSet.{max u v}) _⦋n⦌ := by
  refine ⟨stdSimplex.objEquiv.symm (simplexEnd a), ?_⟩
  intro h
  apply ha
  rintro ⟨i⟩
  obtain ⟨j, hj⟩ := h i
  exact ⟨⟨j⟩, ULift.ext hj⟩

def facesOf (B : (∂Δ[n] : SSet) ⟶ SimplicialNerve C) : Faces (Vertices.{v} n) C where
  face a ha := B.app _ (faceSimplex a ha)
  natural a ha b :=
    congr($(B.naturality (simplexEnd b).op) (faceSimplex a ha))

theorem glue_faces (B : (∂Δ[n] : SSet) ⟶ SimplicialNerve C)
    (F : EnrichedFunctor SSet (SimplicialThickening (Vertices.{v} n)) C)
    (agree : ∀ a ha, (functor a).comp SSet F = (facesOf B).face a ha) :
    ∂Δ[n].ι ≫ (SSet.yonedaEquiv (X := SimplicialNerve C) (n := ⦋n⦌)).symm F = B := by
  ext o x
  induction o using Opposite.rec with
  | op o =>
    cases o with
    | mk m =>
      let s : ⦋m⦌ ⟶ ⦋n⦌ := stdSimplex.objEquiv x.val
      let S := Set.range (show Vertices.{v} m →o Vertices.{v} n from s.toOrderHom.uliftMap)
      have hne : S.Nonempty := ⟨_, ⟨⟨0⟩, rfl⟩⟩
      obtain ⟨a, ha, hfix⟩ := retract_exists S hne
      have proper : ¬Function.Surjective a := by
        intro h
        apply x.property
        intro i
        obtain ⟨j, hj⟩ := h ⟨i⟩
        obtain ⟨t, ht⟩ := ha j
        exact ⟨t.down, congrArg ULift.down (ht.trans hj)⟩
      have fix : s ≫ simplexEnd a = s := by
        ext i
        exact congrArg (fun t : Vertices.{v} n => t.down.val) (hfix _ ⟨⟨i⟩, rfl⟩)
      have fix' : (∂Δ[n] : SSet).map s.op (faceSimplex a proper) = x := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        exact fix
      refine (SSet.yonedaEquiv_symm_app (S := SimplicialNerve C) (n := ⦋n⦌) (m := ⦋m⦌)
        F x.val).trans ?_
      change (SimplicialNerve C).map s.op F = B.app _ x
      calc
        _ = (SimplicialNerve C).map (s ≫ simplexEnd a).op F := by rw [fix]
        _ = (SimplicialNerve C).map s.op ((SimplicialNerve C).map (simplexEnd a).op F) := by
          rw [op_comp, Functor.map_comp]
          rfl
        _ = (SimplicialNerve C).map s.op (B.app _ (faceSimplex a proper)) :=
          congrArg ((SimplicialNerve C).map s.op) (agree a proper)
        _ = _ := by rw [← B.naturality_apply, fix']

end GlobalResolutions.Coherent
