module

public import GlobalResolutions.OverCotensor

@[expose] public section

/-!
# Pullback squares from isomorphisms in a slice

An identification of a strict object with an anchored cotensor gives
its natural tensor projection by forgetting the common anchor.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace GlobalResolutions.Relative.OverCotensor

variable {C B : Type*} [Category* C] [Category* B] [HasPullbacks B]
  {T : B} (U : C ⥤ Over T) {L : C ⥤ C} {F : B ⥤ B} {e : T ⟶ F.obj T}

/-- The natural anchor of a functor to the slice. -/
abbrev anchorOf : U ⋙ Over.forget T ⟶ (Functor.const C).obj T :=
  Functor.whiskerLeft U (anchor T)

/-- Transport the natural pullback square along an isomorphism of
the underlying slice-valued functors. -/
def squareOfIso (i : L ⋙ U ≅ U ⋙ functor F e) :
    AnchorSquare (U ⋙ Over.forget T) (anchorOf U) L F e where
  incl :=
    { app := fun X => (Over.forget T).map (i.hom.app X) ≫ (square F e).incl.app (U.obj X)
      naturality := by
        intro X Y p
        change (Over.forget T).map ((L ⋙ U).map p) ≫ _ = _ ≫ (Over.forget T ⋙ F).map (U.map p)
        rw [← Functor.map_comp_assoc, i.hom.naturality, Functor.map_comp_assoc,
          Category.assoc, ← (square F e).incl.naturality]
        rfl }
  square X := by
    refine ((square F e).square (U.obj X)).of_iso'
      ((Over.forget T).mapIso (i.app X)) (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Over.w (i.hom.app X)).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

@[reassoc]
theorem squareOfIso_incl (i : L ⋙ U ≅ U ⋙ functor F e) (X : C) :
    (squareOfIso U i).incl.app X =
      (Over.forget T).map (i.hom.app X) ≫ (square F e).incl.app (U.obj X) := rfl

variable {G : B ⥤ B} {d : T ⟶ G.obj T} {M : C ⥤ C}

/-- A commuting restriction in the slice gives the required equation
on the transported tensor projections. -/
theorem compatibleOfIso (i : L ⋙ U ≅ U ⋙ functor F e) (j : M ⋙ U ≅ U ⋙ functor G d)
    (φ : F ⟶ G) (δ : L ⟶ M) (r : functor F e ⟶ functor G d)
    (hr : ∀ Y, (Over.forget T).map (r.app Y) ≫ (square G d).incl.app Y =
      (square F e).incl.app Y ≫ φ.app Y.left)
    (X : C) (comm : U.map (δ.app X) ≫ j.hom.app X = i.hom.app X ≫ r.app (U.obj X)) :
    (U ⋙ Over.forget T).map (δ.app X) ≫ (squareOfIso U j).incl.app X =
      (squareOfIso U i).incl.app X ≫ φ.app (U.obj X).left := by
  rw [squareOfIso_incl, squareOfIso_incl, Functor.comp_map, ← Functor.map_comp_assoc,
    comm, Functor.map_comp_assoc, hr, Category.assoc]

end GlobalResolutions.Relative.OverCotensor
