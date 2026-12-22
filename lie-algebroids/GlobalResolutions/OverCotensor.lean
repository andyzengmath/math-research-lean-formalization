module

public import GlobalResolutions.RelativeCorner
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

/-!
# Cotensors in a slice category

For an endofunctor `F` and a map `e : T ⟶ F.obj T`, apply `F` to an arrow
over `T` and pull the result back along `e`. Natural transformations preserving
the chosen maps at `T` induce restrictions on these cotensors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace GlobalResolutions.Relative.OverCotensor

variable {C : Type*} [Category* C] {T : C}

/-- The arrow to the fixed target attached to each object of the slice. -/
abbrev anchor (T : C) : Over.forget T ⟶ (Functor.const (Over T)).obj T :=
  (Over.forgetCocone T).ι

variable [HasPullbacks C] {F G H : C ⥤ C}

/-- The cotensor sends `X ⟶ T` to `F(X) ×_{F(T)} T ⟶ T`. -/
def functor (F : C ⥤ C) (e : T ⟶ F.obj T) : Over T ⥤ Over T :=
  Over.post F ⋙ Over.pullback e

/-- The first projection exhibits the defining pullback over the anchor. -/
def square (F : C ⥤ C) (e : T ⟶ F.obj T) :
    AnchorSquare (Over.forget T) (anchor T) (functor F e) F e where
  incl :=
    { app := fun X => pullback.fst (F.map X.hom) e
      naturality := by
        intro X Y p
        exact pullback.lift_fst _ _ _ }
  square X := IsPullback.of_hasPullback (F.map X.hom) e

/-- The anchor component of an arrow in the slice is already prescribed. -/
theorem hom_ext {e : T ⟶ F.obj T} {X Y : Over T} {u v : X ⟶ (functor F e).obj Y}
    (h : (Over.forget T).map u ≫ (square F e).incl.app Y =
      (Over.forget T).map v ≫ (square F e).incl.app Y) : u = v := by
  apply Over.OverMorphism.ext
  exact ((square F e).square Y).hom_ext h ((Over.w u).trans (Over.w v).symm)

/-- A restriction changes the first component by `φ` and preserves the anchor.
For the induced target map `e ≫ φ.app T`, take `h := rfl`. -/
def restrict (e : T ⟶ F.obj T) (φ : F ⟶ G) {d : T ⟶ G.obj T}
    (h : e ≫ φ.app T = d) : functor F e ⟶ functor G d where
  app X := Over.homMk
    (pullback.lift (W := pullback (F.map X.hom) e) (f := G.map X.hom) (g := d)
      (pullback.fst (F.map X.hom) e ≫ φ.app X.left) (pullback.snd (F.map X.hom) e)
      (by rw [Category.assoc, ← φ.naturality, ← Category.assoc, pullback.condition,
        Category.assoc, h]))
    (pullback.lift_snd _ _ _)
  naturality := by
    intro X Y p
    apply hom_ext
    simp [functor, square]
    dsimp only [Over.Hom.left, Over.homMk, CostructuredArrow.homMk]
    simp [φ.naturality]

@[reassoc]
theorem restrict_incl (e : T ⟶ F.obj T) (φ : F ⟶ G) {d : T ⟶ G.obj T}
    (h : e ≫ φ.app T = d) (X : Over T) :
    (Over.forget T).map ((restrict e φ h).app X) ≫ (square G d).incl.app X =
      (square F e).incl.app X ≫ φ.app ((Over.forget T).obj X) :=
  pullback.lift_fst _ _ _

@[simp]
theorem restrict_id (F : C ⥤ C) (e : T ⟶ F.obj T) :
    restrict e (𝟙 F) (Category.comp_id e) = 𝟙 (functor F e) := by
  apply NatTrans.ext
  funext X
  apply hom_ext
  rw [restrict_incl]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem restrict_comp (e : T ⟶ F.obj T) (φ : F ⟶ G) {d : T ⟶ G.obj T}
    (h : e ≫ φ.app T = d) (ψ : G ⟶ H) {b : T ⟶ H.obj T} (k : d ≫ ψ.app T = b) :
    restrict e φ h ≫ restrict d ψ k =
      restrict e (φ ≫ ψ) (d := b) (by rw [NatTrans.comp_app, ← Category.assoc, h, k]) := by
  apply NatTrans.ext
  funext X
  apply hom_ext
  rw [NatTrans.comp_app, Functor.map_comp, Category.assoc, restrict_incl,
    ← Category.assoc, restrict_incl, Category.assoc, restrict_incl, NatTrans.comp_app]

end GlobalResolutions.Relative.OverCotensor
