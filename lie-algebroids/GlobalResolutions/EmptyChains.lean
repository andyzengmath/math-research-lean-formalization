module

public import GlobalResolutions.ConstantChains

@[expose] public section

/-!
# The empty parameter complex

When the parameter complex is zero, the anchor identifies the cotensor
with the fixed base complex in every degree.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

universe u

namespace GlobalResolutions.Relative

variable {k : Type u} [Field k]

/-- Every summand of the total tensor is zero by additivity of tensoring
on the left. The inclusions determine maps out of the entire coproduct. -/
theorem tensorBy_isZero (X : ChainComplex (ModuleCat.{u} k) ℤ)
    {A : ChainComplex (ModuleCat.{u} k) ℤ} (hA : IsZero A) :
    IsZero ((tensorBy A).obj X) := by
  change IsZero (mapBifunctor X A (curriedTensor (ModuleCat.{u} k)) (.down ℤ))
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro n
  apply mapBifunctor.hom_ext
  intro i j hij
  have hj : IsZero (A.X j) := (HomologicalComplex.eval _ _ j).map_isZero hA
  exact ((tensorLeft (X.X i)).map_isZero hj).eq_of_src _ _

/-- For the empty test the anchor is the pullback of a map between zero objects. -/
theorem AnchorSquare.empty_anchor_iso {C : Type*} [Category* C]
    {S : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ} {A T : ChainComplex (ModuleCat.{u} k) ℤ}
    {ρ : S ⟶ (Functor.const C).obj T} {L : C ⥤ C} {e : T ⟶ (tensorBy A).obj T}
    (sq : AnchorSquare S ρ L (tensorBy A) e) (Y : C) (hA : IsZero A) :
    IsIso (ρ.app (L.obj Y)) :=
  (sq.square Y).isIso_snd_of_isIso
    ((tensorBy_isZero (S.obj Y) hA).isIso (tensorBy_isZero T hA) _)

end GlobalResolutions.Relative
