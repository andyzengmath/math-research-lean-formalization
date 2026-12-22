module

public import GlobalResolutions.CotensorComparison

@[expose] public section

/-!
# Coherent comparison for sections over the algebra of functions

The resolution maps and the strict lifting test are given over the algebra.
Restriction to the ground field supplies the underlying cotensor calculation.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.Limits
open scoped Simplicial

universe u v w t z

namespace GlobalResolutions.Relative

variable {C : Type v} [Category.{w} C] [HasPullbacks C]
  {k A : Type u} [Field k] [CommRing A] [Algebra k A]
  {R : Type z} [Category.{t} R] [SimplicialCategory R]

/-- Theorem 5.2 for a strict presentation with module-valued sections and
cotensor pullbacks over the ground field. -/
theorem cotensor_resolutions_over_ring [Nonempty R]
    (sections : C ⥤ ChainComplex (ModuleCat.{u} A) ℤ)
    [sections.Faithful] [PreservesLimitsOfShape WalkingCospan sections]
    (T : ChainComplex (ModuleCat.{u} k) ℤ)
    (ρ : forgetToField k sections ⟶ (Functor.const C).obj T) (Z : C)
    (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i))
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i))
    (hinj : Mono ((ρ.app Z).f 0))
    (Q objects : R → C) (frames : ∀ X, Frame.{v, w, t} (Q X))
    (a : ∀ X, Q X ⟶ Z) (p : ∀ X, objects X ⟶ Z) (hp : ∀ X, QuasiIso (sections.map (p X)))
    (model : ∀ X Y, sHom X Y ≅ (frames X).maps.obj (objects Y))
    (cofibrant : ∀ X, LiftsAgainst (Q X) (trivialFibrations sections))
    (forms : ∀ X n, Restriction (forgetToField k sections) ρ ((frames X).restrict n))
    (extend : ∀ X n, Epi (forms X n).restrict) :
    (∀ X Y (K : SSet.{t}) (f : K ⟶ sHom X Y),
      f ≫ (model X Y).hom ≫ (frames X).maps.map (p Y) =
        SSet.const ((frames X).vertex (a X))) ∧
    Coherent.LocalExtension R ∧
    (∀ X Y : R, ContractibleKan (sHom X Y)) ∧
    (∀ {X Y : R} (f : X ⟶ Y), HasInverseEdges f) ∧
    ContractibleKan (SimplicialNerve R) := by
  have : (forgetToField k sections).Faithful := by
    unfold forgetToField
    infer_instance
  have : PreservesLimitsOfShape WalkingCospan (forgetToField k sections) := by
    unfold forgetToField
    infer_instance
  let F := ModuleCat.restrictScalars.{u} (algebraMap k A)
  refine cotensor_resolutions (forgetToField k sections) T ρ Z hT
    (fun i hi => F.map_isZero (hZ i hi)) hinj Q objects frames a p ?_ model ?_ forms extend
  · intro X
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (sections.map (p X)) F).mpr
      (hp X)
  · rw [trivialFibrations_forgetToField k sections]
    exact cofibrant

end GlobalResolutions.Relative
