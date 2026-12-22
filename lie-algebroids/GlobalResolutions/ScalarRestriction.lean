module

public import GlobalResolutions.ResolvedMapping
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

/-!
# Testing trivial fibrations over the ground field

Restriction of scalars commutes with homology and reflects isomorphisms.
It also preserves and reflects epimorphisms in every degree.
-/

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace GlobalResolutions.Relative

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {C : Type*} [Category* C] (S : C ⥤ ChainComplex (ModuleCat.{u} A) ℤ)

/-- View the complex of sections as a complex over the ground field. -/
def forgetToField : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  S ⋙ (ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.down ℤ)

/-- The strict trivial fibration test agrees over the algebra and its ground
field for arbitrary unbounded complexes. -/
theorem trivialFibrations_forgetToField :
    trivialFibrations (forgetToField k S) = trivialFibrations S := by
  let F := ModuleCat.restrictScalars.{u} (algebraMap k A)
  apply MorphismProperty.ext
  intro X Y p
  exact and_congr (quasiIso_map_iff_of_preservesHomology (S.map p) F)
    (forall_congr' fun n => F.epi_map_iff_epi ((S.map p).f n))

end GlobalResolutions.Relative
