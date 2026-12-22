module

public import CohesiveK.GradedCriterion
public import CohesiveK.HZero
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# The linear homotopy category H⁰

Objects are bounded cohesive modules. The morphisms are the cohomology
groups of the full right-linear Hom complexes. Categorical isomorphisms
are exactly the homotopy equivalences of the dg model.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open CategoryTheory Function

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A}

instance homotopyCategory (A : Positive k ι J) : Category.{u} (Bounded A) where
  Hom := HZero
  id X := (Closed.id X).classOf
  comp := hComp
  id_comp := id_hComp
  comp_id := hComp_id
  assoc := hComp_assoc

instance homotopyPreadditive (A : Positive k ι J) : Preadditive (Bounded A) where
  homGroup X Y := inferInstanceAs (AddCommGroup (HZero X Y))
  add_comp _ _ _ := add_hComp
  comp_add _ _ _ := hComp_add

instance homotopyLinear (A : Positive k ι J) : Linear k (Bounded A) where
  homModule X Y := inferInstanceAs (Module k (HZero X Y))
  smul_comp _ _ _ := smul_hComp
  comp_smul _ _ _ := hComp_smul

/-- A closed total map gives an arrow in the homotopy category. -/
abbrev Closed.hom {f : E.Space →ₗ[k] F.Space} (hf : Closed E F f) : E ⟶ F := hf.classOf

theorem represent_hom (z : E ⟶ F) :
    ∃ (f : E.Space →ₗ[k] F.Space) (hf : Closed E F f), hf.hom = z :=
  exists_representative z

theorem Closed.hom_comp {f : E.Space →ₗ[k] F.Space} {g : F.Space →ₗ[k] G.Space}
    (hf : Closed E F f) (hg : Closed F G g) : hf.hom ≫ hg.hom = (hg.comp hf).hom :=
  hComp_class hf hg

theorem homotopyEquiv_iff_iso : HomotopyEquiv E F ↔ Nonempty (E ≅ F) := by
  rw [homotopyEquiv_iff_inverse]
  constructor
  · rintro ⟨x, y, l, r⟩
    exact ⟨⟨x, y, l, r⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem Closed.isIso_iff {f : E.Space →ₗ[k] F.Space} (hf : Closed E F f) :
    IsIso hf.hom ↔ HasInverse E F f := by
  constructor
  · rintro ⟨g, hl, hr⟩
    obtain ⟨r, h, rfl⟩ := represent_hom g
    exact ⟨r, h, homotopicId_iff.mpr (((h.comp hf).class_eq_iff (Closed.id E)).mp hl),
      homotopicId_iff.mpr (((hf.comp h).class_eq_iff (Closed.id F)).mp hr)⟩
  · rintro ⟨g, hg, hl, hr⟩
    exact ⟨hg.hom, ((hg.comp hf).class_eq_iff (Closed.id E)).mpr (homotopicId_iff.mp hl),
      ((hf.comp hg).class_eq_iff (Closed.id F)).mpr (homotopicId_iff.mp hr)⟩

/-- Lemma 4.1 for isomorphisms of the constructed category. -/
theorem Closed.isIso_iff_bijective {f : E.Space →ₗ[k] F.Space} (hf : Closed E F f) :
    IsIso hf.hom ↔ ∀ n, Bijective (hf.onCohomology n) :=
  hf.isIso_iff.trans hf.homotopy_iff_bijective

end CohesiveK.Bounded
