module

public import CohesiveK.Subquotients
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# The linear category of horizontal maps

Use the same simultaneous operators, relations and horizontal maps as in
the exact-group calculation. In particular these structures apply to the
heart in the one-form coordinates of the flatness equation.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open CategoryTheory Function

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {X Y Z : Rep P}

/-- The horizontal subspace of the linear maps. -/
def arrows (X Y : Rep P) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | X.Hom Y f}
  zero_mem' := X.hom_zero Y
  add_mem' := by
    intro f g hf hg i x
    rw [LinearMap.add_apply, map_add, hf, hg, LinearMap.add_apply]
  smul_mem' := by
    intro c f hf i x
    rw [LinearMap.smul_apply, map_smul, hf, LinearMap.smul_apply]

instance category (P : Set (FreeAlgebra k ι)) : Category.{u} (Rep P) where
  Hom X Y := arrows X Y
  id X := ⟨LinearMap.id, X.hom_id⟩
  comp f g := ⟨g.val.comp f.val, Hom.comp g.property f.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance preadditive (P : Set (FreeAlgebra k ι)) : Preadditive (Rep P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (arrows X Y))
  add_comp _ _ _ f g h :=
    Subtype.ext (LinearMap.ext fun x ↦ map_add h.val (f.val x) (g.val x))
  comp_add _ _ _ _ _ _ := rfl

instance linear (P : Set (FreeAlgebra k ι)) : Linear k (Rep P) where
  homModule X Y := inferInstanceAs (Module k (arrows X Y))
  smul_comp _ _ _ c f g := Subtype.ext (LinearMap.comp_smul g.val c f.val)
  comp_smul _ _ _ _ _ _ := rfl

theorem horizontal (f : X ⟶ Y) : X.Hom Y f.val := f.property

@[ext] theorem arrow_ext {f g : X ⟶ Y} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (LinearMap.ext h)

theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.V) : (f ≫ g).val x = g.val (f.val x) := rfl

theorem zero_apply (x : X.V) : (0 : X ⟶ Y).val x = 0 := rfl

theorem comp_zero_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = 0 ↔ ∀ x, g.val (f.val x) = 0 :=
  ⟨fun e x ↦ congrArg (fun m : X ⟶ Z ↦ m.val x) e, fun h ↦ arrow_ext h⟩

theorem mono_of_injective (f : X ⟶ Y) (h : Injective f.val) : Mono f where
  right_cancellation _ _ e := arrow_ext fun x ↦
    h (congrArg (fun m ↦ m.val x) e)

theorem epi_of_surjective (f : X ⟶ Y) (h : Surjective f.val) : Epi f where
  left_cancellation _ _ e := by
    apply arrow_ext
    intro y
    obtain ⟨x, rfl⟩ := h y
    exact congrArg (fun m ↦ m.val x) e

/-- Horizontal isomorphisms used to index simple objects are categorical ones. -/
theorem iso_iff : X.Iso Y ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨e, h⟩
    exact ⟨⟨⟨e.toLinearMap, h⟩, ⟨e.symm.toLinearMap, h.inverse⟩,
      arrow_ext e.symm_apply_apply, arrow_ext e.apply_symm_apply⟩⟩
  · rintro ⟨e⟩
    have l : LeftInverse e.inv.val e.hom.val :=
      fun x ↦ congrArg (fun m : X ⟶ X ↦ m.val x) e.hom_inv_id
    have r : LeftInverse e.hom.val e.inv.val :=
      fun x ↦ congrArg (fun m : Y ⟶ Y ↦ m.val x) e.inv_hom_id
    exact (horizontal e.hom).iso_of_bijective ⟨l.injective, r.surjective⟩

end CohesiveK.Rep
