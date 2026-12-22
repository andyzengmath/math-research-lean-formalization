module

public import CohesiveK.AbelianHeart
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Finite length of the abelian category of horizontal maps

Inclusion of categorical subobjects is detected on their underlying images.
A strict increase therefore increases the dimension. We also identify the
simple objects used by the comparison with Mathlib's categorical ones.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open CategoryTheory CategoryTheory.Limits Function Module

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {X Y : Rep P}

theorem subobject_le_iff (U V : Subobject X) :
    U ≤ V ↔ U.arrow.val.range ≤ V.arrow.val.range := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact ⟨(Subobject.ofLE U V h).val x,
      DFunLike.congr_fun (congrArg Subtype.val (Subobject.ofLE_arrow h)) x⟩
  · intro h
    have inj := (mono_iff_injective V.arrow).mp inferInstance
    obtain ⟨g, hg, he⟩ := (horizontal V.arrow).lift inj (horizontal U.arrow)
      fun x ↦ h ⟨x, rfl⟩
    exact Subobject.le_of_comm ⟨g, hg⟩ (arrow_ext he)

theorem subobject_dim (X : Rep P) :
    StrictMono fun U : Subobject X ↦ finrank k U.arrow.val.range := by
  intro U V h
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge ((subobject_le_iff U V).mp h.le)
    (fun e ↦ h.not_ge ((subobject_le_iff V U).mpr e))

instance artinian (X : Rep P) : IsArtinianObject X := by
  rw [isArtinianObject_iff_not_strictAnti]
  exact fun _ h ↦ not_strictAnti_of_wellFoundedLT _ ((subobject_dim X).comp_strictAnti h)

instance noetherian (X : Rep P) : IsNoetherianObject X := by
  rw [isNoetherianObject_iff_not_strictMono]
  intro f h
  have le := ((subobject_dim X).comp h).id_le (finrank k X.V + 1)
  exact (Nat.not_succ_le_self _)
    (le.trans (Submodule.finrank_le (f (finrank k X.V + 1)).arrow.val.range))

theorem isIso_iff_bijective (f : X ⟶ Y) : IsIso f ↔ Bijective f.val := by
  constructor
  · rintro ⟨g, l, r⟩
    have hl : LeftInverse g.val f.val :=
      fun x ↦ congrArg (fun m : X ⟶ X ↦ m.val x) l
    have hr : LeftInverse f.val g.val :=
      fun y ↦ congrArg (fun m : Y ⟶ Y ↦ m.val y) r
    exact ⟨hl.injective, hr.surjective⟩
  · intro b
    let e := LinearEquiv.ofBijective f.val b
    have h : X.Hom Y e.toLinearMap := horizontal f
    exact ⟨⟨e.symm.toLinearMap, h.inverse⟩,
      arrow_ext e.symm_apply_apply, arrow_ext e.apply_symm_apply⟩

/-- Simplicity by invariant subspaces is categorical simplicity. -/
theorem simple_iff_categorical : X.Simple ↔ CategoryTheory.Simple X := by
  constructor
  · intro h
    constructor
    intro Y f hm
    rw [isIso_iff_bijective]
    constructor
    · intro b zero
      have := h.1
      obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
      obtain ⟨y, rfl⟩ := b.surjective x
      exact hx (DFunLike.congr_fun (congrArg Subtype.val zero) y)
    · intro ne
      have full := (h.2 _ (horizontal f).range).resolve_left fun hz ↦
        ne (Subtype.ext (LinearMap.range_eq_bot.mp hz))
      exact ⟨(mono_iff_injective f).mp hm, LinearMap.range_eq_top.mp full⟩
  · intro h
    constructor
    · by_contra hn
      have := not_nontrivial_iff_subsingleton.mp hn
      exact ((CategoryTheory.Simple.mono_isIso_iff_nonzero (𝟙 X)).mp inferInstance)
        (arrow_ext fun _ ↦ Subsingleton.elim _ _)
    · intro U hu
      let f : X.sub U hu ⟶ X := ⟨U.subtype, sub_hom hu⟩
      have := mono_of_injective f U.subtype_injective
      by_cases z : f = 0
      · left
        rw [← U.range_subtype]
        exact LinearMap.range_eq_bot.mpr (congrArg Subtype.val z)
      · right
        have iso := (CategoryTheory.Simple.mono_isIso_iff_nonzero f).mpr z
        rw [← U.range_subtype]
        exact LinearMap.range_eq_top.mpr ((isIso_iff_bijective f).mp iso).surjective

end CohesiveK.Rep
