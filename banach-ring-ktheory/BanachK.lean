module

public import BanachK.AlgebraicColimit
public import BanachK.BanachRing
public import BanachK.FilteredInjectivity
public import BanachK.HomotopyInvariance
public import BanachK.Projective
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Theorem B.5 and Lemma B.6 on `K₋₁` of Banach rings

The numbers refer to the paper *Negative algebraic K-theory of smooth kernel algebras*, labels
`thm:aoki-inputs` and `lem:banach-kminusone-formal`. The statement of Theorem B.5 is due to Ko Aoki
(*Rosenberg's conjecture for the first negative K-group*, arXiv:2409.09651v1, Theorems A and B).

A Banach ring is a complete normed ring with `‖1‖ ≤ 1`, and morphisms are the unital ring
homomorphisms which do not increase norms (`BanachRing`). The group `K₋₁(E)` is defined by Bass's
formula, as the cokernel of `K₀(E[z]) ⊕ K₀(E[z⁻¹]) → K₀(E[z, z⁻¹])`, where `K₀` is the Grothendieck
group of finitely generated projective left modules (`KNegOne` and `KZero.existsUnique_lift`).

* `isIso_kNegOne_map_const`: the inclusion of the constant functions `E → C([0,1], E)` induces an
  isomorphism on `K₋₁`. This is the first part of Theorem B.5.
* `mono_colimit_post_kNegOne`: for a filtered diagram `F` of Banach rings, the canonical map from
  the colimit of the groups `K₋₁(F i)` to `K₋₁` of the colimit of `F` in the category of Banach
  rings is injective. This is the second part of Theorem B.5.
* `kNegOne_map_eval_eq`: the maps induced by the two ends of a homotopy `D → C([0,1], E)` agree.
  This is the first part of Lemma B.6.
* `isIso_colimit_post_kNegOneRing`: `K₋₁` commutes with filtered colimits in the category of rings.
  This is the second part of Lemma B.6.

Index categories are small and may lie in a smaller universe than the rings.
-/

@[expose] public section

namespace BanachK

open CategoryTheory Limits

universe v u

/-- `K₋₁` as a functor from Banach rings to abelian groups. -/
noncomputable def kNegOne : BanachRing.{u} ⥤ AddCommGrpCat.{u} :=
  BanachRing.toRingCat ⋙ kNegOneRing

namespace BanachRing

/-- The Banach ring `C([0,1], E)` of continuous functions, with the supremum norm. -/
noncomputable def functions (E : BanachRing.{u}) : BanachRing.{u} where
  carrier := C(unitInterval, E)
  norm_one_le := (ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ E.norm_one_le

/-- The inclusion of the constant functions. -/
noncomputable def const (E : BanachRing.{u}) : E ⟶ E.functions where
  toRingHom := constHom unitInterval E
  norm_le x := (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun _ ↦ le_rfl

/-- Evaluation at a point of `[0,1]`. -/
noncomputable def eval (E : BanachRing.{u}) (t : unitInterval) : E.functions ⟶ E where
  toRingHom := evalHom E t
  norm_le f := ContinuousMap.norm_coe_le_norm f t

end BanachRing

/-- **Theorem B.5, homotopy invariance.** For a Banach ring `E`, the inclusion of the constant
functions induces an isomorphism `K₋₁(E) → K₋₁(C([0,1], E))`. -/
theorem isIso_kNegOne_map_const (E : BanachRing.{u}) : IsIso (kNegOne.map E.const) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact KNegOne.bijective_map_constHom E

/-- **Theorem B.5, filtered colimits.** For a filtered diagram `F` of Banach rings and short
homomorphisms, the canonical map `colim K₋₁(F i) → K₋₁(colim F)` is injective, where the second
colimit is taken in the category of Banach rings. -/
theorem mono_colimit_post_kNegOne {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ BanachRing.{max v u}) : Mono (colimit.post F kNegOne) := by
  have h := BanachRing.approxColimit_of_isColimit (colimit.isColimit F)
  have : PreservesFilteredColimitsOfSize.{v, v} (forget AddCommGrpCat.{max v u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max v u, max v u} _
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨i, x, rfl⟩ := Concrete.colimit_exists_rep (F ⋙ kNegOne) x
  rw [← ConcreteCategory.comp_apply, colimit.ι_post] at hx
  obtain ⟨j, φ, hφ⟩ := h.exists_kNegOne_map_eq_zero (i := i) x hx
  have e : (F ⋙ kNegOne).map φ x = 0 := hφ
  rw [← colimit.w (F ⋙ kNegOne) φ, ConcreteCategory.comp_apply, e, map_zero]

/-- **Lemma B.6, homotopies.** The maps on `K₋₁` induced by the two ends, or by any two points, of a
homotopy `H : D → C([0,1], E)` agree. -/
theorem kNegOne_map_eval_eq {D E : BanachRing.{u}} (H : D ⟶ E.functions) (s t : unitInterval) :
    kNegOne.map (H ≫ E.eval s) = kNegOne.map (H ≫ E.eval t) :=
  AddCommGrpCat.hom_ext (KNegOne.map_evalHom_comp E H.toRingHom s t)

/-- **Lemma B.6, filtered colimits of rings.** For a filtered diagram `F` of rings, the canonical
map `colim K₋₁(F i) → K₋₁(colim F)` is an isomorphism, where the second colimit is taken in the
category of rings. -/
theorem isIso_colimit_post_kNegOneRing {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ RingCat.{max v u}) : IsIso (colimit.post F kNegOneRing) := by
  have : PreservesFilteredColimitsOfSize.{v, v} kNegOneRing.{max v u} :=
    preservesFilteredColimitsOfSize_of_univLE.{max v u, max v u} _
  infer_instance

end BanachK
