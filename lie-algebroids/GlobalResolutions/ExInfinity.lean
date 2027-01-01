module

public import GlobalResolutions.ExHorns
public import GlobalResolutions.ExAnodyne
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Functor.OfSequence

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# Kan's functor `Ex^∞`

For a simplicial set `X` let `Ex^∞ X` be the colimit of the sequence `X → Ex X → Ex² X → ⋯`. The
transition map from `Ex^r X` to `Ex^(r+1) X = Ex (Ex^r X)` is the last vertex map `j_Y : Y → Ex Y`
of the simplicial set `Y = Ex^r X`. The map `Ex^r (j_X)` has the same source and the same target,
but it is a different map in general. The simplicial set `Ex^∞ X` depends functorially on `X`, and
the map from the first term of the sequence is a natural map `ι_X : X → Ex^∞ X`.

This file proves the following properties.

* For every simplicial set `X` the simplicial set `Ex^∞ X` is a Kan complex. A horn has finitely
  many nondegenerate simplices, so a horn in `Ex^∞ X` comes from a horn in some `Ex^r X`. The image
  of this horn in `Ex^(r+1) X` has a filler in `Ex^(r+2) X` by `exists_horn_filler`.
* The map `ι_X` is an anodyne extension, since it is the composition of a sequence of anodyne
  extensions, see `anodyneExtensions_toEx`. In particular it is a monomorphism.
* The functor `Ex^∞` preserves finite limits and filtered colimits.
* The map `ι_X` is bijective on vertices, and it is an isomorphism for constant simplicial sets.
* The functor `Ex^∞` preserves homotopies and simplicial homotopy equivalences.
* The map `ι_X` is a weak homotopy equivalence. A map `f` is a weak homotopy equivalence if and only
  if `Ex^∞ f` is one, and if and only if `Ex^∞ f` is a simplicial homotopy equivalence.

The anodyne extensions are those of Mathlib: the maps with the left lifting property with respect to
all Kan fibrations. The weak homotopy equivalences are those of
`GlobalResolutions.WeakHomotopyEquivalences`.

These are statements on simplicial sets. The paper uses them for simplicial sheaves. The proof of
Proposition 4.3 applies the Kan condition, the properties of `ι_X` and the statement on finite
limits to the stalks. The proof of Proposition 4.6 uses the statements on vertices and on constant
simplicial sets. The functor on simplicial sheaves and the two propositions are not in this file.

## Main definitions

* `exIter r`, `exIterSucc r`: the functor `Ex^r` and the transition map `Ex^r X → Ex^(r+1) X`.
* `exSequence`: the sequence `X → Ex X → Ex² X → ⋯` as a functor of `X`.
* `exInfty`, `exIterTo r`, `toExInfty`: the functor `Ex^∞`, the map `Ex^r X → Ex^∞ X` into the
  colimit, and the natural map `ι_X : X → Ex^∞ X`.
* `exInftyHomotopy`: the homotopy from `Ex^∞ f` to `Ex^∞ g` which is given by a homotopy from `f` to
  `g`.

## Main statements

* `kanComplex_exInfty`: the simplicial set `Ex^∞ X` is a Kan complex.
* `anodyneExtensions_toExInfty`, `mono_toExInfty`: the map `ι_X` is an anodyne extension and a
  monomorphism.
* `preservesFiniteLimits_exInfty`, `preservesFilteredColimits_exInfty`,
  `preservesColimitsOfShape_nat_exInfty`: the functor `Ex^∞` preserves finite limits, filtered
  colimits, and in particular colimits of sequences.
* `toExInfty_app_zero_bijective`: the map `ι_X` is bijective on vertices.
* `isIso_toExInfty_of_isConstant`, `isConstant_exInfty`: for constant `X` the map `ι_X` is an
  isomorphism, and `Ex^∞ X` is constant.
* `toExInfty_whiskerRight_comp_exInftyHomotopy`, `exInfty_map_whiskerRight_comp_exInftyHomotopy`:
  the homotopy from `Ex^∞ f` to `Ex^∞ g` extends the homotopy from `f` to `g`, and it is natural.
* `isHomotopyEquivalence_exInfty_map`, `exists_homotopyInverse_exInfty_map`: the functor `Ex^∞`
  preserves simplicial homotopy equivalences.
* `isWeakHomotopyEquivalence_toExInfty`, `isWeakHomotopyEquivalence_exInfty_map_iff`,
  `isWeakHomotopyEquivalence_iff_isHomotopyEquivalence_exInfty_map`: the statements on weak homotopy
  equivalences.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.KanEx

open WeakHomotopy

universe u

variable {X Y : SSet.{u}}

/-! ### The functor and the natural map -/

/-- The iterated functor `Ex^r`, with `Ex^0 X = X` and `Ex^(r+1) X = Ex (Ex^r X)`. -/
def exIter : ℕ → (SSet.{u} ⥤ SSet.{u})
  | 0 => 𝟭 _
  | r + 1 => exIter r ⋙ SSet.ex

/-- The transition map `j_(Ex^r X) : Ex^r X → Ex^(r+1) X`. It is the last vertex map of the
simplicial set `Ex^r X`, and not the image `Ex^r (j_X)` of the last vertex map of `X`. -/
def exIterSucc (r : ℕ) : exIter.{u} r ⟶ exIter.{u} (r + 1) where
  app X := toEx.app ((exIter r).obj X)
  naturality _ _ g := toEx.naturality ((exIter r).map g)

/-- The sequence `X → Ex X → Ex² X → ⋯` with the transition maps `j_(Ex^r X)`, as a functor of
`X`. -/
def exSequence : SSet.{u} ⥤ ℕ ⥤ SSet.{u} :=
  (Functor.ofSequence exIterSucc).flip

/-- The term with the index `r` of the sequence is `Ex^r X`. -/
theorem exSequence_obj_obj (X : SSet.{u}) (r : ℕ) :
    (exSequence.obj X).obj r = (exIter r).obj X := rfl

/-- The transition maps of the sequence are the last vertex maps of the simplicial sets
`Ex^r X`. -/
theorem exSequence_obj_map_succ (X : SSet.{u}) (r : ℕ) :
    (exSequence.obj X).map (homOfLE (Nat.le_add_right r 1)) = toEx.app ((exIter r).obj X) :=
  congrArg (fun a => NatTrans.app a X) (Functor.ofSequence_map_homOfLE_succ exIterSucc r)

/-- Kan's functor `Ex^∞`: the simplicial set `Ex^∞ X` is the colimit of the sequence
`X → Ex X → Ex² X → ⋯`. The transition maps are the last vertex maps `j_(Ex^r X)` of the simplicial
sets `Ex^r X`, and not the maps `Ex^r (j_X)`. -/
def exInfty : SSet.{u} ⥤ SSet.{u} := exSequence ⋙ colim

/-- The natural map `Ex^r X → Ex^∞ X` into the colimit. -/
def exIterTo (r : ℕ) : exIter.{u} r ⟶ exInfty.{u} where
  app X := colimit.ι (exSequence.obj X) r
  naturality _ _ g := (ι_colimMap (exSequence.map g) r).symm

/-- The natural map `ι_X : X → Ex^∞ X` from the first term of the sequence into the colimit. -/
def toExInfty : 𝟭 SSet.{u} ⟶ exInfty.{u} := exIterTo 0

/-- The maps into the colimit are compatible with the transition maps. -/
@[reassoc]
theorem exIterSucc_app_comp_exIterTo_app (r : ℕ) (X : SSet.{u}) :
    (exIterSucc r).app X ≫ (exIterTo (r + 1)).app X = (exIterTo r).app X := by
  refine Eq.trans ?_ (colimit.w (exSequence.obj X) (homOfLE (Nat.le_add_right r 1)))
  rw [exSequence_obj_map_succ]
  rfl

/-- The naturality of the map `ι_X : X → Ex^∞ X`. -/
@[reassoc]
theorem toExInfty_naturality (g : X ⟶ Y) :
    g ≫ toExInfty.app Y = toExInfty.app X ≫ exInfty.map g :=
  toExInfty.naturality g

/-- The maps `Ex^r X → Ex^∞ X` as a cocone on the sequence `X → Ex X → Ex² X → ⋯`. -/
def exInftyCocone (X : SSet.{u}) : Cocone (exSequence.obj X) where
  pt := exInfty.obj X
  ι :=
    { app := fun r => (exIterTo r).app X
      naturality := (colimit.cocone (exSequence.obj X)).ι.naturality }

/-- The simplicial set `Ex^∞ X` with the maps `Ex^r X → Ex^∞ X` is the colimit of the sequence. -/
def isColimitExInftyCocone (X : SSet.{u}) : IsColimit (exInftyCocone X) :=
  colimit.isColimit (exSequence.obj X)

/-- Every simplex of `Ex^∞ X` comes from a simplex of some `Ex^r X`. -/
theorem exists_exIterTo_app_eq {n : ℕ} (y : (exInfty.obj X) _⦋n⦌) :
    ∃ (r : ℕ) (x : ((exIter r).obj X) _⦋n⦌), ((exIterTo r).app X).app (op ⦋n⦌) x = y :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (isColimitExInftyCocone X)) y

/-! ### The Kan condition -/

/-- A map from a finite simplicial set to `Ex^∞ X` comes from a map to some `Ex^r X`. -/
theorem exists_comp_exIterTo_eq {K : SSet.{u}} [K.Finite] (f : K ⟶ exInfty.obj X) :
    ∃ (r : ℕ) (g : K ⟶ (exIter r).obj X), g ≫ (exIterTo r).app X = f := by
  have h : PreservesFilteredColimits (coyoneda.obj (op K)) :=
    isFinitelyPresentable_iff_preservesFilteredColimits.mp inferInstance
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (coyoneda.obj (op K))
  exact exists_hom_of_preservesColimit_coyoneda (isColimitExInftyCocone X) f

/-- Every horn in `Ex^∞ X` has a filler: it comes from a horn in some `Ex^r X`, and the image of
this horn in `Ex^(r+1) X` has a filler in `Ex^(r+2) X`. -/
theorem exists_exInfty_horn_filler {n : ℕ} {k : Fin (n + 2)}
    (f : (Λ[n + 1, k] : SSet.{u}) ⟶ exInfty.obj X) :
    ∃ g : Δ[n + 1] ⟶ exInfty.obj X, Λ[n + 1, k].ι ≫ g = f := by
  obtain ⟨r, p, rfl⟩ := exists_comp_exIterTo_eq f
  obtain ⟨g, hg⟩ : ∃ g : Δ[n + 1] ⟶ (exIter (r + 2)).obj X,
      Λ[n + 1, k].ι ≫ g = (p ≫ (exIterSucc r).app X) ≫ (exIterSucc (r + 1)).app X :=
    exists_horn_filler (p ≫ (exIterSucc r).app X)
  refine ⟨g ≫ (exIterTo (r + 2)).app X, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Category.assoc, exIterSucc_app_comp_exIterTo_app,
    exIterSucc_app_comp_exIterTo_app]

/-- For every simplicial set `X` the simplicial set `Ex^∞ X` is a Kan complex. -/
instance kanComplex_exInfty (X : SSet.{u}) : SSet.KanComplex (exInfty.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n k f hf
  obtain ⟨g, hg⟩ := exists_exInfty_horn_filler hf.desc
  refine ⟨g, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι_assoc k j hj, hg, hf.ι_desc]

/-! ### Limits and filtered colimits -/

/-- The functor `Ex^r` preserves all limits. -/
instance preservesLimits_exIter : ∀ r : ℕ, PreservesLimits (exIter.{u} r)
  | 0 => inferInstanceAs (PreservesLimits (𝟭 SSet.{u}))
  | r + 1 =>
    have := preservesLimits_exIter r
    inferInstanceAs (PreservesLimits (exIter r ⋙ SSet.ex))

/-- The functor `Ex^r` preserves filtered colimits. -/
instance preservesFilteredColimits_exIter : ∀ r : ℕ, PreservesFilteredColimits (exIter.{u} r)
  | 0 => inferInstanceAs (PreservesFilteredColimits (𝟭 SSet.{u}))
  | r + 1 =>
    have := preservesFilteredColimits_exIter r
    inferInstanceAs (PreservesFilteredColimits (exIter r ⋙ SSet.ex))

/-- The functor `Ex^∞` preserves finite limits: every functor `Ex^r` preserves limits, and colimits
of sequences of sets commute with finite limits. -/
instance preservesFiniteLimits_exInfty : PreservesFiniteLimits exInfty.{u} := by
  have : HasExactColimitsOfShape ℕ (Type u) := ⟨inferInstance⟩
  have : HasExactColimitsOfShape ℕ SSet.{u} :=
    inferInstanceAs (HasExactColimitsOfShape ℕ (SimplexCategoryᵒᵖ ⥤ Type u))
  have : PreservesFiniteLimits (colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u}) := inferInstance
  have (r : ℕ) : PreservesFiniteLimits (exIter.{u} r) := inferInstance
  have : PreservesFiniteLimits exSequence.{u} := ⟨fun J _ _ =>
    preservesLimitsOfShape_of_evaluation _ _ fun r =>
      inferInstanceAs (PreservesLimitsOfShape J (exIter r))⟩
  exact comp_preservesFiniteLimits exSequence (colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u})

/-- The functor `Ex^∞` preserves filtered colimits: every functor `Ex^r` preserves them, and
colimits commute with colimits. The index categories are the filtered categories in the universe of
the simplicial sets. -/
instance preservesFilteredColimits_exInfty : PreservesFilteredColimits exInfty.{u} := by
  have : PreservesFilteredColimits (colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u}) := inferInstance
  have : PreservesFilteredColimits exSequence.{u} := ⟨fun J _ _ =>
    preservesColimitsOfShape_of_evaluation _ _ fun r =>
      inferInstanceAs (PreservesColimitsOfShape J (exIter r))⟩
  exact comp_preservesFilteredColimits exSequence (colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u})

/-- The functor `Ex^∞` preserves colimits of sequences. -/
instance preservesColimitsOfShape_nat_exInfty : PreservesColimitsOfShape ℕ exInfty.{u} :=
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits exInfty.{u}
  inferInstance

/-! ### The natural map as the composition of a sequence -/

/-- The map `ι_X : X → Ex^∞ X` is the composition of the sequence of the maps `j_(Ex^r X)`. So if
these maps belong to a class `W` of maps, then `ι_X` is the composition of a sequence of maps in
`W`. -/
def transfiniteCompositionToExInfty (W : MorphismProperty SSet.{u}) (X : SSet.{u})
    (h : ∀ r, W (toEx.app ((exIter r).obj X))) :
    W.TransfiniteCompositionOfShape ℕ (toExInfty.app X) where
  F := exSequence.obj X
  isoBot := Iso.refl _
  incl := (exInftyCocone X).ι
  isColimit := isColimitExInftyCocone X
  fac := Category.id_comp _
  map_mem r _ := by
    have h' := h r
    rw [← exSequence_obj_map_succ] at h'
    exact h'

/-- The maps `Ex^r X → Ex^∞ X` are anodyne extensions. -/
theorem anodyneExtensions_exIterTo (r : ℕ) (X : SSet.{u}) :
    SSet.anodyneExtensions ((exIterTo r).app X) :=
  (transfiniteCompositionToExInfty _ X fun _ => anodyneExtensions_toEx _).mem_incl_app r

/-- For every simplicial set `X` the natural map `ι_X : X → Ex^∞ X` is an anodyne extension. -/
theorem anodyneExtensions_toExInfty (X : SSet.{u}) : SSet.anodyneExtensions (toExInfty.app X) :=
  anodyneExtensions_exIterTo 0 X

/-- The maps `Ex^r X → Ex^∞ X` are monomorphisms. -/
instance mono_exIterTo (r : ℕ) (X : SSet.{u}) : Mono ((exIterTo r).app X) :=
  have := MorphismProperty.IsStableUnderTransfiniteComposition.shrink₀.{u}
    (MorphismProperty.monomorphisms SSet.{u})
  (transfiniteCompositionToExInfty (.monomorphisms SSet.{u}) X fun _ => mono_toEx _).mem_incl_app r

/-- The natural map `ι_X : X → Ex^∞ X` is a monomorphism. -/
instance mono_toExInfty (X : SSet.{u}) : Mono (toExInfty.app X) := mono_exIterTo 0 X

/-! ### Vertices and constant simplicial sets -/

/-- The maps `Ex^r X → Ex^∞ X` are bijective on vertices. -/
theorem exIterTo_app_zero_bijective (r : ℕ) (X : SSet.{u}) :
    Function.Bijective (((exIterTo r).app X).app (op ⦋0⦌)) := by
  let W : MorphismProperty SSet.{u} := (MorphismProperty.isomorphisms (Type u)).inverseImage
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
  have h (Y : SSet.{u}) : W (toEx.app Y) :=
    (isIso_iff_bijective _).mpr (toEx_app_zero_bijective Y)
  have : MorphismProperty.IsStableUnderTransfiniteComposition.{0} W := { }
  exact (isIso_iff_bijective _).mp
    ((transfiniteCompositionToExInfty W X fun _ => h _).mem_incl_app r)

/-- The natural map `ι_X : X → Ex^∞ X` is bijective on vertices. -/
theorem toExInfty_app_zero_bijective (X : SSet.{u}) :
    Function.Bijective ((toExInfty.app X).app (op ⦋0⦌)) :=
  exIterTo_app_zero_bijective 0 X

/-- If `X` is constant, then all simplicial sets `Ex^r X` are constant. -/
theorem isConstant_exIter (hX : IsConstant X) : ∀ r : ℕ, IsConstant ((exIter r).obj X)
  | 0 => hX
  | r + 1 => (isConstant_exIter hX r).ex

/-- For a constant simplicial set `X` the natural map `ι_X : X → Ex^∞ X` is an isomorphism. -/
theorem isIso_toExInfty_of_isConstant (hX : IsConstant X) : IsIso (toExInfty.app X) :=
  (transfiniteCompositionToExInfty (.isomorphisms SSet.{u}) X fun r =>
    isIso_toEx_of_isConstant (isConstant_exIter hX r)).isIso

/-- If `X` is constant, then `Ex^∞ X` is constant. -/
theorem isConstant_exInfty (hX : IsConstant X) : IsConstant (exInfty.obj X) :=
  have := isIso_toExInfty_of_isConstant hX
  hX.of_iso (asIso (toExInfty.app X))

/-! ### Homotopies -/

section Homotopies

variable {f g : X ⟶ Y}

/-- A homotopy from `f` to `g` gives a homotopy from `Ex^∞ f` to `Ex^∞ g`. It is the composition
`Ex^∞ X × Δ[1] → Ex^∞ X × Ex^∞ Δ[1] ≅ Ex^∞ (X × Δ[1]) → Ex^∞ Y` of the natural map of `Δ[1]`, the
isomorphism for the product, and the image of the given homotopy. -/
def exInftyHomotopy (H : SSet.Homotopy f g) : SSet.Homotopy (exInfty.map f) (exInfty.map g) :=
  mapHomotopy exInfty toExInfty H

/-- The homotopy from `Ex^∞ f` to `Ex^∞ g` extends the given homotopy from `f` to `g` along the
natural maps `ι_X` and `ι_Y`. -/
theorem toExInfty_whiskerRight_comp_exInftyHomotopy (H : SSet.Homotopy f g) :
    toExInfty.app X ▷ Δ[1] ≫ (exInftyHomotopy H).h = H.h ≫ toExInfty.app Y :=
  app_whiskerRight_comp_mapHomotopy exInfty toExInfty H

/-- The homotopy from `Ex^∞ f` to `Ex^∞ g` is natural: a map between two homotopies gives a map
between their images. -/
theorem exInfty_map_whiskerRight_comp_exInftyHomotopy {X' Y' : SSet.{u}} {f' g' : X' ⟶ Y'}
    (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a ▷ Δ[1] ≫ H'.h = H.h ≫ b) :
    exInfty.map a ▷ Δ[1] ≫ (exInftyHomotopy H').h = (exInftyHomotopy H).h ≫ exInfty.map b :=
  map_whiskerRight_comp_mapHomotopy exInfty toExInfty H H' a b h

/-- The functor `Ex^∞` sends homotopic maps to homotopic maps. -/
theorem homotopic_exInfty_map (h : Homotopic f g) : Homotopic (exInfty.map f) (exInfty.map g) :=
  h.map exInfty toExInfty

/-- The functor `Ex^∞` sends simplicial homotopy equivalences to simplicial homotopy
equivalences. -/
theorem isHomotopyEquivalence_exInfty_map (h : IsHomotopyEquivalence f) :
    IsHomotopyEquivalence (exInfty.map f) :=
  h.map exInfty toExInfty

/-- Let `f : X → Y` have an inverse `g` up to homotopies from `g ∘ f` and `f ∘ g` to the identities.
Then `Ex^∞ f` has an inverse up to homotopies of the same form. -/
theorem exists_homotopyInverse_exInfty_map
    (h : ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))) :
    ∃ g : exInfty.obj Y ⟶ exInfty.obj X,
      Nonempty (SSet.Homotopy (exInfty.map f ≫ g) (𝟙 (exInfty.obj X))) ∧
        Nonempty (SSet.Homotopy (g ≫ exInfty.map f) (𝟙 (exInfty.obj Y))) :=
  exists_homotopyInverse_map exInfty toExInfty h

end Homotopies

/-! ### Weak homotopy equivalences -/

/-- The map `ι_X : X → Ex^∞ X` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_toExInfty (X : SSet.{u}) :
    IsWeakHomotopyEquivalence (toExInfty.app X) :=
  .of_anodyneExtensions (anodyneExtensions_toExInfty X)

/-- A map `f` of simplicial sets is a weak homotopy equivalence if and only if the map `Ex^∞ f` of
Kan complexes is a simplicial homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_iff_isHomotopyEquivalence_exInfty_map {f : X ⟶ Y} :
    IsWeakHomotopyEquivalence f ↔ IsHomotopyEquivalence (exInfty.map f) :=
  isWeakHomotopyEquivalence_iff_of_anodyneExtensions (anodyneExtensions_toExInfty X)
    (anodyneExtensions_toExInfty Y) (toExInfty_naturality f)

/-- The functor `Ex^∞` preserves and detects weak homotopy equivalences. -/
theorem isWeakHomotopyEquivalence_exInfty_map_iff {f : X ⟶ Y} :
    IsWeakHomotopyEquivalence (exInfty.map f) ↔ IsWeakHomotopyEquivalence f :=
  isWeakHomotopyEquivalence_iff_isHomotopyEquivalence.trans
    isWeakHomotopyEquivalence_iff_isHomotopyEquivalence_exInfty_map.symm

end GlobalResolutions.KanEx
