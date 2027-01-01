module

public import HolFol.HomotopyCategory

/-!
# The localization of the category of connective `L∞`-algebroids

Let `A` be a commutative algebra over a field `k` of characteristic zero, and let `L` be a
localization functor of the category of connective `L∞`-algebroids over `A` and `L∞`-morphisms at
the weak equivalences. The modules of the `L∞`-algebroids are arbitrary. By definition `L` maps the
weak equivalences to isomorphisms, and it is universal with this property up to equivalence of
categories. This file describes `L` by the mapping spaces.

For every connective `L∞`-algebroid `Y` we choose a weak equivalence `r_Y : R Y → Y` from a
connective `L∞`-algebroid with a projective module (`HolFol.projectiveReplacement`). For an
`L∞`-morphism `F : Y → Z` there is an `L∞`-morphism `R F : R Y → R Z` such that `r_Z ∘ R F` is
homotopic to `F ∘ r_Y`, and `R F` is unique up to homotopy. This gives a functor from the category
of connective `L∞`-algebroids to the homotopy category (`HolFol.replacementFunctor`).

The main theorems are the following.

* `HolFol.isLocalization_replacementFunctor`: the functor `R` to the homotopy category is a
  localization at the weak equivalences.
* `HolFol.isLocalization_inclusion_comp` and
  `HolFol.isLocalizedEquivalence_projectiveLocalizerMorphism`: the restriction of `L` to the
  connective `L∞`-algebroids with projective modules is a localization at the weak equivalences. In
  other words, the inclusion of these `L∞`-algebroids into all connective `L∞`-algebroids induces an
  equivalence of the localizations.
* `HolFol.localizationHomEquiv`: if the module of `X` is projective, then the morphisms from `L X`
  to `L Y` are the components of the mapping space from `X` to `Y`. So every morphism from `L X` to
  `L Y` is the image of an `L∞`-morphism (`HolFol.localization_map_surjective`), and two
  `L∞`-morphisms have the same image if and only if they are joined by one edge of the mapping space
  (`HolFol.localization_map_eq_iff_nonempty_edge`).
* `HolFol.isIso_localization_map_iff`: an `L∞`-morphism `F` between connective `L∞`-algebroids is a
  weak equivalence if and only if `L F` is an isomorphism.
* `HolFol.exists_homotopyEquiv_of_iso_localization`: let `X` and `Y` be connective `L∞`-algebroids
  with projective modules. For every isomorphism from `L X` to `L Y` there are weak equivalences
  `F : X → Y` and `G : Y → X` such that `L F` is the isomorphism and `L G` is its inverse, and there
  are edges of the mapping spaces from `F ∘ G` and from `G ∘ F` to the identities.
* `HolFol.weaklyEquivalent_iff_nonempty_iso`: two connective `L∞`-algebroids are joined by a zigzag
  of weak equivalences if and only if their images under `L` are isomorphic.

The theorem `HolFol.exists_homotopyEquiv_of_iso_localization` is the theorem on homotopy inverses in
the paper on global `L∞`-algebroid resolutions. The formulation in the paper is different in the
following points. In the paper the modules are finitely generated in every degree. The paper
considers the category of connective `L∞`-algebroids and *strict* morphisms and its localization at
the quasi-isomorphisms as an `∞`-category. Here the morphisms of the category are the
`L∞`-morphisms, and the localization is the ordinary one. This is the homotopy category of the
localization as an `∞`-category, in which two objects are equivalent if and only if they are
isomorphic in the ordinary localization. The category with strict morphisms has the same
localization, and so the theorem also holds for the localization of this category
(`HolFol.exists_homotopyEquiv_of_iso_strictLocalization`). The homotopies here are edges of the
mapping spaces, which are `L∞`-morphisms over the polynomial forms on the interval. Their relation
to the polynomial homotopies of Chevalley–Eilenberg algebras in the paper is explained in
`HolFol.HomotopyInverse`.
-/

@[expose] public section

universe v w u

namespace HolFol

open CategoryTheory SimplicialCategory LInfAlgebroidCat

/-! ### The replacement functor -/

section Replacement

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- For every connective `L∞`-algebroid `Y` over `A` there is a weak equivalence to `Y` from a
connective `L∞`-algebroid whose module is projective. -/
theorem exists_weakEquivalence_from_projective (Y : ConnectiveAlgebroid k A) :
    ∃ (X : ProjectiveAlgebroid k A) (F : X.obj ⟶ Y), weakEquivalences k A F := by
  obtain ⟨X, p, hp, hX, hX', -, -, h⟩ := exists_projectiveReplacement Y.obj Y.property
  have : Module.Projective A X.carrier := inferInstance
  exact ⟨⟨⟨X, hX⟩, this⟩, ObjectProperty.homMk hp.toLInfHom, h⟩

/-- A **projective replacement** of a connective `L∞`-algebroid `Y`. This is a connective
`L∞`-algebroid with a projective module together with the weak equivalence
`HolFol.projectiveReplacementHom` to `Y`. -/
noncomputable def projectiveReplacement (Y : ConnectiveAlgebroid k A) : ProjectiveAlgebroid k A :=
  (exists_weakEquivalence_from_projective Y).choose

/-- The weak equivalence from the projective replacement of `Y` to `Y`. -/
noncomputable def projectiveReplacementHom (Y : ConnectiveAlgebroid k A) :
    (projectiveReplacement Y).obj ⟶ Y :=
  (exists_weakEquivalence_from_projective Y).choose_spec.choose

theorem weakEquivalences_projectiveReplacementHom (Y : ConnectiveAlgebroid k A) :
    weakEquivalences k A (projectiveReplacementHom Y) :=
  (exists_weakEquivalence_from_projective Y).choose_spec.choose_spec

/-- **Lifting along a weak equivalence.** Let `w : Y → Z` be a weak equivalence of connective
`L∞`-algebroids and let `X` be a connective `L∞`-algebroid with a projective module. For every
`L∞`-morphism `G : X → Z` there is an `L∞`-morphism `F : X → Y` such that `w ∘ F` is homotopic to
`G`. -/
theorem exists_homotopic_comp_of_weakEquivalences (X : ProjectiveAlgebroid k A)
    {Y Z : ConnectiveAlgebroid k A} {w : Y ⟶ Z} (hw : weakEquivalences k A w) (G : X.obj ⟶ Z) :
    ∃ F : X.obj ⟶ Y, Homotopic (F ≫ w).hom G.hom := by
  obtain ⟨F, hF⟩ := IsWeakEquiv.exists_homotopic_comp (X := X.obj.obj)
    (IsConnective.gr_eq_bot X.obj.property) (IsConnective.strictAnchor Y.property) Z.property hw
    G.hom
  exact ⟨ObjectProperty.homMk F, hF⟩

/-- **Uniqueness of the lift along a weak equivalence.** Let `w : Y → Z` be a weak equivalence of
connective `L∞`-algebroids and let `X` be a connective `L∞`-algebroid with a projective module. If
`F` and `G` are `L∞`-morphisms from `X` to `Y` such that `w ∘ F` and `w ∘ G` are homotopic, then `F`
and `G` are homotopic. -/
theorem homotopic_of_comp_of_weakEquivalences {X : ProjectiveAlgebroid k A}
    {Y Z : ConnectiveAlgebroid k A} {w : Y ⟶ Z} (hw : weakEquivalences k A w) {F G : X.obj ⟶ Y}
    (h : Homotopic (F ≫ w).hom (G ≫ w).hom) : Homotopic F.hom G.hom :=
  IsWeakEquiv.homotopic_of_comp (X := X.obj.obj)
    (IsConnective.gr_eq_bot X.obj.property) (IsConnective.strictAnchor Y.property) Z.property hw h

/-- The `L∞`-morphism between the projective replacements of `Y` and `Z` which is determined up to
homotopy by an `L∞`-morphism from `Y` to `Z`. -/
noncomputable def replacementMap {Y Z : ConnectiveAlgebroid k A} (F : Y ⟶ Z) :
    projectiveReplacement Y ⟶ projectiveReplacement Z :=
  ObjectProperty.homMk (exists_homotopic_comp_of_weakEquivalences (projectiveReplacement Y)
    (weakEquivalences_projectiveReplacementHom Z) (projectiveReplacementHom Y ≫ F)).choose

/-- The square of the two projective replacements commutes up to homotopy. -/
theorem replacementMap_comp {Y Z : ConnectiveAlgebroid k A} (F : Y ⟶ Z) :
    Homotopic ((replacementMap F).hom ≫ projectiveReplacementHom Z).hom
      (projectiveReplacementHom Y ≫ F).hom :=
  (exists_homotopic_comp_of_weakEquivalences (projectiveReplacement Y)
    (weakEquivalences_projectiveReplacementHom Z) (projectiveReplacementHom Y ≫ F)).choose_spec

/-- The class of `HolFol.replacementMap F` in the homotopy category is the class of any
`L∞`-morphism for which the square of the two projective replacements commutes up to homotopy. -/
theorem toHomotopyCategory_map_replacementMap {Y Z : ConnectiveAlgebroid k A} (F : Y ⟶ Z)
    (G : projectiveReplacement Y ⟶ projectiveReplacement Z)
    (h : Homotopic (G.hom ≫ projectiveReplacementHom Z).hom (projectiveReplacementHom Y ≫ F).hom) :
    (toHomotopyCategory k A).map (replacementMap F) = (toHomotopyCategory k A).map G :=
  (toHomotopyCategory_map_eq_iff _ _).2
    (homotopic_of_comp_of_weakEquivalences (weakEquivalences_projectiveReplacementHom Z)
      ((replacementMap_comp F).trans h.symm))

variable (k A) in
/-- The **replacement functor** from the category of connective `L∞`-algebroids over `A` to the
homotopy category. It sends a connective `L∞`-algebroid to its projective replacement and an
`L∞`-morphism to the homotopy class of the induced `L∞`-morphism between the projective
replacements. -/
noncomputable def replacementFunctor :
    ConnectiveAlgebroid k A ⥤ AlgebroidHomotopyCategory k A where
  obj Y := (toHomotopyCategory k A).obj (projectiveReplacement Y)
  map F := (toHomotopyCategory k A).map (replacementMap F)
  map_id Y := by
    rw [← CategoryTheory.Functor.map_id]
    refine toHomotopyCategory_map_replacementMap _ _ ?_
    change Homotopic (𝟙 _ ≫ projectiveReplacementHom Y).hom (projectiveReplacementHom Y ≫ 𝟙 _).hom
    rw [Category.id_comp, Category.comp_id]
    exact .refl _
  map_comp {X Y Z} F G := by
    rw [← Functor.map_comp]
    refine toHomotopyCategory_map_replacementMap _ _ ?_
    change Homotopic (((replacementMap F).hom ≫ (replacementMap G).hom) ≫
      projectiveReplacementHom Z).hom (projectiveReplacementHom X ≫ F ≫ G).hom
    rw [Category.assoc, ← Category.assoc (projectiveReplacementHom X)]
    have h₁ : Homotopic ((replacementMap F).hom ≫ (replacementMap G).hom ≫
        projectiveReplacementHom Z).hom ((replacementMap F).hom ≫
          projectiveReplacementHom Y ≫ G).hom :=
      (replacementMap_comp G).comp_left (replacementMap F).hom.hom
    have h₂ : Homotopic ((replacementMap F).hom ≫ projectiveReplacementHom Y ≫ G).hom
        ((projectiveReplacementHom X ≫ F) ≫ G).hom := by
      rw [← Category.assoc]
      exact (replacementMap_comp F).comp_right G.hom
    exact h₁.trans h₂

/-- An `L∞`-morphism is a weak equivalence if and only if the induced `L∞`-morphism between the
projective replacements is a weak equivalence. -/
theorem weakEquivalences_replacementMap_iff {Y Z : ConnectiveAlgebroid k A} (F : Y ⟶ Z) :
    projectiveWeakEquivalences k A (replacementMap F) ↔ weakEquivalences k A F := by
  have hY := weakEquivalences_projectiveReplacementHom Y
  have hZ := weakEquivalences_projectiveReplacementHom Z
  have h : weakEquivalences k A ((replacementMap F).hom ≫ projectiveReplacementHom Z) ↔
      weakEquivalences k A (projectiveReplacementHom Y ≫ F) :=
    (replacementMap_comp F).isWeakEquiv_iff
  constructor
  · intro hF
    exact (weakEquivalences k A).of_precomp _ _ hY
      (h.1 ((weakEquivalences k A).comp_mem _ _ hF hZ))
  · intro hF
    exact (weakEquivalences k A).of_postcomp _ _ hZ
      (h.2 ((weakEquivalences k A).comp_mem _ _ hY hF))

/-- The replacement functor sends an `L∞`-morphism to an isomorphism of the homotopy category if and
only if it is a weak equivalence. -/
theorem isIso_replacementFunctor_map_iff {Y Z : ConnectiveAlgebroid k A} (F : Y ⟶ Z) :
    IsIso ((replacementFunctor k A).map F) ↔ weakEquivalences k A F :=
  (isIso_toHomotopyCategory_map_iff _).trans (weakEquivalences_replacementMap_iff F)

/-- The replacement functor maps the weak equivalences to isomorphisms. -/
theorem isInvertedBy_replacementFunctor :
    (weakEquivalences k A).IsInvertedBy (replacementFunctor k A) :=
  fun _ _ F hF ↦ (isIso_replacementFunctor_map_iff F).2 hF

variable (k A) in
/-- On the connective `L∞`-algebroids with projective modules the replacement functor is isomorphic
to the functor which sends an `L∞`-morphism to its homotopy class. -/
noncomputable def inclusionCompReplacementFunctorIso :
    (isProjective k A).ι ⋙ replacementFunctor k A ≅ toHomotopyCategory k A :=
  NatIso.ofComponents
    (fun X ↦ Localization.isoOfHom (toHomotopyCategory k A) (projectiveWeakEquivalences k A)
      (ObjectProperty.homMk (projectiveReplacementHom X.obj) : projectiveReplacement X.obj ⟶ X)
      (weakEquivalences_projectiveReplacementHom X.obj)) fun {X Y} F ↦ by
    change (toHomotopyCategory k A).map (replacementMap F.hom) ≫ (toHomotopyCategory k A).map _ =
      (toHomotopyCategory k A).map _ ≫ (toHomotopyCategory k A).map F
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (toHomotopyCategory_map_eq_iff _ _).2 (replacementMap_comp F.hom)

end Replacement

/-! ### The homotopy category and the localization -/

section Comparison

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {D : Type w} [Category.{v} D] (L : ConnectiveAlgebroid k A ⥤ D)
  [L.IsLocalization (weakEquivalences k A)]

/-- The functor from the homotopy category to a localization `L` of the category of connective
`L∞`-algebroids at the weak equivalences. It sends `X` to `L X` and the homotopy class of `F` to
`L F`. -/
noncomputable def fromHomotopyCategory : AlgebroidHomotopyCategory k A ⥤ D :=
  CategoryTheory.Quotient.lift _ ((isProjective k A).ι ⋙ L) fun _ _ _ _ h ↦
    (areEqualizedByLocalization_of_homotopic h).map_eq L

/-- The image of the homotopy class of `F` is `L F`. -/
theorem fromHomotopyCategory_map {X Y : ProjectiveAlgebroid k A} (F : X ⟶ Y) :
    (fromHomotopyCategory L).map ((toHomotopyCategory k A).map F) = L.map F.hom := rfl

/-- The composition of the replacement functor with the functor from the homotopy category to the
localization is isomorphic to the localization functor. The isomorphism is given by the weak
equivalences from the projective replacements. -/
noncomputable def replacementFunctorCompIso :
    replacementFunctor k A ⋙ fromHomotopyCategory L ≅ L :=
  NatIso.ofComponents
    (fun Y ↦ Localization.isoOfHom L (weakEquivalences k A) (projectiveReplacementHom Y)
      (weakEquivalences_projectiveReplacementHom Y)) fun {Y Z} F ↦ by
    change L.map (replacementMap F).hom ≫ L.map (projectiveReplacementHom Z) =
      L.map (projectiveReplacementHom Y) ≫ L.map F
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (areEqualizedByLocalization_of_homotopic (replacementMap_comp F)).map_eq L

/-- **The homotopy category is equivalent to the localization.** Let `L` be a localization functor
of the category of connective `L∞`-algebroids over `A` at the weak equivalences. Then the functor
from the homotopy category of the connective `L∞`-algebroids with projective modules to the target
of `L` is an equivalence of categories. -/
instance isEquivalence_fromHomotopyCategory : (fromHomotopyCategory L).IsEquivalence := by
  let R : D ⥤ AlgebroidHomotopyCategory k A :=
    Localization.lift (replacementFunctor k A) isInvertedBy_replacementFunctor L
  let e : L ⋙ R ≅ replacementFunctor k A := Localization.fac _ isInvertedBy_replacementFunctor L
  let η' : toHomotopyCategory k A ⋙ fromHomotopyCategory L ⋙ R ≅ toHomotopyCategory k A ⋙ 𝟭 _ :=
    (Functor.isoWhiskerLeft (isProjective k A).ι e ≪≫ inclusionCompReplacementFunctorIso k A) ≪≫
      (Functor.rightUnitor _).symm
  have η : 𝟭 _ ≅ fromHomotopyCategory L ⋙ R := (CategoryTheory.Quotient.natIsoLift _ η').symm
  have ε : R ⋙ fromHomotopyCategory L ≅ 𝟭 D :=
    Localization.liftNatIso L (weakEquivalences k A) (replacementFunctor k A ⋙
      fromHomotopyCategory L) L _ _ (replacementFunctorCompIso L)
  exact .mk' R η ε

variable (k A) in
/-- **The replacement functor is a localization.** The functor which sends a connective
`L∞`-algebroid over `A` to a projective replacement in the homotopy category is a localization of
the category of connective `L∞`-algebroids at the weak equivalences. -/
instance isLocalization_replacementFunctor :
    (replacementFunctor k A).IsLocalization (weakEquivalences k A) :=
  let L := (weakEquivalences k A).Q
  let Φ := (fromHomotopyCategory L).asEquivalence
  Functor.IsLocalization.of_equivalence_target L (weakEquivalences k A) _ Φ.symm
    ((Functor.isoWhiskerRight (replacementFunctorCompIso L) Φ.inverse).symm ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ Φ.unitIso.symm ≪≫
        Functor.rightUnitor _)

/-- **Projective modules are enough.** Let `L` be a localization functor of the category of
connective `L∞`-algebroids over `A` at the weak equivalences. Then the restriction of `L` to the
`L∞`-algebroids with projective modules is a localization functor at the weak equivalences between
them. -/
instance isLocalization_inclusion_comp :
    ((isProjective k A).ι ⋙ L).IsLocalization (projectiveWeakEquivalences k A) :=
  Functor.IsLocalization.of_iso (L₁ := toHomotopyCategory k A ⋙ fromHomotopyCategory L) _
    (Iso.refl _)

variable (k A) in
/-- The inclusion of the connective `L∞`-algebroids with projective modules into all connective
`L∞`-algebroids, with the weak equivalences on both sides. -/
noncomputable def projectiveLocalizerMorphism :
    LocalizerMorphism (projectiveWeakEquivalences k A) (weakEquivalences k A) where
  functor := (isProjective k A).ι
  map := le_rfl

variable (k A) in
/-- **The inclusion induces an equivalence of the localizations.** The functor between the
localizations at the weak equivalences which is induced by the inclusion of the connective
`L∞`-algebroids with projective modules into all connective `L∞`-algebroids is an equivalence of
categories. -/
instance isLocalizedEquivalence_projectiveLocalizerMorphism :
    (projectiveLocalizerMorphism k A).IsLocalizedEquivalence :=
  have : ((projectiveLocalizerMorphism k A).functor ⋙ (weakEquivalences k A).Q).IsLocalization
      (projectiveWeakEquivalences k A) := isLocalization_inclusion_comp _
  LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization _
    (weakEquivalences k A).Q

end Comparison

/-! ### Morphisms and isomorphisms in the localization -/

section Morphisms

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {D : Type w} [Category.{v} D] (L : ConnectiveAlgebroid k A ⥤ D)
  [L.IsLocalization (weakEquivalences k A)]

/-- **The weak equivalences are saturated.** Let `L` be a localization functor of the category of
connective `L∞`-algebroids over `A` at the weak equivalences. An `L∞`-morphism `F` between
connective `L∞`-algebroids is a weak equivalence if and only if `L F` is an isomorphism. The modules
are arbitrary. -/
theorem isIso_localization_map_iff {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) :
    IsIso (L.map F) ↔ weakEquivalences k A F := by
  refine ⟨fun h ↦ ?_, fun h ↦ Localization.inverts L (weakEquivalences k A) F h⟩
  rw [← isIso_replacementFunctor_map_iff]
  have h' : IsIso ((fromHomotopyCategory L).map ((replacementFunctor k A).map F)) :=
    (NatIso.isIso_map_iff (replacementFunctorCompIso L) F).2 h
  exact isIso_of_reflects_iso _ (fromHomotopyCategory L)

/-- **The morphisms of the localization are represented by `L∞`-morphisms.** Let `X` and `Y` be
connective `L∞`-algebroids over `A`, where the module of `X` is projective. Then every morphism from
`L X` to `L Y` is the image of an `L∞`-morphism from `X` to `Y`. -/
theorem localization_map_surjective {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] :
    Function.Surjective (L.map : (X ⟶ Y) → (L.obj X ⟶ L.obj Y)) := by
  intro f
  let X' : ProjectiveAlgebroid k A := ⟨X, ‹_›⟩
  let r := projectiveReplacementHom Y
  let e : L.obj (projectiveReplacement Y).obj ≅ L.obj Y :=
    Localization.isoOfHom L _ r (weakEquivalences_projectiveReplacementHom Y)
  obtain ⟨g, hg⟩ := (fromHomotopyCategory L).map_surjective
    (X := (toHomotopyCategory k A).obj X')
    (Y := (toHomotopyCategory k A).obj (projectiveReplacement Y)) (f ≫ e.inv)
  obtain ⟨G, rfl⟩ := (toHomotopyCategory k A).map_surjective g
  have hG : L.map G.hom = f ≫ e.inv := hg
  refine ⟨G.hom ≫ r, ?_⟩
  rw [Functor.map_comp, hG, Category.assoc]
  exact (congrArg (f ≫ ·) e.inv_hom_id).trans (Category.comp_id f)

/-- **Two `L∞`-morphisms are equal in the localization if and only if they are homotopic.** Here `X`
and `Y` are connective `L∞`-algebroids over `A`, and the module of `X` is projective. -/
theorem localization_map_eq_iff {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] (F G : X ⟶ Y) :
    L.map F = L.map G ↔ Homotopic F.hom G.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ (areEqualizedByLocalization_of_homotopic h).map_eq L⟩
  let X' : ProjectiveAlgebroid k A := ⟨X, ‹_›⟩
  let r := projectiveReplacementHom Y
  have hr := weakEquivalences_projectiveReplacementHom Y
  have : IsIso (L.map r) := Localization.inverts L _ _ hr
  obtain ⟨F', hF⟩ := exists_homotopic_comp_of_weakEquivalences X' hr F
  obtain ⟨G', hG⟩ := exists_homotopic_comp_of_weakEquivalences X' hr G
  have h' : L.map F' = L.map G' := by
    refine (cancel_mono (L.map r)).1 ?_
    rw [← Functor.map_comp, ← Functor.map_comp,
      (areEqualizedByLocalization_of_homotopic hF).map_eq L,
      (areEqualizedByLocalization_of_homotopic hG).map_eq L, h]
  let F'' : X' ⟶ projectiveReplacement Y := ObjectProperty.homMk F'
  let G'' : X' ⟶ projectiveReplacement Y := ObjectProperty.homMk G'
  have h'' : Homotopic F'.hom G'.hom := (toHomotopyCategory_map_eq_iff F'' G'').1
    ((fromHomotopyCategory L).map_injective h')
  exact hF.symm.trans ((h''.comp_right r.hom).trans hG)

/-- Let `X` and `Y` be connective `L∞`-algebroids over `A`, where the module of `X` is projective.
Two `L∞`-morphisms from `X` to `Y` are equal in the localization if and only if they are joined by
one edge of the mapping space. -/
theorem localization_map_eq_iff_nonempty_edge {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] (F G : X ⟶ Y) :
    L.map F = L.map G ↔ Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) :=
  (localization_map_eq_iff L F G).trans
    (homotopic_iff_nonempty_edge (X := X.obj) (Y := Y.obj)
      (IsConnective.gr_eq_bot X.property) (IsConnective.strictAnchor Y.property))

/-- **The morphisms of the localization are the components of the mapping spaces.** Let `X` and `Y`
be connective `L∞`-algebroids over `A`, where the module of `X` is projective, and let `L` be a
localization functor of the category of connective `L∞`-algebroids at the weak equivalences. The
bijection from the set of components of the mapping space from `X` to `Y` to the set of morphisms
from `L X` to `L Y` sends the component of an `L∞`-morphism `F` to `L F`
(`HolFol.localizationHomEquiv_mk`). -/
noncomputable def localizationHomEquiv (X Y : ConnectiveAlgebroid k A)
    [Module.Projective A X.obj.carrier] : SSet.π₀ (sHom X Y) ≃ (L.obj X ⟶ L.obj Y) :=
  Equiv.ofBijective
    (SSet.π₀.lift (fun v ↦ L.map ((homEquiv' X Y).symm v)) fun v w e ↦ by
      refine (localization_map_eq_iff_nonempty_edge L _ _).2 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨e⟩)
    ⟨fun x y h ↦ by
      induction x with | mk v => ?_
      induction y with | mk w => ?_
      obtain ⟨e⟩ := (localization_map_eq_iff_nonempty_edge L _ _).1 h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
      exact SSet.π₀.sound e, fun f ↦ by
      obtain ⟨F, rfl⟩ := localization_map_surjective L f
      refine ⟨SSet.π₀.mk (homEquiv' X Y F), ?_⟩
      change L.map ((homEquiv' X Y).symm (homEquiv' X Y F)) = _
      rw [Equiv.symm_apply_apply]⟩

/-- The bijection sends the component of an `L∞`-morphism `F` to `L F`. -/
theorem localizationHomEquiv_mk {X Y : ConnectiveAlgebroid k A} [Module.Projective A X.obj.carrier]
    (F : X ⟶ Y) : localizationHomEquiv L X Y (SSet.π₀.mk (homEquiv' X Y F)) = L.map F := by
  change L.map ((homEquiv' X Y).symm (homEquiv' X Y F)) = _
  rw [Equiv.symm_apply_apply]

/-- **Equivalent objects of the localization are homotopy equivalent.** Let `A` be a commutative
algebra over a field of characteristic zero, and let `X` and `Y` be connective `L∞`-algebroids over
`A` whose modules are projective over `A`. Let `L` be a localization functor of the category of
connective `L∞`-algebroids over `A` at the weak equivalences, and let `e : L X ≅ L Y` be an
isomorphism. Then there are `L∞`-morphisms `F : X → Y` and `G : Y → X` in both directions with
`L F = e` and `L G = e⁻¹`. They are weak equivalences, and there are edges of the mapping spaces
from `F ∘ G` to the identity of `Y` and from `G ∘ F` to the identity of `X`. The edges are the
`L∞`-morphisms over the polynomial forms on the interval.

This is the theorem on homotopy inverses in the paper on global `L∞`-algebroid resolutions, for the
localization of the category with `L∞`-morphisms. -/
theorem exists_homotopyEquiv_of_iso_localization {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] [Module.Projective A Y.obj.carrier]
    (e : L.obj X ≅ L.obj Y) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X), L.map F = e.hom ∧ L.map G = e.inv ∧
      weakEquivalences k A F ∧ weakEquivalences k A G ∧
      Nonempty (SSet.Edge (homEquiv' Y Y (G ≫ F)) (homEquiv' Y Y (𝟙 Y))) ∧
      Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X))) := by
  obtain ⟨F, hF⟩ := localization_map_surjective L e.hom
  obtain ⟨G, hG⟩ := localization_map_surjective L e.inv
  refine ⟨F, G, hF, hG, (isIso_localization_map_iff L F).1 (hF ▸ inferInstance),
    (isIso_localization_map_iff L G).1 (hG ▸ inferInstance),
    (localization_map_eq_iff_nonempty_edge L (G ≫ F) (𝟙 Y)).1 ?_,
    (localization_map_eq_iff_nonempty_edge L (F ≫ G) (𝟙 X)).1 ?_⟩
  · rw [Functor.map_comp, hF, hG, e.inv_hom_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hF, hG, e.hom_inv_id, CategoryTheory.Functor.map_id]

/-- **Zigzags of weak equivalences and isomorphisms in the localization.** Two connective
`L∞`-algebroids over `A` are weakly equivalent, that is, joined by a finite zigzag of weak
equivalences between connective `L∞`-algebroids, if and only if they are isomorphic in the
localization at the weak equivalences. The modules are arbitrary. -/
theorem weaklyEquivalent_iff_nonempty_iso (X Y : ConnectiveAlgebroid k A) :
    WeaklyEquivalent ⟨X.obj, X.property⟩ ⟨Y.obj, Y.property⟩ ↔
      Nonempty (L.obj X ≅ L.obj Y) := by
  constructor
  · have key {Z Z' : {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective}}
        (h : WeaklyEquivalent Z Z') : Nonempty (L.obj ⟨Z.1, Z.2⟩ ≅ L.obj ⟨Z'.1, Z'.2⟩) := by
      induction h with
      | rel Z Z' h =>
        obtain ⟨F, hF⟩ := h
        exact ⟨Localization.isoOfHom L (weakEquivalences k A) (ObjectProperty.homMk F) hF⟩
      | refl Z => exact ⟨Iso.refl _⟩
      | symm Z Z' _ h => exact h.map Iso.symm
      | trans Z Z' Z'' _ _ h h' => exact h.elim fun e ↦ h'.map fun e' ↦ e ≪≫ e'
    exact key
  · rintro ⟨e⟩
    let rX := projectiveReplacementHom X
    let rY := projectiveReplacementHom Y
    have hX := weakEquivalences_projectiveReplacementHom X
    have hY := weakEquivalences_projectiveReplacementHom Y
    obtain ⟨F, -, -, -, hF, -⟩ := exists_homotopyEquiv_of_iso_localization L
      (X := (projectiveReplacement X).obj) (Y := (projectiveReplacement Y).obj)
      (Localization.isoOfHom L _ rX hX ≪≫ e ≪≫ (Localization.isoOfHom L _ rY hY).symm)
    have zig {Z Z' : ConnectiveAlgebroid k A} (K : Z ⟶ Z') (hK : weakEquivalences k A K) :
        WeaklyEquivalent ⟨Z.obj, Z.property⟩ ⟨Z'.obj, Z'.property⟩ :=
      .rel _ _ ⟨K.hom, hK⟩
    exact .trans _ _ _ (.symm _ _ (zig rX hX)) (.trans _ _ _ (zig F hF) (zig rY hY))

end Morphisms

end HolFol
