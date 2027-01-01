module

public import HolFol.ProjectiveReplacement
public import HolFol.StrictMorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Localization.Quotient

/-!
# The homotopy category of connective `L∞`-algebroids

Let `A` be a commutative algebra over a field `k` of characteristic zero. We consider the category
of connective `L∞`-algebroids over `A` and `L∞`-morphisms (`HolFol.ConnectiveAlgebroid`) and its
full subcategory of the `L∞`-algebroids with projective modules (`HolFol.ProjectiveAlgebroid`). The
modules need not be finitely generated.

* The **weak equivalences** are the `L∞`-morphisms whose first Taylor coefficient is a
  quasi-isomorphism (`HolFol.weakEquivalences`). They contain all isomorphisms, they are closed
  under compositions, and if two of `F`, `G` and `G ∘ F` are weak equivalences, then so is the third
  one.
* The objects of the **homotopy category** (`HolFol.AlgebroidHomotopyCategory`) are the connective
  `L∞`-algebroids over `A` with projective modules. Its morphisms are the homotopy classes of
  `L∞`-morphisms. Two `L∞`-morphisms are homotopic if they are joined by a finite chain of edges of
  the mapping space. For projective modules the mapping spaces are Kan complexes, and so one edge is
  enough (`HolFol.toHomotopyCategory_map_eq_iff_nonempty_edge`). Hence the morphisms of the homotopy
  category are the components of the mapping spaces (`HolFol.toHomotopyCategoryHomEquiv`).

The main theorems are the following.

* `HolFol.isIso_toHomotopyCategory_map_iff`: an `L∞`-morphism between connective `L∞`-algebroids
  with projective modules is a weak equivalence if and only if its class in the homotopy category is
  an isomorphism.
* `HolFol.isLocalization_toHomotopyCategory`: the functor from the category of connective
  `L∞`-algebroids with projective modules to the homotopy category is a localization at the weak
  equivalences.
* `HolFol.areEqualizedByLocalization_of_homotopic`: homotopic `L∞`-morphisms between connective
  `L∞`-algebroids with arbitrary modules become equal in the localization at the weak equivalences.

The localization of the category of all connective `L∞`-algebroids is studied in
`HolFol.Localization`.

The paper on global `L∞`-algebroid resolutions considers the category of connective `L∞`-algebroids
and *strict* morphisms and its localization at the quasi-isomorphisms as an `∞`-category. It states
that the simplicial category of connective `L∞`-algebroids with projective modules, `L∞`-morphisms
and polynomial mapping spaces presents this localization. The theorems of this file differ from this
statement in three points. The category which is localized contains only the `L∞`-algebroids with
projective modules. Its morphisms are the `L∞`-morphisms. The localization is the ordinary one, in
which the weak equivalences become isomorphisms. This is the homotopy category of the localization
as an `∞`-category. The first difference is removed in `HolFol.Localization`. The second one is
removed in `HolFol.StrictLocalization`, where it is shown that the category with strict morphisms
has the same localization.

For the proof of the second theorem let `F` and `G` be two `L∞`-morphisms from `X` to `Y` which are
joined by an edge. Then there are an `L∞`-morphism `H` from `X` to the connective cover `T` of the
paths in `Y` and two weak equivalences `e₀, e₁ : T → Y` with `e₀ ∘ H = F` and `e₁ ∘ H = G`. The
constant paths are a common right inverse `c` of `e₀` and `e₁`. A functor which inverts the weak
equivalences maps `c` to an isomorphism, and so it maps `e₀` and `e₁` to the same morphism. Hence it
maps `F` and `G` to the same morphism. The module of `T` need not be projective. If the functor is
defined on the objects with projective modules only, then `T` is replaced by a projective
replacement, to which `H` and `c` can be lifted.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory SimplicialCategory LInfAlgebroidCat

/-! ### Weak equivalences -/

section WeakEquivalences

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The **weak equivalences** of connective `L∞`-algebroids over `A`. These are the `L∞`-morphisms
whose first Taylor coefficient is a quasi-isomorphism. -/
def weakEquivalences : MorphismProperty (ConnectiveAlgebroid k A) :=
  fun _ _ F ↦ IsWeakEquiv F.hom

variable {k A}

theorem weakEquivalences_iff {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) :
    weakEquivalences k A F ↔ IsWeakEquiv F.hom := Iff.rfl

/-- The identities are weak equivalences, and compositions of weak equivalences are weak
equivalences. -/
instance : (weakEquivalences k A).IsMultiplicative where
  id_mem X := isWeakEquiv_id X.obj
  comp_mem _ _ hF hG := hF.comp hG

/-- **The two-out-of-three property.** If two of the `L∞`-morphisms `F`, `G` and `G ∘ F` are weak
equivalences, then so is the third one. -/
instance : (weakEquivalences k A).HasTwoOutOfThreeProperty where
  of_postcomp _ _ hG hFG := IsWeakEquiv.of_comp hFG hG
  of_precomp _ _ hF hFG := IsWeakEquiv.of_comp_right hFG hF

/-- The isomorphisms of connective `L∞`-algebroids are weak equivalences. -/
theorem weakEquivalences_of_isIso {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) [IsIso F] :
    weakEquivalences k A F := by
  have h₁ : Homotopic ((inv F).hom ≫ F.hom) (𝟙 Y.obj) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, IsIso.inv_hom_id]
    exact .refl _
  have h₂ : Homotopic (F.hom ≫ (inv F).hom) (𝟙 X.obj) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, IsIso.hom_inv_id]
    exact .refl _
  exact isWeakEquiv_of_homotopic h₁ h₂

instance : (weakEquivalences k A).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ F (_ : IsIso F) ↦
    weakEquivalences_of_isIso F

variable (k A) in
/-- The weak equivalences between connective `L∞`-algebroids over `A` with projective modules. -/
abbrev projectiveWeakEquivalences : MorphismProperty (ProjectiveAlgebroid k A) :=
  (weakEquivalences k A).inverseImage (isProjective k A).ι

end WeakEquivalences

/-! ### Homotopic morphisms are equal in the localization -/

section Equalized

/-- If two morphisms have a common right inverse and one of them belongs to `W`, then they become
equal in the localization at `W`. -/
private theorem areEqualizedByLocalization_of_section {C : Type*} [Category* C]
    {W : MorphismProperty C} {T Y : C} {e₀ e₁ : T ⟶ Y} (h₀ : W e₀) {c : Y ⟶ T}
    (hc₀ : c ≫ e₀ = 𝟙 Y) (hc₁ : c ≫ e₁ = 𝟙 Y) : AreEqualizedByLocalization W e₀ e₁ := by
  have : IsIso (W.Q.map e₀) := Localization.inverts W.Q W _ h₀
  have e : W.Q.map c ≫ W.Q.map e₀ = 𝟙 _ := by
    rw [← Functor.map_comp, hc₀, CategoryTheory.Functor.map_id]
  have : IsIso (W.Q.map c) := IsIso.of_isIso_fac_right e
  refine (cancel_epi (W.Q.map c)).1 (e.trans ?_)
  rw [← Functor.map_comp, hc₁, CategoryTheory.Functor.map_id]

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- **Homotopic morphisms are equal in the localization.** Let `X` and `Y` be connective
`L∞`-algebroids over `A`. Their modules are arbitrary. If two `L∞`-morphisms from `X` to `Y` are
homotopic, then they become equal in the localization of the category of connective `L∞`-algebroids
at the weak equivalences. -/
theorem areEqualizedByLocalization_of_homotopic {X Y : ConnectiveAlgebroid k A} {F G : X ⟶ Y}
    (h : Homotopic F.hom G.hom) : AreEqualizedByLocalization (weakEquivalences k A) F G := by
  have key {F G : X.obj ⟶ Y.obj}
      (h : Nonempty (SSet.Edge (homEquiv' X.obj Y.obj F) (homEquiv' X.obj Y.obj G))) :
      AreEqualizedByLocalization (weakEquivalences k A) (X := X) (Y := Y)
        (ObjectProperty.homMk F) (ObjectProperty.homMk G) := by
    have hX : X.obj.IsConnective := X.property
    have hY : Y.obj.IsConnective := Y.property
    obtain ⟨H, rfl, rfl⟩ := (hX.nonempty_edge_iff hY).1 h
    obtain ⟨c, -, hc⟩ := hY.exists_isStrict_constPath
    let T : ConnectiveAlgebroid k A := ⟨hY.pathObject, isConnective_connectiveCover _⟩
    let e (i : Fin 2) : T ⟶ Y := ObjectProperty.homMk (hY.pathObjectEval i)
    have he : (weakEquivalences k A).Q.map (e 0) = (weakEquivalences k A).Q.map (e 1) :=
      areEqualizedByLocalization_of_section (hY.isWeakEquiv_pathObjectEval 0)
        (c := (ObjectProperty.homMk c : Y ⟶ T)) (ObjectProperty.hom_ext _ (hc 0))
        (ObjectProperty.hom_ext _ (hc 1))
    let H' : X ⟶ T := ObjectProperty.homMk H
    change (weakEquivalences k A).Q.map (H' ≫ e 0) = (weakEquivalences k A).Q.map (H' ≫ e 1)
    rw [Functor.map_comp, Functor.map_comp, he]
  obtain ⟨F⟩ := F
  obtain ⟨G⟩ := G
  change Homotopic F G at h
  induction h with
  | rel F G h => exact key h
  | refl F => rfl
  | symm F G _ h => exact h.symm
  | trans F G H _ _ h h' => exact h.trans h'

/-- **Homotopic morphisms are equal in the localization, for projective modules.** Let `X` and `Y`
be connective `L∞`-algebroids over `A` with projective modules. If two `L∞`-morphisms from `X` to
`Y` are homotopic, then they become equal in the localization of the category of connective
`L∞`-algebroids with projective modules at the weak equivalences. -/
theorem areEqualizedByLocalization_of_homotopic_projective {X Y : ProjectiveAlgebroid k A}
    {F G : X ⟶ Y} (h : Homotopic F.hom.hom G.hom.hom) :
    AreEqualizedByLocalization (projectiveWeakEquivalences k A) F G := by
  have hX : X.obj.obj.IsConnective := X.obj.property
  have hY : Y.obj.obj.IsConnective := Y.obj.property
  obtain ⟨H, h₀, h₁⟩ :=
    (hX.nonempty_edge_iff hY).1 ((homotopic_iff_nonempty_edge hX.gr_eq_bot hY.strictAnchor).1 h)
  obtain ⟨c, -, hc⟩ := hY.exists_isStrict_constPath
  obtain ⟨T, p, hp, hT, hT', hp', ⟨𝓝, h𝓝⟩, hpw⟩ :=
    exists_projectiveReplacement hY.pathObject (isConnective_connectiveCover _)
  obtain ⟨H', rfl⟩ := exists_comp_eq hX.gr_eq_bot hp hp' h𝓝 H
  obtain ⟨c', rfl⟩ := exists_comp_eq hY.gr_eq_bot hp hp' h𝓝 c
  have : Module.Projective A T.carrier := inferInstance
  let T' : ProjectiveAlgebroid k A := ⟨⟨T, hT⟩, this⟩
  let e (i : Fin 2) : T' ⟶ Y :=
    ObjectProperty.homMk (ObjectProperty.homMk (hp.toLInfHom ≫ hY.pathObjectEval i))
  let c'' : Y ⟶ T' := ObjectProperty.homMk (ObjectProperty.homMk c')
  let H'' : X ⟶ T' := ObjectProperty.homMk (ObjectProperty.homMk H')
  have hc'' (i : Fin 2) : c'' ≫ e i = 𝟙 Y :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ((Category.assoc _ _ _).symm.trans (hc i)))
  have he : (projectiveWeakEquivalences k A).Q.map (e 0) =
      (projectiveWeakEquivalences k A).Q.map (e 1) :=
    areEqualizedByLocalization_of_section
      (hpw.comp (hY.isWeakEquiv_pathObjectEval 0)) (hc'' 0) (hc'' 1)
  have hF : F = H'' ≫ e 0 :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (h₀.symm.trans (Category.assoc _ _ _)))
  have hG : G = H'' ≫ e 1 :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (h₁.symm.trans (Category.assoc _ _ _)))
  change (projectiveWeakEquivalences k A).Q.map F = (projectiveWeakEquivalences k A).Q.map G
  rw [hF, hG, Functor.map_comp, Functor.map_comp, he]

end Equalized

/-! ### The homotopy category -/

section HomotopyCategory

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The **homotopy relation** between `L∞`-morphisms of connective `L∞`-algebroids over `A` with
projective modules. Two `L∞`-morphisms are related if they are joined by a finite chain of edges of
the mapping space. -/
def homotopyRel : HomRel (ProjectiveAlgebroid k A) :=
  fun _ _ F G ↦ Homotopic F.hom.hom G.hom.hom

/-- Homotopy is an equivalence relation which is compatible with compositions. -/
instance : Congruence (homotopyRel k A) where
  equivalence := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩
  comp_left _ _ _ h := h.comp_left _
  comp_right _ h := h.comp_right _

/-- The **homotopy category** of connective `L∞`-algebroids over `A`. The objects are the connective
`L∞`-algebroids over `A` with projective modules, and the morphisms are the homotopy classes of
`L∞`-morphisms. -/
abbrev AlgebroidHomotopyCategory := CategoryTheory.Quotient (homotopyRel k A)

/-- The functor which sends an `L∞`-morphism between connective `L∞`-algebroids with projective
modules to its homotopy class. -/
noncomputable abbrev toHomotopyCategory :
    ProjectiveAlgebroid k A ⥤ AlgebroidHomotopyCategory k A :=
  CategoryTheory.Quotient.functor (homotopyRel k A)

variable {k A}

/-- Two `L∞`-morphisms have the same class in the homotopy category if and only if they are
homotopic. -/
theorem toHomotopyCategory_map_eq_iff {X Y : ProjectiveAlgebroid k A} (F G : X ⟶ Y) :
    (toHomotopyCategory k A).map F = (toHomotopyCategory k A).map G ↔
      Homotopic F.hom.hom G.hom.hom :=
  CategoryTheory.Quotient.functor_map_eq_iff _ F G

/-- **One edge is enough.** Two `L∞`-morphisms between connective `L∞`-algebroids with projective
modules have the same class in the homotopy category if and only if they are joined by one edge of
the mapping space. -/
theorem toHomotopyCategory_map_eq_iff_nonempty_edge {X Y : ProjectiveAlgebroid k A}
    (F G : X ⟶ Y) :
    (toHomotopyCategory k A).map F = (toHomotopyCategory k A).map G ↔
      Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) :=
  (toHomotopyCategory_map_eq_iff F G).trans
    (homotopic_iff_nonempty_edge (X := X.obj.obj) (Y := Y.obj.obj)
      (IsConnective.gr_eq_bot X.obj.property) (IsConnective.strictAnchor Y.obj.property))

/-- **The morphisms of the homotopy category are the components of the mapping spaces.** The
bijection sends the class of an `L∞`-morphism `F` from `X` to `Y` to the component of the vertex `F`
of the mapping space (`HolFol.toHomotopyCategoryHomEquiv_map`). -/
noncomputable def toHomotopyCategoryHomEquiv (X Y : ProjectiveAlgebroid k A) :
    ((toHomotopyCategory k A).obj X ⟶ (toHomotopyCategory k A).obj Y) ≃ SSet.π₀ (sHom X Y) :=
  Equiv.symm <| Equiv.ofBijective
    (SSet.π₀.lift (fun v ↦ (toHomotopyCategory k A).map ((homEquiv' X Y).symm v)) fun v w e ↦ by
      refine (toHomotopyCategory_map_eq_iff_nonempty_edge _ _).2 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨e⟩)
    ⟨fun x y h ↦ by
      induction x with | mk v => ?_
      induction y with | mk w => ?_
      obtain ⟨e⟩ := (toHomotopyCategory_map_eq_iff_nonempty_edge _ _).1 h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
      exact SSet.π₀.sound e, fun f ↦ by
      obtain ⟨F, rfl⟩ := (toHomotopyCategory k A).map_surjective f
      refine ⟨SSet.π₀.mk (homEquiv' X Y F), ?_⟩
      change (toHomotopyCategory k A).map ((homEquiv' X Y).symm (homEquiv' X Y F)) = _
      rw [Equiv.symm_apply_apply]⟩

/-- The bijection sends the homotopy class of an `L∞`-morphism to its component in the mapping
space. -/
theorem toHomotopyCategoryHomEquiv_map {X Y : ProjectiveAlgebroid k A} (F : X ⟶ Y) :
    toHomotopyCategoryHomEquiv X Y ((toHomotopyCategory k A).map F) =
      SSet.π₀.mk (homEquiv' X Y F) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  change _ = (toHomotopyCategory k A).map ((homEquiv' X Y).symm (homEquiv' X Y F))
  rw [Equiv.symm_apply_apply]

/-- **The weak equivalences are the isomorphisms of the homotopy category.** An `L∞`-morphism
between connective `L∞`-algebroids with projective modules is a weak equivalence if and only if its
homotopy class is an isomorphism. -/
theorem isIso_toHomotopyCategory_map_iff {X Y : ProjectiveAlgebroid k A} (F : X ⟶ Y) :
    IsIso ((toHomotopyCategory k A).map F) ↔ projectiveWeakEquivalences k A F := by
  have hX : X.obj.obj.IsConnective := X.obj.property
  have hY : Y.obj.obj.IsConnective := Y.obj.property
  refine Iff.trans ?_ (isWeakEquiv_iff_exists_homotopyInverse hX.gr_eq_bot hY.gr_eq_bot).symm
  constructor
  · intro h
    obtain ⟨G, hG⟩ := (toHomotopyCategory k A).map_surjective (inv ((toHomotopyCategory k A).map F))
    refine ⟨G.hom.hom, (toHomotopyCategory_map_eq_iff (G ≫ F) (𝟙 Y)).1 ?_,
      (toHomotopyCategory_map_eq_iff (F ≫ G) (𝟙 X)).1 ?_⟩
    · rw [Functor.map_comp, hG, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    · rw [Functor.map_comp, hG, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rintro ⟨G, h₁, h₂⟩
    let G' : Y ⟶ X := ObjectProperty.homMk (ObjectProperty.homMk G)
    refine ⟨(toHomotopyCategory k A).map G', ?_, ?_⟩
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact (toHomotopyCategory_map_eq_iff (F ≫ G') (𝟙 X)).2 h₂
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact (toHomotopyCategory_map_eq_iff (G' ≫ F) (𝟙 Y)).2 h₁

/-- Two connective `L∞`-algebroids with projective modules are isomorphic in the homotopy category
if and only if there are weak equivalences `F` and `G` in both directions and edges of the mapping
spaces from `F ∘ G` and from `G ∘ F` to the identities. -/
theorem nonempty_iso_toHomotopyCategory_iff (X Y : ProjectiveAlgebroid k A) :
    Nonempty ((toHomotopyCategory k A).obj X ≅ (toHomotopyCategory k A).obj Y) ↔
      ∃ (F : X ⟶ Y) (G : Y ⟶ X),
        projectiveWeakEquivalences k A F ∧ projectiveWeakEquivalences k A G ∧
        Nonempty (SSet.Edge (homEquiv' Y Y (G ≫ F)) (homEquiv' Y Y (𝟙 Y))) ∧
        Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X))) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨F, hF⟩ := (toHomotopyCategory k A).map_surjective e.hom
    obtain ⟨G, hG⟩ := (toHomotopyCategory k A).map_surjective e.inv
    refine ⟨F, G, (isIso_toHomotopyCategory_map_iff F).1 (hF ▸ inferInstance),
      (isIso_toHomotopyCategory_map_iff G).1 (hG ▸ inferInstance),
      (toHomotopyCategory_map_eq_iff_nonempty_edge (G ≫ F) (𝟙 Y)).1 ?_,
      (toHomotopyCategory_map_eq_iff_nonempty_edge (F ≫ G) (𝟙 X)).1 ?_⟩
    · rw [Functor.map_comp, hF, hG, e.inv_hom_id, CategoryTheory.Functor.map_id]
    · rw [Functor.map_comp, hF, hG, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · rintro ⟨F, -, hF, -, -, -⟩
    have := (isIso_toHomotopyCategory_map_iff F).2 hF
    exact ⟨asIso ((toHomotopyCategory k A).map F)⟩

variable (k A) in
/-- **The homotopy category is the localization at the weak equivalences.** The functor which sends
an `L∞`-morphism between connective `L∞`-algebroids over `A` with projective modules to its homotopy
class is a localization at the weak equivalences. -/
instance isLocalization_toHomotopyCategory :
    (toHomotopyCategory k A).IsLocalization (projectiveWeakEquivalences k A) := by
  have h : (homotopyRel k A).FactorsThroughLocalization (projectiveWeakEquivalences k A) :=
    fun _ _ _ _ h ↦ areEqualizedByLocalization_of_homotopic_projective h
  have hW : projectiveWeakEquivalences k A =
      (MorphismProperty.isomorphisms _).inverseImage (toHomotopyCategory k A) := by
    ext X Y F
    exact (isIso_toHomotopyCategory_map_iff F).symm
  exact Functor.IsLocalization.mk' _ _
    (h.strictUniversalPropertyFixedTarget hW (𝟭 _)
      (Localization.strictUniversalPropertyFixedTargetId _ _ le_rfl))
    (h.strictUniversalPropertyFixedTarget hW (𝟭 _)
      (Localization.strictUniversalPropertyFixedTargetId _ _ le_rfl))

end HomotopyCategory

end HolFol
