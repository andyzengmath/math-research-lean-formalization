module

public import HolFol.CochainCylinder
public import HolFol.Localization
public import HolFol.StrictMorphisms
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# The localization of the category with strict morphisms

Let `A` be a commutative algebra over a field `k` of characteristic zero. The connective
`L∞`-algebroids over `A` are the objects of two categories. In the category
`HolFol.ConnectiveAlgebroid` the morphisms are the `L∞`-morphisms. In the category
`HolFol.StrictAlgebroid` the morphisms are the strict morphisms. These are the `A`-linear maps of
degree zero which commute with all brackets and with the anchors (`HolFol.strictHomEquiv`). In both
categories the weak equivalences are the quasi-isomorphisms. This file shows that the two categories
have the same localization at the weak equivalences.

**The comparison.**

* `HolFol.isLocalization_strictInclusion_comp`: let `L` be a localization functor of the category
  with `L∞`-morphisms at the weak equivalences. Then the restriction of `L` to the strict morphisms
  is a localization functor of the category with strict morphisms at the quasi-isomorphisms. In
  other words, the inclusion of the category with strict morphisms into the category with
  `L∞`-morphisms induces an equivalence of the localizations
  (`HolFol.isLocalizedEquivalence_strictLocalizerMorphism`).
* `HolFol.isLocalization_extendLocalization`: conversely, let `L` be a localization functor of the
  category with strict morphisms at the quasi-isomorphisms. Then `L` has an extension to the
  `L∞`-morphisms which inverts the weak equivalences (`HolFol.extendLocalization`), this extension
  is unique (`HolFol.eq_of_strictInclusion_comp_eq`), and it is a localization functor of the
  category with `L∞`-morphisms at the weak equivalences.

**Consequences.** Let `L` be a localization functor of the category with *strict* morphisms at the
quasi-isomorphisms.

* `HolFol.homotopyCategoryEquivalence`: the target of `L` is equivalent to the homotopy category.
  The objects of the homotopy category are the connective `L∞`-algebroids with projective modules,
  and its morphisms are the components of the polynomial mapping spaces.
* `HolFol.geometricHomotopyCategoryEquivalence`: this equivalence restricts to an equivalence of the
  full subcategories of the geometric objects. These are the connective `L∞`-algebroids whose parts
  of fixed degree are finitely generated projective modules.
* `HolFol.strictLocalizationHomEquiv`: if the module of `X` is projective, then the morphisms from
  `L X` to `L Y` are the components of the mapping space from `X` to `Y`. The component of an
  `L∞`-morphism `F` corresponds to `L v ∘ (L u)⁻¹` for all strict morphisms `u : T → X` and
  `v : T → Y` such that `u` is a quasi-isomorphism and `F ∘ u` is homotopic to `v`.
* `HolFol.isIso_strictLocalization_map_iff`: a strict morphism `f` is a quasi-isomorphism if and
  only if `L f` is an isomorphism.
* `HolFol.nonempty_iso_strictLocalization_iff`: two connective `L∞`-algebroids become isomorphic
  under `L` if and only if they are joined by a finite zigzag of strict quasi-isomorphisms.
* `HolFol.exists_homotopyEquiv_of_iso_strictLocalization`: let `X` and `Y` be connective
  `L∞`-algebroids with projective modules. For every isomorphism from `L X` to `L Y` there are
  `L∞`-morphisms `F : X → Y` and `G : Y → X` which represent the isomorphism and its inverse. They
  are weak equivalences, and there are edges of the mapping spaces from `F ∘ G` and from `G ∘ F` to
  the identities. In terms of the Chevalley–Eilenberg algebras, the pull-backs along `F ∘ G` and
  `G ∘ F` are joined to the identities by pointed polynomial cylinders
  (`HolFol.exists_pointedHomotopyEquiv_of_iso_strictLocalization`).

**Comparison with the paper.** The paper on global `L∞`-algebroid resolutions considers the category
of connective `L∞`-algebroids and strict morphisms and its localization at the quasi-isomorphisms as
an `∞`-category. Its proposition on the connective polynomial presentation states that the
simplicial category of connective `L∞`-algebroids with projective modules and polynomial mapping
spaces presents this `∞`-category, and that the full subcategory of the geometric objects presents
the full subcategory of the geometric objects of the localization. Here the localization is the
ordinary one, which is the homotopy category of the localization as an `∞`-category. So the second
group of theorems determines the components of the mapping spaces of this `∞`-category and their
composition. The higher homotopy groups of its mapping spaces are not considered here. Two objects
are equivalent in the `∞`-category if and only if they are isomorphic in its homotopy category.
Hence
`HolFol.exists_homotopyEquiv_of_iso_strictLocalization` is the theorem on homotopy inverses in the
paper. In this theorem of the paper the modules are finitely generated in every degree, which is not
needed here. The forward map can be any given weak equivalence
(`HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse_edge` and
`HolFol.exists_pointedHomotopyInverse`).

**The extension of a functor to the `L∞`-morphisms.** Let `H` be a functor on the category with
strict morphisms which maps the quasi-isomorphisms to isomorphisms. The comparison follows from the
fact that `H` has a unique extension to the `L∞`-morphisms which inverts the weak equivalences
(`HolFol.strictExtension`). The extension is constructed in two steps.

* *Homotopic strict morphisms have the same image under `H`* (`HolFol.map_eq_map_of_homotopic`). The
  start and the end of paths are strict quasi-isomorphisms `e₀, e₁` from the path object `T` of `Y`
  to `Y`, and the constant paths are a common strict right inverse. So `H e₀ = H e₁`. Now let
  `f, g : X → Y` be strict morphisms, and let `K : X → T` be a homotopy from `f` to `g`. This is an
  `L∞`-morphism which need not be strict. Let `P` be the mapping path object of `K` with the trivial
  fibration `π : P → X` and the strict morphism `p : P → T`. Since `e₀ ∘ K = f` is strict, there is
  a strict homotopy from `f ∘ π` to `e₀ ∘ p` (`HolFol.LInfAlgebroidCat.exists_strict_mappingPath`),
  and hence `H f ∘ H π = H e₀ ∘ H p`. In the same way `H g ∘ H π = H e₁ ∘ H p`. Since `H π` is an
  isomorphism, `H f = H g`.
* *The values of the extension.* For every `L∞`-morphism `F : X → Y` there are strict morphisms
  `u : T → X` and `v : T → Y` such that `u` is a trivial fibration and `F ∘ u` is homotopic to `v`
  (`HolFol.exists_isStrictSpan`). The image of `F` is `H v ∘ (H u)⁻¹`. By the first step and by the
  pullbacks of trivial fibrations this does not depend on the choice of `u` and `v`, and it is
  compatible with compositions.
-/

@[expose] public section

universe v w u

namespace HolFol

open CategoryTheory SimplicialCategory LInfAlgebroidCat

/-! ### The category with strict morphisms -/

section StrictCategory

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The class of the **strict morphisms** in the category of connective `L∞`-algebroids over `A` and
`L∞`-morphisms. -/
def strictMorphisms : MorphismProperty (ConnectiveAlgebroid k A) :=
  fun _ _ F ↦ IsStrict F.hom

instance : (strictMorphisms k A).IsMultiplicative where
  id_mem X := isStrict_id X.obj
  comp_mem _ _ hF hG := hF.comp hG

/-- **The category of connective `L∞`-algebroids over `A` and strict morphisms.** A strict morphism
is an `L∞`-morphism whose Taylor coefficients of arity at least two are zero. By
`HolFol.strictHomEquiv` it is the same as an `A`-linear map of degree zero which commutes with all
brackets and with the anchors. The modules are arbitrary. -/
abbrev StrictAlgebroid := WideSubcategory (strictMorphisms k A)

/-- The inclusion of the category with strict morphisms into the category with `L∞`-morphisms. It is
the identity on objects. -/
noncomputable abbrev strictInclusion : StrictAlgebroid k A ⥤ ConnectiveAlgebroid k A :=
  wideSubcategoryInclusion (strictMorphisms k A)

/-- The **quasi-isomorphisms** in the category of connective `L∞`-algebroids and strict
morphisms. -/
abbrev strictWeakEquivalences : MorphismProperty (StrictAlgebroid k A) :=
  (weakEquivalences k A).inverseImage (strictInclusion k A)

variable {k A}

/-- The morphisms of the category `HolFol.StrictAlgebroid` are the strict morphisms of
`L∞`-algebroids. A morphism corresponds to its first Taylor coefficient. -/
noncomputable def strictHomEquiv (X Y : StrictAlgebroid k A) :
    (X ⟶ Y) ≃ {p : X.obj.obj.carrier →ₗ[A] Y.obj.obj.carrier //
      IsStrictHom X.obj.obj.str.toPreLInfAlgebroid Y.obj.obj.str.toPreLInfAlgebroid p} where
  toFun f := ⟨f.hom.hom.linearPart, f.property.isStrictHom⟩
  invFun p := ⟨ObjectProperty.homMk p.2.toLInfHom, isStrict_toLInfHom p.2⟩
  left_inv f := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ f.property.toLInfHom_eq)
  right_inv p := Subtype.ext (LinearMap.ext fun x ↦
    congrArg p.1 (GSym.letter_ι (𝒲 := X.obj.obj.dg.gr) x))

/-- A strict morphism is a quasi-isomorphism in the category with strict morphisms if and only if
its linear map is a quasi-isomorphism of the underlying complexes. -/
theorem strictWeakEquivalences_iff {X Y : StrictAlgebroid k A} (f : X ⟶ Y) :
    strictWeakEquivalences k A f ↔
      IsQuasiIso X.obj.obj.dg Y.obj.obj.dg ((strictHomEquiv X Y f).1.restrictScalars k) := Iff.rfl

end StrictCategory

/-! ### Functors which invert the strict quasi-isomorphisms -/

section Homotopic

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {E : Type w} [Category.{v} E] {H : StrictAlgebroid k A ⥤ E}
  (hH : (strictWeakEquivalences k A).IsInvertedBy H)

include hH in
/-- Let `H` be a functor on the category with strict morphisms which maps the quasi-isomorphisms to
isomorphisms. Two strict morphisms which are joined by an edge of the mapping space have the same
image under `H`. The edge is an `L∞`-morphism to the path object, which need not be strict. -/
private theorem map_eq_map_of_nonempty_edge {X Y : StrictAlgebroid k A} {f g : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X.obj.obj Y.obj.obj f.hom.hom)
      (homEquiv' X.obj.obj Y.obj.obj g.hom.hom))) : H.map f = H.map g := by
  have hX : X.obj.obj.IsConnective := X.obj.property
  have hY : Y.obj.obj.IsConnective := Y.obj.property
  -- the path object `T` of `Y` in the category with strict morphisms
  let T : StrictAlgebroid k A := ⟨⟨hY.pathObject, isConnective_connectiveCover _⟩⟩
  let e (i : Fin 2) : T ⟶ Y :=
    ⟨ObjectProperty.homMk (hY.pathObjectEval i), hY.isStrict_pathObjectEval i⟩
  have he : H.map (e 0) = H.map (e 1) := by
    obtain ⟨c, hc, hc'⟩ := hY.exists_isStrict_constPath
    let c' : Y ⟶ T := ⟨ObjectProperty.homMk c, hc⟩
    have hc'' (i : Fin 2) : c' ≫ e i = 𝟙 Y :=
      WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ (hc' i))
    have : IsIso (H.map (e 0)) := hH _ (hY.isWeakEquiv_pathObjectEval 0)
    have e₀ : H.map c' ≫ H.map (e 0) = 𝟙 _ := by
      rw [← Functor.map_comp, hc'', CategoryTheory.Functor.map_id]
    have : IsIso (H.map c') := IsIso.of_isIso_fac_right e₀
    refine (cancel_epi (H.map c')).1 (e₀.trans ?_)
    rw [← Functor.map_comp, hc'', CategoryTheory.Functor.map_id]
  -- the strict mapping path object of the homotopy `K`
  obtain ⟨K, hK₀, hK₁⟩ := (hX.nonempty_edge_iff hY).1 h
  obtain ⟨P, π, p, hP, hπ, hp, -, hw⟩ :=
    exists_strict_mappingPath hX (isConnective_connectiveCover _) K
  let P' : StrictAlgebroid k A := ⟨⟨P, hP⟩⟩
  let π' : P' ⟶ X := ⟨ObjectProperty.homMk π, hπ.isStrict⟩
  let p' : P' ⟶ T := ⟨ObjectProperty.homMk p, hp⟩
  have : IsIso (H.map π') := hH _ hπ.isWeakEquiv
  have key (i : Fin 2) (f' : X ⟶ Y) (hf' : K ≫ hY.pathObjectEval i = f'.hom.hom) :
      H.map π' ≫ H.map f' = H.map p' ≫ H.map (e i) := by
    obtain ⟨w, hws, hw₀, hw₁⟩ := hw hY (hY.pathObjectEval i) (hY.isStrict_pathObjectEval i)
      (hf' ▸ f'.property)
    let w' : P' ⟶ T := ⟨ObjectProperty.homMk w, hws⟩
    have e₀ : w' ≫ e 0 = π' ≫ f' := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _
      (hw₀.trans (congrArg (π ≫ ·) hf')))
    have e₁ : w' ≫ e 1 = p' ≫ e i := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ hw₁)
    rw [← Functor.map_comp, ← Functor.map_comp, ← e₀, ← e₁, Functor.map_comp, Functor.map_comp, he]
  exact (cancel_epi (H.map π')).1 ((key 0 f hK₀).trans ((by rw [he] : _ = _).trans
    (key 1 g hK₁).symm))

include hH in
/-- **Homotopic strict morphisms have the same image.** Let `H` be a functor on the category of
connective `L∞`-algebroids over `A` and strict morphisms which maps the quasi-isomorphisms to
isomorphisms. Let `f` and `g` be strict morphisms which are homotopic as `L∞`-morphisms, that is,
they are joined by a finite chain of edges of the mapping space. The vertices of the chain need not
be strict. Then `H f = H g`. -/
theorem map_eq_map_of_homotopic {X Y : StrictAlgebroid k A} {f g : X ⟶ Y}
    (h : Homotopic f.hom.hom g.hom.hom) : H.map f = H.map g := by
  have hX : X.obj.obj.IsConnective := X.obj.property
  have hY : Y.obj.obj.IsConnective := Y.obj.property
  -- after the composition with a projective replacement of `X` one edge is enough
  obtain ⟨R, r, hr, hR, hR', -, -, hrw⟩ := exists_projectiveReplacement X.obj.obj hX
  have : Module.Projective A R.carrier := inferInstance
  let R' : StrictAlgebroid k A := ⟨⟨R, hR⟩⟩
  let r' : R' ⟶ X := ⟨ObjectProperty.homMk hr.toLInfHom, isStrict_toLInfHom hr⟩
  have : IsIso (H.map r') := hH _ hrw
  have e : H.map (r' ≫ f) = H.map (r' ≫ g) := map_eq_map_of_nonempty_edge hH
    ((homotopic_iff_nonempty_edge hR.gr_eq_bot hY.strictAnchor).1
      (h.comp_left (hr.toLInfHom : R ⟶ _)))
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (cancel_epi (H.map r')).1 e

end Homotopic

/-! ### Strict spans -/

section Spans

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- Let `F : X → Y` be an `L∞`-morphism of connective `L∞`-algebroids. A **strict span** of `F`
consists of strict morphisms `u : T → X` and `v : T → Y` such that `u` is a quasi-isomorphism and
`F ∘ u` is homotopic to `v`. -/
structure IsStrictSpan {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) {T : StrictAlgebroid k A}
    (u : T ⟶ ⟨X⟩) (v : T ⟶ ⟨Y⟩) : Prop where
  /-- The strict morphism `u` is a quasi-isomorphism. -/
  weakEquivalence : strictWeakEquivalences k A u
  /-- The composition `F ∘ u` is homotopic to `v`. -/
  homotopic : Homotopic (u.hom ≫ F).hom v.hom.hom

/-- Every `L∞`-morphism `F : X → Y` of connective `L∞`-algebroids has a strict span `X ← T → Y` in
which the morphism `T → X` is a trivial fibration. In the proof `T` is the connective cover of the
mapping path object of `F`. -/
theorem exists_isStrictSpan {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) :
    ∃ (T : StrictAlgebroid k A) (u : T ⟶ ⟨X⟩) (v : T ⟶ ⟨Y⟩),
      IsTrivialFibration u.hom.hom ∧ IsStrictSpan F u v := by
  obtain ⟨P, π, p, hP, hπ, hp, hF, -⟩ := exists_strict_mappingPath X.property Y.property F.hom
  exact ⟨⟨⟨P, hP⟩⟩, ⟨ObjectProperty.homMk π, hπ.isStrict⟩, ⟨ObjectProperty.homMk p, hp⟩, hπ,
    hπ.isWeakEquiv, .of_edge hF⟩

/-- Let `v : T → Y` be a strict morphism and let `u : T' → Y` be a trivial fibration. There are
strict morphisms `a : P → T` and `b : P → T'` with `v ∘ a = u ∘ b` such that `a` is a
quasi-isomorphism. -/
theorem exists_strictPullback {T T' Y : StrictAlgebroid k A} (v : T ⟶ Y) {u : T' ⟶ Y}
    (hu : IsTrivialFibration u.hom.hom) :
    ∃ (P : StrictAlgebroid k A) (a : P ⟶ T) (b : P ⟶ T'),
      strictWeakEquivalences k A a ∧ a ≫ v = b ≫ u := by
  obtain ⟨P, a, b, hP, ha, hb, hab⟩ :=
    hu.exists_pullback T.obj.property T'.obj.property v.property
  exact ⟨⟨⟨P, hP⟩⟩, ⟨ObjectProperty.homMk a, ha.isStrict⟩, ⟨ObjectProperty.homMk b, hb⟩,
    ha.isWeakEquiv, WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ hab)⟩

/-- **The value of a functor on an `L∞`-morphism is determined by the values on strict morphisms.**
Let `G` be a functor on the category with `L∞`-morphisms which maps the weak equivalences to
isomorphisms. If `u` and `v` form a strict span of `F`, then `G F ∘ G u = G v`. -/
theorem map_comp_map_of_isStrictSpan {E : Type w} [Category.{v} E]
    {G : ConnectiveAlgebroid k A ⥤ E} (hG : (weakEquivalences k A).IsInvertedBy G)
    {X Y : ConnectiveAlgebroid k A} {F : X ⟶ Y} {T : StrictAlgebroid k A} {u : T ⟶ ⟨X⟩}
    {v : T ⟶ ⟨Y⟩} (h : IsStrictSpan F u v) : G.map u.hom ≫ G.map F = G.map v.hom := by
  rw [← G.map_comp]
  exact (areEqualizedByLocalization_of_homotopic h.homotopic).map_eq_of_isInvertedBy G hG

/-- Two morphisms `φ` and `φ'` are equal if `φ ∘ a = b` and `φ' ∘ a' = b'` for an isomorphism `a`
which is equal to `a'`, and for `b` which is equal to `b'`. The equality of the objects is used to
compare the values of two functors. -/
private theorem heq_of_fac {E : Type w} [Category.{v} E] {x y z x' y' z' : E} (hx : x = x')
    (hy : y = y') (hz : z = z') {a : x ⟶ y} {b : x ⟶ z} {φ : y ⟶ z} {a' : x' ⟶ y'} {b' : x' ⟶ z'}
    {φ' : y' ⟶ z'} (_ : IsIso a) (h : a ≫ φ = b) (h' : a' ≫ φ' = b') (ha : HEq a a')
    (hb : HEq b b') : HEq φ φ' := by
  subst hx hy hz
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact heq_of_eq ((cancel_epi a).1 (h.trans h'.symm))

/-- **Uniqueness of the extension to the `L∞`-morphisms.** Two functors on the category of
connective `L∞`-algebroids over `A` and `L∞`-morphisms are equal if they map the weak equivalences
to isomorphisms and if they have the same restriction to the category with strict morphisms. -/
theorem eq_of_strictInclusion_comp_eq {E : Type w} [Category.{v} E]
    {G G' : ConnectiveAlgebroid k A ⥤ E} (hG : (weakEquivalences k A).IsInvertedBy G)
    (hG' : (weakEquivalences k A).IsInvertedBy G')
    (h : strictInclusion k A ⋙ G = strictInclusion k A ⋙ G') : G = G' :=
  Functor.hext (fun X ↦ Functor.congr_obj h ⟨X⟩) fun X Y F ↦ by
    obtain ⟨T, u, v, -, hF⟩ := exists_isStrictSpan F
    exact heq_of_fac (Functor.congr_obj h T) (Functor.congr_obj h ⟨X⟩) (Functor.congr_obj h ⟨Y⟩)
      (hG _ hF.weakEquivalence) (map_comp_map_of_isStrictSpan hG hF)
      (map_comp_map_of_isStrictSpan hG' hF) (Functor.hcongr_hom h u) (Functor.hcongr_hom h v)

end Spans

/-! ### The extension of a functor to the `L∞`-morphisms -/

section Extension

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {E : Type w} [Category.{v} E] {H : StrictAlgebroid k A ⥤ E}
  (hH : (strictWeakEquivalences k A).IsInvertedBy H)

include hH in
/-- Let `H` be a functor on the category with strict morphisms which maps the quasi-isomorphisms to
isomorphisms, and let `F : X → Y` be an `L∞`-morphism. There is exactly one morphism `φ : H X → H Y`
such that `φ ∘ H u = H v` for all strict spans `u`, `v` of `F`. -/
theorem existsUnique_extension {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) :
    ∃! φ : H.obj ⟨X⟩ ⟶ H.obj ⟨Y⟩, ∀ (T : StrictAlgebroid k A) (u : T ⟶ ⟨X⟩) (v : T ⟶ ⟨Y⟩),
      IsStrictSpan F u v → H.map u ≫ φ = H.map v := by
  obtain ⟨T₀, u₀, v₀, hu₀, h₀⟩ := exists_isStrictSpan F
  have hu₀' : IsIso (H.map u₀) := hH _ h₀.weakEquivalence
  refine ⟨inv (H.map u₀) ≫ H.map v₀, fun T u v h ↦ ?_, fun φ hφ ↦ ?_⟩
  · -- compare the two spans on the pullback of `u` and `u₀`
    obtain ⟨P, b, a, hb, hab⟩ := exists_strictPullback u hu₀
    have hb' : IsIso (H.map b) := hH _ hb
    have e : H.map (a ≫ v₀) = H.map (b ≫ v) := by
      refine map_eq_map_of_homotopic hH ?_
      have e₀ : Homotopic ((a ≫ u₀).hom ≫ F).hom (a ≫ v₀).hom.hom := by
        rw [WideSubcategory.comp_def, Category.assoc]
        exact h₀.homotopic.comp_left a.hom.hom
      have e₁ : Homotopic ((b ≫ u).hom ≫ F).hom (b ≫ v).hom.hom := by
        rw [WideSubcategory.comp_def, Category.assoc]
        exact h.homotopic.comp_left b.hom.hom
      rw [hab] at e₁
      exact e₀.symm.trans e₁
    refine (cancel_epi (H.map b)).1 ?_
    rw [← Functor.map_comp_assoc, hab, ← Functor.map_comp, ← e, Functor.map_comp, Category.assoc,
      IsIso.hom_inv_id_assoc, Functor.map_comp]
  · rw [← hφ T₀ u₀ v₀ h₀, IsIso.inv_hom_id_assoc]

/-- The image of an `L∞`-morphism `F : X → Y` under the extension of `H`. This is the morphism
`H v ∘ (H u)⁻¹` for every strict span `u`, `v` of `F`. -/
noncomputable def strictExtensionMap {X Y : ConnectiveAlgebroid k A} (F : X ⟶ Y) :
    H.obj ⟨X⟩ ⟶ H.obj ⟨Y⟩ := (existsUnique_extension hH F).choose

/-- If `u` and `v` form a strict span of `F`, then the extension of `H` maps `F` to
`H v ∘ (H u)⁻¹`. -/
theorem map_comp_strictExtensionMap {X Y : ConnectiveAlgebroid k A} {F : X ⟶ Y}
    {T : StrictAlgebroid k A} {u : T ⟶ ⟨X⟩} {v : T ⟶ ⟨Y⟩} (h : IsStrictSpan F u v) :
    H.map u ≫ strictExtensionMap hH F = H.map v :=
  (existsUnique_extension hH F).choose_spec.1 _ _ _ h

/-- On strict morphisms the extension is equal to `H`. -/
theorem strictExtensionMap_hom {X Y : StrictAlgebroid k A} (f : X ⟶ Y) :
    strictExtensionMap hH f.hom = H.map f := by
  have h := map_comp_strictExtensionMap hH (F := f.hom) (T := X) (u := 𝟙 X) (v := f)
    ⟨MorphismProperty.id_mem _ _, by
      rw [WideSubcategory.id_def, Category.id_comp]
      exact .refl _⟩
  rw [CategoryTheory.Functor.map_id] at h
  exact (Category.id_comp _).symm.trans h

/-- The extension is compatible with compositions. Strict spans `X ← T → Y` of `F` and `Y ← T' → Z`
of `G` are composed by the pullback of `T` and `T'` over `Y`. -/
theorem strictExtensionMap_comp {X Y Z : ConnectiveAlgebroid k A} (F : X ⟶ Y) (G : Y ⟶ Z) :
    strictExtensionMap hH (F ≫ G) = strictExtensionMap hH F ≫ strictExtensionMap hH G := by
  obtain ⟨T, u, v, hu, h⟩ := exists_isStrictSpan F
  obtain ⟨T', u', v', hu', h'⟩ := exists_isStrictSpan G
  obtain ⟨P, a, b, ha, hab⟩ := exists_strictPullback v hu'
  have h'' : IsStrictSpan (F ≫ G) (a ≫ u) (b ≫ v') := by
    refine ⟨MorphismProperty.comp_mem _ _ _ ha h.weakEquivalence, ?_⟩
    have e₀ : Homotopic ((a ≫ u).hom ≫ F ≫ G).hom ((a ≫ v).hom ≫ G).hom := by
      rw [WideSubcategory.comp_def, WideSubcategory.comp_def, Category.assoc, Category.assoc,
        ← Category.assoc u.hom]
      exact (h.homotopic.comp_right G.hom).comp_left a.hom.hom
    have e₁ : Homotopic ((b ≫ u').hom ≫ G).hom (b ≫ v').hom.hom := by
      rw [WideSubcategory.comp_def, Category.assoc]
      exact h'.homotopic.comp_left b.hom.hom
    rw [hab] at e₀
    exact e₀.trans e₁
  have : IsIso (H.map (a ≫ u)) := hH _ h''.weakEquivalence
  refine (cancel_epi (H.map (a ≫ u))).1 ((map_comp_strictExtensionMap hH h'').trans ?_)
  rw [H.map_comp a u, Category.assoc, ← Category.assoc (H.map u),
    map_comp_strictExtensionMap hH h, ← Category.assoc, ← H.map_comp, hab, H.map_comp, H.map_comp,
    Category.assoc, map_comp_strictExtensionMap hH h']

/-- **The extension of a functor to the `L∞`-morphisms.** Let `H` be a functor on the category of
connective `L∞`-algebroids over `A` and strict morphisms which maps the quasi-isomorphisms to
isomorphisms. The extension of `H` to the category with `L∞`-morphisms has the same values on
objects. It sends an `L∞`-morphism `F` to `H v ∘ (H u)⁻¹`, where `u` and `v` form a strict span of
`F`. -/
noncomputable def strictExtension : ConnectiveAlgebroid k A ⥤ E where
  obj X := H.obj ⟨X⟩
  map F := strictExtensionMap hH F
  map_id X := (strictExtensionMap_hom hH (𝟙 (⟨X⟩ : StrictAlgebroid k A))).trans
    (CategoryTheory.Functor.map_id _ _)
  map_comp F G := strictExtensionMap_comp hH F G

/-- The restriction of the extension of `H` to the strict morphisms is `H`. -/
theorem strictInclusion_comp_strictExtension : strictInclusion k A ⋙ strictExtension hH = H :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (strictExtensionMap_hom hH f)

/-- The extension of `H` maps the weak equivalences to isomorphisms. -/
theorem isInvertedBy_strictExtension : (weakEquivalences k A).IsInvertedBy (strictExtension hH) :=
  fun X Y F hF ↦ by
    obtain ⟨T, u, v, -, h⟩ := exists_isStrictSpan F
    have hv : strictWeakEquivalences k A v :=
      h.homotopic.isWeakEquiv_iff.1 ((weakEquivalences k A).comp_mem _ _ h.weakEquivalence hF)
    have : IsIso (H.map u) := hH _ h.weakEquivalence
    have : IsIso (H.map v) := hH _ hv
    have h' : IsIso (strictExtensionMap hH F) :=
      IsIso.of_isIso_fac_left (map_comp_strictExtensionMap hH h)
    exact h'

end Extension

/-! ### The two localizations -/

section Comparison

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- **The universal property.** The composition of the inclusion of the category with strict
morphisms with the localization of the category with `L∞`-morphisms has the universal property of
the localization at the strict quasi-isomorphisms. Every functor `H` on the category with strict
morphisms which inverts the quasi-isomorphisms factors through this composition in exactly one way.
The factorization is given by the extension of `H` to the `L∞`-morphisms. -/
noncomputable def strictInclusionUniversalProperty (E : Type w) [Category.{v} E] :
    Localization.StrictUniversalPropertyFixedTarget
      (strictInclusion k A ⋙ (weakEquivalences k A).Q) (strictWeakEquivalences k A) E where
  inverts _ _ f hf := Localization.inverts (weakEquivalences k A).Q (weakEquivalences k A) f.hom hf
  lift H hH := Localization.Construction.lift (strictExtension hH) (isInvertedBy_strictExtension hH)
  fac H hH := by
    rw [Functor.assoc, Localization.Construction.fac, strictInclusion_comp_strictExtension]
  uniq G G' h := Localization.Construction.uniq _ _ <| eq_of_strictInclusion_comp_eq
    ((Localization.inverts (weakEquivalences k A).Q (weakEquivalences k A)).of_comp _ _ G)
    ((Localization.inverts (weakEquivalences k A).Q (weakEquivalences k A)).of_comp _ _ G') h

/-- The inclusion of the category with strict morphisms into the category with `L∞`-morphisms, with
the quasi-isomorphisms on both sides. -/
noncomputable def strictLocalizerMorphism :
    LocalizerMorphism (strictWeakEquivalences k A) (weakEquivalences k A) where
  functor := strictInclusion k A
  map := le_rfl

/-- **The inclusion induces an equivalence of the localizations.** Let `A` be a commutative algebra
over a field of characteristic zero. The inclusion of the category of connective `L∞`-algebroids
over `A` and strict morphisms into the category with `L∞`-morphisms induces an equivalence of the
localizations at the quasi-isomorphisms. -/
instance isLocalizedEquivalence_strictLocalizerMorphism :
    (strictLocalizerMorphism k A).IsLocalizedEquivalence :=
  have : ((strictLocalizerMorphism k A).functor ⋙ (weakEquivalences k A).Q).IsLocalization
      (strictWeakEquivalences k A) :=
    Functor.IsLocalization.mk' _ _ (strictInclusionUniversalProperty k A _)
      (strictInclusionUniversalProperty k A _)
  LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization _
    (weakEquivalences k A).Q

variable {k A}

/-- **Strict morphisms are enough.** Let `L` be a localization functor of the category of connective
`L∞`-algebroids over `A` and `L∞`-morphisms at the weak equivalences. Then the restriction of `L` to
the category with strict morphisms is a localization functor at the strict quasi-isomorphisms. -/
instance isLocalization_strictInclusion_comp {D : Type w} [Category.{v} D]
    (L : ConnectiveAlgebroid k A ⥤ D) [L.IsLocalization (weakEquivalences k A)] :
    (strictInclusion k A ⋙ L).IsLocalization (strictWeakEquivalences k A) :=
  inferInstanceAs (((strictLocalizerMorphism k A).functor ⋙ L).IsLocalization
    (strictWeakEquivalences k A))

end Comparison

/-! ### Homotopy inverses and pointed polynomial cylinders -/

section Pointed

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : ConnectiveAlgebroid k A}

/-- An edge of the mapping space from `G ∘ F` to the identity of `X` gives a pointed polynomial
cylinder from the pull-back of cochains along `G ∘ F` to the identity. -/
private theorem pointedPolynomialHomotopic_of_edge {F : X ⟶ Y} {G : Y ⟶ X}
    (h : Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X)))) :
    PointedPolynomialHomotopic X.property ((cePull F.hom).comp (cePull G.hom))
      (CdgaHom.id _) := by
  have e₁ : cePull (F ≫ G).hom = (cePull F.hom).comp (cePull G.hom) := cePull_comp _ _
  have e₂ : cePull (𝟙 X : X ⟶ X).hom = CdgaHom.id _ := cePull_id _
  rw [← e₁, ← e₂]
  exact pointedPolynomialHomotopic_cePull X.property h

/-- **Homotopy inverses and pointed polynomial cylinders.** Let `X` and `Y` be connective
`L∞`-algebroids over `A` whose modules are projective over `A`, and let `F : X → Y` be an
`L∞`-morphism whose first Taylor coefficient is a quasi-isomorphism. Then there is an `L∞`-morphism
`G : Y → X` whose first Taylor coefficient is a quasi-isomorphism, such that the pull-backs of
cochains along `F ∘ G` and `G ∘ F` are joined to the identities of the Chevalley–Eilenberg algebras
by pointed polynomial cylinders (`HolFol.LInfAlgebroidCat.PointedPolynomialHomotopic`). -/
theorem exists_pointedHomotopyInverse [Module.Projective A X.obj.carrier]
    [Module.Projective A Y.obj.carrier] {F : X ⟶ Y} (hF : weakEquivalences k A F) :
    ∃ G : Y ⟶ X, weakEquivalences k A G ∧
      PointedPolynomialHomotopic Y.property ((cePull G.hom).comp (cePull F.hom)) (CdgaHom.id _) ∧
      PointedPolynomialHomotopic X.property ((cePull F.hom).comp (cePull G.hom))
        (CdgaHom.id _) := by
  obtain ⟨G, hG, h, h'⟩ := IsWeakEquiv.exists_homotopyInverse_edge X.property Y.property hF
  let G' : Y ⟶ X := ObjectProperty.homMk G
  exact ⟨G', hG, pointedPolynomialHomotopic_of_edge (F := G') (G := F) h,
    pointedPolynomialHomotopic_of_edge (F := F) (G := G') h'⟩

end Pointed

/-! ### The localization of the category with strict morphisms -/

section StrictLocalization

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {D : Type w} [Category.{v} D] (L : StrictAlgebroid k A ⥤ D)
  [L.IsLocalization (strictWeakEquivalences k A)]

/-- Let `L` be a localization functor of the category of connective `L∞`-algebroids over `A` and
strict morphisms at the quasi-isomorphisms. This is the unique extension of `L` to the category with
`L∞`-morphisms which maps the weak equivalences to isomorphisms. It has the same values on
objects. -/
noncomputable def extendLocalization : ConnectiveAlgebroid k A ⥤ D :=
  strictExtension (Localization.inverts L (strictWeakEquivalences k A))

/-- The restriction of the extension of `L` to the strict morphisms is `L`. -/
theorem strictInclusion_comp_extendLocalization :
    strictInclusion k A ⋙ extendLocalization L = L := strictInclusion_comp_strictExtension _

/-- The extension of `L` sends a strict morphism `f` to `L f`. -/
theorem extendLocalization_map_hom {X Y : StrictAlgebroid k A} (f : X ⟶ Y) :
    (extendLocalization L).map f.hom = L.map f :=
  strictExtensionMap_hom (Localization.inverts L (strictWeakEquivalences k A)) f

/-- The extension of `L` sends an `L∞`-morphism `F` to `L v ∘ (L u)⁻¹` for every strict span `u`,
`v` of `F`. -/
theorem map_comp_extendLocalization_map {X Y : ConnectiveAlgebroid k A} {F : X ⟶ Y}
    {T : StrictAlgebroid k A} {u : T ⟶ ⟨X⟩} {v : T ⟶ ⟨Y⟩} (h : IsStrictSpan F u v) :
    L.map u ≫ (extendLocalization L).map F = L.map v :=
  map_comp_strictExtensionMap (Localization.inverts L (strictWeakEquivalences k A)) h

/-- **The extension of the localization is a localization.** Let `L` be a localization functor of
the category of connective `L∞`-algebroids over `A` and strict morphisms at the quasi-isomorphisms.
Then the extension of `L` to the `L∞`-morphisms is a localization functor of the category with
`L∞`-morphisms at the weak equivalences. -/
instance isLocalization_extendLocalization :
    (extendLocalization L).IsLocalization (weakEquivalences k A) := by
  let W := weakEquivalences k A
  have hL : W.IsInvertedBy (extendLocalization L) := isInvertedBy_strictExtension _
  let G : W.Localization ⥤ D := Localization.Construction.lift (extendLocalization L) hL
  have hG : W.Q ⋙ G = extendLocalization L := Localization.Construction.fac _ hL
  have e : (strictInclusion k A ⋙ W.Q) ⋙ G ≅ L := eqToIso (by
    rw [Functor.assoc, hG, strictInclusion_comp_extendLocalization])
  have : G.IsEquivalence := Functor.isEquivalence_of_iso
    (Localization.isoUniqFunctor (strictInclusion k A ⋙ W.Q) L (strictWeakEquivalences k A)
      G e).symm
  rw [← hG]
  infer_instance

/-- **The homotopy category is the localization of the category with strict morphisms.** Let `L` be
a localization functor of the category of connective `L∞`-algebroids over `A` and strict morphisms
at the quasi-isomorphisms. The homotopy category of the connective `L∞`-algebroids with projective
modules, whose morphisms are the components of the polynomial mapping spaces, is equivalent to the
target of `L`. The equivalence sends `X` to `L X` and the class of an `L∞`-morphism to its image
under the extension of `L`.

This is the statement of the proposition on the connective polynomial presentation in the paper on
global `L∞`-algebroid resolutions that the simplicial category presents the localization, on the
level of the homotopy categories. That the mapping spaces are Kan complexes is
`HolFol.kanComplex_sHom`. In the paper an `L∞`-morphism represents a span which is constructed with
the cobar object. Here it represents all its strict spans
(`HolFol.map_comp_extendLocalization_map`). The statement of the proposition on the geometric
objects is `HolFol.geometricHomotopyCategoryEquivalence`. -/
noncomputable def homotopyCategoryEquivalence : AlgebroidHomotopyCategory k A ≌ D :=
  (fromHomotopyCategory (extendLocalization L)).asEquivalence

/-- The equivalence sends `X` to `L X`. -/
theorem homotopyCategoryEquivalence_functor_obj (X : ProjectiveAlgebroid k A) :
    (homotopyCategoryEquivalence L).functor.obj ((toHomotopyCategory k A).obj X) = L.obj ⟨X.obj⟩ :=
  rfl

/-- The equivalence sends the homotopy class of an `L∞`-morphism `F` to the image of `F` under the
extension of `L`. -/
theorem homotopyCategoryEquivalence_functor_map {X Y : ProjectiveAlgebroid k A} (F : X ⟶ Y) :
    (homotopyCategoryEquivalence L).functor.map ((toHomotopyCategory k A).map F) =
      (extendLocalization L).map F.hom := rfl

variable (k A) in
/-- The geometric objects of the homotopy category: the connective `L∞`-algebroids over `A` whose
parts of fixed degree are finitely generated projective modules. The morphisms of the full
subcategory are the homotopy classes of `L∞`-morphisms. -/
def geometricClasses : ObjectProperty (AlgebroidHomotopyCategory k A) :=
  fun X ↦ isGeometric k A X.as

omit [L.IsLocalization (strictWeakEquivalences k A)] in
/-- The geometric objects of the localization: the objects of the target of `L` which are isomorphic
to `L X` for a geometric `L∞`-algebroid `X`. -/
def geometricObjects : ObjectProperty D :=
  fun d ↦ ∃ X : GeometricAlgebroid k A, Nonempty (L.obj ⟨X.obj.obj⟩ ≅ d)

/-- The equivalence from the homotopy category to the target of `L` sends the geometric objects to
geometric objects. -/
theorem geometricObjects_homotopyCategoryEquivalence_obj
    (X : (geometricClasses k A).FullSubcategory) : geometricObjects L
      (((geometricClasses k A).ι ⋙ (homotopyCategoryEquivalence L).functor).obj X) :=
  ⟨⟨X.obj.as, X.property⟩, ⟨Iso.refl _⟩⟩

/-- **The homotopy category of the geometric `L∞`-algebroids.** Let `L` be a localization functor of
the category of connective `L∞`-algebroids over `A` and strict morphisms at the quasi-isomorphisms.
Consider the geometric `L∞`-algebroids over `A`, whose parts of fixed degree are finitely generated
projective modules. The category with these objects, whose morphisms are the components of the
polynomial mapping spaces, is equivalent to the full subcategory of the target of `L` on the objects
which are isomorphic to `L X` for a geometric `X`. The equivalence is the restriction of
`HolFol.homotopyCategoryEquivalence`
(`HolFol.geometricHomotopyCategoryEquivalence_functor_comp_ι`).

This is the statement on the geometric objects in the proposition on the connective polynomial
presentation in the paper on global `L∞`-algebroid resolutions, on the level of the homotopy
categories. As in the paper, the geometric objects form a full subcategory of the localization of
all connective `L∞`-algebroids. The localization of the category of the geometric `L∞`-algebroids
itself is not considered here. -/
noncomputable def geometricHomotopyCategoryEquivalence :
    (geometricClasses k A).FullSubcategory ≌ (geometricObjects L).FullSubcategory :=
  have : ((geometricObjects L).lift _
      (geometricObjects_homotopyCategoryEquivalence_obj L)).IsEquivalence :=
    { essSurj := ⟨fun ⟨_, X, ⟨e⟩⟩ ↦ ⟨⟨(toHomotopyCategory k A).obj X.obj, X.property⟩,
        ⟨(geometricObjects L).ι.preimageIso e⟩⟩⟩ }
  ((geometricObjects L).lift _ (geometricObjects_homotopyCategoryEquivalence_obj L)).asEquivalence

/-- The equivalence of the full subcategories of the geometric objects is the restriction of the
equivalence `HolFol.homotopyCategoryEquivalence`. So it sends `X` to `L X` and the homotopy class of
an `L∞`-morphism to its image under the extension of `L`. -/
theorem geometricHomotopyCategoryEquivalence_functor_comp_ι :
    (geometricHomotopyCategoryEquivalence L).functor ⋙ (geometricObjects L).ι =
      (geometricClasses k A).ι ⋙ (homotopyCategoryEquivalence L).functor := rfl

/-- **The morphisms of the localization are the components of the mapping spaces.** Let `X` and `Y`
be connective `L∞`-algebroids over `A`, where the module of `X` is projective, and let `L` be a
localization functor of the category of connective `L∞`-algebroids and strict morphisms at the
quasi-isomorphisms. This is the bijection from the set of components of the mapping space from `X`
to `Y` to the set of morphisms from `L X` to `L Y`. It sends the component of an `L∞`-morphism `F`
to the image of `F` under the extension of `L` (`HolFol.strictLocalizationHomEquiv_mk`). So it is
compatible with compositions, it sends the component of a strict morphism `f` to `L f`, and it sends
the component of `F` to `L v ∘ (L u)⁻¹` for every strict span `u`, `v` of `F`. -/
noncomputable def strictLocalizationHomEquiv (X Y : ConnectiveAlgebroid k A)
    [Module.Projective A X.obj.carrier] : SSet.π₀ (sHom X Y) ≃ (L.obj ⟨X⟩ ⟶ L.obj ⟨Y⟩) :=
  localizationHomEquiv (extendLocalization L) X Y

/-- The bijection sends the component of an `L∞`-morphism `F` to the image of `F` under the
extension of `L`. -/
theorem strictLocalizationHomEquiv_mk {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] (F : X ⟶ Y) :
    strictLocalizationHomEquiv L X Y (SSet.π₀.mk (homEquiv' X Y F)) =
      (extendLocalization L).map F := localizationHomEquiv_mk _ F

/-- **The quasi-isomorphisms are saturated.** Let `L` be a localization functor of the category of
connective `L∞`-algebroids over `A` and strict morphisms at the quasi-isomorphisms. A strict
morphism `f` is a quasi-isomorphism if and only if `L f` is an isomorphism. The modules are
arbitrary. -/
theorem isIso_strictLocalization_map_iff {X Y : StrictAlgebroid k A} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ strictWeakEquivalences k A f := by
  rw [← extendLocalization_map_hom]
  exact isIso_localization_map_iff (extendLocalization L) f.hom

/-- **Isomorphisms in the localization and zigzags.** Let `L` be a localization functor of the
category of connective `L∞`-algebroids over `A` and strict morphisms at the quasi-isomorphisms. Two
connective `L∞`-algebroids over `A` become isomorphic under `L` if and only if they are joined by a
finite zigzag of strict quasi-isomorphisms between connective `L∞`-algebroids. The modules are
arbitrary. -/
theorem nonempty_iso_strictLocalization_iff (X Y : StrictAlgebroid k A) :
    Nonempty (L.obj X ≅ L.obj Y) ↔ Relation.EqvGen
      (fun Z Z' : StrictAlgebroid k A ↦ ∃ f : Z ⟶ Z', strictWeakEquivalences k A f) X Y := by
  constructor
  · intro e
    -- replace every weak equivalence in a zigzag of `L∞`-morphisms by a strict span
    have key {Z Z' : {Z : LInfAlgebroidCat (Cdga.ofComm k A) // Z.IsConnective}}
        (h : WeaklyEquivalent Z Z') : Relation.EqvGen
          (fun Z Z' : StrictAlgebroid k A ↦ ∃ f : Z ⟶ Z', strictWeakEquivalences k A f)
          ⟨⟨Z.1, Z.2⟩⟩ ⟨⟨Z'.1, Z'.2⟩⟩ := by
      induction h with
      | rel Z Z' h =>
        obtain ⟨F, hF⟩ := h
        let F' : (⟨Z.1, Z.2⟩ : ConnectiveAlgebroid k A) ⟶ ⟨Z'.1, Z'.2⟩ := ObjectProperty.homMk F
        have hF' : weakEquivalences k A F' := hF
        obtain ⟨T, u, v, -, h⟩ := exists_isStrictSpan F'
        exact .trans _ T _ (.symm _ _ (.rel _ _ ⟨u, h.weakEquivalence⟩)) (.rel _ _ ⟨v,
          h.homotopic.isWeakEquiv_iff.1
            ((weakEquivalences k A).comp_mem _ _ h.weakEquivalence hF')⟩)
      | refl Z => exact .refl _
      | symm Z Z' _ h => exact h.symm
      | trans Z Z' Z'' _ _ h h' => exact h.trans _ _ _ h'
    exact key ((weaklyEquivalent_iff_nonempty_iso (extendLocalization L) X.obj Y.obj).2 e)
  · intro h
    induction h with
    | rel Z Z' h =>
      obtain ⟨f, hf⟩ := h
      exact ⟨Localization.isoOfHom L (strictWeakEquivalences k A) f hf⟩
    | refl Z => exact ⟨Iso.refl _⟩
    | symm Z Z' _ h => exact h.map Iso.symm
    | trans Z Z' Z'' _ _ h h' => exact h.elim fun e ↦ h'.map fun e' ↦ e ≪≫ e'

/-- **Equivalent objects of the localization are homotopy equivalent.** Let `A` be a commutative
algebra over a field of characteristic zero, and let `X` and `Y` be connective `L∞`-algebroids over
`A` whose modules are projective over `A`. Let `L` be a localization functor of the category of
connective `L∞`-algebroids over `A` and *strict* morphisms at the quasi-isomorphisms, and let
`e : L X ≅ L Y` be an isomorphism. Then there are `L∞`-morphisms `F : X → Y` and `G : Y → X` in both
directions which represent `e` and its inverse. They are weak equivalences, and there are edges of
the mapping spaces from `F ∘ G` to the identity of `Y` and from `G ∘ F` to the identity of `X`. The
edges are the `L∞`-morphisms over the polynomial forms on the interval.

This is the theorem on homotopy inverses in the paper on global `L∞`-algebroid resolutions. In this
theorem of the paper the modules are finitely generated in every degree, which is not needed here.
The paper forms the localization as an `∞`-category. Its objects are equivalent if and only if they
are isomorphic in the ordinary localization. -/
theorem exists_homotopyEquiv_of_iso_strictLocalization {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] [Module.Projective A Y.obj.carrier]
    (e : L.obj ⟨X⟩ ≅ L.obj ⟨Y⟩) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X),
      (extendLocalization L).map F = e.hom ∧ (extendLocalization L).map G = e.inv ∧
      weakEquivalences k A F ∧ weakEquivalences k A G ∧
      Nonempty (SSet.Edge (homEquiv' Y Y (G ≫ F)) (homEquiv' Y Y (𝟙 Y))) ∧
      Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X))) :=
  exists_homotopyEquiv_of_iso_localization (extendLocalization L) e

/-- **Equivalent objects of the localization and pointed polynomial cylinders.** Let `X` and `Y` be
connective `L∞`-algebroids over `A` whose modules are projective over `A`. Let `L` be a localization
functor of the category of connective `L∞`-algebroids over `A` and strict morphisms at the
quasi-isomorphisms, and let `e : L X ≅ L Y` be an isomorphism. Then there are `L∞`-morphisms
`F : X → Y` and `G : Y → X` which represent `e` and its inverse. Their first Taylor coefficients are
quasi-isomorphisms, and the pull-backs of cochains along `F ∘ G` and `G ∘ F` are joined to the
identities of the Chevalley–Eilenberg algebras by pointed polynomial cylinders
(`HolFol.LInfAlgebroidCat.PointedPolynomialHomotopic`).

This is the theorem on homotopy inverses in the formulation with the pointed polynomial cylinders of
the Chevalley–Eilenberg algebras. -/
theorem exists_pointedHomotopyEquiv_of_iso_strictLocalization {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] [Module.Projective A Y.obj.carrier]
    (e : L.obj ⟨X⟩ ≅ L.obj ⟨Y⟩) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X),
      (extendLocalization L).map F = e.hom ∧ (extendLocalization L).map G = e.inv ∧
      weakEquivalences k A F ∧ weakEquivalences k A G ∧
      PointedPolynomialHomotopic Y.property ((cePull G.hom).comp (cePull F.hom)) (CdgaHom.id _) ∧
      PointedPolynomialHomotopic X.property ((cePull F.hom).comp (cePull G.hom))
        (CdgaHom.id _) := by
  obtain ⟨F, G, h₁, h₂, hF, hG, h, h'⟩ := exists_homotopyEquiv_of_iso_strictLocalization L e
  exact ⟨F, G, h₁, h₂, hF, hG, pointedPolynomialHomotopic_of_edge h,
    pointedPolynomialHomotopic_of_edge h'⟩

end StrictLocalization

end HolFol
