module

public import GlobalResolutions.KanComplexes

/-!
# Categories of fibrant objects which are detected by functors to simplicial sets

Let `E` be a category with finite limits and `F i : E ⥤ SSet` a family of functors which preserve
finite limits. The example for which this file is made is a category of simplicial sheaves on a site
with enough points, with the stalk functors. Suppose that
* the fibrations and the weak equivalences of `E`, and a class `Q` of objects of `E`, are detected
  by the functors: a morphism `f` is a fibration if and only if all `F i f` are Kan fibrations, it
  is a weak equivalence if and only if all `F i f` are weak homotopy equivalences, and `X` belongs
  to `Q` if and only if all `F i X` are Kan complexes (`IsDetectedBy`);
* there are functorial path spaces `P X` in `E`, with natural constant paths and end points, and
  natural isomorphisms `F i (P X) ≅ (F i X)^{Δ[1]}` which are compatible with the end points
  (`PathSpaces`).

Then the objects in `Q` form a category of fibrant objects with the path objects `P X`:

* `IsDetectedBy.categoryOfFibrantObjects`: the axioms of K. S. Brown.
* `IsDetectedBy.isPullback_iff_hom`, `IsDetectedBy.preservesLimit_ι_empty`,
  `IsDetectedBy.preservesLimit_ι_cospan`, `IsDetectedBy.preservesFiniteProducts_ι`: the terminal
  object, finite products and pull-backs along fibrations are computed in `E`.
* `IsDetectedBy.pathObject`, `IsDetectedBy.isGood_pathObject`, `IsDetectedBy.pathMap`: the
  functorial path objects.
* `IsDetectedBy.fibration_relEnds_pathMap`, `IsDetectedBy.verticalPathObject`,
  `IsDetectedBy.isGood_verticalPathObject`, `IsDetectedBy.verticalPathMap`: for a fibration
  `X ⟶ B` the vertical paths `P X ×_(P B) B` are a functorial path object in the category of the
  fibrations over `B`.
* `IsDetectedBy.isPullback_mappingPath_hom`: the mapping path objects `X ×_(B, p₀) P B` are computed
  in `E`.
* `IsDetectedBy.categoryOfFibrantObjects_of_evaluation`: functors with values in Kan complexes, with
  the objectwise Kan fibrations and the objectwise weak homotopy equivalences.

This is the part of Theorem 4.2 and of Proposition 4.7 of the paper which does not depend on the
site. Sheaves and stalks do not occur in this file. In order to apply it to simplicial sheaves one
has to show that the stalk functors preserve finite limits and that they commute with the cotensor
by `Δ[1]`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

universe u w v' u'

namespace GlobalResolutions.WeakHomotopy

open CategoryOfFibrantObjects

variable {E : Type u'} [Category.{v'} E] {I : Type w}

/-- Let `F i : E ⥤ SSet` be a family of functors to the category of simplicial sets, for example the
stalk functors of a category of simplicial sheaves. The fibrations and the weak equivalences of `E`
and a class `Q` of objects of `E` are **detected** by the family if
* a morphism `f` is a fibration if and only if all maps `F i f` are Kan fibrations,
* a morphism `f` is a weak equivalence if and only if all maps `F i f` are weak homotopy
  equivalences, and
* an object `X` belongs to `Q` if and only if all `F i X` are Kan complexes. -/
structure IsDetectedBy [CategoryWithFibrations E] [CategoryWithWeakEquivalences E]
    (F : I → E ⥤ SSet.{u}) (Q : ObjectProperty E) : Prop where
  /-- A morphism is a fibration if and only if its images are Kan fibrations. -/
  fibration_iff : ∀ {X Y : E} (f : X ⟶ Y), Fibration f ↔ ∀ i, Fibration ((F i).map f)
  /-- A morphism is a weak equivalence if and only if its images are weak homotopy equivalences. -/
  weakEquivalence_iff : ∀ {X Y : E} (f : X ⟶ Y),
    WeakEquivalence f ↔ ∀ i, WeakEquivalence ((F i).map f)
  /-- An object belongs to `Q` if and only if its images are Kan complexes. -/
  mem_iff : ∀ X : E, Q X ↔ ∀ i, KanComplex ((F i).obj X)

/-- **Functorial path spaces** for a family of functors `F i : E ⥤ SSet`: a functor `X ↦ P X` with
natural constant paths `ι : X ⟶ P X` and natural end points `p₀ p₁ : P X ⟶ X`, such that `F i (P X)`
is naturally isomorphic to the path space `(F i X)^{Δ[1]}` with its two evaluations. For the stalk
functors of a category of simplicial sheaves, `P X` is the cotensor `X^{Δ[1]}`.

It is not required that the isomorphisms are compatible with the constant paths, because this is not
needed. -/
structure PathSpaces (F : I → E ⥤ SSet.{u}) where
  /-- The functor `X ↦ P X`. -/
  functor : E ⥤ E
  /-- The constant paths `X ⟶ P X`. -/
  ι : 𝟭 E ⟶ functor
  /-- The starting point of a path. -/
  p₀ : functor ⟶ 𝟭 E
  /-- The end point of a path. -/
  p₁ : functor ⟶ 𝟭 E
  /-- The constant path at `x` starts at `x`. -/
  ι_p₀ : ι ≫ p₀ = 𝟙 (𝟭 E)
  /-- The constant path at `x` ends at `x`. -/
  ι_p₁ : ι ≫ p₁ = 𝟙 (𝟭 E)
  /-- The functor `F i` sends `P X` to the path space of `F i X`. -/
  iso (i : I) : functor ⋙ F i ≅ F i ⋙ ihom Δ[1]
  /-- The isomorphism is compatible with the evaluation at the vertex `0`. -/
  iso_evalZero (i : I) (X : E) :
    (iso i).hom.app X ≫ evalZero ((F i).obj X) = (F i).map (p₀.app X)
  /-- The isomorphism is compatible with the evaluation at the vertex `1`. -/
  iso_evalOne (i : I) (X : E) :
    (iso i).hom.app X ≫ evalOne ((F i).obj X) = (F i).map (p₁.app X)

/-- The path space `P X` of an object `X` as a pre-path object. -/
@[simps]
def PathSpaces.prepathObject {F : I → E ⥤ SSet.{u}} (𝓟 : PathSpaces F) (X : E) :
    PrepathObject X where
  P := 𝓟.functor.obj X
  p₀ := 𝓟.p₀.app X
  p₁ := 𝓟.p₁.app X
  ι := 𝓟.ι.app X
  ι_p₀ := congrArg (fun α => α.app X) 𝓟.ι_p₀
  ι_p₁ := congrArg (fun α => α.app X) 𝓟.ι_p₁

namespace IsDetectedBy

variable [CategoryWithFibrations E] [CategoryWithWeakEquivalences E]
  {F : I → E ⥤ SSet.{u}} {Q : ObjectProperty E} (h : IsDetectedBy F Q)

/-- The functor from the category of the objects in `Q` to the category of the Kan complexes which
is given by the functor `F i`. -/
@[simps!]
def toKan (i : I) : Q.FullSubcategory ⥤ FibrantObject SSet.{u} :=
  ObjectProperty.lift _ (Q.ι ⋙ F i) fun X => (h.mem_iff X.obj).1 X.property i

/-- A morphism of the full subcategory is a fibration if and only if its images in the category of
Kan complexes are fibrations. -/
theorem fibration_iff_toKan {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    Fibration f ↔ ∀ i, Fibration ((h.toKan i).map f) := by
  rw [fibration_iff_hom, h.fibration_iff]
  exact forall_congr' fun i => (fibration_iff_hom ((h.toKan i).map f)).symm

/-- A morphism of the full subcategory is a weak equivalence if and only if its images in the
category of Kan complexes are weak equivalences. -/
theorem weakEquivalence_iff_toKan {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ i, WeakEquivalence ((h.toKan i).map f) := by
  rw [weakEquivalence_iff_of_objectProperty, h.weakEquivalence_iff]
  exact forall_congr' fun i => (weakEquivalence_iff_of_objectProperty _ ((h.toKan i).map f)).symm

/-! ### Limits -/

section Limits

include h

/-- A terminal object of `E` belongs to `Q`. -/
theorem mem_of_isTerminal [∀ i, PreservesLimit (Functor.empty.{0} E) (F i)] {T : E}
    (hT : IsTerminal T) : Q T :=
  (h.mem_iff T).2 fun i =>
    (isFibrant_iff_of_isTerminal (𝟙 _) (hT.isTerminalObj (F i) T)).2 inferInstance

/-- Let `p : X ⟶ S` be a fibration and `f : Y ⟶ S` a morphism, where `Y` belongs to `Q`. Then a
pull-back `Z` of `p` and `f` belongs to `Q`. -/
theorem mem_of_isPullback {X Y S Z : E} {p : X ⟶ S} {f : Y ⟶ S} [Fibration p]
    [∀ i, PreservesLimit (cospan p f) (F i)] {a : Z ⟶ X} {b : Z ⟶ Y} (sq : IsPullback a b p f)
    (hY : Q Y) : Q Z := by
  refine (h.mem_iff Z).2 fun i => ?_
  have := (h.mem_iff Y).1 hY i
  have := (h.fibration_iff p).1 inferInstance i
  have : Fibration ((F i).map b) := (HomotopicalAlgebra.fibration_iff _).2
    ((fibrations SSet).of_isPullback (sq.map (F i)) (mem_fibrations ((F i).map p)))
  exact isFibrant_of_fibration ((F i).map b)

variable [∀ i, PreservesFiniteLimits (F i)]

/-- A terminal object of `E` is a terminal object of the full subcategory of the objects in `Q`. -/
theorem nonempty_isTerminal {T : E} (hT : IsTerminal T) :
    Nonempty (IsTerminal (⟨T, h.mem_of_isTerminal hT⟩ : Q.FullSubcategory)) :=
  ⟨IsTerminal.isTerminalOfObj Q.ι _ hT⟩

/-- A fibration `p` and a morphism `f` between objects of `Q` have a pull-back in the full
subcategory which is a pull-back in `E`. -/
theorem exists_isPullback [HasPullbacks E] {X Y S : Q.FullSubcategory} (p : X ⟶ S) (f : Y ⟶ S)
    [Fibration p] : ∃ (Z : Q.FullSubcategory) (a : Z ⟶ X) (b : Z ⟶ Y),
      IsPullback a b p f ∧ IsPullback a.hom b.hom p.hom f.hom := by
  have sq := IsPullback.of_hasPullback p.hom f.hom
  let Z : Q.FullSubcategory := ⟨pullback p.hom f.hom, h.mem_of_isPullback sq Y.property⟩
  exact ⟨Z, Q.homMk (pullback.fst p.hom f.hom), Q.homMk (pullback.snd p.hom f.hom),
    IsPullback.of_map_of_faithful Q.ι sq, sq⟩

/-- **Pull-backs along fibrations** in the full subcategory of the objects in `Q` are computed
in `E`. -/
theorem isPullback_iff_hom [HasPullbacks E] {W X Y S : Q.FullSubcategory} {a : W ⟶ X} {b : W ⟶ Y}
    {p : X ⟶ S} {f : Y ⟶ S} [Fibration p] :
    IsPullback a b p f ↔ IsPullback a.hom b.hom p.hom f.hom := by
  refine ⟨fun sq => ?_, fun sq => IsPullback.of_map_of_faithful Q.ι sq⟩
  obtain ⟨Z, _, _, _, sq'⟩ := h.exists_isPullback p f
  exact isPullback_hom sq sq' Z.property

/-- The inclusion of the full subcategory of the objects in `Q` into `E` preserves the terminal
object. -/
theorem preservesLimit_ι_empty [HasTerminal E] :
    PreservesLimit (Functor.empty.{0} Q.FullSubcategory) Q.ι :=
  preservesLimit_of_preserves_limit_cone (h.nonempty_isTerminal terminalIsTerminal).some
    ((isLimitMapConeEmptyConeEquiv Q.ι _).symm terminalIsTerminal)

/-- The inclusion of the full subcategory of the objects in `Q` into `E` preserves the pull-backs
along fibrations. -/
theorem preservesLimit_ι_cospan [HasPullbacks E] {X Y S : Q.FullSubcategory} (p : X ⟶ S)
    (f : Y ⟶ S) [Fibration p] : PreservesLimit (cospan p f) Q.ι := by
  obtain ⟨_, _, _, sq, sq'⟩ := h.exists_isPullback p f
  exact sq.preservesLimit_cospan_iff.2 sq'

/-- The inclusion of the full subcategory of the objects in `Q` into `E` preserves finite
products. -/
theorem preservesFiniteProducts_ι [HasFiniteLimits E] : PreservesFiniteProducts Q.ι := by
  have := (h.nonempty_isTerminal terminalIsTerminal).some.hasTerminal
  have := h.preservesLimit_ι_empty
  -- the product `X × Y` in `E` belongs to `Q`, because it is a pull-back over the terminal object
  have key (X Y : Q.FullSubcategory) : ∃ (Z : Q.FullSubcategory) (a : Z ⟶ X) (b : Z ⟶ Y),
      Nonempty (IsLimit (BinaryFan.mk a b)) ∧
        Nonempty (IsLimit (BinaryFan.mk (Q.ι.map a) (Q.ι.map b))) := by
    have sq := IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd X.obj Y.obj)
      terminalIsTerminal
    have : Fibration (terminalIsTerminal.from X.obj) := (h.fibration_iff _).2 fun i =>
      have := (h.mem_iff X.obj).1 X.property i
      (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj (F i) _)).1 this
    let Z : Q.FullSubcategory := ⟨X.obj ⨯ Y.obj, h.mem_of_isPullback sq Y.property⟩
    exact ⟨Z, Q.homMk prod.fst, Q.homMk prod.snd,
      ⟨isLimitOfReflectsOfMapIsLimit Q.ι _ _ (prodIsProd X.obj Y.obj)⟩, ⟨prodIsProd X.obj Y.obj⟩⟩
  have : HasBinaryProducts Q.FullSubcategory :=
    have (X Y : Q.FullSubcategory) : HasLimit (pair X Y) :=
      have ⟨_, _, _, ⟨hc⟩, _⟩ := key X Y
      ⟨⟨⟨_, hc⟩⟩⟩
    hasBinaryProducts_of_hasLimit_pair _
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Q.FullSubcategory)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal Q.ι
  have : PreservesLimitsOfShape (Discrete WalkingPair) Q.ι := ⟨fun {K} => by
    obtain ⟨_, _, _, ⟨hc⟩, ⟨hc'⟩⟩ := key (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)
    have := preservesLimit_of_preserves_limit_cone hc
      ((isLimitMapConeBinaryFanEquiv Q.ι _ _).symm hc')
    exact preservesLimit_of_iso_diagram Q.ι (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal Q.ι

/-- The functor `toKan i` to the category of Kan complexes preserves the terminal object. -/
theorem preservesLimit_toKan_empty [HasTerminal E] (i : I) :
    PreservesLimit (Functor.empty.{0} Q.FullSubcategory) (h.toKan i) :=
  preservesLimit_of_preserves_limit_cone (h.nonempty_isTerminal terminalIsTerminal).some
    ((isLimitMapConeEmptyConeEquiv (h.toKan i) _).symm (IsTerminal.isTerminalOfObj FibrantObject.ι _
      (terminalIsTerminal.isTerminalObj (F i) _)))

/-- The functor `toKan i` to the category of Kan complexes preserves the pull-backs along
fibrations. -/
theorem preservesLimit_toKan_cospan [HasPullbacks E] {X Y S : Q.FullSubcategory} (p : X ⟶ S)
    (f : Y ⟶ S) [Fibration p] (i : I) : PreservesLimit (cospan p f) (h.toKan i) := by
  obtain ⟨_, _, _, sq, sq'⟩ := h.exists_isPullback p f
  exact sq.preservesLimit_cospan_iff.2
    (IsPullback.of_map_of_faithful FibrantObject.ι (sq'.map (F i)))

end Limits

/-! ### The category of fibrant objects -/

section Main

variable (𝓟 : PathSpaces F)

include h in
/-- The path space of an object of `Q` belongs to `Q`. -/
theorem mem_pathSpace {X : E} (hX : Q X) : Q (𝓟.functor.obj X) := by
  refine (h.mem_iff _).2 fun i => ?_
  have := (h.mem_iff X).1 hX i
  have : KanComplex ((F i ⋙ ihom Δ[1]).obj X) :=
    inferInstanceAs (KanComplex ((ihom Δ[1]).obj ((F i).obj X)))
  exact isFibrant_of_fibration ((𝓟.iso i).app X).hom

/-- The path space of an object `X` of `Q`, as a pre-path object in the full subcategory of the
objects in `Q`. -/
abbrev prepathObject (X : Q.FullSubcategory) : PrepathObject X :=
  (𝓟.prepathObject X.obj).toFullSubcategory (h.mem_pathSpace 𝓟 X.property)

/-- The functor `F i` sends the path space of `X` to the path space of the Kan complex `F i X`. -/
noncomputable def isoKanPathObject (X : Q.FullSubcategory) (i : I) :
    ((h.prepathObject 𝓟 X).map (h.toKan i)).P ≅ (kanPathObject ((h.toKan i).obj X)).P :=
  ObjectProperty.isoMk _ ((𝓟.iso i).app X.obj)

/-- The isomorphism `isoKanPathObject` is compatible with the starting points. -/
theorem isoKanPathObject_hom_p₀ (X : Q.FullSubcategory) (i : I) :
    (h.isoKanPathObject 𝓟 X i).hom ≫ (kanPathObject ((h.toKan i).obj X)).p₀ =
      ((h.prepathObject 𝓟 X).map (h.toKan i)).p₀ := by
  ext : 1
  exact 𝓟.iso_evalZero i X.obj

/-- The isomorphism `isoKanPathObject` is compatible with the end points. -/
theorem isoKanPathObject_hom_p₁ (X : Q.FullSubcategory) (i : I) :
    (h.isoKanPathObject 𝓟 X i).hom ≫ (kanPathObject ((h.toKan i).obj X)).p₁ =
      ((h.prepathObject 𝓟 X).map (h.toKan i)).p₁ := by
  ext : 1
  exact 𝓟.iso_evalOne i X.obj

/-- The functor `F i` sends the constant paths to a weak homotopy equivalence, because they are a
section of a trivial fibration. -/
theorem weakEquivalence_toKan_map_ι (X : Q.FullSubcategory) (i : I) :
    WeakEquivalence ((h.toKan i).map (h.prepathObject 𝓟 X).ι) := by
  have : WeakEquivalence ((h.prepathObject 𝓟 X).map (h.toKan i)).p₀ := by
    rw [← h.isoKanPathObject_hom_p₀ 𝓟 X i]
    infer_instance
  exact weakEquivalence_of_postcomp_of_fac ((h.prepathObject 𝓟 X).map (h.toKan i)).ι_p₀

/-- The functor `F i` sends the pair of the end points to a Kan fibration. -/
theorem fibration_toKan_p (X : Q.FullSubcategory) (i : I) :
    Fibration ((h.prepathObject 𝓟 X).map (h.toKan i)).p :=
  (fibration_p_iff_of_iso (h.isoKanPathObject 𝓟 X i) (h.isoKanPathObject_hom_p₀ 𝓟 X i)
    (h.isoKanPathObject_hom_p₁ 𝓟 X i)).2 (isGood_kanPathObject _).fibration_p

variable [HasFiniteLimits E] [∀ i, PreservesFiniteLimits (F i)]

include h 𝓟 in
/-- **A category of fibrant objects which is detected by functors to simplicial sets.** Let `E` be
a category with finite limits and `F i : E ⥤ SSet` a family of functors which preserve finite
limits. Suppose that the fibrations and the weak equivalences of `E` and a class `Q` of objects are
detected by the functors `F i`, and that there are functorial path spaces `P X` with
`F i (P X) ≅ (F i X)^{Δ[1]}`. Then the full subcategory of the objects in `Q` is a category of
fibrant objects. -/
theorem categoryOfFibrantObjects : CategoryOfFibrantObjects Q.FullSubcategory :=
  have := (h.nonempty_isTerminal terminalIsTerminal).some.hasTerminal
  have := h.preservesLimit_toKan_empty
  CategoryOfFibrantObjects.of_functors h.toKan h.fibration_iff_toKan h.weakEquivalence_iff_toKan
    (fun p f _ => have ⟨_, _, _, sq, _⟩ := h.exists_isPullback p f; sq.hasPullback)
    h.preservesLimit_toKan_cospan fun X => ⟨h.prepathObject 𝓟 X,
      fun i => ⟨h.weakEquivalence_toKan_map_ι 𝓟 X i, h.fibration_toKan_p 𝓟 X i⟩⟩

end Main

/-! ### Functorial path objects and vertical paths -/

section Paths

variable (𝓟 : PathSpaces F)

/-- **The functorial path objects.** The path space `P X` of an object `X` of `Q`, with the constant
paths and the two end points, is a path object in the full subcategory of the objects in `Q`. -/
abbrev pathObject (X : Q.FullSubcategory) : PathObject X where
  __ := h.prepathObject 𝓟 X
  weakEquivalence_ι := (h.weakEquivalence_iff_toKan _).2 (h.weakEquivalence_toKan_map_ι 𝓟 X)

/-- A morphism `f : X ⟶ Y` induces a morphism `P X ⟶ P Y`, which is compatible with the constant
paths and with the end points. -/
@[simps]
def pathMap {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    PathMap f (h.pathObject 𝓟 X).toPrepathObject (h.pathObject 𝓟 Y).toPrepathObject where
  hom := ObjectProperty.homMk (𝓟.functor.map f.hom)
  ι_hom := by
    ext : 1
    exact (𝓟.ι.naturality f.hom).symm
  hom_p₀ := by
    ext : 1
    exact 𝓟.p₀.naturality f.hom
  hom_p₁ := by
    ext : 1
    exact 𝓟.p₁.naturality f.hom

variable [HasFiniteLimits E] [∀ i, PreservesFiniteLimits (F i)]
  [CategoryOfFibrantObjects Q.FullSubcategory]

/-- The path objects `P X` are good: the two end points form a fibration `P X ⟶ X × X`. In
particular both end points are trivial fibrations. The instance argument
`CategoryOfFibrantObjects Q.FullSubcategory` of this and of the following statements is given by
`IsDetectedBy.categoryOfFibrantObjects`. -/
theorem isGood_pathObject (X : Q.FullSubcategory) : (h.pathObject 𝓟 X).IsGood :=
  have := h.preservesLimit_toKan_empty
  ⟨(fibration_p_iff_of_functors h.toKan h.fibration_iff_toKan h.preservesLimit_toKan_cospan _).2
    (h.fibration_toKan_p 𝓟 X)⟩

/-- **Compatibility of the path objects with a fibration.** For a fibration `p : X ⟶ B` between
objects of `Q` the relative end points `P X ⟶ P B ×_(B × B) (X × X)` form a fibration. -/
theorem fibration_relEnds_pathMap {X B : Q.FullSubcategory} (p : X ⟶ B) [Fibration p] :
    Fibration (h.pathMap 𝓟 p).relEnds := by
  have := h.preservesLimit_toKan_empty
  have := (h.fibration_iff_toKan p).1 inferInstance
  refine ((h.pathMap 𝓟 p).fibration_relEnds_iff_of_functors h.toKan h.fibration_iff_toKan
    h.preservesLimit_toKan_cospan).2 fun i => ?_
  refine (((h.pathMap 𝓟 p).map (h.toKan i)).fibration_relEnds_iff_of_iso
    (kanPathMap ((h.toKan i).map p)) (h.isoKanPathObject 𝓟 X i) (h.isoKanPathObject 𝓟 B i)
    (h.isoKanPathObject_hom_p₀ 𝓟 X i) (h.isoKanPathObject_hom_p₁ 𝓟 X i)
    (h.isoKanPathObject_hom_p₀ 𝓟 B i) (h.isoKanPathObject_hom_p₁ 𝓟 B i) ?_).2 inferInstance
  ext : 1
  exact (𝓟.iso i).hom.naturality p.hom

/-- For a fibration `p : X ⟶ B` between objects of `Q` the morphism `P X ⟶ P B` is a fibration. -/
theorem fibration_pathMap_hom {X B : Q.FullSubcategory} (p : X ⟶ B) [Fibration p] :
    Fibration (h.pathMap 𝓟 p).hom :=
  have := h.fibration_relEnds_pathMap 𝓟 p
  inferInstance

/-- **Vertical paths.** Let `p : X ⟶ B` be a fibration between objects of `Q`. The vertical paths
`V = P X ×_(P B) B` are a path object of `p` in the category of the fibrations over `B`. Here `V`
is an arbitrary pull-back of `P X ⟶ P B ⟵ B` in the full subcategory of the objects in `Q`. By
`isPullback_iff_hom` this is the same as a pull-back in `E`. -/
noncomputable def verticalPathObject {X B : Q.FullSubcategory} (p : X ⟶ B) [Fibration p]
    {V : Q.FullSubcategory} {v : V ⟶ (h.pathObject 𝓟 X).P} {b : V ⟶ B}
    (sq : IsPullback v b (h.pathMap 𝓟 p).hom (h.pathObject 𝓟 B).ι) :
    PathObject (FibrantSlice.mk p) :=
  have := h.fibration_relEnds_pathMap 𝓟 p
  (h.pathMap 𝓟 p).verticalPathObject sq

/-- The path object of the vertical paths is good: the two end points form a fibration
`V ⟶ X ×_B X`. -/
theorem isGood_verticalPathObject {X B : Q.FullSubcategory} (p : X ⟶ B) [Fibration p]
    {V : Q.FullSubcategory} {v : V ⟶ (h.pathObject 𝓟 X).P} {b : V ⟶ B}
    (sq : IsPullback v b (h.pathMap 𝓟 p).hom (h.pathObject 𝓟 B).ι) :
    (h.verticalPathObject 𝓟 p sq).IsGood :=
  have := h.fibration_relEnds_pathMap 𝓟 p
  (h.pathMap 𝓟 p).isGood_verticalPathObject sq

section Functoriality

variable {X X' B : Q.FullSubcategory} {p : X ⟶ B} {p' : X' ⟶ B} [Fibration p] [Fibration p']
  {V V' : Q.FullSubcategory} {v : V ⟶ (h.pathObject 𝓟 X).P} {b : V ⟶ B}
  (sq : IsPullback v b (h.pathMap 𝓟 p).hom (h.pathObject 𝓟 B).ι)
  {v' : V' ⟶ (h.pathObject 𝓟 X').P} {b' : V' ⟶ B}
  (sq' : IsPullback v' b' (h.pathMap 𝓟 p').hom (h.pathObject 𝓟 B).ι)
  (f : FibrantSlice.mk p ⟶ FibrantSlice.mk p')

/-- **Functoriality of the vertical paths.** Let `p : X ⟶ B` and `p' : X' ⟶ B` be fibrations between
objects of `Q`. A morphism `f : X ⟶ X'` over `B` induces a morphism of the vertical path objects,
which is compatible with the constant paths and with the end points. -/
noncomputable def verticalPathMap :
    PathMap f (h.verticalPathObject 𝓟 p sq).toPrepathObject
      (h.verticalPathObject 𝓟 p' sq').toPrepathObject :=
  have := h.fibration_relEnds_pathMap 𝓟 p
  have := h.fibration_relEnds_pathMap 𝓟 p'
  (h.pathMap 𝓟 p).verticalPathMap sq (h.pathMap 𝓟 p') sq' (h.pathMap 𝓟 f.hom.left) (by
    ext : 1
    exact (𝓟.functor.map_comp _ _).symm.trans
      (congrArg (fun g => 𝓟.functor.map g.hom) (Over.w f.hom)))

/-- The morphism of the vertical paths is the restriction of the morphism `P X ⟶ P X'`. -/
theorem verticalPathMap_hom_left_comp :
    ((h.verticalPathMap 𝓟 sq sq' f).hom.hom.left : V ⟶ V') ≫ v' =
      v ≫ (h.pathMap 𝓟 f.hom.left).hom :=
  sq'.lift_fst _ _ _

end Functoriality

/-- **Mapping path objects.** For a morphism `u : X ⟶ B` between objects of `Q` the mapping path
object `X ×_(B, p₀) P B`, which is the total space of the value of `mappingPathFunctor` at `u`, is
the pull-back of `u` and `p₀ : P B ⟶ B` in the category `E`. -/
theorem isPullback_mappingPath_hom {X B : Q.FullSubcategory} (u : X ⟶ B)
    [(h.pathObject 𝓟 B).IsGood] :
    IsPullback (mappingPath.r u (h.pathObject 𝓟 B)).hom (mappingPath.path u (h.pathObject 𝓟 B)).hom
      u.hom (𝓟.p₀.app B.obj) :=
  have key (P : PathObject B) [P.IsGood] : Fibration P.p₀ := inferInstance
  have := key (h.pathObject 𝓟 B)
  (h.isPullback_iff_hom.1 (mappingPath.isPullback u (h.pathObject 𝓟 B)).flip).flip

end Paths

end IsDetectedBy

/-! ### Functors with values in Kan complexes -/

section Evaluation

variable (C : Type u') [Category.{v'} C]

/-- The path spaces of functors `X : C ⥤ SSet` are formed objectwise: `(P X)(c) = X(c)^{Δ[1]}`. -/
noncomputable def evaluationPathSpaces :
    PathSpaces fun c : C => (evaluation C SSet.{u}).obj c where
  functor := (Functor.whiskeringRight C _ _).obj (ihom Δ[1])
  ι := {
    app X := {
      app c := constPath (X.obj c)
      naturality _ _ f := (constPath_map (X.map f)).symm }
    naturality X Y f := by
      ext c : 2
      exact (constPath_map (f.app c)).symm }
  p₀ := {
    app X := {
      app c := evalZero (X.obj c)
      naturality _ _ f := map_evalZero (X.map f) }
    naturality X Y f := by
      ext c : 2
      exact map_evalZero (f.app c) }
  p₁ := {
    app X := {
      app c := evalOne (X.obj c)
      naturality _ _ f := map_evalOne (X.map f) }
    naturality X Y f := by
      ext c : 2
      exact map_evalOne (f.app c) }
  ι_p₀ := by
    ext X c : 4
    exact constPath_evalZero
  ι_p₁ := by
    ext X c : 4
    exact constPath_evalOne
  iso c := Iso.refl _
  iso_evalZero c X := Category.id_comp _
  iso_evalOne c X := Category.id_comp _

variable {C}

/-- **Functors with values in Kan complexes.** The functors `X : C ⥤ SSet` such that all `X(c)` are
Kan complexes form a category of fibrant objects, if the fibrations and the weak equivalences are
the objectwise Kan fibrations and the objectwise weak homotopy equivalences. This is an example for
`IsDetectedBy.categoryOfFibrantObjects`, with the evaluation functors. For simplicial sheaves one
takes the stalks and not the sections. -/
theorem IsDetectedBy.categoryOfFibrantObjects_of_evaluation [CategoryWithFibrations (C ⥤ SSet.{u})]
    [CategoryWithWeakEquivalences (C ⥤ SSet.{u})] {Q : ObjectProperty (C ⥤ SSet.{u})}
    (h : IsDetectedBy (fun c : C => (evaluation C SSet.{u}).obj c) Q) :
    CategoryOfFibrantObjects Q.FullSubcategory :=
  h.categoryOfFibrantObjects (evaluationPathSpaces C)

end Evaluation

end GlobalResolutions.WeakHomotopy
