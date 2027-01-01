module

public import GlobalResolutions.FibrantObjects
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Slices of a category of fibrant objects, vertical paths and mapping path objects

Let `C` be a category of fibrant objects and `B` an object of `C`. This file contains the general
parts of Proposition 4.7, of the construction of the functor `T_B` after it, and of Theorem 4.8 of
the paper. There `C` is the category of the locally Kan simplicial sheaves, which does not occur
here.

* `FibrantSlice B` is the full subcategory of `Over B` on the fibrations `X ⟶ B`. It is a category
  of fibrant objects (`FibrantSlice.categoryOfFibrantObjects`) with the terminal object `𝟙 B`
  (`FibrantSlice.isTerminalId`), and its products are the fibre products over `B`
  (`FibrantSlice.nonempty_isLimit_binaryFan_iff`).
* `CategoryOfFibrantObjects.weakEquivalence_of_isPullback`: the base change of a weak equivalence
  along a fibration is a weak equivalence.
* `PathMap p PX PB` is a morphism `P X ⟶ P B` of path objects over `p : X ⟶ B`. If `p` is a
  fibration and if the relative end points `P X ⟶ P B ×_(B × B) (X × X)` form a fibration, then the
  vertical paths `P X ×_(P B) B` are a good path object of `p` in the fibrant slice
  (`PathMap.verticalPathObject`, `PathMap.isGood_verticalPathObject`), which is functorial in `p`
  (`PathMap.verticalPathMap`). The condition on the relative end points can be tested with a family
  of functors which detect the fibrations (`PathMap.fibration_relEnds_iff_of_functors`).
* `mappingPathFunctor P : Over B ⥤ FibrantSlice B` replaces an arbitrary morphism `u : X ⟶ B` by the
  fibration `X ×_(B, p₀) P ⟶ B`, where `P` is a good path object of `B`. It preserves and detects
  weak equivalences (`mappingPathFunctor.weakEquivalence_map_iff`). The projection to `X` is a
  natural trivial fibration `mappingPathFunctor.r` in `C`, and its section
  `mappingPathFunctor.j` is a natural weak equivalence over `B`. The value at the terminal object
  `𝟙 B` is weakly equivalent to the terminal object, but it is isomorphic to it only if `p₁` is an
  isomorphism (`mappingPathFunctor.weakEquivalence_isTerminalId_from`,
  `mappingPathFunctor.nonempty_iso_mk_id_iff`).
* The inclusion `FibrantSlice B ⥤ Over B` and the functor of mapping path objects induce
  equivalences of the localizations at the weak equivalences
  (`FibrantSlice.isLocalizedEquivalence`, `mappingPathFunctor.isLocalizedEquivalence`). For the
  infinity-localizations see `FibrantSlice.isInfinityLocalization_comp_iff`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

universe w v' v u' u

namespace GlobalResolutions

open CategoryOfFibrantObjects

variable {C : Type u} [Category.{v} C] [CategoryWithFibrations C]

/-! ### The fibrant slice -/

/-- The **fibrant slice** over an object `B`: the full subcategory of `Over B` whose objects are the
fibrations `X ⟶ B`. The morphisms are all morphisms over `B`. By the conventions for `Over B` and
for full subcategories a morphism of the fibrant slice is a fibration, respectively a weak
equivalence, if the morphism of the total spaces is one, see `FibrantSlice.fibration_iff_left` and
`FibrantSlice.weakEquivalence_iff_left`. -/
abbrev FibrantSlice (B : C) : Type max u v :=
  ((fibrations C).overObj (X := B)).FullSubcategory

namespace FibrantSlice

variable {B : C}

/-- A fibration `p : X ⟶ B` as an object of the fibrant slice. -/
abbrev mk {X : C} (p : X ⟶ B) [Fibration p] : FibrantSlice B :=
  ⟨Over.mk p, mem_fibrations p⟩

/-- The structure morphism `X ⟶ B` of an object of the fibrant slice is a fibration. -/
instance fibration_hom (X : FibrantSlice B) : Fibration X.obj.hom :=
  (fibration_iff _).2 X.property

/-- A morphism of the fibrant slice is a fibration if and only if the morphism of the total
spaces is one. -/
theorem fibration_iff_left {X Y : FibrantSlice B} (f : X ⟶ Y) :
    Fibration f ↔ Fibration f.hom.left := by
  rw [fibration_iff_hom, fibrations_over_iff]

/-- A morphism of the fibrant slice is a weak equivalence if and only if the morphism of the
total spaces is one. -/
theorem weakEquivalence_iff_left [CategoryWithWeakEquivalences C] {X Y : FibrantSlice B}
    (f : X ⟶ Y) : WeakEquivalence f ↔ WeakEquivalence f.hom.left := by
  rw [weakEquivalence_iff_of_objectProperty, weakEquivalences_over_iff]

/-- A square in the fibrant slice is a pull-back square if the square of the total spaces is one. -/
theorem isPullback_of_left {W X Y S : FibrantSlice B} {a : W ⟶ X} {b : W ⟶ Y} {p : X ⟶ S}
    {f : Y ⟶ S} (sq : IsPullback a.hom.left b.hom.left p.hom.left f.hom.left) :
    IsPullback a b p f :=
  (IsPullback.of_map_of_faithful (Over.forget B) sq).of_map_of_faithful
    ((fibrations C).overObj (X := B)).ι

variable [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C]

/-- A fibre product over `B` is a product in `Over B`. -/
noncomputable def isLimitOver {W X Y : Over B} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a.left b.left X.hom Y.hom) : IsLimit (BinaryFan.mk a b) :=
  isProductOfIsTerminalIsPullback (Over.mkIdTerminal.from X) (Over.mkIdTerminal.from Y) a b
    Over.mkIdTerminal
    (IsPullback.of_map_of_faithful (Over.forget B) (by simpa using sq)).isLimit

private theorem exists_pullback {X Y S : Over B} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p]
    (hY : Fibration Y.hom) :
    ∃ (Z : Over B) (a : Z ⟶ X) (b : Z ⟶ Y), IsPullback a b p f ∧ Fibration Z.hom ∧ Fibration b ∧
      (WeakEquivalence p → WeakEquivalence b) := by
  have sq := IsPullback.of_hasPullback p.left f.left
  let Z : Over B := Over.mk (pullback.snd p.left f.left ≫ Y.hom)
  let a : Z ⟶ X := Over.homMk (pullback.fst p.left f.left) (by
    simp only [Z, Over.mk_hom]
    rw [← Over.w p, ← Over.w f, reassoc_of% sq.w])
  let b : Z ⟶ Y := Over.homMk (pullback.snd p.left f.left) rfl
  refine ⟨Z, a, b, IsPullback.of_map_of_faithful (Over.forget B) sq,
    inferInstanceAs (Fibration (pullback.snd p.left f.left ≫ Y.hom)),
    (fibrations_over_iff B b).2 (inferInstanceAs (Fibration (pullback.snd p.left f.left))),
    fun _ => (weakEquivalences_over_iff B b).2
      (inferInstanceAs (WeakEquivalence (pullback.snd p.left f.left)))⟩

/-- **The slice of a category of fibrant objects.** The fibrations `X ⟶ B` over a fixed object `B`,
with the fibrations and the weak equivalences of the total spaces, form a category of fibrant
objects. The total space of a pull-back is the pull-back of the total spaces. -/
instance categoryOfFibrantObjects (B : C) : CategoryOfFibrantObjects (FibrantSlice B) := by
  have : (fibrations (Over B)).IsStableUnderComposition := by
    rw [fibrations_over_def, MorphismProperty.over_eq_inverseImage]
    infer_instance
  refine CategoryOfFibrantObjects.fullSubcategory
    (fun f _ => (fibrations_over_iff B f).2 inferInstance)
    (fun f _ => (weakEquivalences_over_iff B f).2 inferInstance) Over.mkIdTerminal
    (mem_fibrations (𝟙 B)) (fun {X} f hX => ?_) (fun p f _ _ hY _ => ?_) (fun X hX => ?_)
  · rw [fibrations_over_iff, show f.left = X.hom by simpa using Over.w f]
    exact (fibration_iff _).2 hX
  · obtain ⟨Z, a, b, sq, hZ, h₁, h₂⟩ := exists_pullback p f ((fibration_iff _).2 hY)
    exact ⟨Z, a, b, sq, hZ.mem, h₁, h₂⟩
  · have : Fibration X.hom := (fibration_iff _).2 hX
    -- factor the diagonal of `X` over `B` into a weak equivalence and a fibration
    obtain ⟨Z, j, q, _, hq, _, _, _, _, _⟩ :=
      exists_factorization (pullback.lift (𝟙 X.left) (𝟙 X.left) rfl : X.left ⟶ pullback X.hom X.hom)
    let D : Over B := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
    let a : D ⟶ X := Over.homMk (pullback.fst X.hom X.hom) rfl
    let b : D ⟶ X := Over.homMk (pullback.snd X.hom X.hom) pullback.condition.symm
    have hD : IsLimit (BinaryFan.mk a b) := isLimitOver (IsPullback.of_hasPullback X.hom X.hom)
    let q' : Over.mk (q ≫ D.hom) ⟶ D := Over.homMk q rfl
    have hj : j ≫ q ≫ pullback.fst X.hom X.hom = 𝟙 _ := by rw [reassoc_of% hq]; simp
    have hj' : j ≫ q ≫ pullback.snd X.hom X.hom = 𝟙 _ := by rw [reassoc_of% hq]; simp
    let P : PathObject X :=
      { P := Over.mk (q ≫ D.hom)
        p₀ := q' ≫ a
        p₁ := q' ≫ b
        ι := Over.homMk j (by simp [D, reassoc_of% hj])
        ι_p₀ := by ext; exact hj
        ι_p₁ := by ext; exact hj'
        weakEquivalence_ι := (weakEquivalences_over_iff B _).2 (by assumption) }
    have hP : BinaryFan.IsLimit.lift hD P.p₀ P.p₁ = q' :=
      BinaryFan.IsLimit.hom_ext hD (BinaryFan.IsLimit.lift_fst hD _ _)
        (BinaryFan.IsLimit.lift_snd hD _ _)
    refine ⟨P, _, hD, mem_fibrations (q ≫ pullback.fst X.hom X.hom ≫ X.hom),
      mem_fibrations (pullback.fst X.hom X.hom ≫ X.hom), ?_⟩
    rw [hP]
    exact (fibrations_over_iff B q').2 (by assumption)

/-- The identity of `B` is a terminal object of the fibrant slice over `B`. -/
noncomputable def isTerminalId (B : C) : IsTerminal (mk (𝟙 B)) :=
  IsTerminal.isTerminalOfObj ((fibrations C).overObj (X := B)).ι _ Over.mkIdTerminal

/-- The morphism from a fibration `X ⟶ B` to the terminal object `𝟙 B` is the fibration
itself. -/
@[simp]
theorem isTerminalId_from_left (X : FibrantSlice B) :
    ((isTerminalId B).from X).hom.left = X.obj.hom := by
  simpa using Over.w ((isTerminalId B).from X).hom

/-- Pull-backs along fibrations in the fibrant slice are computed in `C`: a square in the fibrant
slice is a pull-back square if and only if the square of the total spaces is one. -/
theorem isPullback_iff_left {W X Y S : FibrantSlice B} {a : W ⟶ X} {b : W ⟶ Y} {p : X ⟶ S}
    {f : Y ⟶ S} [Fibration p] :
    IsPullback a b p f ↔ IsPullback a.hom.left b.hom.left p.hom.left f.hom.left := by
  refine ⟨fun sq => ?_, isPullback_of_left⟩
  obtain ⟨Z, a', b', sq', hZ, _⟩ := exists_pullback p.hom f.hom (fibration_hom Y)
  exact (isPullback_hom sq sq' hZ.mem).map (Over.forget B)

/-- **The products of the fibrant slice are the fibre products over `B`.** -/
theorem nonempty_isLimit_binaryFan_iff {W X Y : FibrantSlice B} (a : W ⟶ X) (b : W ⟶ Y) :
    Nonempty (IsLimit (BinaryFan.mk a b)) ↔
      IsPullback a.hom.left b.hom.left X.obj.hom Y.obj.hom := by
  have : Fibration ((isTerminalId B).from X) := by
    rw [fibration_iff_left, isTerminalId_from_left]
    infer_instance
  have h := isPullback_iff_left (a := a) (b := b) (p := (isTerminalId B).from X)
    (f := (isTerminalId B).from Y)
  rw [isTerminalId_from_left, isTerminalId_from_left] at h
  rw [← h]
  exact ⟨fun ⟨hc⟩ => IsPullback.of_isLimit_binaryFan_of_isTerminal hc (isTerminalId B),
    fun sq => ⟨isProductOfIsTerminalIsPullback _ _ a b (isTerminalId B) sq.isLimit⟩⟩

end FibrantSlice

/-! ### Base change of weak equivalences -/

namespace CategoryOfFibrantObjects

variable [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C]

/-- The base change along a morphism `w : A ⟶ B`, as the functor which sends a fibration `X ⟶ B` to
the object `X ×_B A`. -/
@[implicit_reducible]
private noncomputable def baseChange {A B : C} (w : A ⟶ B) : FibrantSlice B ⥤ C where
  obj X := pullback X.obj.hom w
  map {X Y} f := pullback.lift (pullback.fst X.obj.hom w ≫ f.hom.left) (pullback.snd X.obj.hom w)
    (by rw [Category.assoc, Over.w f.hom, pullback.condition])
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

private theorem baseChange_map_fst {A B : C} (w : A ⟶ B) {X Y : FibrantSlice B} (f : X ⟶ Y) :
    (baseChange w).map f ≫ pullback.fst Y.obj.hom w = pullback.fst X.obj.hom w ≫ f.hom.left :=
  pullback.lift_fst _ _ _

/-- The base change along `w : A ⟶ B` sends the weak equivalences between fibrations over `B` to
weak equivalences. By Brown's lemma it suffices to consider the trivial fibrations. -/
private theorem weakEquivalence_baseChange_map {A B : C} (w : A ⟶ B) {X Y : FibrantSlice B}
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence ((baseChange w).map f) := by
  rw [weakEquivalence_iff]
  refine map_mem_of_weakEquivalence (baseChange w) (weakEquivalences C) (fun {X Y} p _ _ => ?_) f
  have : Fibration p.hom.left := (FibrantSlice.fibration_iff_left p).1 inferInstance
  have : WeakEquivalence p.hom.left := (FibrantSlice.weakEquivalence_iff_left p).1 inferInstance
  have h : (baseChange w).map p ≫ pullback.snd Y.obj.hom w = pullback.snd X.obj.hom w :=
    pullback.lift_snd _ _ _
  have sq : IsPullback (pullback.fst X.obj.hom w) ((baseChange w).map p) p.hom.left
      (pullback.fst Y.obj.hom w) := by
    refine IsPullback.of_bot ?_ (baseChange_map_fst w p).symm
      (IsPullback.of_hasPullback Y.obj.hom w)
    rw [h, Over.w p.hom]
    exact IsPullback.of_hasPullback _ _
  exact ((mem_trivialFibrations_iff _).1
    ((trivialFibrations C).of_isPullback sq (mem_trivialFibrations p.hom.left))).2.mem

/-- The base change of a section `j` of a trivial fibration `r : Z ⟶ A` along a fibration
`p : E ⟶ Z` is a weak equivalence. -/
private theorem weakEquivalence_fst_of_section {E Z A : C} (p : E ⟶ Z) [Fibration p] (j : A ⟶ Z)
    (r : Z ⟶ A) [Fibration r] [WeakEquivalence r] (h : j ≫ r = 𝟙 A) :
    WeakEquivalence (pullback.fst p j) := by
  -- the graph `s` of `p` is a weak equivalence from `E` to `E ×_A Z`, and it is a morphism over `Z`
  let s : E ⟶ pullback (p ≫ r) r := pullback.lift (𝟙 E) p (by simp)
  have hs : s ≫ pullback.fst (p ≫ r) r = 𝟙 E := pullback.lift_fst _ _ _
  have hs' : s ≫ pullback.snd (p ≫ r) r = p := pullback.lift_snd _ _ _
  have hs'' : WeakEquivalence s := weakEquivalence_of_postcomp_of_fac hs
  let s' : FibrantSlice.mk p ⟶ FibrantSlice.mk (pullback.snd (p ≫ r) r) :=
    ObjectProperty.homMk (Over.homMk s hs')
  have : WeakEquivalence s' := (FibrantSlice.weakEquivalence_iff_left _).2 hs''
  have hj : WeakEquivalence ((baseChange j).map s') := weakEquivalence_baseChange_map j s'
  -- its base change along `j` is the morphism in question, because `(E ×_A Z) ×_Z A = E`
  have sq : IsPullback (pullback.fst (pullback.snd (p ≫ r) r) j ≫ pullback.fst (p ≫ r) r)
      (pullback.snd (pullback.snd (p ≫ r) r) j) (p ≫ r) (𝟙 A) := by
    rw [← h]
    exact (IsPullback.of_hasPullback (pullback.snd (p ≫ r) r) j).paste_horiz
      (IsPullback.of_hasPullback (p ≫ r) r)
  have := sq.isIso_fst_of_isIso
  have h₁ : (baseChange j).map s' ≫ pullback.fst (pullback.snd (p ≫ r) r) j =
    pullback.fst p j ≫ s := baseChange_map_fst j s'
  have h₂ : (baseChange j).map s' ≫ pullback.fst (pullback.snd (p ≫ r) r) j ≫
      pullback.fst (p ≫ r) r = pullback.fst p j := by
    rw [reassoc_of% h₁, hs, Category.comp_id]
  rw [← h₂]
  infer_instance

/-- **The base change of a weak equivalence along a fibration is a weak equivalence.** In the
pull-back square `E' = E ×_B A` the morphism `p : E ⟶ B` is a fibration and `u : A ⟶ B` is a weak
equivalence. Then `E' ⟶ E` is a weak equivalence. In the language of model categories this property
is called right properness. By the factorization lemma it suffices to consider trivial fibrations
and sections of trivial fibrations. -/
theorem weakEquivalence_of_isPullback {E' E A B : C} {a : E' ⟶ E} {b : E' ⟶ A} {p : E ⟶ B}
    {u : A ⟶ B} (sq : IsPullback a b p u) [Fibration p] [WeakEquivalence u] :
    WeakEquivalence a := by
  obtain ⟨Z, j, q, r, rfl, _, hr, _, _, _⟩ := exists_factorization u
  have : WeakEquivalence q := weakEquivalence_of_precomp_of_fac (f := j) (fg := j ≫ q) rfl
  have := weakEquivalence_fst_of_section (pullback.snd p q) j r hr
  have sq' := (IsPullback.of_hasPullback (pullback.snd p q) j).paste_horiz
    (IsPullback.of_hasPullback p q)
  rw [← sq.isoIsPullback_hom_fst _ _ sq']
  infer_instance

end CategoryOfFibrantObjects

/-! ### Vertical paths -/

/-- Let `PX` and `PB` be pre-path objects of `X` and `B`, and let `p : X ⟶ B` be a morphism. A
**morphism of path objects over `p`** is a morphism `P X ⟶ P B` which is compatible with the
constant paths and with both end points. If the path objects are mapping spaces
`P X = X^{Δ[1]}` and `P B = B^{Δ[1]}`, this is the composition of a path in `X` with `p`. -/
structure PathMap {X B : C} (p : X ⟶ B) (PX : PrepathObject X) (PB : PrepathObject B) where
  /-- The morphism `P X ⟶ P B`. -/
  hom : PX.P ⟶ PB.P
  /-- The image of the constant path at `x` is the constant path at `p x`. -/
  ι_hom : PX.ι ≫ hom = p ≫ PB.ι
  /-- The image of a path from `x₀` to `x₁` starts at `p x₀`. -/
  hom_p₀ : hom ≫ PB.p₀ = PX.p₀ ≫ p
  /-- The image of a path from `x₀` to `x₁` ends at `p x₁`. -/
  hom_p₁ : hom ≫ PB.p₁ = PX.p₁ ≫ p

namespace PathMap

attribute [reassoc] ι_hom hom_p₀ hom_p₁

/-- The image of a morphism of path objects under a functor. -/
@[simps]
def map {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {X B : C} {p : X ⟶ B} {PX : PrepathObject X}
    {PB : PrepathObject B} (φ : PathMap p PX PB) : PathMap (F.map p) (PX.map F) (PB.map F) where
  hom := F.map φ.hom
  ι_hom := (F.map_comp _ _).symm.trans ((congrArg F.map φ.ι_hom).trans (F.map_comp _ _))
  hom_p₀ := (F.map_comp _ _).symm.trans ((congrArg F.map φ.hom_p₀).trans (F.map_comp _ _))
  hom_p₁ := (F.map_comp _ _).symm.trans ((congrArg F.map φ.hom_p₁).trans (F.map_comp _ _))

variable [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C] {X B : C} {p : X ⟶ B}

section

variable {PX : PrepathObject X} {PB : PrepathObject B} [Fibration p] (φ : PathMap p PX PB)

/-- The **relative end points** `P X ⟶ P B ×_(B × B) (X × X)`. This morphism sends a path in `X` to
its image in `B` and to its two end points in `X`. -/
noncomputable def relEnds : PX.P ⟶ pullback PB.p (prod.map p p) :=
  pullback.lift φ.hom PX.p (by ext <;> simp [φ.hom_p₀, φ.hom_p₁])

/-- The first component of the relative end points is the image of a path in `B`. -/
@[reassoc (attr := simp)]
theorem relEnds_fst : φ.relEnds ≫ pullback.fst PB.p (prod.map p p) = φ.hom :=
  pullback.lift_fst _ _ _

/-- The second component of the relative end points is the pair of the end points in `X`. -/
@[reassoc (attr := simp)]
theorem relEnds_snd : φ.relEnds ≫ pullback.snd PB.p (prod.map p p) = PX.p :=
  pullback.lift_snd _ _ _

/-- Whether the relative end points form a fibration can be tested with arbitrary products `X × X`
and `B × B` and with an arbitrary pull-back `E` of `P B ⟶ B × B ⟵ X × X`. -/
theorem fibration_relEnds_iff {c : BinaryFan X X} (hc : IsLimit c) {d : BinaryFan B B}
    (hd : IsLimit d) {E : C} {π : E ⟶ PB.P} {e : E ⟶ c.pt} {q : PB.P ⟶ d.pt} {m : c.pt ⟶ d.pt}
    (sq : IsPullback π e q m) (hq₀ : q ≫ d.fst = PB.p₀) (hq₁ : q ≫ d.snd = PB.p₁)
    (hm₀ : m ≫ d.fst = c.fst ≫ p) (hm₁ : m ≫ d.snd = c.snd ≫ p) {l : PX.P ⟶ E}
    (hl : l ≫ π = φ.hom) (hl₀ : l ≫ e ≫ c.fst = PX.p₀) (hl₁ : l ≫ e ≫ c.snd = PX.p₁) :
    Fibration φ.relEnds ↔ Fibration l := by
  let i : X ⨯ X ≅ c.pt := (prodIsProd X X).conePointUniqueUpToIso hc
  let j : B ⨯ B ≅ d.pt := (prodIsProd B B).conePointUniqueUpToIso hd
  have hi₀ : i.hom ≫ c.fst = prod.fst :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ hc ⟨WalkingPair.left⟩
  have hi₁ : i.hom ≫ c.snd = prod.snd :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ hc ⟨WalkingPair.right⟩
  have hj₀ : j.hom ≫ d.fst = prod.fst :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ hd ⟨WalkingPair.left⟩
  have hj₁ : j.hom ≫ d.snd = prod.snd :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ hd ⟨WalkingPair.right⟩
  have h₁ : PB.p ≫ j.hom = q := by
    refine BinaryFan.IsLimit.hom_ext hd ?_ ?_
    · rw [Category.assoc, hj₀, PrepathObject.p_fst, hq₀]
    · rw [Category.assoc, hj₁, PrepathObject.p_snd, hq₁]
  have h₂ : prod.map p p ≫ j.hom = i.hom ≫ m := by
    refine BinaryFan.IsLimit.hom_ext hd ?_ ?_
    · rw [Category.assoc, Category.assoc, hj₀, hm₀, prod.map_fst, reassoc_of% hi₀]
    · rw [Category.assoc, Category.assoc, hj₁, hm₁, prod.map_snd, reassoc_of% hi₁]
  have sq' : IsPullback (pullback.fst PB.p (prod.map p p))
      (pullback.snd PB.p (prod.map p p) ≫ i.hom) q m :=
    (IsPullback.of_hasPullback PB.p (prod.map p p)).of_iso (Iso.refl _) (Iso.refl _) i j
      (by simp) (by simp) (by simp [h₁]) (by simp [h₂])
  have h : φ.relEnds ≫ (sq'.isoIsPullback _ _ sq).hom = l := by
    refine sq.hom_ext (by simp [hl]) (BinaryFan.IsLimit.hom_ext hc ?_ ?_)
    · simp [hi₀, hl₀]
    · simp [hi₁, hl₁]
  rw [fibration_iff, fibration_iff]
  exact (fibrations C).arrow_mk_iso_iff (Arrow.isoMk (Iso.refl _) (sq'.isoIsPullback _ _ sq)
    (by simp [h]))

/-- Whether the relative end points form a fibration is invariant under isomorphisms of the path
objects of `X` and of `B` which are compatible with the end points and with the morphisms
`P X ⟶ P B`. -/
theorem fibration_relEnds_iff_of_iso {PX' : PrepathObject X} {PB' : PrepathObject B}
    (φ' : PathMap p PX' PB') (eX : PX.P ≅ PX'.P) (eB : PB.P ≅ PB'.P)
    (hX₀ : eX.hom ≫ PX'.p₀ = PX.p₀) (hX₁ : eX.hom ≫ PX'.p₁ = PX.p₁)
    (hB₀ : eB.hom ≫ PB'.p₀ = PB.p₀) (hB₁ : eB.hom ≫ PB'.p₁ = PB.p₁)
    (h : φ.hom ≫ eB.hom = eX.hom ≫ φ'.hom) :
    Fibration φ.relEnds ↔ Fibration φ'.relEnds := by
  have hB : eB.inv ≫ PB.p = PB'.p := by
    rw [Iso.inv_comp_eq]
    ext <;> simp [hB₀, hB₁]
  have sq : IsPullback (pullback.fst PB'.p (prod.map p p) ≫ eB.inv)
      (pullback.snd PB'.p (prod.map p p)) PB.p (prod.map p p) :=
    (IsPullback.of_hasPullback PB'.p (prod.map p p)).of_iso (Iso.refl _) eB.symm (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp [hB]) (by simp)
  rw [φ.fibration_relEnds_iff (prodIsProd X X) (prodIsProd B B) sq (PB.p_fst) (PB.p_snd)
    (prod.map_fst p p) (prod.map_snd p p) (l := eX.hom ≫ φ'.relEnds) (by simp [← reassoc_of% h])
    (by simp [hX₀]) (by simp [hX₁]), fibration_iff, fibration_iff]
  exact (fibrations C).cancel_left_of_respectsIso eX.hom φ'.relEnds

/-- If the relative end points form a fibration, then `P X ⟶ P B` is a fibration. -/
instance fibration_hom [Fibration φ.relEnds] : Fibration φ.hom := by
  rw [← φ.relEnds_fst]
  infer_instance

/-- **Detection of the compatibility with a fibration by functors.** In the situation of
`CategoryOfFibrantObjects.of_functors` the relative end points of a morphism `φ` of path objects
over a fibration `p` form a fibration if and only if the relative end points of all images of `φ`
form fibrations. -/
theorem fibration_relEnds_iff_of_functors {I : Type w} {D : I → Type u'}
    [∀ i, Category.{v'} (D i)] [∀ i, CategoryWithFibrations (D i)]
    [∀ i, CategoryWithWeakEquivalences (D i)] [∀ i, CategoryOfFibrantObjects (D i)]
    (F : ∀ i, C ⥤ D i)
    (hfib : ∀ {X Y : C} (f : X ⟶ Y), Fibration f ↔ ∀ i, Fibration ((F i).map f))
    [∀ i, PreservesLimit (Functor.empty.{0} C) (F i)]
    (hpres : ∀ {X Y S : C} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p] (i : I),
      PreservesLimit (cospan p f) (F i)) [∀ i, Fibration ((F i).map p)] :
    Fibration φ.relEnds ↔ ∀ i, Fibration (φ.map (F i)).relEnds := by
  rw [hfib]
  refine forall_congr' fun i => ?_
  have := hpres (terminal.from X) (terminal.from X) i
  have := hpres (terminal.from B) (terminal.from B) i
  have := hpres (prod.map p p) PB.p i
  have h {U V W : C} {f : U ⟶ V} {g : V ⟶ W} {k : U ⟶ W} (h : f ≫ g = k) :
      (F i).map f ≫ (F i).map g = (F i).map k := by rw [← (F i).map_comp, h]
  exact ((φ.map (F i)).fibration_relEnds_iff (isLimitMapProd (F i) (prodIsProd X X))
    (isLimitMapProd (F i) (prodIsProd B B))
    ((IsPullback.of_hasPullback PB.p (prod.map p p)).flip.map (F i)).flip
    (h PB.p_fst) (h PB.p_snd) ((h (prod.map_fst p p)).trans ((F i).map_comp _ _))
    ((h (prod.map_snd p p)).trans ((F i).map_comp _ _)) (l := (F i).map φ.relEnds)
    (h φ.relEnds_fst) ((congrArg _ (h rfl)).trans (h (by simp)))
    ((congrArg _ (h rfl)).trans (h (by simp)))).symm

end

variable {PX : PathObject X} {PB : PathObject B} [Fibration p]
  (φ : PathMap p PX.toPrepathObject PB.toPrepathObject) [Fibration φ.relEnds]

include φ in
/-- If the relative end points form a fibration and `P B` is a good path object, then `P X` is a
good path object. In particular both of its end points are trivial fibrations. -/
theorem isGood [PB.IsGood] : PX.IsGood := ⟨by rw [← φ.relEnds_snd]; infer_instance⟩

variable {V : C} {v : V ⟶ PX.P} {b : V ⟶ B} (sq : IsPullback v b φ.hom PB.ι)

omit [Fibration φ.relEnds] in
include sq in
/-- The square which exhibits the end points of a vertical path as a base change of the relative
end points. -/
private theorem isPullback_relEnds {l : V ⟶ pullback p p}
    (h₀ : l ≫ pullback.fst p p = v ≫ PX.p₀) (h₁ : l ≫ pullback.snd p p = v ≫ PX.p₁) :
    IsPullback v l φ.relEnds (pullback.lift (pullback.fst p p ≫ p ≫ PB.ι)
      (prod.lift (pullback.fst p p) (pullback.snd p p)) (by
        ext <;> simp [pullback.condition])) := by
  have hb : v ≫ PX.p₀ ≫ p = b := by rw [← φ.hom_p₀, sq.w_assoc, PB.ι_p₀, Category.comp_id]
  refine IsPullback.mk' ?_ (fun W f g h₂ _ => sq.hom_ext h₂ ?_) (fun W t x h => ?_)
  · ext
    · simp [reassoc_of% h₀, reassoc_of% hb, sq.w]
    · simp [h₀]
    · simp [h₁]
  · rw [← hb, reassoc_of% h₂]
  · have h₂ := h =≫ pullback.fst _ _
    have h₃ := (h =≫ pullback.snd _ _) =≫ prod.fst
    have h₄ := (h =≫ pullback.snd _ _) =≫ prod.snd
    simp only [Category.assoc, relEnds_fst, relEnds_snd, pullback.lift_fst, pullback.lift_snd,
      PrepathObject.p_fst, PrepathObject.p_snd, prod.lift_fst, prod.lift_snd] at h₂ h₃ h₄
    refine ⟨sq.lift t (x ≫ pullback.fst p p ≫ p) (by simpa using h₂), by simp, ?_⟩
    ext
    · simp [h₀, h₃]
    · simp [h₁, h₄]

/-- **Vertical paths.** Let `p : X ⟶ B` be a fibration, let `P X` and `P B` be path objects with a
morphism `P X ⟶ P B` over `p`, and suppose that the relative end points
`P X ⟶ P B ×_(B × B) (X × X)` form a fibration. The object `V = P X ×_(P B) B` of the vertical
paths consists of the paths in `X` whose image in `B` is constant. With the projection to `B`, the
constant paths and the end points it is a path object of `p` in the fibrant slice over `B`.

Here `V` is an arbitrary pull-back of `P X ⟶ P B ⟵ B`. It is not assumed that `P X` and `P B` are
good path objects. If the end points of `P B` form a fibration `P B ⟶ B × B`, then `P X` is good,
too, see `PathMap.isGood`.

The constant paths `X ⟶ V` are a weak equivalence because their composition with `V ⟶ P X` is one
and because `V ⟶ P X` is the base change of `B ⟶ P B` along the fibration `P X ⟶ P B`. -/
noncomputable def verticalPathObject : PathObject (FibrantSlice.mk p) where
  P := ⟨Over.mk b, (fibrations C).of_isPullback sq (mem_fibrations φ.hom)⟩
  p₀ := ObjectProperty.homMk (Over.homMk (v ≫ PX.p₀) (by
    simp [← φ.hom_p₀, sq.w_assoc]))
  p₁ := ObjectProperty.homMk (Over.homMk (v ≫ PX.p₁) (by
    simp [← φ.hom_p₁, sq.w_assoc]))
  ι := ObjectProperty.homMk (Over.homMk (sq.lift PX.ι p φ.ι_hom) (by simp))
  ι_p₀ := by ext; simp
  ι_p₁ := by ext; simp
  weakEquivalence_ι := by
    have : WeakEquivalence v := weakEquivalence_of_isPullback sq
    have : WeakEquivalence (sq.lift PX.ι p φ.ι_hom) :=
      weakEquivalence_of_postcomp_of_fac (sq.lift_fst PX.ι p φ.ι_hom)
    exact (FibrantSlice.weakEquivalence_iff_left _).2 this

/-- The vertical path object is a good path object: the two end points `V ⟶ X ×_B X` form a
fibration. They are the base change of the relative end points along the morphism
`X ×_B X ⟶ P B ×_(B × B) (X × X)` which sends `(x, x')` to the constant path at `p x = p x'` and
the pair `(x, x')`. -/
instance isGood_verticalPathObject : (φ.verticalPathObject sq).IsGood := by
  let D : FibrantSlice B := FibrantSlice.mk (pullback.fst p p ≫ p)
  let d₀ : D ⟶ FibrantSlice.mk p := ObjectProperty.homMk (Over.homMk (pullback.fst p p) rfl)
  let d₁ : D ⟶ FibrantSlice.mk p :=
    ObjectProperty.homMk (Over.homMk (pullback.snd p p) pullback.condition.symm)
  obtain ⟨hD⟩ := (FibrantSlice.nonempty_isLimit_binaryFan_iff d₀ d₁).2
    (IsPullback.of_hasPullback p p)
  refine ⟨(fibration_p_iff _ hD).2 ((FibrantSlice.fibration_iff_left _).2 ?_)⟩
  refine (fibration_iff _).2 ((fibrations C).of_isPullback
    (φ.isPullback_relEnds sq ?_ ?_) (mem_fibrations φ.relEnds))
  · exact congrArg (fun f => f.hom.left) (BinaryFan.IsLimit.lift_fst hD
      (φ.verticalPathObject sq).p₀ (φ.verticalPathObject sq).p₁)
  · exact congrArg (fun f => f.hom.left) (BinaryFan.IsLimit.lift_snd hD
      (φ.verticalPathObject sq).p₀ (φ.verticalPathObject sq).p₁)

/-- A morphism over `B` to the object `V` of the vertical paths is determined by its composition
with the morphism `V ⟶ P X`. -/
theorem verticalPathObject_hom_ext {W : FibrantSlice B}
    {g g' : W ⟶ (φ.verticalPathObject sq).P}
    (h : (g.hom.left : W.obj.left ⟶ V) ≫ v = (g'.hom.left : W.obj.left ⟶ V) ≫ v) : g = g' := by
  ext
  exact sq.hom_ext h ((Over.w g.hom).trans (Over.w g'.hom).symm)

section Functoriality

variable {X' : C} {p' : X' ⟶ B} [Fibration p'] {PX' : PathObject X'}
  (φ' : PathMap p' PX'.toPrepathObject PB.toPrepathObject) [Fibration φ'.relEnds]
  {V' : C} {v' : V' ⟶ PX'.P} {b' : V' ⟶ B} (sq' : IsPullback v' b' φ'.hom PB.ι)
  {f : FibrantSlice.mk p ⟶ FibrantSlice.mk p'}
  (ψ : PathMap f.hom.left PX.toPrepathObject PX'.toPrepathObject) (h : ψ.hom ≫ φ'.hom = φ.hom)

/-- **Functoriality of the vertical paths.** Let `p : X ⟶ B` and `p' : X' ⟶ B` be fibrations with
path objects as in `PathMap.verticalPathObject`, and let `f : X ⟶ X'` be a morphism over `B`. A
morphism of path objects `P X ⟶ P X'` over `f` which is compatible with the morphisms to `P B`
restricts to a morphism of the vertical path objects over `f`. -/
noncomputable def verticalPathMap :
    PathMap f (φ.verticalPathObject sq).toPrepathObject
      (φ'.verticalPathObject sq').toPrepathObject :=
  have w : (v ≫ ψ.hom) ≫ φ'.hom = b ≫ PB.ι := by rw [Category.assoc, h, sq.w]
  { hom := ObjectProperty.homMk (Over.homMk (sq'.lift (v ≫ ψ.hom) b w) (sq'.lift_snd _ _ _))
    ι_hom := by
      ext
      change sq.lift PX.ι p φ.ι_hom ≫ sq'.lift (v ≫ ψ.hom) b w =
        f.hom.left ≫ sq'.lift PX'.ι p' φ'.ι_hom
      have hf : f.hom.left ≫ p' = p := Over.w f.hom
      exact sq'.hom_ext (by simp [ψ.ι_hom]) (by simp [hf])
    hom_p₀ := by
      ext
      change sq'.lift (v ≫ ψ.hom) b w ≫ v' ≫ PX'.p₀ = (v ≫ PX.p₀) ≫ f.hom.left
      rw [sq'.lift_fst_assoc, Category.assoc, Category.assoc, ψ.hom_p₀]
    hom_p₁ := by
      ext
      change sq'.lift (v ≫ ψ.hom) b w ≫ v' ≫ PX'.p₁ = (v ≫ PX.p₁) ≫ f.hom.left
      rw [sq'.lift_fst_assoc, Category.assoc, Category.assoc, ψ.hom_p₁] }

/-- The morphism of the vertical paths is the restriction of the morphism `P X ⟶ P X'`. This
determines it by `PathMap.verticalPathObject_hom_ext`. -/
theorem verticalPathMap_hom_left_comp :
    ((φ.verticalPathMap sq φ' sq' ψ h).hom.hom.left : V ⟶ V') ≫ v' = v ≫ ψ.hom :=
  sq'.lift_fst _ _ _

end Functoriality

end PathMap

/-! ### The functor of mapping path objects -/

section MappingPathFunctor

variable [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C] {B : C}
  (P : PathObject B) [P.IsGood]

/-- The **functor of mapping path objects** `T_B : Over B ⥤ FibrantSlice B` for a good path object
`P` of `B`. It is defined for all morphisms `u : X ⟶ B`, which need not be fibrations, and sends
`u` to the fibration `X ×_(B, p₀) P ⟶ B` which is given by the other end point `p₁`. A morphism
`v : X ⟶ Y` over `B` is sent to `(v, 1)`. -/
noncomputable def mappingPathFunctor : Over B ⥤ FibrantSlice B where
  obj X := FibrantSlice.mk (mappingPath.q X.hom P)
  map {X Y} f := ObjectProperty.homMk (Over.homMk
    (pullback.lift (pullback.fst X.hom P.p₀ ≫ f.left) (pullback.snd X.hom P.p₀)
      (by simp [pullback.condition])) (by simp [mappingPath.q]))
  map_id X := by
    ext
    simp
  map_comp f g := by
    ext
    refine pullback.hom_ext ?_ ?_ <;> simp

namespace mappingPathFunctor

/-- The projection `r : T_B(u) ⟶ X`, as a natural transformation between functors from `Over B` to
`C`. It is not a morphism over `B` in general: the morphism `T_B(u) ⟶ B` is given by the end point
`p₁`, and `u ∘ r` is given by the end point `p₀`, see `mappingPathFunctor.r_app_comp_hom`. -/
noncomputable def r : mappingPathFunctor P ⋙ ((fibrations C).overObj (X := B)).ι ⋙ Over.forget B ⟶
    Over.forget B where
  app X := mappingPath.r X.hom P
  naturality X Y f := by simp [mappingPathFunctor, mappingPath.r]

/-- The composition of `r` with `u : X ⟶ B` is the end point `p₀` of the path, not the end point
`p₁` which gives the morphism `T_B(u) ⟶ B`. -/
theorem r_app_comp_hom (X : Over B) :
    (r P).app X ≫ X.hom = pullback.snd X.hom P.p₀ ≫ P.p₀ :=
  pullback.condition

/-- The projection `r : T_B(u) ⟶ X` is a fibration. -/
instance fibration_r_app (X : Over B) : Fibration ((r P).app X) :=
  mappingPath.fibration_r X.hom P

/-- The projection `r : T_B(u) ⟶ X` is a weak equivalence, so it is a trivial fibration. -/
instance weakEquivalence_r_app (X : Over B) : WeakEquivalence ((r P).app X) :=
  mappingPath.weakEquivalence_r X.hom P

/-- The section `j : (X, u) ⟶ T_B(u)` of `r`, which is given by the constant paths. It is a morphism
over `B`, and it is natural in `(X, u)`. -/
noncomputable def j : 𝟭 (Over B) ⟶ mappingPathFunctor P ⋙ ((fibrations C).overObj (X := B)).ι where
  app X := Over.homMk (mappingPath.j X.hom P) (mappingPath.j_q X.hom P)
  naturality X Y f := by
    ext
    refine pullback.hom_ext ?_ ?_ <;> simp [mappingPathFunctor, mappingPath.j]

/-- The morphism `j` is a section of `r`. -/
@[reassoc (attr := simp)]
theorem j_app_left_r_app (X : Over B) : ((j P).app X).left ≫ (r P).app X = 𝟙 X.left :=
  mappingPath.j_r X.hom P

/-- The section `j : (X, u) ⟶ T_B(u)` is a weak equivalence in `Over B`. -/
instance weakEquivalence_j_app (X : Over B) : WeakEquivalence ((j P).app X) :=
  (weakEquivalences_over_iff B _).2 (mappingPath.weakEquivalence_j X.hom P)

/-- **The functor `T_B` preserves and detects weak equivalences.** Let `f : X ⟶ Y` be a morphism
over `B`. Then `T_B(f)` is a weak equivalence of the fibrant slice if and only if `f` is a weak
equivalence of `Over B`. In both categories this means that the morphism of the total spaces is a
weak equivalence of `C`. -/
theorem weakEquivalence_map_iff {X Y : Over B} (f : X ⟶ Y) :
    WeakEquivalence ((mappingPathFunctor P).map f) ↔ WeakEquivalence f := by
  have h : ((mappingPathFunctor P).map f).hom.left ≫ (r P).app Y = (r P).app X ≫ f.left :=
    (r P).naturality f
  rw [FibrantSlice.weakEquivalence_iff_left, weakEquivalences_over_iff,
    ← weakEquivalence_precomp_iff ((r P).app X) f.left, ← h]
  exact (weakEquivalence_postcomp_iff _ _).symm

/-- The weak equivalences of `Over B` are the morphisms which `T_B` sends to weak equivalences. -/
theorem inverseImage_weakEquivalences :
    (weakEquivalences (FibrantSlice B)).inverseImage (mappingPathFunctor P) =
      weakEquivalences (Over B) := by
  ext X Y f
  rw [MorphismProperty.inverseImage_iff, ← weakEquivalence_iff, ← weakEquivalence_iff]
  exact weakEquivalence_map_iff P f

/-- **The general part of Theorem 4.8 of the paper.** Let `G : D ⥤ Over B` be a functor which sends
a class `W` of morphisms of `D` to weak equivalences. Then the composition of `G` with the functor
`T_B` of mapping path objects, with values in the fibrations over `B`, sends `W` to weak
equivalences.

In the paper the objects of `D` are the geometric `L∞`-algebroids `E` over a manifold `M`, and `G`
sends `E` to the morphism `u_E : I(E) ⟶ B_M` from its integration. This functor is not constructed
here. -/
theorem le_inverseImage_comp {D : Type u'} [Category.{v'} D] (W : MorphismProperty D)
    (G : D ⥤ Over B) (hG : W ≤ (weakEquivalences (Over B)).inverseImage G) :
    W ≤ (weakEquivalences (FibrantSlice B)).inverseImage (G ⋙ mappingPathFunctor P) := by
  intro X Y f hf
  have h := hG f hf
  rw [← inverseImage_weakEquivalences P] at h
  exact h

/-- The restriction of `j` to the fibrant slice: a natural transformation from the identity of the
fibrant slice to the restriction of `T_B`. -/
noncomputable def jFibrant :
    𝟭 (FibrantSlice B) ⟶ ((fibrations C).overObj (X := B)).ι ⋙ mappingPathFunctor P where
  app X := ObjectProperty.homMk ((j P).app X.obj)
  naturality X Y f := by
    ext : 1
    exact (j P).naturality f.hom

/-- The restriction of `j` to the fibrant slice is a weak equivalence. -/
instance weakEquivalence_jFibrant_app (X : FibrantSlice B) :
    WeakEquivalence ((jFibrant P).app X) :=
  (weakEquivalence_iff_of_objectProperty _ _).2 (weakEquivalence_j_app P X.obj)

/-- **The image of the terminal object.** The functor `T_B` sends the terminal object `𝟙 B` of
`Over B` to an object which is weakly equivalent to the terminal object `𝟙 B` of the fibrant slice:
the morphism to the terminal object is a weak equivalence. -/
theorem weakEquivalence_isTerminalId_from : WeakEquivalence
    ((FibrantSlice.isTerminalId B).from ((mappingPathFunctor P).obj (Over.mk (𝟙 B)))) := by
  rw [FibrantSlice.weakEquivalence_iff_left, FibrantSlice.isTerminalId_from_left]
  have h : WeakEquivalence (mappingPath.q (𝟙 B) P) :=
    weakEquivalence_of_precomp_of_fac (mappingPath.j_q (𝟙 B) P)
  exact h

/-- The object `T_B(𝟙 B)` is isomorphic to the terminal object `𝟙 B` of the fibrant slice if and
only if the end point `p₁ : P ⟶ B` is an isomorphism. Indeed, up to the isomorphism
`B ×_(B, p₀) P ≅ P`, the object `T_B(𝟙 B)` is the path object `P` with the morphism `p₁` to `B`. -/
theorem nonempty_iso_mk_id_iff :
    Nonempty ((mappingPathFunctor P).obj (Over.mk (𝟙 B)) ≅ FibrantSlice.mk (𝟙 B)) ↔
      IsIso P.p₁ := by
  constructor
  · rintro ⟨e⟩
    have hq : (e.hom.hom.left : mappingPath (𝟙 B) P ⟶ B) = pullback.snd (𝟙 B) P.p₀ ≫ P.p₁ :=
      (Category.comp_id _).symm.trans (Over.w e.hom.hom)
    have : IsIso (pullback.snd (𝟙 B) P.p₀ ≫ P.p₁) := by
      rw [← hq]
      exact inferInstanceAs
        (IsIso ((((fibrations C).overObj (X := B)).ι ⋙ Over.forget B).map e.hom))
    exact IsIso.of_isIso_comp_left (pullback.snd (𝟙 B) P.p₀) P.p₁
  · intro _
    let i : mappingPath (𝟙 B) P ≅ B := asIso (pullback.snd (𝟙 B) P.p₀ ≫ P.p₁)
    exact ⟨ObjectProperty.isoMk _ (Over.isoMk i (Category.comp_id _))⟩

/-- The functor `T_B` as a morphism of categories with weak equivalences. -/
@[simps, implicit_reducible]
noncomputable def localizerMorphism :
    LocalizerMorphism (weakEquivalences (Over B)) (weakEquivalences (FibrantSlice B)) where
  functor := mappingPathFunctor P
  map := (inverseImage_weakEquivalences P).ge

end mappingPathFunctor

variable (B) in
/-- The inclusion of the fibrant slice into `Over B` as a morphism of categories with weak
equivalences. -/
@[simps, implicit_reducible]
def FibrantSlice.localizerMorphism :
    LocalizerMorphism (weakEquivalences (FibrantSlice B)) (weakEquivalences (Over B)) where
  functor := ((fibrations C).overObj (X := B)).ι
  map := le_rfl

/-- **The slice and the fibrant slice have the same localization.** The inclusion of the fibrant
slice into `Over B` induces an equivalence between the categories which one obtains by inverting
the weak equivalences. An inverse is induced by the functor `T_B` of mapping path objects, because
`j` is a natural weak equivalence on both categories. This is a statement on the ordinary
localizations. For the localizations as infinity-categories see
`FibrantSlice.isInfinityLocalization_comp_iff`. -/
instance FibrantSlice.isLocalizedEquivalence (B : C) :
    (FibrantSlice.localizerMorphism B).IsLocalizedEquivalence := by
  obtain ⟨P, _⟩ := exists_isGood B
  exact LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit _
    (mappingPathFunctor.localizerMorphism P) (mappingPathFunctor.jFibrant P)
    (mappingPathFunctor.j P) (fun X => mem_weakEquivalences ((mappingPathFunctor.jFibrant P).app X))
    (fun X => mem_weakEquivalences ((mappingPathFunctor.j P).app X))

/-- The functor `T_B` of mapping path objects induces an equivalence between the localizations of
`Over B` and of the fibrant slice at the weak equivalences. -/
instance mappingPathFunctor.isLocalizedEquivalence :
    (mappingPathFunctor.localizerMorphism P).IsLocalizedEquivalence :=
  LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit _
    (FibrantSlice.localizerMorphism B) (mappingPathFunctor.j P) (mappingPathFunctor.jFibrant P)
    (fun X => mem_weakEquivalences ((mappingPathFunctor.j P).app X))
    (fun X => mem_weakEquivalences ((mappingPathFunctor.jFibrant P).app X))

end MappingPathFunctor

end GlobalResolutions
