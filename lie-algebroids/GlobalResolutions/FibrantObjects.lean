module

public import Mathlib.AlgebraicTopology.ModelCategory.PathObject
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.PiProd

/-!
# Categories of fibrant objects

The axioms of K. S. Brown, *Abstract homotopy theory and generalized sheaf cohomology*,
Section 1, for a category with two classes of morphisms, the fibrations and the weak equivalences.
The two classes are those of Mathlib's `CategoryWithFibrations` and `CategoryWithWeakEquivalences`.
Theorem 4.2 and Proposition 4.7 of the paper refer to these axioms.

Mathlib's `PathObject X` consists of an object `P`, a weak equivalence `ι : X ⟶ P` and two morphisms
`p₀ p₁ : P ⟶ X` whose compositions with `ι` are the identity. A path object in the sense of Brown is
a **good** path object of Mathlib (`PathObject.IsGood`): in addition the pair
`(p₀, p₁) : P ⟶ X × X` is a fibration.

* `CategoryOfFibrantObjects C`: the axioms.
* `CategoryOfFibrantObjects.hasFiniteProducts` and `CategoryOfFibrantObjects.fibration_pi_π`:
  finite products exist and their projections are fibrations.
* `mappingPath f P`: the mapping path object `X ×_Y P` of a morphism `f : X ⟶ Y` for a good path
  object `P` of `Y`, with the projections `r` to `X` and `path` to `P`, the section `j` of `r` and
  the evaluation `q` at the other end.
* `CategoryOfFibrantObjects.exists_factorization`: the factorization lemma.
* `CategoryOfFibrantObjects.map_mem_of_weakEquivalence`: if a functor sends the trivial fibrations
  to a class which contains the identities and satisfies two out of three, then it sends all weak
  equivalences to this class.
* `CategoryOfFibrantObjects.of_functors`: a category with a terminal object and pull-backs along
  fibrations is a category of fibrant objects if its fibrations and weak equivalences are detected
  by functors to categories of fibrant objects which preserve these limits, and if every object has
  a candidate for a path object which the functors send to good path objects.
* `CategoryOfFibrantObjects.fibration_p_iff_of_functors`: in this situation the good path objects
  are detected by the functors, too.
* `CategoryOfFibrantObjects.fullSubcategory`: a criterion for a full subcategory of a category with
  fibrations and weak equivalences. The fibrations of a full subcategory are defined by the scoped
  instance `categoryWithFibrationsFullSubcategory`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

universe w w' v' v u' u

namespace GlobalResolutions

/-- A **category of fibrant objects** in the sense of K. S. Brown: a category `C` with two classes
of morphisms, the fibrations and the weak equivalences, which satisfy the following axioms. Both
classes contain all identities and are closed under composition. So they are *wide* subcategories
of `C`. They are not full in general: a morphism of `C` need not be a fibration, and it need not be
a weak equivalence. A fibration which is a weak equivalence is called a trivial fibration.

The letters are those of Brown's list of axioms. Brown assumes from the beginning that `C` has
finite products, in particular a terminal object. Here only the terminal object is assumed, and it
is listed under (E). The other finite products exist by (C) and (E), see
`CategoryOfFibrantObjects.hasFiniteProducts`. -/
class CategoryOfFibrantObjects (C : Type u) [Category.{v} C] [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] : Prop where
  /-- (A) Isomorphisms are weak equivalences. -/
  weakEquivalence_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : WeakEquivalence f
  /-- (A) If two of the three morphisms `f`, `g`, `f ≫ g` are weak equivalences, then so is the
  third one. -/
  hasTwoOutOfThreeProperty : (weakEquivalences C).HasTwoOutOfThreeProperty
  /-- (B) Isomorphisms are fibrations. -/
  fibration_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : Fibration f
  /-- (B) The composition of two fibrations is a fibration. -/
  isStableUnderComposition_fibrations : (fibrations C).IsStableUnderComposition
  /-- (C) The pull-back of a fibration along an arbitrary morphism exists. -/
  hasPullback {X Y S : C} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p] : HasPullback p f
  /-- (C) The base change of a fibration is a fibration. -/
  isStableUnderBaseChange_fibrations : (fibrations C).IsStableUnderBaseChange
  /-- (C) The base change of a trivial fibration is a trivial fibration. -/
  isStableUnderBaseChange_trivialFibrations : (trivialFibrations C).IsStableUnderBaseChange
  /-- (E) There is a terminal object. -/
  hasTerminal : HasTerminal C
  /-- (E) The morphism from an object to the terminal object is a fibration. -/
  isFibrant (X : C) : IsFibrant X
  /-- (D) Every object `X` has a path object: there is a factorization `X ⟶ P ⟶ X × X` of the
  diagonal into a weak equivalence `ι` followed by a fibration `(p₀, p₁)`. Here `X × X` is the
  vertex of some product cone. Then the same holds for every product cone, see
  `CategoryOfFibrantObjects.fibration_p_iff`. -/
  exists_pathObject (X : C) : ∃ (P : PathObject X) (c : BinaryFan X X) (hc : IsLimit c),
    Fibration (BinaryFan.IsLimit.lift hc P.p₀ P.p₁)

namespace CategoryOfFibrantObjects

attribute [instance] weakEquivalence_of_isIso hasTwoOutOfThreeProperty fibration_of_isIso
  isStableUnderComposition_fibrations hasPullback isStableUnderBaseChange_fibrations
  isStableUnderBaseChange_trivialFibrations hasTerminal isFibrant

variable {C : Type u} [Category.{v} C] [CategoryWithFibrations C]
  [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C]

/-- The pull-back of an arbitrary morphism along a fibration exists. -/
instance hasPullback' {X Y S : C} (f : X ⟶ S) (p : Y ⟶ S) [Fibration p] : HasPullback f p :=
  hasPullback_symmetry p f

/-- The fibrations contain the identities and are closed under composition. -/
instance isMultiplicative_fibrations : (fibrations C).IsMultiplicative where
  id_mem X := mem_fibrations (𝟙 X)

/-- The weak equivalences contain the identities and are closed under composition. -/
instance isMultiplicative_weakEquivalences : (weakEquivalences C).IsMultiplicative where
  id_mem X := mem_weakEquivalences (𝟙 X)

/-- The weak equivalences are invariant under isomorphisms of arrows. -/
instance respectsIso_weakEquivalences : (weakEquivalences C).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    fun _ _ f (_ : IsIso f) => mem_weakEquivalences f

/-! ### Finite products -/

/-- Two objects have a product, the pull-back over the terminal object. -/
instance hasBinaryProduct (X Y : C) : HasBinaryProduct X Y :=
  ⟨⟨⟨_, isProductOfIsTerminalIsPullback (terminal.from X) (terminal.from Y) _ _
    terminalIsTerminal (pullbackIsPullback (terminal.from X) (terminal.from Y))⟩⟩⟩

/-- A category of fibrant objects has finite products. -/
instance hasFiniteProducts : HasFiniteProducts C :=
  have : HasBinaryProducts C := hasBinaryProducts_of_hasLimit_pair C
  hasFiniteProducts_of_has_binary_and_terminal

/-- The first projection of a product is a fibration, for every product cone. -/
theorem fibration_fst {X Y : C} {c : BinaryFan X Y} (hc : IsLimit c) : Fibration c.fst := by
  rw [fibration_iff]
  exact (fibrations C).of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal hc terminalIsTerminal).flip
    (mem_fibrations (terminal.from Y))

/-- The second projection of a product is a fibration, for every product cone. -/
theorem fibration_snd {X Y : C} {c : BinaryFan X Y} (hc : IsLimit c) : Fibration c.snd := by
  rw [fibration_iff]
  exact (fibrations C).of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal hc terminalIsTerminal)
    (mem_fibrations (terminal.from X))

/-- The projections of a finite product are fibrations. -/
instance fibration_pi_π {J : Type w} [Finite J] (X : J → C) (j : J) : Fibration (Pi.π X j) := by
  classical
  let Z : {i // i = j} → C := fun i => X i.val
  let q : ∏ᶜ X ⟶ ∏ᶜ Z := Pi.map' Subtype.val fun _ => 𝟙 _
  have h₁ : Fibration q := fibration_fst (Pi.binaryFanOfPropIsLimit X fun i => i = j)
  have h₂ : IsIso (Pi.π Z ⟨j, rfl⟩) :=
    ⟨Pi.lift fun i => eqToHom (by rw [i.2] : X j = X i.val), by
      ext ⟨i, rfl⟩
      simp, by simp⟩
  have h₃ : Pi.π X j = q ≫ Pi.π Z ⟨j, rfl⟩ := by simp [q, Z]
  rw [h₃]
  infer_instance

/-- The product of two fibrations is a fibration. -/
instance fibration_prod_map {X X' Y Y' : C} (p : X ⟶ Y) (q : X' ⟶ Y') [Fibration p]
    [Fibration q] : Fibration (prod.map p q) := by
  have h {A B : C} (f : A ⟶ B) [Fibration f] (Z : C) : Fibration (prod.map f (𝟙 Z)) := by
    rw [fibration_iff]
    exact (fibrations C).of_isPullback (IsPullback.of_prod_fst_with_id f Z) (mem_fibrations f)
  have := h p X'
  have := h q Y
  have e : prod.map p q = prod.map p (𝟙 X') ≫
      (prod.braiding Y X').hom ≫ prod.map q (𝟙 Y) ≫ (prod.braiding Y' Y).hom := by
    ext <;> simp
  rw [e]
  infer_instance

/-- Whether the pair of the end points `(p₀, p₁) : P ⟶ X × X` is a fibration does not depend on
the choice of the product `X × X`. -/
theorem fibration_p_iff {X : C} (P : PrepathObject X) {c : BinaryFan X X} (hc : IsLimit c) :
    Fibration P.p ↔ Fibration (BinaryFan.IsLimit.lift hc P.p₀ P.p₁) := by
  rw [fibration_iff, fibration_iff]
  refine (fibrations C).arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) ((prodIsProd X X).conePointUniqueUpToIso hc) ?_)
  refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
  · simp [PrepathObject.p]
  · simp [PrepathObject.p]

/-- Whether the end points of a pre-path object form a fibration is invariant under isomorphisms
which are compatible with the end points. -/
theorem fibration_p_iff_of_iso {X : C} {P P' : PrepathObject X} (e : P.P ≅ P'.P)
    (h₀ : e.hom ≫ P'.p₀ = P.p₀) (h₁ : e.hom ≫ P'.p₁ = P.p₁) : Fibration P.p ↔ Fibration P'.p := by
  have h : e.hom ≫ P'.p = P.p := by ext <;> simp [h₀, h₁]
  rw [fibration_iff, fibration_iff]
  exact (fibrations C).arrow_mk_iso_iff (Arrow.isoMk e (Iso.refl _) (by simp [h]))

/-- Every object `X` has a good path object, that is, a path object in the sense of Brown. Here
`X × X` is the product which Mathlib chooses. -/
theorem exists_isGood (X : C) : ∃ P : PathObject X, P.IsGood := by
  obtain ⟨P, c, hc, h⟩ := exists_pathObject X
  exact ⟨P, ⟨(fibration_p_iff P.toPrepathObject hc).2 h⟩⟩

end CategoryOfFibrantObjects

/-! ### Mapping path objects -/

section MappingPath

open CategoryOfFibrantObjects

variable {C : Type u} [Category.{v} C] [CategoryWithFibrations C]
  [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C]
  {X Y : C} (f : X ⟶ Y) (P : PathObject Y) [P.IsGood]

/-- The **mapping path object** `X ×_(Y, p₀) P` of a morphism `f : X ⟶ Y` for a good path object
`P` of `Y`. One can think of its points as the pairs of a point `x` of `X` and a path in `Y` which
starts at `f x`. -/
noncomputable abbrev mappingPath : C := pullback f P.p₀

namespace mappingPath

/-- The projection `r` of the mapping path object to `X`, which forgets the path. -/
noncomputable def r : mappingPath f P ⟶ X := pullback.fst f P.p₀

/-- The evaluation `q` of the mapping path object at the other end of the path. -/
noncomputable def q : mappingPath f P ⟶ Y := pullback.snd f P.p₀ ≫ P.p₁

/-- The projection of the mapping path object to the path object `P`, which forgets the point
of `X`. -/
noncomputable def path : mappingPath f P ⟶ P.P := pullback.snd f P.p₀

/-- The mapping path object is the pull-back of `f : X ⟶ Y` and `p₀ : P ⟶ Y`. -/
theorem isPullback : IsPullback (r f P) (path f P) f P.p₀ :=
  IsPullback.of_hasPullback f P.p₀

/-- The evaluation `q` is the end point `p₁` of the path. -/
@[reassoc]
theorem path_p₁ : path f P ≫ P.p₁ = q f P := rfl

/-- The section `j` of `r` which adds the constant path at `f x` to a point `x` of `X`. -/
noncomputable def j : X ⟶ mappingPath f P :=
  pullback.lift (𝟙 X) (f ≫ P.ι) (by simp)

/-- The morphism `j` is a section of `r`. -/
@[reassoc (attr := simp)]
theorem j_r : j f P ≫ r f P = 𝟙 X := by simp [j, r]

/-- The composition of `j` and `q` is the given morphism `f`. -/
@[reassoc (attr := simp)]
theorem j_q : j f P ≫ q f P = f := by simp [j, q]

/-- The pair `(r, q)` is the base change of the end points `(p₀, p₁) : P ⟶ Y × Y` along the
morphism `f × 1 : X × Y ⟶ Y × Y`. -/
theorem isPullback_lift : IsPullback (pullback.snd f P.p₀) (prod.lift (r f P) (q f P))
    P.p (prod.map f (𝟙 Y)) := by
  refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := prod.fst) (v₂₂ := prod.fst) ?_ ?_
    (IsPullback.of_prod_fst_with_id f Y).flip
  · simpa [r] using (IsPullback.of_hasPullback f P.p₀).flip
  · ext
    · simp [r, pullback.condition]
    · simp [q]

/-- The pair `(r, q) : X ×_(Y, p₀) P ⟶ X × Y` is a fibration. -/
instance fibration_lift : Fibration (prod.lift (r f P) (q f P)) := by
  rw [fibration_iff]
  exact (fibrations C).of_isPullback (isPullback_lift f P) (mem_fibrations P.p)

/-- The evaluation at the other end is a fibration, for every morphism `f`. -/
instance fibration_q : Fibration (q f P) := by
  rw [← prod.lift_snd (r f P) (q f P)]
  infer_instance

/-- The projection to `X` is a fibration, because it is a base change of `p₀`. -/
instance fibration_r : Fibration (r f P) :=
  inferInstanceAs (Fibration (pullback.fst f P.p₀))

/-- The projection to `X` is a weak equivalence, so it is a trivial fibration. -/
instance weakEquivalence_r : WeakEquivalence (r f P) :=
  inferInstanceAs (WeakEquivalence (pullback.fst f P.p₀))

/-- The section `j` of the trivial fibration `r` is a weak equivalence. -/
instance weakEquivalence_j : WeakEquivalence (j f P) :=
  weakEquivalence_of_postcomp_of_fac (j_r f P)

end mappingPath

end MappingPath

namespace CategoryOfFibrantObjects

variable {C : Type u} [Category.{v} C] [CategoryWithFibrations C]
  [CategoryWithWeakEquivalences C] [CategoryOfFibrantObjects C]

/-- **The factorization lemma** of K. S. Brown. Every morphism `f : X ⟶ Y` of a category of fibrant
objects is the composition of a morphism `j : X ⟶ Z` with a fibration `q : Z ⟶ Y`, where `j` is a
section of a trivial fibration `r : Z ⟶ X`. In particular `j` is a weak equivalence. -/
theorem exists_factorization {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (j : X ⟶ Z) (q : Z ⟶ Y) (r : Z ⟶ X), j ≫ q = f ∧ Fibration q ∧
      j ≫ r = 𝟙 X ∧ Fibration r ∧ WeakEquivalence r ∧ WeakEquivalence j := by
  obtain ⟨P, _⟩ := exists_isGood Y
  exact ⟨mappingPath f P, mappingPath.j f P, mappingPath.q f P, mappingPath.r f P, by simp,
    inferInstance, by simp, inferInstance, inferInstance, inferInstance⟩

/-- **Brown's lemma**. Let `F : C ⥤ D` be a functor on a category of fibrant objects and `W` a class
of morphisms of `D` which contains the identities and satisfies two out of three. If `F` sends the
trivial fibrations to `W`, then `F` sends all weak equivalences to `W`. -/
theorem map_mem_of_weakEquivalence {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    (W : MorphismProperty D) [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    (hF : ∀ {X Y : C} (p : X ⟶ Y) [Fibration p] [WeakEquivalence p], W (F.map p))
    {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] : W (F.map f) := by
  obtain ⟨Z, j, q, r, hf, _, hr, _, _, _⟩ := exists_factorization f
  have : WeakEquivalence q := weakEquivalence_of_precomp_of_fac hf
  have hj : W (F.map j) := by
    refine W.of_postcomp _ (F.map r) (hF r) ?_
    rw [← F.map_comp, hr, F.map_id]
    exact W.id_mem _
  rw [← hf, F.map_comp]
  exact W.comp_mem _ _ hj (hF q)

/-! ### Detection by functors -/

/-- A functor which preserves the terminal object and the pull-back `X ×_⊤ Y` over the terminal
object sends product cones of `X` and `Y` to product cones. -/
noncomputable def isLimitMapProd {C : Type u} [Category.{v} C] [HasTerminal C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [PreservesLimit (Functor.empty.{0} C) F]
    {X Y : C} [PreservesLimit (cospan (terminal.from X) (terminal.from Y)) F] {c : BinaryFan X Y}
    (hc : IsLimit c) : IsLimit (BinaryFan.mk (F.map c.fst) (F.map c.snd)) :=
  have sq : IsPullback c.fst c.snd (terminal.from X) (terminal.from Y) :=
    IsPullback.of_isLimit_binaryFan_of_isTerminal hc terminalIsTerminal
  isProductOfIsTerminalIsPullback (F.map (terminal.from X)) (F.map (terminal.from Y)) _ _
    (terminalIsTerminal.isTerminalObj F _) (sq.map F).isLimit

private theorem map_lift_eq {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) {X : C} {c : BinaryFan X X} (hc : IsLimit c)
    (hc' : IsLimit (BinaryFan.mk (F.map c.fst) (F.map c.snd))) (P : PrepathObject X) :
    F.map (BinaryFan.IsLimit.lift hc P.p₀ P.p₁) =
      BinaryFan.IsLimit.lift hc' (P.map F).p₀ (P.map F).p₁ := by
  refine BinaryFan.IsLimit.hom_ext hc' ?_ ?_
  · refine .trans ?_ (BinaryFan.IsLimit.lift_fst hc' _ _).symm
    exact (F.map_comp _ _).symm.trans
      (congrArg F.map (BinaryFan.IsLimit.lift_fst hc P.p₀ P.p₁))
  · refine .trans ?_ (BinaryFan.IsLimit.lift_snd hc' _ _).symm
    exact (F.map_comp _ _).symm.trans
      (congrArg F.map (BinaryFan.IsLimit.lift_snd hc P.p₀ P.p₁))

/-- **Detection by functors.** Let `F i : C ⥤ D i` be a family of functors to categories of fibrant
objects, and suppose that a morphism of `C` is a fibration, respectively a weak equivalence, if and
only if all `F i` send it to a fibration, respectively to a weak equivalence. Suppose that `C` has a
terminal object and pull-backs along fibrations, that all `F i` preserve these limits, and that
every object `X` of `C` has a pre-path object `(P; p₀, p₁; ι)` whose image under each `F i` is a
good path object of `F i X`. Then `C` is a category of fibrant objects.

The functors are not assumed to preserve other limits, and no condition is imposed on pull-backs
along morphisms which are not fibrations. -/
theorem of_functors {C : Type u} [Category.{v} C] [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] {I : Type w} {D : I → Type u'}
    [∀ i, Category.{v'} (D i)] [∀ i, CategoryWithFibrations (D i)]
    [∀ i, CategoryWithWeakEquivalences (D i)] [∀ i, CategoryOfFibrantObjects (D i)]
    (F : ∀ i, C ⥤ D i)
    (hfib : ∀ {X Y : C} (f : X ⟶ Y), Fibration f ↔ ∀ i, Fibration ((F i).map f))
    (hweq : ∀ {X Y : C} (f : X ⟶ Y), WeakEquivalence f ↔ ∀ i, WeakEquivalence ((F i).map f))
    [HasTerminal C] [∀ i, PreservesLimit (Functor.empty.{0} C) (F i)]
    (hpull : ∀ {X Y S : C} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p], HasPullback p f)
    (hpres : ∀ {X Y S : C} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p] (i : I),
      PreservesLimit (cospan p f) (F i))
    (hpath : ∀ X : C, ∃ P : PrepathObject X, ∀ i,
      WeakEquivalence ((F i).map P.ι) ∧ Fibration (P.map (F i)).p) :
    CategoryOfFibrantObjects C := by
  have hT (i : I) : IsTerminal ((F i).obj (⊤_ C)) := terminalIsTerminal.isTerminalObj (F i) _
  have hfibrant (X : C) : IsFibrant X := (hfib _).2 fun i =>
    (isFibrant_iff_of_isTerminal ((F i).map (terminal.from X)) (hT i)).1 inferInstance
  have hmap {X Y X' Y' : C} {g : X ⟶ Y} {f : Y' ⟶ Y} {f' : X' ⟶ X} {g' : X' ⟶ Y'} [Fibration g]
      (sq : IsPullback f' g' g f) (i : I) :
      IsPullback ((F i).map f') ((F i).map g') ((F i).map g) ((F i).map f) :=
    have := hpres g f i
    sq.map (F i)
  have hcomp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Fibration f) (hg : Fibration g) :
      Fibration (f ≫ g) := (hfib _).2 fun i => by
    have := (hfib f).1 hf i
    have := (hfib g).1 hg i
    rw [(F i).map_comp]
    infer_instance
  exact {
    weakEquivalence_of_isIso f _ := (hweq f).2 fun i => inferInstance
    hasTwoOutOfThreeProperty :=
      { comp_mem f g hf hg := by
          rw [← weakEquivalence_iff, hweq] at hf hg ⊢
          intro i
          have := hf i
          have := hg i
          rw [(F i).map_comp]
          infer_instance
        of_postcomp f g hg hfg := by
          rw [← weakEquivalence_iff, hweq] at hg hfg ⊢
          intro i
          have := hg i
          have := hfg i
          exact weakEquivalence_of_postcomp_of_fac ((F i).map_comp f g).symm
        of_precomp f g hf hfg := by
          rw [← weakEquivalence_iff, hweq] at hf hfg ⊢
          intro i
          have := hf i
          have := hfg i
          exact weakEquivalence_of_precomp_of_fac ((F i).map_comp f g).symm }
    fibration_of_isIso f _ := (hfib f).2 fun i => inferInstance
    isStableUnderComposition_fibrations :=
      ⟨fun f g hf hg => (fibration_iff _).1 (hcomp f g ((fibration_iff _).2 hf)
        ((fibration_iff _).2 hg))⟩
    hasPullback := hpull
    isStableUnderBaseChange_fibrations :=
      { of_isPullback sq hg := by
          rw [← fibration_iff] at hg
          rw [← fibration_iff, hfib]
          intro i
          rw [fibration_iff]
          exact (fibrations (D i)).of_isPullback (hmap sq i) ((hfib _).1 hg i).mem }
    isStableUnderBaseChange_trivialFibrations :=
      { of_isPullback sq hg := by
          rw [mem_trivialFibrations_iff] at hg
          obtain ⟨hg₁, hg₂⟩ := hg
          have h i := (mem_trivialFibrations_iff _).1 ((trivialFibrations (D i)).of_isPullback
            (hmap sq i) ⟨((hfib _).1 hg₁ i).mem, ((hweq _).1 hg₂ i).mem⟩)
          exact (mem_trivialFibrations_iff _).2
            ⟨(hfib _).2 fun i => (h i).1, (hweq _).2 fun i => (h i).2⟩ }
    hasTerminal := inferInstance
    isFibrant := hfibrant
    exists_pathObject X := by
      obtain ⟨P, hP⟩ := hpath X
      have := hpull (terminal.from X) (terminal.from X)
      have sq := IsPullback.of_hasPullback (terminal.from X) (terminal.from X)
      have hc := isProductOfIsTerminalIsPullback _ _ _ _ terminalIsTerminal sq.isLimit
      refine ⟨{ P with weakEquivalence_ι := (hweq _).2 fun i => (hP i).1 }, _, hc,
        (hfib _).2 fun i => ?_⟩
      have := hpres (terminal.from X) (terminal.from X) i
      rw [map_lift_eq (F i) hc (isLimitMapProd (F i) hc)]
      exact (fibration_p_iff (P.map (F i)) _).1 (hP i).2 }

/-- **Detection of good path objects by functors.** In the situation of
`CategoryOfFibrantObjects.of_functors` the end points of a pre-path object `P` form a fibration if
and only if the end points of all images `F i P` form fibrations. -/
theorem fibration_p_iff_of_functors {I : Type w} {D : I → Type u'} [∀ i, Category.{v'} (D i)]
    [∀ i, CategoryWithFibrations (D i)] [∀ i, CategoryWithWeakEquivalences (D i)]
    [∀ i, CategoryOfFibrantObjects (D i)] (F : ∀ i, C ⥤ D i)
    (hfib : ∀ {X Y : C} (f : X ⟶ Y), Fibration f ↔ ∀ i, Fibration ((F i).map f))
    [∀ i, PreservesLimit (Functor.empty.{0} C) (F i)]
    (hpres : ∀ {X Y S : C} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p] (i : I),
      PreservesLimit (cospan p f) (F i)) {X : C} (P : PrepathObject X) :
    Fibration P.p ↔ ∀ i, Fibration (P.map (F i)).p := by
  rw [fibration_p_iff P (prodIsProd X X), hfib]
  refine forall_congr' fun i => ?_
  have := hpres (terminal.from X) (terminal.from X) i
  rw [map_lift_eq (F i) _ (isLimitMapProd (F i) (prodIsProd X X)), ← fibration_p_iff]

end CategoryOfFibrantObjects

/-! ### Full subcategories -/

section FullSubcategory

variable {E : Type u} [Category.{v} E] [CategoryWithFibrations E] {Q : ObjectProperty E}

/-- The fibrations of a full subcategory are the morphisms which are fibrations in the ambient
category. Mathlib has the same convention for the weak equivalences of a full subcategory. -/
scoped instance categoryWithFibrationsFullSubcategory :
    CategoryWithFibrations Q.FullSubcategory where
  fibrations := (fibrations E).inverseImage Q.ι

/-- A morphism of a full subcategory is a fibration if and only if it is one in the ambient
category. -/
theorem fibration_iff_hom {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    Fibration f ↔ Fibration f.hom := by
  simp only [fibration_iff]
  rfl

/-- A fibration of a full subcategory is a fibration in the ambient category. -/
instance fibration_hom {X Y : Q.FullSubcategory} (f : X ⟶ Y) [Fibration f] : Fibration f.hom :=
  (fibration_iff_hom f).1 inferInstance

omit [CategoryWithFibrations E] in
/-- Let `p` and `f` be morphisms of a full subcategory which have in the ambient category a
pull-back whose vertex belongs to the subcategory. Then every pull-back square of `p` and `f` in the
subcategory is a pull-back square in the ambient category. -/
theorem isPullback_hom {W X Y S : Q.FullSubcategory} {a : W ⟶ X} {b : W ⟶ Y} {p : X ⟶ S}
    {f : Y ⟶ S} (sq : IsPullback a b p f) {Z : E} {a' : Z ⟶ X.obj} {b' : Z ⟶ Y.obj}
    (sq' : IsPullback a' b' p.hom f.hom) (hZ : Q Z) :
    IsPullback a.hom b.hom p.hom f.hom := by
  let Z' : Q.FullSubcategory := ⟨Z, hZ⟩
  have sq'' : IsPullback (Q.homMk a' : Z' ⟶ X) (Q.homMk b' : Z' ⟶ Y) p f :=
    IsPullback.of_map_of_faithful Q.ι sq'
  let e := sq''.isoIsPullback _ _ sq
  refine sq'.of_iso (Q.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · exact (Category.comp_id _).trans
      (congrArg InducedCategory.Hom.hom (sq''.isoIsPullback_hom_fst _ _ sq)).symm
  · exact (Category.comp_id _).trans
      (congrArg InducedCategory.Hom.hom (sq''.isoIsPullback_hom_snd _ _ sq)).symm

/-- **A criterion for full subcategories.** Let `E` be a category with fibrations and weak
equivalences, and `Q` a class of objects of `E`. Suppose that
* isomorphisms are fibrations and weak equivalences, fibrations are closed under composition and
  weak equivalences satisfy two out of three;
* `Q` contains a terminal object `T` of `E`, and for `X` in `Q` every morphism `X ⟶ T` is a
  fibration;
* a fibration `p : X ⟶ S` and a morphism `f : Y ⟶ S` between objects of `Q` have a pull-back `Z`
  in `E` which belongs to `Q`, the projection `Z ⟶ Y` is a fibration, and it is a weak equivalence
  if `p` is one;
* every `X` in `Q` has a path object `P` in `Q` whose end points form a fibration `P ⟶ X × X` to
  some product `X × X` which belongs to `Q`.
Then the full subcategory of the objects in `Q` is a category of fibrant objects. -/
theorem CategoryOfFibrantObjects.fullSubcategory [CategoryWithWeakEquivalences E]
    (hfib : ∀ {X Y : E} (f : X ⟶ Y) [IsIso f], Fibration f)
    (hweq : ∀ {X Y : E} (f : X ⟶ Y) [IsIso f], WeakEquivalence f)
    [(fibrations E).IsStableUnderComposition] [(weakEquivalences E).HasTwoOutOfThreeProperty]
    {T : E} (hT : IsTerminal T) (hQT : Q T)
    (hQ : ∀ {X : E} (f : X ⟶ T), Q X → Fibration f)
    (hpull : ∀ {X Y S : E} (p : X ⟶ S) (f : Y ⟶ S) [Fibration p], Q X → Q Y → Q S →
      ∃ (Z : E) (a : Z ⟶ X) (b : Z ⟶ Y), IsPullback a b p f ∧ Q Z ∧ Fibration b ∧
        (WeakEquivalence p → WeakEquivalence b))
    (hpath : ∀ X : E, Q X → ∃ (P : PathObject X) (c : BinaryFan X X) (hc : IsLimit c),
      Q P.P ∧ Q c.pt ∧ Fibration (BinaryFan.IsLimit.lift hc P.p₀ P.p₁)) :
    CategoryOfFibrantObjects Q.FullSubcategory := by
  let T' : Q.FullSubcategory := ⟨T, hQT⟩
  have hT' : IsTerminal T' := IsTerminal.isTerminalOfObj Q.ι _ hT
  have : HasTerminal Q.FullSubcategory := hT'.hasTerminal
  have hiso {X Y : Q.FullSubcategory} (f : X ⟶ Y) [IsIso f] : Fibration f :=
    (fibration_iff_hom f).2 (hfib f.hom)
  have hcomp : (fibrations Q.FullSubcategory).IsStableUnderComposition :=
    inferInstanceAs ((fibrations E).inverseImage Q.ι).IsStableUnderComposition
  have : (fibrations Q.FullSubcategory).RespectsIso :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      fun _ _ f (_ : IsIso f) => (hiso f).mem
  have hbase {X Y X' S : Q.FullSubcategory} {p : X ⟶ S} {f : Y ⟶ S} {a : X' ⟶ X} {b : X' ⟶ Y}
      (sq : IsPullback a b p f) (hp : Fibration p) :
      Fibration b ∧ (WeakEquivalence p → WeakEquivalence b) := by
    obtain ⟨Z, a', b', sq', hZ, h₁, h₂⟩ := hpull p.hom f.hom X.property Y.property S.property
    have h : b.hom = ((isPullback_hom sq sq' hZ).isoIsPullback _ _ sq').hom ≫ b' :=
      (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm
    have := hfib ((isPullback_hom sq sq' hZ).isoIsPullback _ _ sq').hom
    have := hweq ((isPullback_hom sq sq' hZ).isoIsPullback _ _ sq').hom
    refine ⟨(fibration_iff_hom b).2 (by rw [h]; infer_instance), fun hp => ?_⟩
    have := h₂ inferInstance
    exact (weakEquivalence_iff_of_objectProperty _ _).2 (by rw [h]; infer_instance)
  exact {
    weakEquivalence_of_isIso f _ := (weakEquivalence_iff_of_objectProperty _ _).2 (hweq f.hom)
    hasTwoOutOfThreeProperty := inferInstance
    fibration_of_isIso f _ := hiso f
    isStableUnderComposition_fibrations := hcomp
    hasPullback {X Y S} p f _ := by
      obtain ⟨Z, a, b, sq, hZ, _⟩ := hpull p.hom f.hom X.property Y.property S.property
      let Z' : Q.FullSubcategory := ⟨Z, hZ⟩
      have sq' : IsPullback (Q.homMk a : Z' ⟶ _) (Q.homMk b : Z' ⟶ _) p f :=
        IsPullback.of_map_of_faithful Q.ι sq
      exact sq'.hasPullback
    isStableUnderBaseChange_fibrations :=
      ⟨fun sq hp => (hbase sq ((fibration_iff _).2 hp)).1.mem⟩
    isStableUnderBaseChange_trivialFibrations :=
      ⟨fun sq hp => by
        rw [mem_trivialFibrations_iff] at hp ⊢
        exact ⟨(hbase sq hp.1).1, (hbase sq hp.1).2 hp.2⟩⟩
    hasTerminal := inferInstance
    isFibrant X := (isFibrant_iff_of_isTerminal (hT'.from X) hT').2
      ((fibration_iff_hom _).2 (hQ _ X.property))
    exists_pathObject X := by
      obtain ⟨P, c, hc, hP, hc', h⟩ := hpath X.obj X.property
      let Z : Q.FullSubcategory := ⟨c.pt, hc'⟩
      let P' : PathObject X :=
        { __ := P.toPrepathObject.toFullSubcategory hP
          weakEquivalence_ι := (weakEquivalence_iff_of_objectProperty _ _).2 P.weakEquivalence_ι }
      have hZ : IsLimit (BinaryFan.mk (Q.homMk c.fst : Z ⟶ X) (Q.homMk c.snd : Z ⟶ X)) :=
        BinaryFan.isLimitMk (fun s => Q.homMk (BinaryFan.IsLimit.lift hc s.fst.hom s.snd.hom))
          (fun s => by ext; exact BinaryFan.IsLimit.lift_fst hc _ _)
          (fun s => by ext; exact BinaryFan.IsLimit.lift_snd hc _ _)
          (fun s m h₁ h₂ => by
            ext
            refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
            · exact (congrArg InducedCategory.Hom.hom h₁).trans
                (BinaryFan.IsLimit.lift_fst hc _ _).symm
            · exact (congrArg InducedCategory.Hom.hom h₂).trans
                (BinaryFan.IsLimit.lift_snd hc _ _).symm)
      have e : (BinaryFan.IsLimit.lift hZ P'.p₀ P'.p₁).hom =
          BinaryFan.IsLimit.lift hc P.p₀ P.p₁ := by
        refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
        · exact (congrArg InducedCategory.Hom.hom
            (BinaryFan.IsLimit.lift_fst hZ P'.p₀ P'.p₁)).trans
            (BinaryFan.IsLimit.lift_fst hc _ _).symm
        · exact (congrArg InducedCategory.Hom.hom
            (BinaryFan.IsLimit.lift_snd hZ P'.p₀ P'.p₁)).trans
            (BinaryFan.IsLimit.lift_snd hc _ _).symm
      rw [← e] at h
      exact ⟨P', _, hZ, (fibration_iff_hom _).2 h⟩ }

end FullSubcategory

end GlobalResolutions
