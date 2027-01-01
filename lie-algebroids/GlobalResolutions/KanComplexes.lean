module

public import GlobalResolutions.KanFibrations
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

/-!
# The Kan complexes as a category of fibrant objects

The Kan complexes, with the Kan fibrations and the weak homotopy equivalences, form a category of
fibrant objects in the sense of K. S. Brown. The category of the Kan complexes is Mathlib's full
subcategory `FibrantObject SSet` of the category of simplicial sets. Its morphisms are all maps; the
fibrations and the weak equivalences are two classes of maps, which contain all identities.

* `universalPath`, `toPath`, `evalZero`, `evalOne`, `constPath`: the path space `X^{Δ[1]}` of a
  simplicial set. Maps `W ⟶ X^{Δ[1]}` are the same as homotopies `W × Δ[1] ⟶ X`.
* `rlp_evalZero`, `rlp_evalOne`, `fibration_lift_evalZero_evalOne`: for a Kan complex `X` the two
  evaluations `X^{Δ[1]} ⟶ X` are trivial fibrations, and the pair of them is a Kan fibration.
* `categoryOfFibrantObjects`: the Kan complexes form a category of fibrant objects. Its weak
  equivalences are the simplicial homotopy equivalences
  (`weakEquivalence_iff_isHomotopyEquivalence`). This is a scoped instance. It is available after
  `open SSet.modelCategoryQuillen GlobalResolutions GlobalResolutions.WeakHomotopy`; the namespace
  `GlobalResolutions` contains the fibrations of full subcategories.
* `kanPathObject`, `isGood_kanPathObject`, `kanPathObject_mem_trivialFibrations`, `kanPathMap`: the
  functorial path objects `X^{Δ[1]}`.
* `fibration_relEnds_kanPathMap`: for a Kan fibration `X ⟶ B` between Kan complexes the relative end
  points `X^{Δ[1]} ⟶ B^{Δ[1]} ×_(B × B) (X × X)` form a Kan fibration.
* `verticalPathObject`, `isGood_verticalPathObject`, `verticalPathMap`: the vertical paths
  `X^{Δ[1]} ×_(B^{Δ[1]}) B` are a functorial path object in the category of the Kan fibrations over
  `B`, which is a category of fibrant objects by `FibrantSlice.categoryOfFibrantObjects`.
* `exists_isEmpty_mappingPathFunctor_iso`: for the functor `T_B` of mapping path objects the object
  `T_B(𝟙 B)` need not be isomorphic to the terminal object `𝟙 B` of the slice.
* `isWeakHomotopyEquivalence_iff_exists_lift`: a map of Kan complexes is a weak homotopy equivalence
  if and only if it has the right lifting property for the boundary inclusions up to a homotopy
  relative to the boundary.

These statements are about simplicial sets, not about simplicial sheaves. So Theorem 4.2 and
Proposition 4.7 of the paper are proved here for simplicial sets instead of simplicial sheaves. A
category in which fibrations and weak equivalences are detected by a family of functors to the
category of Kan complexes is treated by `CategoryOfFibrantObjects.of_functors`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace GlobalResolutions.WeakHomotopy

open CylinderLifting

/-! ### Path spaces -/

section PathSpace

variable {W W' X Y B : SSet.{u}}

variable (X) in
/-- The evaluation `X^{Δ[1]} × Δ[1] ⟶ X`. It is the universal homotopy with values in `X`. -/
noncomputable def universalPath : (ihom Δ[1]).obj X ⊗ Δ[1] ⟶ X :=
  (β_ _ _).hom ≫ (ihom.ev Δ[1]).app X

/-- The map `W ⟶ X^{Δ[1]}` which corresponds to a homotopy `H : W × Δ[1] ⟶ X`. -/
noncomputable def toPath (H : W ⊗ Δ[1] ⟶ X) : W ⟶ (ihom Δ[1]).obj X :=
  MonoidalClosed.curry ((β_ Δ[1] W).hom ≫ H)

/-- The homotopy which corresponds to a map `f : W ⟶ X^{Δ[1]}`, in terms of the universal
homotopy and in terms of the adjunction. -/
@[reassoc]
theorem whiskerRight_universalPath (f : W ⟶ (ihom Δ[1]).obj X) :
    f ▷ Δ[1] ≫ universalPath X = (β_ W Δ[1]).hom ≫ MonoidalClosed.uncurry f := by
  rw [MonoidalClosed.uncurry_eq]
  rfl

/-- The homotopy which corresponds to the map `toPath H` is `H`. -/
@[reassoc (attr := simp)]
theorem toPath_universalPath (H : W ⊗ Δ[1] ⟶ X) : toPath H ▷ Δ[1] ≫ universalPath X = H := by
  rw [whiskerRight_universalPath, toPath, MonoidalClosed.uncurry_curry]
  rfl

/-- Two maps to `X^{Δ[1]}` agree if the corresponding homotopies agree. -/
theorem toPath_ext {f g : W ⟶ (ihom Δ[1]).obj X}
    (h : f ▷ Δ[1] ≫ universalPath X = g ▷ Δ[1] ≫ universalPath X) : f = g := by
  rw [whiskerRight_universalPath, whiskerRight_universalPath, cancel_epi] at h
  exact MonoidalClosed.uncurry_injective h

/-- The universal homotopy is natural in `X`. -/
@[reassoc (attr := simp)]
theorem map_universalPath (p : X ⟶ B) :
    (ihom Δ[1]).map p ▷ Δ[1] ≫ universalPath B = universalPath X ≫ p := by
  rw [whiskerRight_universalPath, universalPath, MonoidalClosed.uncurry_eq, ihom.ev_naturality,
    Category.assoc]

variable (X) in
/-- The evaluation `X^{Δ[1]} ⟶ X` of a path at the vertex `0`. -/
noncomputable def evalZero : (ihom Δ[1]).obj X ⟶ X := ι₀ ≫ universalPath X

variable (X) in
/-- The evaluation `X^{Δ[1]} ⟶ X` of a path at the vertex `1`. -/
noncomputable def evalOne : (ihom Δ[1]).obj X ⟶ X := ι₁ ≫ universalPath X

variable (X) in
/-- The map `X ⟶ X^{Δ[1]}` which sends a point to the constant path. -/
noncomputable def constPath : X ⟶ (ihom Δ[1]).obj X := toPath (fst X Δ[1])

/-- The composition of `f : W ⟶ X^{Δ[1]}` with the evaluation at `0` is the start of the
corresponding homotopy. -/
@[reassoc]
theorem comp_evalZero (f : W ⟶ (ihom Δ[1]).obj X) :
    f ≫ evalZero X = ι₀ ≫ f ▷ Δ[1] ≫ universalPath X := by
  rw [evalZero, ι₀_comp_assoc]

/-- The composition of `f : W ⟶ X^{Δ[1]}` with the evaluation at `1` is the end of the
corresponding homotopy. -/
@[reassoc]
theorem comp_evalOne (f : W ⟶ (ihom Δ[1]).obj X) :
    f ≫ evalOne X = ι₁ ≫ f ▷ Δ[1] ≫ universalPath X := by
  rw [evalOne, ι₁_comp_assoc]

@[reassoc (attr := simp)]
theorem toPath_evalZero (H : W ⊗ Δ[1] ⟶ X) : toPath H ≫ evalZero X = ι₀ ≫ H := by
  rw [comp_evalZero, toPath_universalPath]

@[reassoc (attr := simp)]
theorem toPath_evalOne (H : W ⊗ Δ[1] ⟶ X) : toPath H ≫ evalOne X = ι₁ ≫ H := by
  rw [comp_evalOne, toPath_universalPath]

/-- The evaluation at the vertex `0` is natural in `X`. -/
@[reassoc]
theorem map_evalZero (p : X ⟶ B) : (ihom Δ[1]).map p ≫ evalZero B = evalZero X ≫ p := by
  rw [comp_evalZero, map_universalPath, evalZero, Category.assoc]

/-- The evaluation at the vertex `1` is natural in `X`. -/
@[reassoc]
theorem map_evalOne (p : X ⟶ B) : (ihom Δ[1]).map p ≫ evalOne B = evalOne X ≫ p := by
  rw [comp_evalOne, map_universalPath, evalOne, Category.assoc]

/-- The constant paths are natural in `X`. -/
@[reassoc]
theorem constPath_map (p : X ⟶ B) : constPath X ≫ (ihom Δ[1]).map p = p ≫ constPath B := by
  apply toPath_ext
  simp [constPath]

@[reassoc (attr := simp)]
theorem constPath_evalZero : constPath X ≫ evalZero X = 𝟙 X := by
  simp [constPath]

@[reassoc (attr := simp)]
theorem constPath_evalOne : constPath X ≫ evalOne X = 𝟙 X := by
  simp [constPath]

/-- Let `X` be a Kan complex. The evaluation of the paths in `X` at the vertex `0` has the right
lifting property for all monomorphisms, so it is a trivial fibration. -/
theorem rlp_evalZero (X : SSet.{u}) [KanComplex X] :
    (MorphismProperty.monomorphisms SSet).rlp (evalZero X) := by
  intro A W i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, h₁, h₂, _⟩ := exists_lift_zero (i := i) (p := terminal.from X)
    (a ▷ Δ[1] ≫ universalPath X) b (terminal.from _) (by rw [← sq.w, comp_evalZero])
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact ⟨⟨⟨toPath l, toPath_ext (by rw [comp_whiskerRight_assoc, toPath_universalPath, h₁]),
    by rw [toPath_evalZero, h₂]⟩⟩⟩

/-- Let `X` be a Kan complex. The evaluation of the paths in `X` at the vertex `1` has the right
lifting property for all monomorphisms, so it is a trivial fibration. -/
theorem rlp_evalOne (X : SSet.{u}) [KanComplex X] :
    (MorphismProperty.monomorphisms SSet).rlp (evalOne X) := by
  intro A W i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, h₁, h₂, _⟩ := exists_lift_one (i := i) (p := terminal.from X)
    (a ▷ Δ[1] ≫ universalPath X) b (terminal.from _) (by rw [← sq.w, comp_evalOne])
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact ⟨⟨⟨toPath l, toPath_ext (by rw [comp_whiskerRight_assoc, toPath_universalPath, h₁]),
    by rw [toPath_evalOne, h₂]⟩⟩⟩

/-- A map with the right lifting property for all anodyne extensions is a Kan fibration. -/
theorem fibration_of_rlp_anodyneExtensions {p : X ⟶ Y} (hp : anodyneExtensions.rlp p) :
    Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  exact MorphismProperty.antitone_rlp (MorphismProperty.le_llp_rlp J) p hp

/-- **The end points of paths.** For a Kan complex `X` the pair of the evaluations
`X^{Δ[1]} ⟶ X × X` is a Kan fibration. -/
scoped instance fibration_lift_evalZero_evalOne (X : SSet.{u}) [KanComplex X] :
    Fibration (lift (evalZero X) (evalOne X)) := by
  refine fibration_of_rlp_anodyneExtensions fun A W i hi => ⟨fun {a b} sq => ?_⟩
  have h₀ := sq.w =≫ fst X X
  have h₁ := sq.w =≫ snd X X
  rw [Category.assoc, Category.assoc, lift_fst] at h₀
  rw [Category.assoc, Category.assoc, lift_snd] at h₁
  obtain ⟨l, h₂, h₃, h₄, _⟩ := exists_lift_ends_of_anodyne hi (p := terminal.from X)
    (a ▷ Δ[1] ≫ universalPath X) (b ≫ fst X X) (b ≫ snd X X) (terminal.from _)
    (by rw [← h₀, comp_evalZero]) (by rw [← h₁, comp_evalOne])
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact ⟨⟨⟨toPath l, toPath_ext (by rw [comp_whiskerRight_assoc, toPath_universalPath, h₂]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [h₃]) (by simp [h₄])⟩⟩⟩

/-- **The relative end points of paths.** Let `p : X ⟶ B` be a Kan fibration, and let `E` be the
pull-back of `B^{Δ[1]} ⟶ B × B ⟵ X × X`. So a point of `E` is a path in `B` together with lifts of
its two end points to `X`. The map `X^{Δ[1]} ⟶ E` is a Kan fibration. -/
theorem fibration_of_isPullback_ends (p : X ⟶ B) [Fibration p] {E : SSet.{u}}
    {π : E ⟶ (ihom Δ[1]).obj B} {e : E ⟶ X ⊗ X}
    (sq : IsPullback π e (lift (evalZero B) (evalOne B)) (p ⊗ₘ p)) {l : (ihom Δ[1]).obj X ⟶ E}
    (hl : l ≫ π = (ihom Δ[1]).map p) (hl' : l ≫ e = lift (evalZero X) (evalOne X)) :
    Fibration l := by
  refine fibration_of_rlp_anodyneExtensions fun A W i hi => ⟨fun {a b} s => ?_⟩
  have h₀ := s.w =≫ e ≫ fst X X
  have h₁ := s.w =≫ e ≫ snd X X
  have h₂ := s.w =≫ π
  simp only [Category.assoc, reassoc_of% hl', lift_fst, lift_snd, hl] at h₀ h₁ h₂
  have h₃ := (b ≫ π) ≫= lift_fst (evalZero B) (evalOne B)
  have h₄ := (b ≫ π) ≫= lift_snd (evalZero B) (evalOne B)
  rw [Category.assoc, sq.w_assoc, tensorHom_fst] at h₃
  rw [Category.assoc, sq.w_assoc, tensorHom_snd] at h₄
  obtain ⟨l', h₅, h₆, h₇, h₈⟩ := exists_lift_ends_of_anodyne hi (p := p)
    (a ▷ Δ[1] ≫ universalPath X) (b ≫ e ≫ fst X X) (b ≫ e ≫ snd X X)
    ((b ≫ π) ▷ Δ[1] ≫ universalPath B)
    (by rw [← h₀, comp_evalZero]) (by rw [← h₁, comp_evalOne])
    (by rw [← comp_whiskerRight_assoc, ← h₂, comp_whiskerRight_assoc, map_universalPath,
      Category.assoc])
    (by rw [← comp_evalZero, ← h₃, Category.assoc, Category.assoc])
    (by rw [← comp_evalOne, ← h₄, Category.assoc, Category.assoc])
  refine ⟨⟨⟨toPath l', toPath_ext (by rw [comp_whiskerRight_assoc, toPath_universalPath, h₅]),
    sq.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩⟩⟩
  · rw [Category.assoc, hl]
    apply toPath_ext
    rw [comp_whiskerRight_assoc, map_universalPath, toPath_universalPath_assoc, h₈]
  · simp [reassoc_of% hl', h₆]
  · simp [reassoc_of% hl', h₇]

/-- **The path object `X^{Δ[1]}`** of a Kan complex `X`, with the constant paths
`X ⟶ X^{Δ[1]}` and the evaluations at the two vertices of `Δ[1]`. The constant paths are a weak
homotopy equivalence because they are a section of a trivial fibration. -/
noncomputable def pathObject (X : SSet.{u}) [KanComplex X] : PathObject X where
  P := (ihom Δ[1]).obj X
  p₀ := evalZero X
  p₁ := evalOne X
  ι := constPath X
  ι_p₀ := constPath_evalZero
  ι_p₁ := constPath_evalOne
  weakEquivalence_ι := (weakEquivalence_iff_isWeakHomotopyEquivalence _).2 (.of_postcomp
    (isHomotopyEquivalence_of_rlp (rlp_evalZero X)).isWeakHomotopyEquivalence
    (by rw [constPath_evalZero]; exact .of_isIso _))

end PathSpace

/-! ### Kan complexes form a category of fibrant objects -/

/-- The base change of a Kan fibration is a Kan fibration. -/
scoped instance isStableUnderBaseChange_fibrations :
    (fibrations SSet.{u}).IsStableUnderBaseChange := by
  rw [fibrations_eq]
  infer_instance

/-- The product of two Kan complexes is a Kan complex. -/
scoped instance kanComplex_tensorObj (X Y : SSet.{u}) [KanComplex X] [KanComplex Y] :
    KanComplex (X ⊗ Y) := by
  have h := IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct X Y)
    terminalIsTerminal
  have : Fibration (fst X Y) := (HomotopicalAlgebra.fibration_iff _).2
    (MorphismProperty.of_isPullback h.flip (mem_fibrations (terminal.from Y)))
  exact isFibrant_of_fibration (fst X Y)

/-- **The Kan complexes form a category of fibrant objects.** The category `FibrantObject SSet` is
the full subcategory of the Kan complexes in the category of simplicial sets. Its fibrations are the
Kan fibrations, and its weak equivalences are the weak homotopy equivalences, which are here the
same as the simplicial homotopy equivalences. -/
scoped instance categoryOfFibrantObjects :
    CategoryOfFibrantObjects (FibrantObject SSet.{u}) := by
  refine CategoryOfFibrantObjects.fullSubcategory (Q := fibrantObjects SSet.{u})
    (fun f _ => inferInstance) (fun f _ => inferInstance) terminalIsTerminal
    (show Fibration (terminal.from (⊤_ SSet.{u})) from
      (Subsingleton.elim (𝟙 _) (terminal.from (⊤_ SSet.{u}))) ▸ inferInstance)
    (fun {X} f hX => ?_) (fun {X Y S} p f _ hX hY hS => ?_) (fun X hX => ?_)
  · rw [Subsingleton.elim f (terminal.from X)]
    exact hX
  · have : KanComplex S := hS
    have : KanComplex Y := hY
    refine ⟨pullback p f, pullback.fst p f, pullback.snd p f, IsPullback.of_hasPullback p f,
      isFibrant_of_fibration (pullback.snd p f), inferInstance, fun hp => ?_⟩
    have h := rlp_of_isWeakHomotopyEquivalence
      ((weakEquivalence_iff_isWeakHomotopyEquivalence p).1 hp)
    exact (weakEquivalence_iff_isWeakHomotopyEquivalence _).2 (isHomotopyEquivalence_of_rlp
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback p f) h)).isWeakHomotopyEquivalence
  · have : KanComplex X := hX
    exact ⟨pathObject X, BinaryFan.mk (fst X X) (snd X X), tensorProductIsBinaryProduct X X,
      inferInstanceAs (KanComplex ((ihom Δ[1]).obj X)), inferInstanceAs (KanComplex (X ⊗ X)),
      fibration_lift_evalZero_evalOne X⟩

/-- The weak equivalences in the category of Kan complexes are the simplicial homotopy
equivalences. -/
theorem weakEquivalence_iff_isHomotopyEquivalence {X Y : FibrantObject SSet.{u}} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsHomotopyEquivalence f.hom := by
  have : KanComplex X.obj := X.property
  have : KanComplex Y.obj := Y.property
  rw [weakEquivalence_iff_of_objectProperty, weakEquivalence_iff_isWeakHomotopyEquivalence]
  exact isWeakHomotopyEquivalence_iff_isHomotopyEquivalence

/-- The product of two Kan complexes in the category of Kan complexes is their product as
simplicial sets. -/
noncomputable def isLimitProd (X Y : FibrantObject SSet.{u}) :
    IsLimit (BinaryFan.mk (X := X) (Y := Y) (P := FibrantObject.mk (X.obj ⊗ Y.obj))
      (ObjectProperty.homMk (fst X.obj Y.obj)) (ObjectProperty.homMk (snd X.obj Y.obj))) :=
  BinaryFan.isLimitMk (fun s => ObjectProperty.homMk (lift s.fst.hom s.snd.hom))
    (fun s => by ext : 1; exact lift_fst _ _) (fun s => by ext : 1; exact lift_snd _ _)
    (fun s m h₁ h₂ => by
      ext : 1
      exact CartesianMonoidalCategory.hom_ext _ _
        ((congrArg InducedCategory.Hom.hom h₁).trans (lift_fst _ _).symm)
        ((congrArg InducedCategory.Hom.hom h₂).trans (lift_snd _ _).symm))

/-- **The functorial path object** of a Kan complex `X` in the category of Kan complexes: the
mapping space `X^{Δ[1]}` with the constant paths and the evaluations at the two vertices. -/
noncomputable def kanPathObject (X : FibrantObject SSet.{u}) : PathObject X where
  __ := (pathObject X.obj).toPrepathObject.toFullSubcategory
    (inferInstanceAs (KanComplex ((ihom Δ[1]).obj X.obj)))
  weakEquivalence_ι := (weakEquivalence_iff_of_objectProperty _ _).2
    (pathObject X.obj).weakEquivalence_ι

/-- The path object `X^{Δ[1]}` is good: the two end points form a Kan fibration
`X^{Δ[1]} ⟶ X × X`. In particular both evaluations are trivial fibrations. -/
scoped instance isGood_kanPathObject (X : FibrantObject SSet.{u}) : (kanPathObject X).IsGood :=
  ⟨(CategoryOfFibrantObjects.fibration_p_iff _ (isLimitProd X X)).2
    ((fibration_iff_hom _).2 (fibration_lift_evalZero_evalOne X.obj))⟩

/-- **Both evaluations `X^{Δ[1]} ⟶ X` are trivial fibrations** in the category of Kan complexes. -/
theorem kanPathObject_mem_trivialFibrations (X : FibrantObject SSet.{u}) :
    trivialFibrations (FibrantObject SSet.{u}) (kanPathObject X).p₀ ∧
      trivialFibrations (FibrantObject SSet.{u}) (kanPathObject X).p₁ :=
  ⟨mem_trivialFibrations _, mem_trivialFibrations _⟩

/-- **Functoriality of the path objects.** A map `f : X ⟶ Y` of Kan complexes induces the map
`X^{Δ[1]} ⟶ Y^{Δ[1]}`, which is compatible with the constant paths and with the end points. -/
noncomputable def kanPathMap {X Y : FibrantObject SSet.{u}} (f : X ⟶ Y) :
    PathMap f (kanPathObject X).toPrepathObject (kanPathObject Y).toPrepathObject where
  hom := ObjectProperty.homMk ((ihom Δ[1]).map f.hom)
  ι_hom := by
    ext : 1
    exact constPath_map f.hom
  hom_p₀ := by
    ext : 1
    exact map_evalZero f.hom
  hom_p₁ := by
    ext : 1
    exact map_evalOne f.hom

@[simp]
theorem kanPathMap_id_hom (X : FibrantObject SSet.{u}) : (kanPathMap (𝟙 X)).hom = 𝟙 _ := by
  ext : 1
  exact (ihom Δ[1]).map_id X.obj

theorem kanPathMap_comp_hom {X Y Z : FibrantObject SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (kanPathMap (f ≫ g)).hom = (kanPathMap f).hom ≫ (kanPathMap g).hom := by
  ext : 1
  exact (ihom Δ[1]).map_comp f.hom g.hom

/-! ### Vertical paths of a Kan fibration -/

section VerticalPaths

variable {X B : FibrantObject SSet.{u}} (p : X ⟶ B) [Fibration p]

/-- **Compatibility of the path objects with a fibration.** For a Kan fibration `p : X ⟶ B` between
Kan complexes the relative end points `X^{Δ[1]} ⟶ B^{Δ[1]} ×_(B × B) (X × X)` form a Kan
fibration. -/
scoped instance fibration_relEnds_kanPathMap : Fibration (kanPathMap p).relEnds := by
  have sq := IsPullback.of_hasPullback (lift (evalZero B.obj) (evalOne B.obj)) (p.hom ⊗ₘ p.hom)
  have : KanComplex (pullback (lift (evalZero B.obj) (evalOne B.obj)) (p.hom ⊗ₘ p.hom)) :=
    isFibrant_of_fibration (pullback.snd _ _)
  have w : (ihom Δ[1]).map p.hom ≫ lift (evalZero B.obj) (evalOne B.obj) =
      lift (evalZero X.obj) (evalOne X.obj) ≫ (p.hom ⊗ₘ p.hom) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [map_evalZero]) (by simp [map_evalOne])
  refine ((kanPathMap p).fibration_relEnds_iff (isLimitProd X X) (isLimitProd B B)
    (E := FibrantObject.mk (pullback (lift (evalZero B.obj) (evalOne B.obj)) (p.hom ⊗ₘ p.hom)))
    (π := ObjectProperty.homMk (pullback.fst _ _)) (e := ObjectProperty.homMk (pullback.snd _ _))
    (q := ObjectProperty.homMk (lift (evalZero B.obj) (evalOne B.obj)))
    (m := ObjectProperty.homMk (p.hom ⊗ₘ p.hom))
    (l := ObjectProperty.homMk (pullback.lift _ _ w))
    (IsPullback.of_map_of_faithful FibrantObject.ι sq) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    ((fibration_iff_hom _).2 (fibration_of_isPullback_ends p.hom sq (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)))
  · ext : 1
    exact lift_fst _ _
  · ext : 1
    exact lift_snd _ _
  · ext : 1
    exact tensorHom_fst _ _
  · ext : 1
    exact tensorHom_snd _ _
  · ext : 1
    exact pullback.lift_fst _ _ _
  · ext : 1
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)
  · ext : 1
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

/-- The space of the vertical paths of a Kan fibration between Kan complexes is a Kan
complex. -/
scoped instance kanComplex_verticalPaths :
    KanComplex (pullback ((ihom Δ[1]).map p.hom) (constPath B.obj)) :=
  isFibrant_of_fibration (pullback.snd _ _)

/-- The Kan complex `X^{Δ[1]} ×_(B^{Δ[1]}) B` of the **vertical paths** of a Kan fibration
`p : X ⟶ B` is the pull-back of `X^{Δ[1]} ⟶ B^{Δ[1]}` along the constant paths, in the category of
simplicial sets. This is the corresponding pull-back square in the category of Kan complexes. -/
theorem isPullback_verticalPaths : IsPullback
    (P := FibrantObject.mk (pullback ((ihom Δ[1]).map p.hom) (constPath B.obj)))
    (ObjectProperty.homMk (pullback.fst _ _)) (ObjectProperty.homMk (pullback.snd _ _))
    (kanPathMap p).hom (kanPathObject B).ι :=
  IsPullback.of_map_of_faithful FibrantObject.ι
    (IsPullback.of_hasPullback ((ihom Δ[1]).map p.hom) (constPath B.obj))

/-- **The vertical path object of a Kan fibration.** Let `p : X ⟶ B` be a Kan fibration between Kan
complexes. The vertical paths `X^{Δ[1]} ×_(B^{Δ[1]}) B`, with the constant paths and the two
evaluations, are a path object of `p` in the category of the Kan fibrations over `B`. -/
noncomputable def verticalPathObject : PathObject (FibrantSlice.mk p) :=
  (kanPathMap p).verticalPathObject (isPullback_verticalPaths p)

/-- The vertical path object of a Kan fibration `p : X ⟶ B` is good: the two evaluations form a Kan
fibration to the fibre product `X ×_B X`. -/
scoped instance isGood_verticalPathObject : (verticalPathObject p).IsGood :=
  (kanPathMap p).isGood_verticalPathObject (isPullback_verticalPaths p)

variable {p} {X' X'' : FibrantObject SSet.{u}} {p' : X' ⟶ B} {p'' : X'' ⟶ B} [Fibration p']
  [Fibration p'']

/-- **Functoriality of the vertical path objects.** Let `p : X ⟶ B` and `p' : X' ⟶ B` be Kan
fibrations between Kan complexes. A map `f : X ⟶ X'` over `B` induces a map of the vertical paths,
which is compatible with the constant paths and with the end points. -/
noncomputable def verticalPathMap (f : FibrantSlice.mk p ⟶ FibrantSlice.mk p') :
    PathMap f (verticalPathObject p).toPrepathObject (verticalPathObject p').toPrepathObject :=
  (kanPathMap p).verticalPathMap (isPullback_verticalPaths p) (kanPathMap p')
    (isPullback_verticalPaths p') (kanPathMap f.hom.left) ((kanPathMap_comp_hom _ _).symm.trans
      (congrArg (fun g => (kanPathMap g).hom) (Over.w f.hom)))

/-- The map of the vertical paths is the restriction of the map `X^{Δ[1]} ⟶ X'^{Δ[1]}`. -/
theorem verticalPathMap_hom_left_comp (f : FibrantSlice.mk p ⟶ FibrantSlice.mk p') :
    ((verticalPathMap f).hom.hom.left :
      FibrantObject.mk (pullback ((ihom Δ[1]).map p.hom) (constPath B.obj)) ⟶
        FibrantObject.mk (pullback ((ihom Δ[1]).map p'.hom) (constPath B.obj))) ≫
      ObjectProperty.homMk (pullback.fst _ _) =
    ObjectProperty.homMk (pullback.fst _ _) ≫ (kanPathMap f.hom.left).hom :=
  (kanPathMap p).verticalPathMap_hom_left_comp (isPullback_verticalPaths p) (kanPathMap p')
    (isPullback_verticalPaths p') (kanPathMap f.hom.left) _

/-- The identity of `p` induces the identity of the vertical paths. -/
@[simp]
theorem verticalPathMap_id_hom : (verticalPathMap (𝟙 (FibrantSlice.mk p))).hom = 𝟙 _ := by
  refine (kanPathMap p).verticalPathObject_hom_ext (isPullback_verticalPaths p) ?_
  refine (verticalPathMap_hom_left_comp _).trans ?_
  exact (congrArg _ (kanPathMap_id_hom X)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map of the vertical paths which is induced by a composition is the composition of the
induced maps. -/
theorem verticalPathMap_comp_hom (f : FibrantSlice.mk p ⟶ FibrantSlice.mk p')
    (g : FibrantSlice.mk p' ⟶ FibrantSlice.mk p'') :
    (verticalPathMap (f ≫ g)).hom = (verticalPathMap f).hom ≫ (verticalPathMap g).hom := by
  refine (kanPathMap p'').verticalPathObject_hom_ext (isPullback_verticalPaths p'') ?_
  refine (verticalPathMap_hom_left_comp _).trans ((congrArg _ (kanPathMap_comp_hom _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (kanPathMap g.hom.left).hom)
    (verticalPathMap_hom_left_comp f).symm).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg _ (verticalPathMap_hom_left_comp g).symm).trans (Category.assoc _ _ _).symm

end VerticalPaths

/-! ### The terminal object of the slice and its image under the functor of mapping path objects -/

/-- Let `B` be a Kan complex with an edge whose end points are different. Then the object
`T_B(𝟙 B)`, which is up to isomorphism the fibration `B^{Δ[1]} ⟶ B` given by the evaluation at the
vertex `1`, is not isomorphic over `B` to the terminal object `𝟙 B`. -/
theorem isEmpty_mappingPathFunctor_iso (B : FibrantObject SSet.{u}) (e : Δ[1] ⟶ B.obj)
    (he : stdSimplex.δ 1 ≫ e ≠ stdSimplex.δ 0 ≫ e) :
    IsEmpty ((mappingPathFunctor (kanPathObject B)).obj (Over.mk (𝟙 B)) ≅
      FibrantSlice.mk (𝟙 B)) := by
  rw [← not_nonempty_iff, mappingPathFunctor.nonempty_iso_mk_id_iff]
  intro h
  have : IsIso (evalOne B.obj) :=
    inferInstanceAs (IsIso (FibrantObject.ι.map (kanPathObject B).p₁))
  -- the path `e` and the constant path at the end of `e` have the same end
  let γ : Δ[0] ⟶ (ihom Δ[1]).obj B.obj := toPath (snd Δ[0] Δ[1] ≫ e)
  have h₀ : γ ≫ evalZero B.obj = stdSimplex.δ 1 ≫ e := by
    rw [toPath_evalZero, ι₀_snd_assoc, stdSimplex.δ_one_eq_const]
  have h₁ : γ ≫ evalOne B.obj = stdSimplex.δ 0 ≫ e := by
    rw [toPath_evalOne, ι₁_snd_assoc, stdSimplex.δ_zero_eq_const]
  have h₂ : γ = (stdSimplex.δ 0 ≫ e) ≫ constPath B.obj := by
    rw [← cancel_mono (evalOne B.obj), h₁, Category.assoc, constPath_evalOne, Category.comp_id]
  apply he
  rw [← h₀, h₂, Category.assoc, constPath_evalZero, Category.comp_id]

/-- **The terminal object of the slice and its image under `T_B` can fail to be isomorphic.** There
is a Kan complex `B` with this property. The two objects are weakly equivalent for every `B`, see
`mappingPathFunctor.weakEquivalence_isTerminalId_from`. -/
theorem exists_isEmpty_mappingPathFunctor_iso : ∃ B : FibrantObject SSet.{u},
    IsEmpty ((mappingPathFunctor (kanPathObject B)).obj (Over.mk (𝟙 B)) ≅
      FibrantSlice.mk (𝟙 B)) := by
  -- a Kan replacement of `Δ[1]` contains an edge with different end points
  obtain ⟨K, _, i, _, _, hK, _, hi, _⟩ := exists_kanReplacement (𝟙 (Δ[1] : SSet.{u}))
  have := mono_of_anodyneExtensions hi
  refine ⟨FibrantObject.mk K, isEmpty_mappingPathFunctor_iso _ i fun h => ?_⟩
  have h₁ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ 0 :=
    stdSimplex.{u}.map_injective ((cancel_mono i).1 h)
  exact absurd h₁ (by decide)

/-! ### A criterion for weak homotopy equivalences -/

section RelativeLifting

variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)

/-- **The mapping path fibration of a map of Kan complexes.** Every map `f : X ⟶ Y` of Kan complexes
factors through the space `Z = X ×_Y Y^{Δ[1]}` of the pairs `(x, γ)` with `γ(0) = f(x)`. The map
`f` is a weak homotopy equivalence if and only if the Kan fibration `Z ⟶ Y`, `(x, γ) ↦ γ(1)`, has
the right lifting property for all monomorphisms. -/
private theorem exists_mappingPath : ∃ (Z : SSet.{u}) (r : Z ⟶ X) (s : Z ⟶ (ihom Δ[1]).obj Y)
    (j : X ⟶ Z), IsPullback r s f (evalZero Y) ∧ j ≫ r = 𝟙 X ∧ j ≫ s = f ≫ constPath Y ∧
      (IsWeakHomotopyEquivalence f ↔
        (MorphismProperty.monomorphisms SSet).rlp (s ≫ evalOne Y)) := by
  let f' : FibrantObject.mk X ⟶ FibrantObject.mk Y := FibrantObject.homMk f
  let P := kanPathObject (FibrantObject.mk Y)
  have hP : KanComplex (pullback f (evalZero Y)) := by
    have := fibration_of_rlp (rlp_evalZero Y)
    exact isFibrant_of_fibration (pullback.fst f (evalZero Y))
  let Z : SSet.{u} := (mappingPath f' P).obj
  let r : Z ⟶ X := (mappingPath.r f' P).hom
  let s : Z ⟶ (ihom Δ[1]).obj Y := (pullback.snd f' P.p₀).hom
  let j : X ⟶ Z := (mappingPath.j f' P).hom
  have sq : IsPullback r s f (evalZero Y) :=
    isPullback_hom (IsPullback.of_hasPullback f' P.p₀) (IsPullback.of_hasPullback f (evalZero Y)) hP
  have hj : j ≫ s ≫ evalOne Y = f := congrArg InducedCategory.Hom.hom (mappingPath.j_q f' P)
  have hr : j ≫ r = 𝟙 X := congrArg InducedCategory.Hom.hom (mappingPath.j_r f' P)
  have hs : mappingPath.j f' P ≫ pullback.snd f' P.p₀ = f' ≫ P.ι := pullback.lift_snd _ _ _
  have hjw : IsWeakHomotopyEquivalence j := (weakEquivalence_iff_isWeakHomotopyEquivalence j).1
    ((weakEquivalence_iff_of_objectProperty _ _).1 (mappingPath.weakEquivalence_j f' P))
  have hq : Fibration (s ≫ evalOne Y) :=
    (fibration_iff_hom (mappingPath.q f' P)).1 (mappingPath.fibration_q f' P)
  refine ⟨Z, r, s, j, sq, hr, congrArg InducedCategory.Hom.hom hs, ?_⟩
  rw [rlp_monomorphisms_iff_of_kanComplex]
  refine ⟨fun h => ⟨hq, hjw.of_precomp (by rwa [hj])⟩, fun h => ?_⟩
  rw [← hj]
  exact hjw.comp h.2

variable {f}

/-- **Lifting up to a relative homotopy.** Let `f : X ⟶ Y` be a weak homotopy equivalence between
Kan complexes and `i : A ⟶ W` a monomorphism. Let `a : A ⟶ X` and `b : W ⟶ Y` be maps with
`f ∘ a = b ∘ i`. Then `a` extends to a map `c : W ⟶ X` such that `f ∘ c` is homotopic to `b` by a
homotopy which is constant on `A`. -/
theorem IsWeakHomotopyEquivalence.exists_lift (hf : IsWeakHomotopyEquivalence f) {A W : SSet.{u}}
    (i : A ⟶ W) [Mono i] (a : A ⟶ X) (b : W ⟶ Y) (w : a ≫ f = i ≫ b) :
    ∃ c : W ⟶ X, i ≫ c = a ∧ ∃ H : W ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = c ≫ f ∧ ι₁ ≫ H = b ∧
      i ▷ Δ[1] ≫ H = fst A Δ[1] ≫ i ≫ b := by
  obtain ⟨Z, r, s, j, sq, hr, hs, h⟩ := exists_mappingPath f
  have := h.1 hf i (MorphismProperty.monomorphisms.infer_property i)
  have sq' : CommSq (a ≫ j) i (s ≫ evalOne Y) b := ⟨by
    rw [Category.assoc, reassoc_of% hs, constPath_evalOne, Category.comp_id, w]⟩
  have h₁ := sq'.fac_left
  have h₂ := sq'.fac_right
  refine ⟨sq'.lift ≫ r, by rw [reassoc_of% h₁, hr, Category.comp_id],
    (sq'.lift ≫ s) ▷ Δ[1] ≫ universalPath Y, ?_, ?_, ?_⟩
  · rw [← comp_evalZero, Category.assoc, Category.assoc, sq.w]
  · rw [← comp_evalOne, Category.assoc, h₂]
  · rw [← comp_whiskerRight_assoc, reassoc_of% h₁, hs, ← w, constPath]
    simp

/-- **A criterion for weak homotopy equivalences.** A map `f : X ⟶ Y` of Kan complexes is a weak
homotopy equivalence if and only if for all `n ≥ 0` and for all maps `a : ∂Δ[n] ⟶ X` and
`b : Δ[n] ⟶ Y` with `f ∘ a = b|_{∂Δ[n]}` there is an extension `c : Δ[n] ⟶ X` of `a` such that
`f ∘ c` and `b` are homotopic relative to `∂Δ[n]`.

The homotopy `H : Δ[n] × Δ[1] ⟶ Y` starts at `f ∘ c`, it ends at `b`, and its restriction to
`∂Δ[n] × Δ[1]` is constant. -/
theorem isWeakHomotopyEquivalence_iff_exists_lift :
    IsWeakHomotopyEquivalence f ↔
      ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ X) (b : Δ[n] ⟶ Y), a ≫ f = ∂Δ[n].ι ≫ b →
        ∃ c : Δ[n] ⟶ X, ∂Δ[n].ι ≫ c = a ∧ ∃ H : Δ[n] ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = c ≫ f ∧ ι₁ ≫ H = b ∧
          ∂Δ[n].ι ▷ Δ[1] ≫ H = fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ ∂Δ[n].ι ≫ b := by
  refine ⟨fun hf n a b w => hf.exists_lift ∂Δ[n].ι a b w, fun h => ?_⟩
  obtain ⟨Z, r, s, j, sq, hr, hs, hf⟩ := exists_mappingPath f
  refine hf.2 (rlp_monomorphisms_iff.2 fun n => ⟨fun {t b} sq' => ?_⟩)
  -- a point of `Z` is a point of `X` and a path `G` in `Y`; extend `G` to `Δ[n]` from the end `b`
  obtain ⟨K, hK, hK₁, _⟩ := exists_lift_one (i := ∂Δ[n].ι) (p := terminal.from Y)
    ((t ≫ s) ▷ Δ[1] ≫ universalPath Y) b (terminal.from _)
    (by rw [← sq'.w, ← comp_evalOne, Category.assoc]) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  -- the start of the extension lifts to `X` up to a relative homotopy
  obtain ⟨c, hc, H, hH₀, hH₁, hH⟩ := h n (t ≫ r) (ι₀ ≫ K) (by
    rw [← ι₀_comp_assoc, hK, ← comp_evalZero, Category.assoc, Category.assoc, sq.w])
  -- the composition of the two homotopies is the wanted path
  obtain ⟨L, hL₀, hL₁, hL⟩ := exists_comp_homotopy (i := ∂Δ[n].ι) hH₁ (by rw [hH, hH₁])
  refine ⟨⟨⟨sq.lift c (toPath L) (by rw [toPath_evalZero, hL₀, hH₀]), ?_, ?_⟩⟩⟩
  · refine sq.hom_ext (by rw [Category.assoc, sq.lift_fst, hc]) ?_
    rw [Category.assoc, sq.lift_snd]
    apply toPath_ext
    rw [comp_whiskerRight_assoc, toPath_universalPath, hL, hK]
  · rw [sq.lift_snd_assoc, toPath_evalOne, hL₁, hK₁]

end RelativeLifting

end GlobalResolutions.WeakHomotopy
