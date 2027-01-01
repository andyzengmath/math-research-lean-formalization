module

public import GlobalResolutions.MatchingObjects
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Cotensors of simplicial sheaves

Let `X` be a simplicial sheaf on the site of Euclidean open sets and let `K` be a simplicial set.
The cotensor `X^K` is the simplicial sheaf with the simplicial sets of sections

`X^K(U) = X(U)^K`,

where `Z^K` for a simplicial set `Z` is the internal Hom of simplicial sets. An `n`-simplex of `Z^K`
is a map `Δ[n] × K → Z`, so `(X^K)_n = M_{Δ[n] × K} X` is a matching object, which is the definition
in the paper. For `K = Δ[1]` this is the path object of `X`, with the evaluations at the two
vertices and with the constant paths. The cotensor sends colimits in `K` and limits in `X` to
limits. So `X^K` is the terminal object if `K` is empty, and for a disjoint union of `K` and `L` it
is the product of `X^K` and `X^L`. If `K` is a point, then `X^K` is `X`.

For a finite simplicial set `K` the stalks of the cotensor are the cotensors of the stalks,

`(X^K)_d ≅ (X_d)^K`,

naturally in `K` and `X`. This isomorphism is compatible with the evaluations at the vertices of `K`
and with the constant maps.

The construction works for all functors `G` from simplicial sets to simplicial sets which preserve
limits. Then `U ↦ G(X(U))` is again a simplicial sheaf, and no sheafification is necessary. If `G`
preserves colimits of sequences, then its stalks are the simplicial sets `G(X_d)`.

## Main definitions

* `SimplicialSheaf.mapSections`: the simplicial sheaf `U ↦ G(X(U))` for a limit preserving functor
  `G`.
* `SimplicialSheaf.cosimplicialHom`: the functor `Z ↦ Hom(C, Z)` of a cosimplicial simplicial set
  `C`, where the `n`-simplices of `Hom(C, Z)` are the maps `C^n → Z`.
* `SimplicialSheaf.cotensor`: the cotensor `X^K` as a functor of `K` and `X`.
* `SimplicialSheaf.cotensorEval`, `SimplicialSheaf.cotensorConst`: the evaluation `X^K → X` at a
  vertex of `K` and the map `X → X^K` of the constant maps.
* `SimplicialSheaf.cotensorStalk`: the natural map `(X^K)_d → (X_d)^K`.

## Main results

* `SimplicialSheaf.cotensorIsoMatching`: `(X^K)_n ≅ M_{Δ[n] × K} X`, naturally in `n` and `X`. It is
  natural in `K` by `SimplicialSheaf.cotensorIsoMatching_naturality`.
* `SimplicialSheaf.cotensorHomEquiv`: the morphisms `Y → X^K` are the families of maps of simplicial
  sets `K × Y(U) → X(U)` which are natural in `U`.
* `SimplicialSheaf.preservesLimitsOfShape_cotensor_flip_obj`: the cotensor sends colimits in `K` to
  limits.
* `SimplicialSheaf.isTerminalCotensor`, `SimplicialSheaf.cotensorPointIso`: the cotensors with the
  empty simplicial set and with the point.
* `SimplicialSheaf.mapSectionsStalkIso`, `SimplicialSheaf.cotensorStalkIso`: the stalks of
  `U ↦ G(X(U))` and of `X^K`.
* `SimplicialSheaf.stalk_map_cotensorEval`, `SimplicialSheaf.stalk_map_cotensorConst`: the
  evaluations and the constant maps on the stalks.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.SimplicialSheaf

open Kernel.Bar Kernel.Bar.TestOpen

universe u

/-! ### Limit preserving functors on sections -/

section MapSections

variable (G : SSet.{u} ⥤ SSet.{u}) [PreservesLimitsOfSize.{0, 0} G]

/-- Let `G` be a functor from simplicial sets to simplicial sets which preserves limits. For a
simplicial sheaf `X` the presheaf `U ↦ G(X(U))` is again a simplicial sheaf. This is a functor of
`X`. -/
def mapSections : SimplicialSheaf.{u} ⥤ SimplicialSheaf.{u} where
  obj X := ofSections (sections.obj X ⋙ G)
    (Presheaf.isSheaf_comp_of_isSheaf testTopology _ G (isSheaf_sections X))
  map f := homOfSections (Functor.whiskerRight (sections.map f) G)
  map_id X := sections.map_injective
    ((congrArg (fun φ => Functor.whiskerRight φ G) (sections.map_id X)).trans
      (Functor.whiskerRight_id _))
  map_comp f g := sections.map_injective
    ((congrArg (fun φ => Functor.whiskerRight φ G) (sections.map_comp f g)).trans
      (Functor.whiskerRight_comp _ _ _))

/-- The simplicial sets of sections of `mapSections G X` are the simplicial sets `G(X(U))`. -/
theorem mapSections_comp_sections :
    mapSections G ⋙ sections = sections ⋙ (Functor.whiskeringRight _ _ _).obj G := rfl

theorem mapSections_id : mapSections (𝟭 SSet.{u}) = 𝟭 SimplicialSheaf.{u} := rfl

/-- The construction is compatible with compositions of functors. -/
theorem mapSections_comp (G' : SSet.{u} ⥤ SSet.{u}) [PreservesLimitsOfSize.{0, 0} G'] :
    mapSections (G ⋙ G') = mapSections G ⋙ mapSections G' := rfl

variable {G} {G' G'' : SSet.{u} ⥤ SSet.{u}} [PreservesLimitsOfSize.{0, 0} G']
  [PreservesLimitsOfSize.{0, 0} G'']

/-- A natural transformation `G → G'` gives the morphisms of simplicial sheaves with the maps
`G(X(U)) → G'(X(U))` on the sections. -/
def mapSectionsNatTrans (τ : G ⟶ G') : mapSections G ⟶ mapSections G' where
  app X := homOfSections (Functor.whiskerLeft (sections.obj X) τ)
  naturality _ _ f := sections.map_injective
    (NatTrans.ext (funext fun U => τ.naturality ((sections.map f).app U)))

theorem mapSectionsNatTrans_id : mapSectionsNatTrans (𝟙 G) = 𝟙 (mapSections G) := rfl

theorem mapSectionsNatTrans_comp (τ : G ⟶ G') (τ' : G' ⟶ G'') :
    mapSectionsNatTrans (τ ≫ τ') = mapSectionsNatTrans τ ≫ mapSectionsNatTrans τ' := rfl

/-- Isomorphic functors `G ≅ G'` give isomorphic simplicial sheaves. -/
def mapSectionsIso (e : G ≅ G') : mapSections G ≅ mapSections G' where
  hom := mapSectionsNatTrans e.hom
  inv := mapSectionsNatTrans e.inv
  hom_inv_id := (mapSectionsNatTrans_comp _ _).symm.trans (congrArg _ e.hom_inv_id)
  inv_hom_id := (mapSectionsNatTrans_comp _ _).symm.trans (congrArg _ e.inv_hom_id)

variable (G) in
/-- The natural map from the stalk of the simplicial sheaf `U ↦ G(X(U))` to `G(X_d)`. -/
def mapSectionsStalk (d : ℕ) : mapSections G ⋙ stalk d ⟶ stalk d ⋙ G :=
  Functor.whiskerLeft sections (stalkComparison d G)

/-- The map from the stalk of `U ↦ G(X(U))` to `G(X_d)` is natural in `G`. -/
theorem mapSectionsStalk_naturality (d : ℕ) (τ : G ⟶ G') (X : SimplicialSheaf.{u}) :
    (stalk d).map ((mapSectionsNatTrans τ).app X) ≫ (mapSectionsStalk G' d).app X =
      (mapSectionsStalk G d).app X ≫ τ.app ((stalk d).obj X) :=
  stalkComparison_naturality (sections.obj X) τ

/-- A natural transformation `1 → G` gives the morphism of simplicial sheaves from `X` to
`U ↦ G(X(U))`, and on the stalks this is the map `X_d → G(X_d)`. -/
theorem stalk_map_mapSectionsNatTrans_from_id (d : ℕ) (τ : 𝟭 SSet.{u} ⟶ G)
    (X : SimplicialSheaf.{u}) :
    (stalk d).map ((mapSectionsNatTrans (G := 𝟭 SSet.{u}) τ).app X) ≫
        (mapSectionsStalk G d).app X = τ.app ((stalk d).obj X) := by
  refine (stalkComparison_naturality (d := d) (sections.obj X) τ).trans ?_
  rw [stalkComparison_id_app]
  exact Category.id_comp _

/-- A natural transformation `G → 1` gives the morphism of simplicial sheaves from `U ↦ G(X(U))` to
`X`, and on the stalks this is the map `G(X_d) → X_d`. -/
theorem stalk_map_mapSectionsNatTrans_to_id (d : ℕ) (τ : G ⟶ 𝟭 SSet.{u})
    (X : SimplicialSheaf.{u}) :
    (stalk d).map ((mapSectionsNatTrans (G' := 𝟭 SSet.{u}) τ).app X) =
      (mapSectionsStalk G d).app X ≫ τ.app ((stalk d).obj X) := by
  refine Eq.trans ?_ (stalkComparison_naturality (d := d) (sections.obj X) τ)
  rw [stalkComparison_id_app]
  exact (Category.comp_id _).symm

variable (G) in
instance isIso_mapSectionsStalk_app [PreservesColimitsOfShape ℕ G] (d : ℕ)
    (X : SimplicialSheaf.{u}) : IsIso ((mapSectionsStalk G d).app X) :=
  isIso_stalkComparison_app (sections.obj X) G

variable (G) in
/-- If `G` preserves limits and colimits of sequences, then the stalk of the simplicial sheaf
`U ↦ G(X(U))` is `G(X_d)`, naturally in `X`. -/
def mapSectionsStalkIso [PreservesColimitsOfShape ℕ G] (d : ℕ) :
    mapSections G ⋙ stalk d ≅ stalk d ⋙ G :=
  have := NatIso.isIso_of_isIso_app (mapSectionsStalk G d)
  asIso (mapSectionsStalk G d)

variable (G) in
/-- If `G` preserves limits of the shape `J`, then so does the functor which sends `X` to the
simplicial sheaf `U ↦ G(X(U))`. -/
instance preservesLimitsOfShape_mapSections {J : Type*} [Category* J] [HasLimitsOfShape J (Type u)]
    [PreservesLimitsOfShape J G] : PreservesLimitsOfShape J (mapSections G) := by
  have : PreservesLimitsOfShape J (mapSections G ⋙ sections) := by
    rw [mapSections_comp_sections]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves (mapSections G) sections

end MapSections

/-! ### Cosimplicial simplicial sets -/

section Cosimplicial

variable (C : CosimplicialObject SSet.{u})

/-- A cosimplicial simplicial set `C` gives the functor which sends `Z` to the simplicial set with
the `n`-simplices `Hom(C^n, Z)`. -/
def cosimplicialHom : SSet.{u} ⥤ SSet.{u} := (C.op ⋙ coyoneda).flip

instance preservesLimits_cosimplicialHom : PreservesLimitsOfSize.{0, 0} (cosimplicialHom C) where
  preservesLimitsOfShape {J} _ := preservesLimitsOfShape_of_evaluation _ _ fun n =>
    inferInstanceAs (PreservesLimitsOfShape J (coyoneda.obj (op (C.obj n.unop))))

instance preservesColimits_cosimplicialHom [∀ n, (C.obj n).Finite] :
    PreservesColimitsOfShape ℕ (cosimplicialHom C) :=
  preservesColimitsOfShape_of_evaluation _ _ fun n =>
    inferInstanceAs (PreservesColimitsOfShape ℕ (coyoneda.obj (op (C.obj n.unop))))

/-- The simplicial sheaf `U ↦ Hom(C, X(U))` has the matching objects `M_{C^n} X` as sheaves of
`n`-simplices. -/
theorem mapSections_cosimplicialHom :
    mapSections (cosimplicialHom C) = (C.op ⋙ matching).flip := rfl

end Cosimplicial

/-! ### The internal Hom of simplicial sets -/

section InternalHom

variable {K L Z Z' : SSet.{u}} {m n : SimplexCategory}

/-- The `n`-simplices of the internal Hom `Z^K` are the maps `Δ[n] × K → Z`. -/
def ihomEquiv (K Z : SSet.{u}) (n : SimplexCategory) :
    ((ihom K).obj Z).obj (op n) ≃ (SSet.stdSimplex.obj n ⊗ K ⟶ Z) :=
  SSet.yonedaEquiv.symm.trans (((ihom.adjunction K).homEquiv _ _).symm.trans
    (β_ (SSet.stdSimplex.obj n) K).homFromEquiv.symm)

theorem ihomEquiv_apply (K Z : SSet.{u}) (n : SimplexCategory)
    (σ : ((ihom K).obj Z).obj (op n)) :
    ihomEquiv K Z n σ = (β_ (SSet.stdSimplex.obj n) K).hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ) := rfl

theorem ihomEquiv_map (θ : m ⟶ n) (σ : ((ihom K).obj Z).obj (op n)) :
    ihomEquiv K Z m (((ihom K).obj Z).map θ.op σ) =
      SSet.stdSimplex.map θ ▷ K ≫ ihomEquiv K Z n σ := by
  rw [ihomEquiv_apply, ihomEquiv_apply, SSet.yonedaEquiv_symm_map,
    MonoidalClosed.uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

theorem ihomEquiv_ihom_map (f : Z ⟶ Z') (σ : ((ihom K).obj Z).obj (op n)) :
    ihomEquiv K Z' n (((ihom K).map f).app (op n) σ) = ihomEquiv K Z n σ ≫ f := by
  rw [ihomEquiv_apply, ihomEquiv_apply, ← SSet.yonedaEquiv_symm_comp,
    MonoidalClosed.uncurry_natural_right, Category.assoc]

theorem ihomEquiv_pre (i : K ⟶ L) (σ : ((ihom L).obj Z).obj (op n)) :
    ihomEquiv K Z n (((MonoidalClosed.pre i).app Z).app (op n) σ) =
      SSet.stdSimplex.obj n ◁ i ≫ ihomEquiv L Z n σ := by
  rw [ihomEquiv_apply, ihomEquiv_apply, ← SSet.yonedaEquiv_symm_comp,
    MonoidalClosed.uncurry_pre_app, BraidedCategory.braiding_naturality_right_assoc]

/-- The internal Hom `Z^K` is the simplicial set of the maps `Δ[n] × K → Z`, naturally in `Z`. -/
def ihomIsoCosimplicialHom (K : SSet.{u}) :
    ihom K ≅ cosimplicialHom (SSet.stdSimplex ⋙ tensorRight K) :=
  NatIso.ofComponents
    (fun Z => NatIso.ofComponents (fun n => (ihomEquiv K Z n.unop).toIso)
      fun θ => by
        ext σ
        exact ihomEquiv_map θ.unop σ)
    fun f => by
      ext n σ
      exact ihomEquiv_ihom_map f σ

/-- For a finite simplicial set `K` the functor `Z ↦ Z^K` preserves colimits of sequences. -/
instance preservesColimits_ihom (K : SSet.{u}) [K.Finite] : PreservesColimitsOfShape ℕ (ihom K) :=
  have (n : SimplexCategory) : ((SSet.stdSimplex ⋙ tensorRight K).obj n).Finite :=
    inferInstanceAs (SSet.stdSimplex.obj n ⊗ K).Finite
  preservesColimitsOfShape_of_natIso (ihomIsoCosimplicialHom K).symm

/-- The evaluation `Z^K → Z` at a vertex `k` of `K`, naturally in `Z`. -/
def ihomEval (k : K _⦋0⦌) : ihom K ⟶ 𝟭 SSet.{u} where
  app Z := lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app Z
  naturality Z Z' f := by
    have h : (ihom K).map f ≫ lift (SSet.const k) (𝟙 _) =
        lift (SSet.const k) (𝟙 _) ≫ K ◁ (ihom K).map f := by
      ext1 <;> simp
    rw [reassoc_of% h, ihom.ev_naturality, Category.assoc]
    rfl

/-- The map `Z → Z^K` which sends a simplex to the constant map, naturally in `Z`. -/
def ihomConst (K : SSet.{u}) : 𝟭 SSet.{u} ⟶ ihom K where
  app Z := MonoidalClosed.curry (snd K Z)
  naturality Z Z' f := by
    rw [← MonoidalClosed.curry_natural_right, Functor.id_map, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd]
    rfl

/-- The evaluation at `k` sends an `n`-simplex `Δ[n] × K → Z` of `Z^K` to its restriction to
`Δ[n] × {k}`. -/
theorem ihomEval_app_app (k : K _⦋0⦌) (σ : ((ihom K).obj Z).obj (op n)) :
    ((ihomEval k).app Z).app (op n) σ =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const k) ≫ ihomEquiv K Z n σ) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ihomEquiv_apply, MonoidalClosed.uncurry_eq]
  refine (SSet.yonedaEquiv_symm_comp σ ((ihomEval k).app Z)).symm.trans ?_
  have h : SSet.yonedaEquiv.symm σ ≫ lift (SSet.const k) (𝟙 _) =
      lift (𝟙 _) (SSet.const k) ≫ (β_ (SSet.stdSimplex.obj n) K).hom ≫
        K ◁ SSet.yonedaEquiv.symm σ := by
    ext1 <;> simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom.ev K).app Z) h).trans
    (by simp only [Category.assoc]))

/-- The constant `n`-simplex of `Z^K` at an `n`-simplex `σ` of `Z` is the composition of the
projection `Δ[n] × K → Δ[n]` with `σ : Δ[n] → Z`. -/
theorem ihomEquiv_ihomConst (K : SSet.{u}) (σ : Z.obj (op n)) :
    ihomEquiv K Z n (((ihomConst K).app Z).app (op n) σ) =
      fst _ _ ≫ SSet.yonedaEquiv.symm σ := by
  rw [ihomEquiv_apply, ← SSet.yonedaEquiv_symm_comp]
  change _ ≫ MonoidalClosed.uncurry (_ ≫ MonoidalClosed.curry (snd K Z)) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
    ← Category.assoc, braiding_hom_snd]

/-- The value of a constant map at a vertex is the given simplex. -/
theorem ihomConst_comp_ihomEval (k : K _⦋0⦌) : ihomConst K ≫ ihomEval k = 𝟙 _ := by
  ext Z : 2
  have h : MonoidalClosed.curry (snd K Z) ≫ lift (SSet.const k) (𝟙 _) =
      lift (SSet.const k) (𝟙 _) ≫ K ◁ MonoidalClosed.curry (snd K Z) := by
    ext1 <;> simp
  change MonoidalClosed.curry (snd K Z) ≫ lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app Z = 𝟙 Z
  rw [reassoc_of% h, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  exact lift_snd _ _

/-- If `K` is a point, then each simplex of `Z^K` is constant. -/
theorem ihomEval_comp_ihomConst (hK : IsTerminal K) (k : K _⦋0⦌) :
    ihomEval k ≫ ihomConst K = 𝟙 _ := by
  ext Z n σ
  refine (ihomEquiv K Z n.unop).injective ((ihomEquiv_ihomConst K _).trans ?_)
  have h : fst (SSet.stdSimplex.obj n.unop) K ≫ lift (𝟙 _) (SSet.const k) = 𝟙 _ := by
    ext1
    · simp
    · exact hK.hom_ext _ _
  refine (congrArg (fst _ _ ≫ SSet.yonedaEquiv.symm ·) (ihomEval_app_app k σ)).trans ?_
  rw [Equiv.symm_apply_apply, reassoc_of% h]
  rfl

/-- The restriction of a constant map along `i : K → L` is constant. -/
theorem ihomConst_comp_pre (i : K ⟶ L) : ihomConst L ≫ MonoidalClosed.pre i = ihomConst K := by
  ext Z : 2
  change MonoidalClosed.curry (snd L Z) ≫ (MonoidalClosed.pre i).app Z = _
  rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]
  rfl

/-- The evaluation at a vertex of `K` after the restriction along `i : K → L` is the evaluation at
the image of the vertex. -/
theorem pre_comp_ihomEval (i : K ⟶ L) (k : K _⦋0⦌) :
    MonoidalClosed.pre i ≫ ihomEval k = ihomEval (i.app _ k) := by
  ext Z : 2
  have h : (MonoidalClosed.pre i).app Z ≫ lift (SSet.const k) (𝟙 _) =
      lift (SSet.const k) (𝟙 _) ≫ K ◁ (MonoidalClosed.pre i).app Z := by
    ext1 <;> simp
  have h' : lift (SSet.const k) (𝟙 _) ≫ i ▷ (ihom L).obj Z =
      lift (SSet.const (i.app _ k)) (𝟙 _) := by
    ext1 <;> simp
  change (MonoidalClosed.pre i).app Z ≫ lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app Z = _
  rw [reassoc_of% h, MonoidalClosed.id_tensor_pre_app_comp_ev, reassoc_of% h']
  rfl

end InternalHom

/-! ### Cotensors -/

/-- The cotensor `X^K` of a simplicial sheaf `X` and a simplicial set `K`. This is the simplicial
sheaf with the sections `X^K(U) = X(U)^K`, where the right hand side is the internal Hom of
simplicial sets. It is contravariant in `K` and covariant in `X`. -/
def cotensor : SSet.{u}ᵒᵖ ⥤ SimplicialSheaf.{u} ⥤ SimplicialSheaf.{u} where
  obj K := mapSections (ihom K.unop)
  map k := mapSectionsNatTrans (MonoidalClosed.pre k.unop)
  map_id K := (congrArg mapSectionsNatTrans (MonoidalClosed.pre_id K.unop)).trans
    mapSectionsNatTrans_id
  map_comp k l := (congrArg mapSectionsNatTrans (MonoidalClosed.pre_map l.unop k.unop)).trans
    (mapSectionsNatTrans_comp _ _)

section Cotensor

variable {K L : SSet.{u}} {X Y : SimplicialSheaf.{u}}

/-- The simplicial sets of sections of `X^K` are the simplicial sets `X(U)^K`. -/
theorem sections_cotensor (K : SSet.{u}) (X : SimplicialSheaf.{u}) :
    sections.obj ((cotensor.obj (op K)).obj X) = sections.obj X ⋙ ihom K := rfl

/-- On the sections over `U` the restriction `X^L → X^K` along `i : K → L` is the restriction
`X(U)^L → X(U)^K`. -/
theorem sections_map_cotensor_map (i : K ⟶ L) (X : SimplicialSheaf.{u}) :
    sections.map ((cotensor.map i.op).app X) =
      Functor.whiskerLeft (sections.obj X) (MonoidalClosed.pre i) := rfl

/-- The functor `K ↦ X^K` sends colimits of simplicial sets to limits of simplicial sheaves. For
example the cotensor with a disjoint union of `K` and `L` is the product of `X^K` and `X^L`. The
functor `X ↦ X^K` preserves limits by `SimplicialSheaf.preservesLimitsOfShape_cotensor_obj`. -/
instance preservesLimitsOfShape_cotensor_flip_obj (X : SimplicialSheaf.{u}) {J : Type*}
    [Category* J] [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J (cotensor.{u}.flip.obj X) := by
  have : PreservesLimitsOfShape J (cotensor.{u}.flip.obj X ⋙ sections) :=
    preservesLimitsOfShape_of_evaluation _ _ fun U => inferInstanceAs
      (PreservesLimitsOfShape J (MonoidalClosed.internalHom.flip.obj ((sections.obj X).obj U)))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ sections

/-- The functor `X ↦ X^K` preserves limits. -/
instance preservesLimitsOfShape_cotensor_obj (K : SSet.{u}ᵒᵖ) {J : Type*} [Category* J]
    [HasLimitsOfShape J (Type u)] : PreservesLimitsOfShape J (cotensor.{u}.obj K) :=
  preservesLimitsOfShape_mapSections (ihom K.unop)

/-- The cotensor of `X` with the empty simplicial set is a terminal object. -/
def isTerminalCotensor (hK : IsInitial K) (X : SimplicialSheaf.{u}) :
    IsTerminal ((cotensor.obj (op K)).obj X) :=
  (terminalOpOfInitial hK).isTerminalObj (cotensor.flip.obj X) _

/-- The sheaf of the `n`-simplices of `X^K` is the matching object `M_{Δ[n] × K} X`, naturally in
`n` and `X`. -/
def cotensorIsoMatching (K : SSet.{u}) :
    cotensor.obj (op K) ≅ ((SSet.stdSimplex ⋙ tensorRight K).op ⋙ matching).flip :=
  mapSectionsIso (ihomIsoCosimplicialHom K)

/-- The isomorphism `(X^K)_n ≅ M_{Δ[n] × K} X` is natural in `K`. -/
theorem cotensorIsoMatching_naturality (i : K ⟶ L) (X : SimplicialSheaf.{u})
    (n : SimplexCategory) :
    ((cotensor.map i.op).app X).app (op n) ≫
        ((cotensorIsoMatching K).hom.app X).app (op n) =
      ((cotensorIsoMatching L).hom.app X).app (op n) ≫
        (matching.map (SSet.stdSimplex.obj n ◁ i).op).app X := by
  ext U σ
  exact ihomEquiv_pre i σ

/-- The morphisms `Y → X^K` of simplicial sheaves are the same as the families of maps of simplicial
sets `K × Y(U) → X(U)` which are natural in `U`. -/
def cotensorHomEquiv (K : SSet.{u}) (Y X : SimplicialSheaf.{u}) :
    (Y ⟶ (cotensor.obj (op K)).obj X) ≃ (sections.obj Y ⋙ tensorLeft K ⟶ sections.obj X) :=
  fullyFaithfulSections.homEquiv.trans
    (((ihom.adjunction K).whiskerRight TestOpenᵒᵖ).homEquiv (sections.obj Y) (sections.obj X)).symm

/-- The map `K × Y(U) → X(U)` of a morphism `Y → X^K` corresponds to the map `Y(U) → X(U)^K` of the
sections. -/
theorem cotensorHomEquiv_app (f : Y ⟶ (cotensor.obj (op K)).obj X) (U : TestOpenᵒᵖ) :
    (cotensorHomEquiv K Y X f).app U = MonoidalClosed.uncurry ((sections.map f).app U) := by
  refine (NatTrans.congr_app (Adjunction.homEquiv_counit
    ((ihom.adjunction K).whiskerRight TestOpenᵒᵖ) (sections.obj Y) (sections.obj X)
    (sections.map f)) U).trans ?_
  refine Eq.trans ?_ (MonoidalClosed.uncurry_eq _).symm
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))

/-- The evaluation `X^K → X` at a vertex `k` of `K`, naturally in `X`. For `K = Δ[1]` these are the
two end points of paths. -/
def cotensorEval (k : K _⦋0⦌) : cotensor.obj (op K) ⟶ 𝟭 SimplicialSheaf.{u} :=
  mapSectionsNatTrans (G' := 𝟭 SSet.{u}) (ihomEval k)

/-- The morphism `X → X^K` of the constant maps, naturally in `X`. For `K = Δ[1]` these are the
constant paths. -/
def cotensorConst (K : SSet.{u}) : 𝟭 SimplicialSheaf.{u} ⟶ cotensor.obj (op K) :=
  mapSectionsNatTrans (G := 𝟭 SSet.{u}) (ihomConst K)

theorem sections_map_cotensorEval (k : K _⦋0⦌) (X : SimplicialSheaf.{u}) :
    sections.map ((cotensorEval k).app X) = Functor.whiskerLeft (sections.obj X) (ihomEval k) := rfl

theorem sections_map_cotensorConst (K : SSet.{u}) (X : SimplicialSheaf.{u}) :
    sections.map ((cotensorConst K).app X) =
      Functor.whiskerLeft (sections.obj X) (ihomConst K) := rfl

/-- The value of a constant map at a vertex is the given simplex. -/
theorem cotensorConst_comp_cotensorEval (k : K _⦋0⦌) :
    cotensorConst K ≫ cotensorEval k = 𝟙 _ :=
  (mapSectionsNatTrans_comp _ _).symm.trans (congrArg (mapSectionsNatTrans (G' := 𝟭 SSet.{u}))
    (ihomConst_comp_ihomEval k))

/-- If `K` is a point, then the evaluation `X^K → X` is an isomorphism. Its inverse sends a simplex
to the constant map. -/
def cotensorPointIso (hK : IsTerminal K) (k : K _⦋0⦌) :
    cotensor.obj (op K) ≅ 𝟭 SimplicialSheaf.{u} where
  hom := cotensorEval k
  inv := cotensorConst K
  hom_inv_id := (mapSectionsNatTrans_comp _ _).symm.trans
    (congrArg mapSectionsNatTrans (ihomEval_comp_ihomConst hK k))
  inv_hom_id := cotensorConst_comp_cotensorEval k

/-- The restriction of a constant map is constant. -/
theorem cotensorConst_comp_map (i : K ⟶ L) :
    cotensorConst L ≫ cotensor.map i.op = cotensorConst K :=
  (mapSectionsNatTrans_comp _ _).symm.trans (congrArg mapSectionsNatTrans (ihomConst_comp_pre i))

/-- The evaluation at a vertex of `K` after the restriction along `i : K → L` is the evaluation at
the image of the vertex. -/
theorem map_comp_cotensorEval (i : K ⟶ L) (k : K _⦋0⦌) :
    cotensor.map i.op ≫ cotensorEval k = cotensorEval (i.app _ k) :=
  (mapSectionsNatTrans_comp _ _).symm.trans (congrArg mapSectionsNatTrans (pre_comp_ihomEval i k))

end Cotensor

/-! ### Stalks of cotensors -/

section Stalks

variable (d : ℕ) {K : SSet.{u}}

/-- The natural map `(X^K)_d → (X_d)^K`. The naturality in `K` contains the compatibility with the
restrictions along maps `K → L`. -/
def cotensorStalk :
    cotensor.{u} ⋙ (Functor.whiskeringRight _ _ _).obj (stalk d) ⟶
      MonoidalClosed.internalHom ⋙ (Functor.whiskeringLeft _ _ _).obj (stalk d) where
  app K := mapSectionsStalk (ihom K.unop) d
  naturality _ _ k := NatTrans.ext (funext fun X =>
    stalkComparison_naturality (sections.obj X) (MonoidalClosed.pre k.unop))

/-- For a finite simplicial set `K` the map `(X^K)_d → (X_d)^K` is an isomorphism. -/
instance isIso_cotensorStalk_app_app (K : SSet.{u}) [K.Finite] (X : SimplicialSheaf.{u}) :
    IsIso (((cotensorStalk d).app (op K)).app X) :=
  isIso_stalkComparison_app (sections.obj X) (ihom K)

/-- For a finite simplicial set `K` the stalks of `X^K` are the simplicial sets `(X_d)^K`, naturally
in `X`. -/
def cotensorStalkIso (K : SSet.{u}) [K.Finite] :
    cotensor.obj (op K) ⋙ stalk d ≅ stalk d ⋙ ihom K :=
  mapSectionsStalkIso (ihom K) d

theorem cotensorStalkIso_hom (K : SSet.{u}) [K.Finite] :
    (cotensorStalkIso d K).hom = (cotensorStalk d).app (op K) := rfl

/-- The map `(X^K)_d → (X_d)^K` is compatible with the restrictions along `i : K → L`. -/
theorem stalk_map_cotensor_map {L : SSet.{u}} (i : K ⟶ L) (X : SimplicialSheaf.{u}) :
    (stalk d).map ((cotensor.map i.op).app X) ≫ ((cotensorStalk d).app (op K)).app X =
      ((cotensorStalk d).app (op L)).app X ≫ (MonoidalClosed.pre i).app ((stalk d).obj X) :=
  stalkComparison_naturality (sections.obj X) (MonoidalClosed.pre i)

/-- The evaluation `X^K → X` at a vertex of `K` is on the stalks the evaluation `(X_d)^K → X_d`. -/
theorem stalk_map_cotensorEval (k : K _⦋0⦌) (X : SimplicialSheaf.{u}) :
    (stalk d).map ((cotensorEval k).app X) =
      ((cotensorStalk d).app (op K)).app X ≫ (ihomEval k).app ((stalk d).obj X) :=
  stalk_map_mapSectionsNatTrans_to_id d (ihomEval k) X

/-- The morphism `X → X^K` of the constant maps is on the stalks the map `X_d → (X_d)^K` of the
constant maps. -/
theorem stalk_map_cotensorConst (K : SSet.{u}) (X : SimplicialSheaf.{u}) :
    (stalk d).map ((cotensorConst K).app X) ≫ ((cotensorStalk d).app (op K)).app X =
      (ihomConst K).app ((stalk d).obj X) :=
  stalk_map_mapSectionsNatTrans_from_id d (ihomConst K) X

end Stalks

end GlobalResolutions.SimplicialSheaf
