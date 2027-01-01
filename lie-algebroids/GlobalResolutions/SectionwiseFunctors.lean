module

public import GlobalResolutions.SheafCotensors

/-!
# Functors applied to the sections of simplicial sheaves

Let `G` be a functor from simplicial sets to simplicial sets and let `X` be a simplicial sheaf on
the site of Euclidean open sets. The simplicial sets `G(X(U))` form a presheaf of simplicial sets.
In general it is not a sheaf, and we denote by `G_𝓔 X` its sheafification in each degree. This is a
functor of `X` and of `G`. An example is the colimit `G = Ex^∞` of the iterates of Kan's functor
`Ex`, which does not preserve infinite limits. This functor is not defined in this file.

If `G` preserves colimits of sequences, then the stalks of `G_𝓔 X` are

`(G_𝓔 X)_d ≅ G(X_d)`,

naturally in `X` and `G`. In particular a natural transformation `1 → G` gives a morphism
`X → G_𝓔 X`, and on the stalks this is the map `X_d → G(X_d)`. If `G` preserves finite limits, then
so does `G_𝓔`. If `G` preserves all limits, then the sheafification is not necessary, and `G_𝓔 X` is
the simplicial sheaf with the sections `G(X(U))`, see `SimplicialSheaf.mapSections`.

The construction `G ↦ G_𝓔` preserves colimits. So for a sequence of functors `G_0 → G_1 → …` with
the colimit `G` the simplicial sheaf `G_𝓔 X` is the colimit of the simplicial sheaves `(G_r)_𝓔 X`.

If `G` is left adjoint to `G'`, then `G_𝓔` is left adjoint to the functor which sends `X` to the
simplicial sheaf with the sections `G'(X(U))`. For the product `G = K × -` with a simplicial set `K`
this gives the adjunction between the cotensor `X^K` and the product `K × Y` in simplicial sheaves,
where `K` is considered as a constant simplicial sheaf.

## Main definitions

* `SimplicialSheaf.sheafify`: the sheafification of a presheaf of simplicial sets in each degree. It
  is left adjoint to `SimplicialSheaf.sections`, see `SimplicialSheaf.sheafifyAdjunction`.
* `SimplicialSheaf.sectionwise`: the simplicial sheaf `G_𝓔 X` as a functor of `G` and `X`.
* `SimplicialSheaf.toSectionwise`: the natural maps `G(X(U)) → (G_𝓔 X)(U)`.
* `SimplicialSheaf.sectionwiseUnit`: the morphism `X → G_𝓔 X` of a natural transformation `1 → G`.
* `SimplicialSheaf.sectionwiseStalk`: the natural map `(G_𝓔 X)_d → G(X_d)`.
* `SimplicialSheaf.constantSheaf`: the constant simplicial sheaf of a simplicial set.
* `SimplicialSheaf.toProduct`: the natural maps `K × Y(U) → (K × Y)(U)` to the sections of the
  product in simplicial sheaves.

## Main results

* `SimplicialSheaf.sheafifyStalkIso`: the sheafification does not change the stalks.
* `SimplicialSheaf.isIso_sheafifyAdjunction_unit_app_point`: the sheafification does not change the
  sections over the one-point space.
* `SimplicialSheaf.sectionwiseStalkIso`: `(G_𝓔 X)_d ≅ G(X_d)` if `G` preserves colimits of
  sequences.
* `SimplicialSheaf.preservesColimitsOfShape_nat_colimit`: this condition on `G` is inherited by
  colimits of functors.
* `SimplicialSheaf.stalk_map_sectionwiseUnit`: the morphism `X → G_𝓔 X` on the stalks.
* `SimplicialSheaf.preservesFiniteLimits_sectionwise_obj`: `G_𝓔` preserves finite limits if `G`
  does.
* `SimplicialSheaf.preservesColimitsOfShape_sectionwise`: `G ↦ G_𝓔` preserves colimits.
* `SimplicialSheaf.mapSectionsIsoSectionwise`: the comparison for functors which preserve limits.
* `SimplicialSheaf.productHomEquiv`, `SimplicialSheaf.productHomEquiv_apply`: the morphisms
  `K × Y → X` are the natural families of maps `K × Y(U) → X(U)`. The family of a morphism is its
  composition with the maps `K × Y(U) → (K × Y)(U)`.
* `SimplicialSheaf.productCotensorAdjunction`: the product with `K` is left adjoint to `X ↦ X^K`.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.SimplicialSheaf

open Kernel.Bar Kernel.Bar.TestOpen

universe u

/-! ### Sheafification -/

/-- The sheafification of a presheaf of simplicial sets in each degree. The `n`-simplices of the
simplicial sheaf are the sheafification of the presheaf of the `n`-simplices. -/
def sheafify : (TestOpenᵒᵖ ⥤ SSet.{u}) ⥤ SimplicialSheaf.{u} :=
  flipFunctor _ _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj (presheafToSheaf testTopology (Type u))

/-- The sheafification is left adjoint to the functor which sends a simplicial sheaf to the presheaf
of its simplicial sets of sections. -/
def sheafifyAdjunction : sheafify.{u} ⊣ sections.{u} :=
  (Functor.flipping (C := TestOpenᵒᵖ) (D := SimplexCategoryᵒᵖ) (E := Type u)).toAdjunction.comp
    ((sheafificationAdjunction testTopology (Type u)).whiskerRight SimplexCategoryᵒᵖ)

/-- In each degree the unit of the adjunction is the map from a presheaf of sets to its
sheafification. -/
theorem flip_sheafifyAdjunction_unit_app (P : TestOpenᵒᵖ ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).map (sheafifyAdjunction.unit.app P)).app n =
      CategoryTheory.toSheafify testTopology (P.flip.obj n) := by
  ext U x
  rfl

/-- The sheafification in each degree preserves finite limits. -/
instance preservesFiniteLimits_sheafify : PreservesFiniteLimits sheafify.{u} := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight SimplexCategoryᵒᵖ
      (TestOpenᵒᵖ ⥤ Type u) SmoothSheaf.{u}).obj (presheafToSheaf testTopology (Type u))) :=
    ⟨fun _ _ _ => whiskeringRight_preservesLimitsOfShape _⟩
  exact comp_preservesFiniteLimits (flipFunctor _ _ _) _

/-- The map from the stalk of a presheaf of simplicial sets to the stalk of its sheafification. -/
def sheafifyStalk (d : ℕ) : presheafStalk.{u} d ⟶ sheafify ⋙ stalk d :=
  Functor.whiskerRight sheafifyAdjunction.unit (presheafStalk d)

instance isIso_sheafifyStalk_app (d : ℕ) (P : TestOpenᵒᵖ ⥤ SSet.{u}) :
    IsIso ((sheafifyStalk d).app P) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (((sheafifyStalk d).app P).app n) := by
    change IsIso ((germPoint.{u} d).presheafFiber.map
      (((flipFunctor _ _ _).map (sheafifyAdjunction.unit.app P)).app n))
    rw [flip_sheafifyAdjunction_unit_app]
    exact GrothendieckTopology.Point.W_isInvertedBy_presheafFiber _ _
      (GrothendieckTopology.W_toSheafify testTopology (P.flip.obj n))
  exact NatIso.isIso_of_isIso_app _

/-- The stalks of a presheaf of simplicial sets are the stalks of its sheafification. -/
def sheafifyStalkIso (d : ℕ) : presheafStalk.{u} d ≅ sheafify ⋙ stalk d :=
  have := NatIso.isIso_of_isIso_app (sheafifyStalk.{u} d)
  asIso (sheafifyStalk d)

/-- The sheafification of a presheaf of simplicial sets does not change the simplicial set of the
sections over the one-point space `ℝ^0`. -/
instance isIso_sheafifyAdjunction_unit_app_point (P : TestOpenᵒᵖ ⥤ SSet.{u}) :
    IsIso ((sheafifyAdjunction.unit.app P).app (op point)) := by
  have h := toStalk_naturality (d := 0) (sheafifyAdjunction.unit.app P) (fiberPoint point origin)
  have h₁ : IsIso ((presheafStalk 0).map (sheafifyAdjunction.unit.app P)) :=
    isIso_sheafifyStalk_app 0 P
  have h₂ : IsIso ((sheafifyAdjunction.unit.app P).app (op point) ≫
      toStalk (d := 0) _ (fiberPoint.{u} point origin)) :=
    h ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (toStalk (d := 0) _ (fiberPoint.{u} point origin))

/-! ### Functors on sections -/

/-- Let `G` be a functor from simplicial sets to simplicial sets and let `X` be a simplicial sheaf.
The simplicial sheaf `G_𝓔 X` is the sheafification in each degree of the presheaf `U ↦ G(X(U))` of
simplicial sets. This is a functor of `G` and of `X`. -/
def sectionwise : (SSet.{u} ⥤ SSet.{u}) ⥤ SimplicialSheaf.{u} ⥤ SimplicialSheaf.{u} :=
  Functor.whiskeringRight TestOpenᵒᵖ SSet.{u} SSet.{u} ⋙
    (Functor.whiskeringLeft _ _ _).obj sections ⋙ (Functor.whiskeringRight _ _ _).obj sheafify

theorem sectionwise_obj (G : SSet.{u} ⥤ SSet.{u}) :
    sectionwise.obj G = sections ⋙ (Functor.whiskeringRight _ _ _).obj G ⋙ sheafify := rfl

theorem sectionwise_obj_obj (G : SSet.{u} ⥤ SSet.{u}) (X : SimplicialSheaf.{u}) :
    (sectionwise.obj G).obj X = sheafify.obj (sections.obj X ⋙ G) := rfl

theorem sectionwise_map_app {G G' : SSet.{u} ⥤ SSet.{u}} (τ : G ⟶ G') (X : SimplicialSheaf.{u}) :
    (sectionwise.map τ).app X = sheafify.map (Functor.whiskerLeft (sections.obj X) τ) := rfl

/-- The maps of simplicial sets `G(X(U)) → (G_𝓔 X)(U)`, naturally in `U`. -/
def toSectionwise (G : SSet.{u} ⥤ SSet.{u}) (X : SimplicialSheaf.{u}) :
    sections.obj X ⋙ G ⟶ sections.obj ((sectionwise.obj G).obj X) :=
  sheafifyAdjunction.unit.app (sections.obj X ⋙ G)

section Naturality

variable {G G' : SSet.{u} ⥤ SSet.{u}}

/-- The maps `G(X(U)) → (G_𝓔 X)(U)` are natural in `G`. -/
theorem toSectionwise_naturality_left (τ : G ⟶ G') (X : SimplicialSheaf.{u}) :
    toSectionwise G X ≫ sections.map ((sectionwise.map τ).app X) =
      Functor.whiskerLeft (sections.obj X) τ ≫ toSectionwise G' X :=
  (sheafifyAdjunction.unit.naturality (Functor.whiskerLeft (sections.obj X) τ)).symm

/-- The maps `G(X(U)) → (G_𝓔 X)(U)` are natural in `X`. -/
theorem toSectionwise_naturality_right (G : SSet.{u} ⥤ SSet.{u}) {X Y : SimplicialSheaf.{u}}
    (f : X ⟶ Y) : toSectionwise G X ≫ sections.map ((sectionwise.obj G).map f) =
      Functor.whiskerRight (sections.map f) G ≫ toSectionwise G Y :=
  (sheafifyAdjunction.unit.naturality (Functor.whiskerRight (sections.map f) G)).symm

/-- A natural transformation `1 → G` of functors on simplicial sets gives a morphism of simplicial
sheaves `X → G_𝓔 X`, naturally in `X`. On the sections over `U` it is the composition of the maps
`X(U) → G(X(U)) → (G_𝓔 X)(U)`. -/
def sectionwiseUnit (τ : 𝟭 SSet.{u} ⟶ G) : 𝟭 SimplicialSheaf.{u} ⟶ sectionwise.obj G where
  app X := homOfSections (Functor.whiskerLeft (sections.obj X) τ ≫ toSectionwise G X)
  naturality X Y f := sections.map_injective <| by
    change sections.map f ≫ Functor.whiskerLeft (sections.obj Y) τ ≫ toSectionwise G Y =
      (Functor.whiskerLeft (sections.obj X) τ ≫ toSectionwise G X) ≫
        sections.map ((sectionwise.obj G).map f)
    have h : sections.map f ≫ Functor.whiskerLeft (sections.obj Y) τ =
        Functor.whiskerLeft (sections.obj X) τ ≫ Functor.whiskerRight (sections.map f) G :=
      NatTrans.ext (funext fun U => τ.naturality ((sections.map f).app U))
    rw [Category.assoc, toSectionwise_naturality_right, reassoc_of% h]

theorem sections_map_sectionwiseUnit_app (τ : 𝟭 SSet.{u} ⟶ G) (X : SimplicialSheaf.{u}) :
    sections.map ((sectionwiseUnit τ).app X) =
      Functor.whiskerLeft (sections.obj X) τ ≫ toSectionwise G X := rfl

/-- The morphism `X → G_𝓔 X` is natural in `G`. -/
theorem sectionwiseUnit_comp (τ : 𝟭 SSet.{u} ⟶ G) (σ : G ⟶ G') :
    sectionwiseUnit τ ≫ sectionwise.map σ = sectionwiseUnit (τ ≫ σ) :=
  NatTrans.ext (funext fun X => sections.map_injective <| by
    change (Functor.whiskerLeft (sections.obj X) τ ≫ toSectionwise G X) ≫
        sections.map ((sectionwise.map σ).app X) =
      Functor.whiskerLeft (sections.obj X) (τ ≫ σ) ≫ toSectionwise G' X
    rw [Category.assoc, toSectionwise_naturality_left]
    rfl)

end Naturality

/-! ### Stalks -/

section Stalks

variable (d : ℕ)

/-- The natural map `(G_𝓔 X)_d → G(X_d)`. It sends the germ of the section of `G_𝓔 X` which belongs
to a simplex of `G(X(U))` to the image of this simplex under the map `G(X(U)) → G(X_d)`, see
`SimplicialSheaf.toStalk_sectionwiseStalk`. It is natural in `G` and in `X`. -/
def sectionwiseStalk :
    sectionwise.{u} ⋙ (Functor.whiskeringRight _ _ _).obj (stalk d) ⟶
      (Functor.whiskeringLeft _ _ _).obj (stalk d) where
  app G := Functor.whiskerLeft sections
    (Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj G) (sheafifyStalkIso d).inv ≫
      stalkComparison d G)
  naturality G G' τ := by
    ext X : 2
    change (stalk d).map (sheafify.map (Functor.whiskerLeft (sections.obj X) τ)) ≫
      (sheafifyStalkIso d).inv.app (sections.obj X ⋙ G') ≫
        (stalkComparison d G').app (sections.obj X) =
      ((sheafifyStalkIso d).inv.app (sections.obj X ⋙ G) ≫
        (stalkComparison d G).app (sections.obj X)) ≫ τ.app ((stalk d).obj X)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine ((sheafifyStalkIso d).inv.naturality_assoc
      (Functor.whiskerLeft (sections.obj X) τ) _).trans (congrArg (_ ≫ ·) ?_)
    exact stalkComparison_naturality (sections.obj X) τ

/-- The map `(G_𝓔 X)_d → G(X_d)` is the comparison map for the presheaf `U ↦ G(X(U))`, up to the
identification of the stalks of this presheaf and of its sheafification. -/
theorem sheafifyStalk_sectionwiseStalk (G : SSet.{u} ⥤ SSet.{u}) (X : SimplicialSheaf.{u}) :
    (sheafifyStalk d).app (sections.obj X ⋙ G) ≫ ((sectionwiseStalk d).app G).app X =
      (stalkComparison d G).app (sections.obj X) :=
  (sheafifyStalkIso d).hom_inv_id_app_assoc (sections.obj X ⋙ G) _

variable {d} in
/-- The formula for the map `(G_𝓔 X)_d → G(X_d)`. Let `x` be an element of the fibre at `U` of the
germ point `p_d`. The composition `G(X(U)) → (G_𝓔 X)(U) → (G_𝓔 X)_d → G(X_d)`, where the second map
sends a simplex to its germ at `x`, is the image under `G` of the map `X(U) → X_d`. -/
theorem toStalk_sectionwiseStalk (G : SSet.{u} ⥤ SSet.{u}) (X : SimplicialSheaf.{u})
    {U : TestOpen} (x : (germPoint.{u} d).fiber.obj U) :
    (toSectionwise G X).app (op U) ≫ toStalk (sections.obj ((sectionwise.obj G).obj X)) x ≫
      ((sectionwiseStalk d).app G).app X = G.map (toStalk (sections.obj X) x) := by
  refine (toStalk_naturality_assoc (toSectionwise G X) x _).symm.trans ?_
  exact (congrArg (_ ≫ ·) (sheafifyStalk_sectionwiseStalk d G X)).trans
    (toStalk_stalkComparison (sections.obj X) G x)

/-- If `G` preserves colimits of sequences, then the map `(G_𝓔 X)_d → G(X_d)` is an isomorphism. -/
instance isIso_sectionwiseStalk_app_app (G : SSet.{u} ⥤ SSet.{u}) [PreservesColimitsOfShape ℕ G]
    (X : SimplicialSheaf.{u}) : IsIso (((sectionwiseStalk d).app G).app X) := by
  have h₁ : IsIso ((sheafifyStalkIso d).inv.app (sections.obj X ⋙ G)) := inferInstance
  have h₂ : IsIso ((stalkComparison d G).app (sections.obj X)) := inferInstance
  exact IsIso.comp_isIso' h₁ h₂

/-- A colimit of functors which preserve colimits of sequences preserves colimits of sequences. -/
instance preservesColimitsOfShape_nat_colimit {J : Type*} [Category* J]
    [HasColimitsOfShape J (Type u)] (F : J ⥤ SSet.{u} ⥤ SSet.{u})
    [∀ j, PreservesColimitsOfShape ℕ (F.obj j)] : PreservesColimitsOfShape ℕ (colimit F) := by
  have : PreservesColimitsOfShape ℕ F.flip := preservesColimitsOfShape_of_evaluation _ _ fun j =>
    inferInstanceAs (PreservesColimitsOfShape ℕ (F.obj j))
  exact preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim F).symm

/-- If `G` preserves colimits of sequences, then the stalks of `G_𝓔 X` are the simplicial sets
`G(X_d)`, naturally in `X`. The isomorphism is also natural in `G`, because it is the value at `G`
of the natural transformation `SimplicialSheaf.sectionwiseStalk`. The hypothesis on `G` is inherited
by compositions and, by `SimplicialSheaf.preservesColimitsOfShape_nat_colimit`, by colimits of
functors. Kan's functor `Ex` satisfies it, because the subdivisions `Sd Δ[n]` are finite simplicial
sets. So the isomorphism also exists for the iterates of `Ex` and for their colimit `Ex^∞`. The
functor `Ex^∞` is not defined in this file. -/
def sectionwiseStalkIso (G : SSet.{u} ⥤ SSet.{u}) [PreservesColimitsOfShape ℕ G] :
    sectionwise.obj G ⋙ stalk d ≅ stalk d ⋙ G :=
  have (X : SimplicialSheaf.{u}) : IsIso (((sectionwiseStalk d).app G).app X) := inferInstance
  have := NatIso.isIso_of_isIso_app ((sectionwiseStalk d).app G)
  asIso ((sectionwiseStalk d).app G)

theorem sectionwiseStalkIso_hom (G : SSet.{u} ⥤ SSet.{u}) [PreservesColimitsOfShape ℕ G] :
    (sectionwiseStalkIso d G).hom = (sectionwiseStalk d).app G := rfl

/-- The morphism `X → G_𝓔 X` of a natural transformation `1 → G` is on the stalks the map
`X_d → G(X_d)`. -/
theorem stalk_map_sectionwiseUnit {G : SSet.{u} ⥤ SSet.{u}} (τ : 𝟭 SSet.{u} ⟶ G)
    (X : SimplicialSheaf.{u}) :
    (stalk d).map ((sectionwiseUnit τ).app X) ≫ ((sectionwiseStalk d).app G).app X =
      τ.app ((stalk d).obj X) := by
  refine (congrArg (· ≫ ((sectionwiseStalk d).app G).app X) ((presheafStalk d).map_comp
    (Functor.whiskerLeft (sections.obj X) τ) (toSectionwise G X))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (sheafifyStalk_sectionwiseStalk d G X)).trans ?_
  refine (stalkComparison_naturality (sections.obj X) τ).trans ?_
  rw [stalkComparison_id_app]
  exact Category.id_comp _

end Stalks

/-! ### Limits and colimits -/

/-- If `G` preserves limits of a finite shape `J`, then so does the functor `X ↦ G_𝓔 X`. -/
instance preservesLimitsOfShape_sectionwise_obj {J : Type} [SmallCategory J] [FinCategory J]
    (G : SSet.{u} ⥤ SSet.{u}) [PreservesLimitsOfShape J G] :
    PreservesLimitsOfShape J (sectionwise.obj G) := by
  rw [sectionwise_obj]
  infer_instance

/-- If `G` preserves finite limits, then the functor `X ↦ G_𝓔 X` preserves finite limits. -/
instance preservesFiniteLimits_sectionwise_obj (G : SSet.{u} ⥤ SSet.{u})
    [PreservesFiniteLimits G] : PreservesFiniteLimits (sectionwise.obj G) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- The construction `G ↦ G_𝓔` preserves colimits of functors. If `G` is the colimit of a sequence
of functors `G_0 → G_1 → …`, then `G_𝓔 X` is the colimit of the sequence of the simplicial sheaves
`(G_r)_𝓔 X`. -/
instance preservesColimitsOfShape_sectionwise {J : Type*} [Category* J]
    [HasColimitsOfShape J (Type u)] : PreservesColimitsOfShape J sectionwise.{u} := by
  have : PreservesColimitsOfShape J sheafify.{u} :=
    sheafifyAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact preservesColimitsOfShape_of_evaluation _ _ fun X => inferInstanceAs
    (PreservesColimitsOfShape J
      ((Functor.whiskeringLeft TestOpenᵒᵖ SSet.{u} SSet.{u}).obj (sections.obj X) ⋙ sheafify))

/-! ### Functors which preserve limits -/

section Comparison

variable (G : SSet.{u} ⥤ SSet.{u}) [PreservesLimitsOfSize.{0, 0} G]

/-- Let `G` preserve limits. This is the morphism from the simplicial sheaf with the sections
`G(X(U))` to the simplicial sheaf `G_𝓔 X`. -/
def mapSectionsToSectionwise : mapSections G ⟶ sectionwise.obj G where
  app X := homOfSections (toSectionwise G X)
  naturality _ _ f := sections.map_injective (toSectionwise_naturality_right G f).symm

instance isIso_mapSectionsToSectionwise : IsIso (mapSectionsToSectionwise G) := by
  have (X : SimplicialSheaf.{u}) : IsIso ((mapSectionsToSectionwise G).app X) := by
    have : IsIso (sections.map ((mapSectionsToSectionwise G).app X)) :=
      sheafifyAdjunction.isIso_unit_app_iff_mem_essImage.mpr
        (sections.obj_mem_essImage ((mapSections G).obj X))
    exact isIso_of_fully_faithful sections _
  exact NatIso.isIso_of_isIso_app _

/-- If `G` preserves limits, then `G_𝓔 X` is the simplicial sheaf with the sections `G(X(U))`. -/
def mapSectionsIsoSectionwise : mapSections G ≅ sectionwise.obj G :=
  asIso (mapSectionsToSectionwise G)

/-- The comparison of the two constructions is natural in `G`. -/
theorem mapSectionsNatTrans_comp_mapSectionsToSectionwise {G G' : SSet.{u} ⥤ SSet.{u}}
    [PreservesLimitsOfSize.{0, 0} G] [PreservesLimitsOfSize.{0, 0} G'] (τ : G ⟶ G') :
    mapSectionsNatTrans τ ≫ mapSectionsToSectionwise G' =
      mapSectionsToSectionwise G ≫ sectionwise.map τ :=
  NatTrans.ext (funext fun X => sections.map_injective
    (toSectionwise_naturality_left τ X).symm)

/-- The comparison of the two constructions is compatible with the morphisms from `X` which belong
to a natural transformation `1 → G`. -/
theorem mapSectionsNatTrans_from_id_comp {G : SSet.{u} ⥤ SSet.{u}}
    [PreservesLimitsOfSize.{0, 0} G] (τ : 𝟭 SSet.{u} ⟶ G) :
    mapSectionsNatTrans (G := 𝟭 SSet.{u}) τ ≫ mapSectionsToSectionwise G = sectionwiseUnit τ :=
  rfl

/-- The comparison of the two constructions is compatible with the maps from the stalks to
`G(X_d)`. -/
theorem stalk_map_mapSectionsToSectionwise (d : ℕ) (X : SimplicialSheaf.{u}) :
    (stalk d).map ((mapSectionsToSectionwise G).app X) ≫ ((sectionwiseStalk d).app G).app X =
      (mapSectionsStalk G d).app X :=
  sheafifyStalk_sectionwiseStalk d G X

end Comparison

/-! ### Adjunctions -/

/-- Let `L` be left adjoint to `R`, for functors `L` and `R` on simplicial sets. Then `L_𝓔` is left
adjoint to the functor which sends `X` to the simplicial sheaf with the sections `R(X(U))`. -/
def sectionwiseAdjunction {L R : SSet.{u} ⥤ SSet.{u}} (adj : L ⊣ R)
    [PreservesLimitsOfSize.{0, 0} R] : sectionwise.obj L ⊣ mapSections R :=
  ((adj.whiskerRight TestOpenᵒᵖ).comp sheafifyAdjunction).restrictFullyFaithful
    fullyFaithfulSections (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

section Product

variable (K : SSet.{u})

/-- The constant simplicial sheaf of a simplicial set `K`. This is the sheafification of the
constant presheaf `U ↦ K`. -/
def constantSheaf : SSet.{u} ⥤ SimplicialSheaf.{u} := Functor.const TestOpenᵒᵖ ⋙ sheafify

/-- The projections `K × P(U) → K` for a presheaf `P` of simplicial sets. -/
def tensorLeftFst (P : TestOpenᵒᵖ ⥤ SSet.{u}) :
    P ⋙ tensorLeft K ⟶ (Functor.const TestOpenᵒᵖ).obj K where
  app U := CartesianMonoidalCategory.fst K (P.obj U)
  naturality _ _ f := (CartesianMonoidalCategory.whiskerLeft_fst K (P.map f)).trans
    (Category.comp_id _).symm

/-- The projection `K × Z → Z` of simplicial sets, naturally in `Z`. -/
def tensorLeftSnd : tensorLeft K ⟶ 𝟭 SSet.{u} where
  app Z := CartesianMonoidalCategory.snd K Z
  naturality _ _ f := CartesianMonoidalCategory.whiskerLeft_snd K f

/-- The presheaf `U ↦ K × P(U)` is the product of the constant presheaf of `K` and of `P`. -/
def isLimitTensorLeft (P : TestOpenᵒᵖ ⥤ SSet.{u}) :
    IsLimit (BinaryFan.mk (P := P ⋙ tensorLeft K) (tensorLeftFst K P)
      (Functor.whiskerLeft P (tensorLeftSnd K) : _ ⟶ P)) :=
  evaluationJointlyReflectsLimits _ fun U => (isLimitMapConeBinaryFanEquiv _ _ _).symm
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct K (P.obj U))

/-- The projection from the sheafification of `U ↦ K × Y(U)` to the constant simplicial sheaf of
`K`. -/
def productFst : sectionwise.obj (tensorLeft K) ⟶
    (Functor.const SimplicialSheaf.{u}).obj (constantSheaf.obj K) where
  app Y := sheafify.map (tensorLeftFst K (sections.obj Y))
  naturality Y Y' f := by
    refine (sheafify.map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact congrArg sheafify.map (NatTrans.ext (funext fun U =>
      CartesianMonoidalCategory.whiskerLeft_fst K ((sections.map f).app U)))

/-- The projection from the sheafification of `U ↦ K × Y(U)` to `Y`. -/
def productSnd : sectionwise.obj (tensorLeft K) ⟶ 𝟭 SimplicialSheaf.{u} :=
  sectionwise.map (tensorLeftSnd K) ≫ sheafifyAdjunction.counit

/-- The sheafification of `U ↦ K × Y(U)` is the product of the constant simplicial sheaf of `K` and
of `Y` in the category of simplicial sheaves. -/
def isLimitProduct (Y : SimplicialSheaf.{u}) :
    IsLimit (BinaryFan.mk ((productFst K).app Y) ((productSnd K).app Y)) :=
  BinaryFan.isLimitCompRightIso _ (sheafifyAdjunction.counit.app Y)
    (mapIsLimitOfPreservesOfIsLimit sheafify _ _ (isLimitTensorLeft K (sections.obj Y)))

/-- The sheafification of `U ↦ K × Y(U)` is the product of the constant simplicial sheaf of `K` and
of `Y`, naturally in `Y`. -/
def productIso : sectionwise.obj (tensorLeft K) ≅ prod.functor.obj (constantSheaf.obj K) :=
  NatIso.ofComponents (fun Y => (isLimitProduct K Y).conePointUniqueUpToIso (limit.isLimit _))
    fun {Y Y'} f => by
      have h₁ (Y : SimplicialSheaf.{u}) : ((isLimitProduct K Y).conePointUniqueUpToIso
          (limit.isLimit (pair (constantSheaf.obj K) Y))).hom ≫ prod.fst = (productFst K).app Y :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.left)
      have h₂ (Y : SimplicialSheaf.{u}) : ((isLimitProduct K Y).conePointUniqueUpToIso
          (limit.isLimit (pair (constantSheaf.obj K) Y))).hom ≫ prod.snd = (productSnd K).app Y :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.right)
      refine Limits.prod.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ Y')).trans ?_)
        refine ((productFst K).naturality f).trans
          ((Category.comp_id _).trans ((h₁ Y).symm.trans ?_))
        exact (congrArg (_ ≫ ·) ((prod.map_fst (𝟙 _) f).trans (Category.comp_id _)).symm).trans
          (Category.assoc _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂ Y')).trans ?_)
        refine ((productSnd K).naturality f).trans ((congrArg (· ≫ f) (h₂ Y).symm).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.map_snd (𝟙 _) f).symm).trans
          (Category.assoc _ _ _).symm)

theorem productIso_hom_app_fst (Y : SimplicialSheaf.{u}) :
    (productIso K).hom.app Y ≫ prod.fst = (productFst K).app Y :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitProduct K Y) _ (Discrete.mk WalkingPair.left)

theorem productIso_hom_app_snd (Y : SimplicialSheaf.{u}) :
    (productIso K).hom.app Y ≫ prod.snd = (productSnd K).app Y :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitProduct K Y) _ (Discrete.mk WalkingPair.right)

/-- Let `K × Y` be the product of the constant simplicial sheaf of `K` and of `Y` in the category of
simplicial sheaves. These are the natural maps of simplicial sets `K × Y(U) → (K × Y)(U)`. The
components are the map from `K` to the sections over `U` of the constant simplicial sheaf and the
identity of `Y(U)`, see `SimplicialSheaf.toProduct_fst` and `SimplicialSheaf.toProduct_snd`. -/
def toProduct (Y : SimplicialSheaf.{u}) :
    sections.obj Y ⋙ tensorLeft K ⟶ sections.obj (constantSheaf.obj K ⨯ Y) :=
  toSectionwise (tensorLeft K) Y ≫ sections.map ((productIso K).hom.app Y)

/-- The first component of the map `K × Y(U) → (K × Y)(U)` is the projection to `K` followed by the
map from `K` to the sections over `U` of the constant simplicial sheaf of `K`. -/
theorem toProduct_fst (Y : SimplicialSheaf.{u}) :
    toProduct K Y ≫ sections.map prod.fst =
      tensorLeftFst K (sections.obj Y) ≫ sheafifyAdjunction.unit.app _ := by
  refine (Category.assoc _ _ _).trans ?_
  rw [← sections.map_comp, productIso_hom_app_fst]
  exact (sheafifyAdjunction.unit.naturality (tensorLeftFst K (sections.obj Y))).symm

/-- The second component of the map `K × Y(U) → (K × Y)(U)` is the projection to `Y(U)`. -/
theorem toProduct_snd (Y : SimplicialSheaf.{u}) :
    toProduct K Y ≫ sections.map prod.snd =
      Functor.whiskerLeft (sections.obj Y) (tensorLeftSnd K) := by
  refine (Category.assoc _ _ _).trans ?_
  rw [← sections.map_comp, productIso_hom_app_snd]
  refine (congrArg (_ ≫ ·) (sections.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [toSectionwise_naturality_left]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (sheafifyAdjunction.right_triangle_components Y)).trans ?_
  exact Category.comp_id _

/-- Two maps from a presheaf of simplicial sets to the sections of a product of simplicial sheaves
are equal if their compositions with the two projections are equal. -/
theorem sections_prod_hom_ext {P : TestOpenᵒᵖ ⥤ SSet.{u}} {X Y : SimplicialSheaf.{u}}
    {φ ψ : P ⟶ sections.obj (X ⨯ Y)} (h₁ : φ ≫ sections.map prod.fst = ψ ≫ sections.map prod.fst)
    (h₂ : φ ≫ sections.map prod.snd = ψ ≫ sections.map prod.snd) : φ = ψ := by
  refine (sheafifyAdjunction.homEquiv _ _).symm.injective (Limits.prod.hom_ext ?_ ?_)
  · rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm,
      h₁]
  · rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm,
      h₂]

variable {K} in
/-- The maps `K × Y(U) → (K × Y)(U)` are natural in `K`. -/
theorem toProduct_naturality_left {K' : SSet.{u}} (α : K ⟶ K') (Y : SimplicialSheaf.{u}) :
    toProduct K Y ≫ sections.map (prod.map (constantSheaf.map α) (𝟙 Y)) =
      Functor.whiskerLeft (sections.obj Y) ((tensoringLeft SSet.{u}).map α) ≫ toProduct K' Y := by
  have h₁ : sections.map (prod.map (constantSheaf.map α) (𝟙 Y)) ≫ sections.map prod.fst =
      sections.map prod.fst ≫ sections.map (constantSheaf.map α) := by
    rw [← sections.map_comp, prod.map_fst, sections.map_comp]
  have h₂ : sections.map (prod.map (constantSheaf.map α) (𝟙 Y)) ≫ sections.map prod.snd =
      sections.map prod.snd := by
    rw [← sections.map_comp, prod.map_snd, Category.comp_id]
  refine sections_prod_hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₁).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (toProduct_fst K Y)).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (toProduct_fst K' Y)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (sheafifyAdjunction.unit.naturality
      ((Functor.const TestOpenᵒᵖ).map α)).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (NatTrans.ext (funext fun U =>
      (CartesianMonoidalCategory.whiskerRight_fst α _).symm))).trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₂).trans <|
      (toProduct_snd K Y).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (toProduct_snd K' Y)).symm.trans
      (Category.assoc _ _ _).symm)
    exact NatTrans.ext (funext fun U => (CartesianMonoidalCategory.whiskerRight_snd α _).symm)

/-- Over the one-point space `ℝ^0` the product in simplicial sheaves is the product of simplicial
sets: the map `K × Y(ℝ^0) → (K × Y)(ℝ^0)` is an isomorphism. -/
instance isIso_toProduct_app_point (Y : SimplicialSheaf.{u}) :
    IsIso ((toProduct K Y).app (op point)) := by
  have h₁ : IsIso ((toSectionwise (tensorLeft K) Y).app (op point)) :=
    isIso_sheafifyAdjunction_unit_app_point _
  have h₂ : IsIso ((sections.map ((productIso K).hom.app Y)).app (op point)) := inferInstance
  exact IsIso.comp_isIso' h₁ h₂

/-- Let `K × Y` be the product of the constant simplicial sheaf of `K` and of `Y` in the category of
simplicial sheaves. The morphisms from `K × Y` to a simplicial sheaf `X` are the same as the
families of maps of simplicial sets `K × Y(U) → X(U)` which are natural in `U`. So it makes no
difference for the morphisms to a simplicial sheaf whether the product is taken in simplicial
presheaves or in simplicial sheaves. -/
def productHomEquiv (Y X : SimplicialSheaf.{u}) :
    (constantSheaf.obj K ⨯ Y ⟶ X) ≃ (sections.obj Y ⋙ tensorLeft K ⟶ sections.obj X) :=
  ((productIso K).app Y).symm.homFromEquiv.trans (sheafifyAdjunction.homEquiv _ _)

/-- The family of maps `K × Y(U) → X(U)` which corresponds to a morphism `f : K × Y → X` of
simplicial sheaves is the composition of the maps `K × Y(U) → (K × Y)(U)` with `f`. -/
theorem productHomEquiv_apply (Y X : SimplicialSheaf.{u}) (f : constantSheaf.obj K ⨯ Y ⟶ X) :
    productHomEquiv K Y X f = toProduct K Y ≫ sections.map f := by
  refine (sheafifyAdjunction.homEquiv_unit _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (sections.map_comp _ _)).trans (Category.assoc _ _ _).symm

/-- The functor `Y ↦ K × Y` on simplicial sheaves, where `K` is considered as a constant simplicial
sheaf, is left adjoint to the functor `X ↦ X^K`. -/
def productCotensorAdjunction :
    prod.functor.obj (constantSheaf.obj K) ⊣ cotensor.obj (op K) :=
  (sectionwiseAdjunction (ihom.adjunction K)).ofNatIsoLeft (productIso K)

end Product

end GlobalResolutions.SimplicialSheaf
