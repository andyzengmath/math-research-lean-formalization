module

public import GlobalResolutions.PresheafMapping
public import GlobalResolutions.SectionwiseFunctors
public import GlobalResolutions.SheafCopower
public import GlobalResolutions.SimplicialSheaves

/-!
# Products with simplicial sets in simplicial sheaves over a manifold

Let `S` and `T` be simplicial presheaves over a manifold `M` and let `K` be a simplicial set. The
product `S ⊗ K` of presheaves (`SimplicialPresheaf.copower`) has the simplicial sets `S(U) × K` as
sections over `U`. If `S` is a simplicial sheaf, then there is also the product `K × S` in the
category of simplicial sheaves, where `K` is considered as a constant simplicial sheaf. It is the
sheafification of the first product. Both products are simplicial presheaves over `M`, where the
maps to `M` are those of `S`, and there is a morphism `S ⊗ K → K × S` over `M`.

We show that both products have the same morphisms to a simplicial sheaf `T` over `M`: each morphism
`S ⊗ K → T` over `M` factors uniquely through the morphism `S ⊗ K → K × S`. For the standard
simplices `K = Δ[n]` it follows that the mapping space from `S` to `T` is the simplicial set

`[n] ↦ Hom(Δ[n] × S, T)`

of morphisms over `M` from products of simplicial sheaves. So for simplicial sheaves the mapping
spaces of `SimplicialPresheaf.mapping`, which are defined by the products of presheaves, are the
mapping spaces of simplicial sheaves over `M`.

Without the maps to `M` the comparison is the universal property of the sheafification. The maps
`U → M` of the vertices over all open sets `U` are determined by the points of `M` which belong to
the vertices over the one-point space, and over this space the two products are the same. So the
comparison holds for the morphisms over `M` too.

For simplicial sheaves `S` and `T` without maps to `M` the product `S ⊗ K` of
`GlobalResolutions.SheafCopower`, which is the sheafification in each degree of the product of
presheaves, is the product `K × S` in the category of simplicial sheaves. So the mapping space of
Mathlib from `S` to `T` is the simplicial set `[n] ↦ Hom(Δ[n] × S, T)` as well.

## Main definitions

* `SimplicialPresheaf.ofMap`: a presheaf of simplicial sets with a map to a simplicial presheaf over
  `M` is a simplicial presheaf over `M`.
* `SimplicialPresheaf.homOfPoint`: a map of presheaves of simplicial sets is a morphism over `M` if
  it does not change the points of `M` which belong to the vertices over the one-point space.
* `SimplicialPresheaf.sheafProduct`: the product `K × S` in simplicial sheaves as a functor of `K`.
* `SimplicialPresheaf.toSheafProduct`: the morphism `S ⊗ K → K × S` over `M`.
* `SimplicialPresheaf.toSheafCopower`: the maps from `K × S(U)` to the sections of the product
  `S ⊗ K` of simplicial sheaves without a map to `M`.

## Main results

* `SimplicialPresheaf.sheafCopowerSectionsEquiv`, `SimplicialPresheaf.sheafCopowerIso`: the product
  `S ⊗ K` of simplicial sheaves represents the natural families of maps `K × S(U) → T(U)`, and it is
  the product `K × S`.
* `SimplicialPresheaf.sheafMappingIsoProduct`: the mapping space of two simplicial sheaves in terms
  of the products `Δ[n] × S`.
* `SimplicialPresheaf.isSheaf_sheafProduct`: the product `K × S` satisfies the sheaf condition.
* `SimplicialPresheaf.bijective_toSheafProduct_comp_sections`: both products have the same maps to a
  simplicial sheaf, without the condition on the maps to `M`.
* `SimplicialPresheaf.bijective_toSheafProduct_comp`, `SimplicialPresheaf.sheafProductHomIso`: both
  products have the same morphisms over `M` to a simplicial sheaf.
* `SimplicialPresheaf.mappingIsoSheafProduct`: the mapping space from `S` to `T` in terms of the
  products in simplicial sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory Limits Opposite MonoidalCategory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.SimplicialPresheaf

open Kernel.Bar Kernel.Bar.TestOpen SimplicialSheaf

universe u

/-! ### Simplicial sheaves without a map to `M` -/

section Copower

variable (S : SimplicialSheaf.{u}) (K : SSet.{u}) (T : SimplicialSheaf.{u})

/-- The maps of simplicial sets `K × S(U) → (S ⊗ K)(U)`, `(k, σ) ↦ (σ, k)`, naturally in `U`. -/
def toSheafCopower : sections.obj S ⋙ tensorLeft K ⟶ sections.obj ((sheafCopower S).obj K) where
  app U :=
    { app := fun n => ↾fun z : K.obj n × ((sections.obj S).obj U).obj n =>
        sheafCopowerMk (U := U.unop) (p := n.unop.len) z.2 z.1
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun z =>
        (sheafCopower_obj_map_mk θ.unop z.2 z.1).symm }
  naturality _ _ φ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    (sheafCopower_obj_parameter_mk φ.unop z.2 z.1).symm

/-- The morphisms from `S ⊗ K` to a simplicial sheaf `T` are the same as the families of maps of
simplicial sets `K × S(U) → T(U)` which are natural in `U`. The family of a morphism is its
composition with the maps `SimplicialPresheaf.toSheafCopower`. -/
def sheafCopowerSectionsEquiv : ((sheafCopower S).obj K ⟶ T) ≃
    (sections.obj S ⋙ tensorLeft K ⟶ sections.obj T) where
  toFun f := toSheafCopower S K ≫ sections.map f
  invFun g := sheafCopowerDesc
    { app := fun c k => ObjectProperty.homMk
        { app := fun U => ↾fun σ => (g.app U).app c (k, σ)
          naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun σ =>
            congrArg (fun a => a.app c (k, σ)) (g.naturality φ) }
      naturality := fun θ k => Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
        ConcreteCategory.hom_ext _ _ fun σ =>
          ConcreteCategory.congr_hom ((g.app U).naturality θ)
            ((k, σ) : K.obj _ × ((sections.obj S).obj U).obj _) }
  left_inv _ := sheafCopower_hom_ext fun _ _ σ k => sheafCopowerDesc_mk _ σ k
  right_inv _ := NatTrans.ext <| funext fun U => NatTrans.ext <| funext fun n =>
    ConcreteCategory.hom_ext _ _ fun z =>
      sheafCopowerDesc_mk (U := U.unop) (p := n.unop.len) _ z.2 z.1

theorem sheafCopowerSectionsEquiv_apply (f : (sheafCopower S).obj K ⟶ T) :
    sheafCopowerSectionsEquiv S K T f = toSheafCopower S K ≫ sections.map f := rfl

private theorem toSheafCopower_symm_apply (g : sections.obj S ⋙ tensorLeft K ⟶ sections.obj T) :
    toSheafCopower S K ≫ sections.map ((sheafCopowerSectionsEquiv S K T).symm g) = g :=
  (sheafCopowerSectionsEquiv S K T).apply_symm_apply g

private theorem toProduct_symm_apply (g : sections.obj S ⋙ tensorLeft K ⟶ sections.obj T) :
    toProduct K S ≫ sections.map ((productHomEquiv K S T).symm g) = g :=
  (productHomEquiv_apply K S T _).symm.trans ((productHomEquiv K S T).apply_symm_apply g)

/-- The product `S ⊗ K` of `GlobalResolutions.SheafCopower` is the product `K × S` of simplicial
sheaves, where `K` is considered as a constant simplicial sheaf. Both represent the families of maps
`K × S(U) → T(U)` which are natural in `U`. The simplex of `S ⊗ K` which belongs to a pair `(σ, k)`
corresponds to the simplex with the components `k` and `σ`, see
`SimplicialPresheaf.toSheafCopower_objIso_hom`. -/
def sheafCopowerObjIso : (sheafCopower S).obj K ≅ constantSheaf.obj K ⨯ S where
  hom := (sheafCopowerSectionsEquiv S K _).symm (toProduct K S)
  inv := (productHomEquiv K S _).symm (toSheafCopower S K)
  hom_inv_id := (sheafCopowerSectionsEquiv S K _).injective <| by
    rw [sheafCopowerSectionsEquiv_apply, sheafCopowerSectionsEquiv_apply, sections.map_comp,
      ← Category.assoc, toSheafCopower_symm_apply, toProduct_symm_apply, sections.map_id,
      Category.comp_id]
  inv_hom_id := (productHomEquiv K S _).injective <| by
    rw [productHomEquiv_apply, productHomEquiv_apply, sections.map_comp, ← Category.assoc,
      toProduct_symm_apply, toSheafCopower_symm_apply, sections.map_id, Category.comp_id]

/-- The isomorphism `S ⊗ K ≅ K × S` is compatible with the maps from `K × S(U)` to the sections of
both sides. -/
theorem toSheafCopower_objIso_hom :
    toSheafCopower S K ≫ sections.map (sheafCopowerObjIso S K).hom = toProduct K S :=
  toSheafCopower_symm_apply S K _ _

variable {K} in
private theorem toSheafCopower_naturality_left {K' : SSet.{u}} (α : K ⟶ K') :
    toSheafCopower S K ≫ sections.map ((sheafCopower S).map α) =
      Functor.whiskerLeft (sections.obj S) ((tensoringLeft SSet.{u}).map α) ≫
        toSheafCopower S K' :=
  NatTrans.ext <| funext fun U => NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _
    fun z => sheafCopower_map_mk (U := U.unop) (p := n.unop.len) α z.2 z.1

/-- The product `S ⊗ K` of `GlobalResolutions.SheafCopower` is the product `K × S` in the category
of simplicial sheaves, naturally in the simplicial set `K`. -/
def sheafCopowerIso : sheafCopower S ≅ constantSheaf ⋙ prod.functor.flip.obj S :=
  NatIso.ofComponents (sheafCopowerObjIso S) fun {K K'} α =>
    (sheafCopowerSectionsEquiv S K _).injective <| by
      rw [sheafCopowerSectionsEquiv_apply, sheafCopowerSectionsEquiv_apply, sections.map_comp,
        sections.map_comp, ← Category.assoc, ← Category.assoc, toSheafCopower_naturality_left,
        Category.assoc, toSheafCopower_objIso_hom, toSheafCopower_objIso_hom]
      exact (toProduct_naturality_left α S).symm

/-- The mapping space from `S` to `T` in the simplicial category of the simplicial objects of the
category of sheaves is the simplicial set `[n] ↦ Hom(Δ[n] × S, T)`, where the products are formed in
the category of simplicial sheaves. -/
def sheafMappingIsoProduct :
    sHom S T ≅ (SSet.stdSimplex ⋙ constantSheaf ⋙ prod.functor.flip.obj S).op ⋙ yoneda.obj T :=
  sheafMappingIso S T ≪≫ Functor.isoWhiskerRight
    (NatIso.op (Functor.isoWhiskerLeft SSet.stdSimplex (sheafCopowerIso S).symm)) (yoneda.obj T)

end Copower

/-! ### Maps of presheaves and morphisms over `M` -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S T : SimplicialPresheaf.{u} I M}

/-- Let `p : P → S` be a map of presheaves of simplicial sets, where `S` is a simplicial presheaf
over `M`. Then `P` is a simplicial presheaf over `M` as well. The map `U → M` of a vertex `x` of
`P(U)` is that of the vertex `p(x)` of `S(U)`. -/
def ofMap {P : TestOpenᵒᵖ ⥤ SSet.{u}} (p : P ⟶ S.toFunctor) : SimplicialPresheaf.{u} I M where
  toFunctor := P
  base {U} x := S.base ((p.app (op U)).app _ x)
  contMDiff_base _ := S.contMDiff_base _
  base_map φ x t := (congrArg (fun a => S.base (a.app (op ⦋0⦌) x) t) (p.naturality φ.op)).trans
    (S.base_map φ _ t)

/-- Let `φ : S → T` be a map of presheaves of simplicial sets between simplicial presheaves over
`M`. If `φ` does not change the points of `M` which belong to the vertices over the one-point space,
then `φ` is a morphism over `M`. The reason is that the value at `t ∈ U` of the map `U → M` of a
vertex over `U` is the point of `M` which belongs to the restriction of this vertex to `t`. -/
def homOfPoint (φ : S.toFunctor ⟶ T.toFunctor)
    (h : ∀ x : S.Simplex point 0, T.base ((φ.app (op point)).app _ x) = S.base x) : S ⟶ T where
  toNatTrans := φ
  base_app {U} x := funext fun t => by
    have e := congrArg (fun a => a.app (op ⦋0⦌) x) (φ.naturality (pointAt t).op)
    exact (T.base_map (pointAt t) _ origin).symm.trans <|
      (congrArg (fun y => T.base y origin) e.symm).trans <|
      (congrFun (h (pull (pointAt t) x)) origin).trans (S.base_map (pointAt t) x origin)

/-! ### The product in simplicial sheaves -/

/-- The product `K × S` of a simplicial set `K` and a simplicial sheaf `S` over `M` in the category
of simplicial sheaves, as a functor of `K`. Here `K` is considered as a constant simplicial sheaf.
The map to `M` is that of `S`. -/
def sheafProduct (hS : S.IsSheaf) : SSet.{u} ⥤ SimplicialPresheaf.{u} I M :=
  let F := constantSheaf ⋙ prod.functor.flip.obj hS.simplicialSheaf ⋙ sections
  { obj := fun K => ofMap (S := S) (P := F.obj K) (sections.map prod.snd)
    map := fun α =>
      { toNatTrans := F.map α
        base_app := fun {U} x => by
          have h : sections.map (prod.map (constantSheaf.map α) (𝟙 hS.simplicialSheaf)) ≫
              sections.map prod.snd = sections.map prod.snd := by
            rw [← sections.map_comp, prod.map_snd, Category.comp_id]
          exact congrArg (fun a => S.base ((a.app (op U)).app (op ⦋0⦌) x)) h }
    map_id := fun K => Hom.ext (F.map_id K)
    map_comp := fun α β => Hom.ext (F.map_comp α β) }

/-- The simplicial sets of sections of `K × S` are those of the product in simplicial sheaves. -/
theorem sheafProduct_obj_toFunctor (hS : S.IsSheaf) (K : SSet.{u}) :
    ((sheafProduct hS).obj K).toFunctor =
      sections.obj (constantSheaf.obj K ⨯ hS.simplicialSheaf) := rfl

/-- The product `K × S` in simplicial sheaves satisfies the sheaf condition. -/
theorem isSheaf_sheafProduct (hS : S.IsSheaf) (K : SSet.{u}) : ((sheafProduct hS).obj K).IsSheaf :=
  fun n => ((constantSheaf.obj K ⨯ hS.simplicialSheaf).obj (op ⦋n⦌)).property

/-- The morphism `S ⊗ K → K × S` over `M` from the product of presheaves to the product in
simplicial sheaves, naturally in `K`. It sends a pair `(σ, k)` to the pair with the components `k`
and `σ`. -/
def toSheafProduct (hS : S.IsSheaf) : copower S ⟶ sheafProduct hS where
  app K :=
    { toNatTrans := Functor.whiskerLeft S.toFunctor
        (BraidedCategory.tensorLeftIsoTensorRight K).inv ≫ toProduct K hS.simplicialSheaf
      base_app := fun {U} x => by
        let y : (K ⊗ S.toFunctor.obj (op U)) _⦋0⦌ := (x.2, x.1)
        exact congrArg (fun a : S.toFunctor ⋙ tensorLeft K ⟶ S.toFunctor =>
          S.base ((a.app (op U)).app (op ⦋0⦌) y)) (toProduct_snd K hS.simplicialSheaf) }
  naturality K K' α := Hom.ext <| by
    have h := toProduct_naturality_left α hS.simplicialSheaf
    exact ((Category.assoc _ _ _).trans (congrArg (Functor.whiskerLeft S.toFunctor
      (BraidedCategory.tensorLeftIsoTensorRight K).inv ≫ ·) h)).symm

/-- Over the one-point space `ℝ^0` the two products are the same: the morphism `S ⊗ K → K × S` gives
an isomorphism of the simplicial sets of sections over `ℝ^0`. -/
instance isIso_toSheafProduct_app_point (hS : S.IsSheaf) (K : SSet.{u}) :
    IsIso ((Hom.toNatTrans ((toSheafProduct hS).app K)).app (op point)) := by
  have h₁ : IsIso ((BraidedCategory.tensorLeftIsoTensorRight K).inv.app
    (S.toFunctor.obj (op point))) := inferInstance
  have h₂ : IsIso ((toProduct K hS.simplicialSheaf).app (op point)) := inferInstance
  exact IsIso.comp_isIso' h₁ h₂

/-! ### The comparison of the morphisms -/

/-- The comparison without the maps to `M`. The morphisms of simplicial sheaves `K × S → T` are the
same as the maps of presheaves of simplicial sets `S ⊗ K → T`. -/
theorem bijective_toSheafProduct_comp_sections (hS : S.IsSheaf) (hT : T.IsSheaf) (K : SSet.{u}) :
    Function.Bijective fun f : constantSheaf.obj K ⨯ hS.simplicialSheaf ⟶ hT.simplicialSheaf =>
      Hom.toNatTrans ((toSheafProduct hS).app K) ≫ sections.map f := by
  let e := (Functor.isoWhiskerLeft S.toFunctor
    (BraidedCategory.tensorLeftIsoTensorRight K)).homFromEquiv (Z := T.toFunctor)
  have h : (fun f : constantSheaf.obj K ⨯ hS.simplicialSheaf ⟶ hT.simplicialSheaf =>
      Hom.toNatTrans ((toSheafProduct hS).app K) ≫ sections.map f) =
      e ∘ productHomEquiv K hS.simplicialSheaf hT.simplicialSheaf := by
    funext f
    exact (Category.assoc _ _ _).trans
      (congrArg e (productHomEquiv_apply K hS.simplicialSheaf hT.simplicialSheaf f)).symm
  rw [h]
  exact e.bijective.comp (productHomEquiv K _ _).bijective

/-- Let `S` and `T` be simplicial sheaves over `M` and let `K` be a simplicial set. Each morphism
`S ⊗ K → T` over `M` from the product of presheaves is the composition of the morphism
`S ⊗ K → K × S` with a unique morphism `K × S → T` over `M` from the product in simplicial
sheaves. -/
theorem bijective_toSheafProduct_comp (hS : S.IsSheaf) (hT : T.IsSheaf) (K : SSet.{u}) :
    Function.Bijective fun f : (sheafProduct hS).obj K ⟶ T => (toSheafProduct hS).app K ≫ f := by
  have hb := bijective_toSheafProduct_comp_sections hS hT K
  constructor
  · intro f f' h
    have h' := hb.1 (a₁ := homOfSections (Y := hT.simplicialSheaf) (Hom.toNatTrans f))
      (a₂ := homOfSections (Y := hT.simplicialSheaf) (Hom.toNatTrans f'))
      (congrArg Hom.toNatTrans h)
    exact Hom.ext (congrArg sections.map h')
  · intro g
    obtain ⟨f, hf⟩ := hb.2 (Hom.toNatTrans g)
    refine ⟨homOfPoint (sections.map f) fun x => ?_, Hom.ext hf⟩
    have hi : IsIso (((Hom.toNatTrans ((toSheafProduct hS).app K)).app (op point)).app
      (op ⦋0⦌)) := inferInstance
    obtain ⟨y, rfl⟩ := ((isIso_iff_bijective _).mp hi).2 x
    have h := congrArg (fun a => (a.app (op point)).app (op ⦋0⦌) y) hf
    exact (congrArg T.base h).trans ((Hom.base_app g y).trans
      (Hom.base_app ((toSheafProduct hS).app K) y).symm)

/-- Let `S` and `T` be simplicial sheaves over `M`. The morphisms `K × S → T` over `M` from the
product in simplicial sheaves are the same as the morphisms `S ⊗ K → T` over `M` from the product of
presheaves, naturally in the simplicial set `K`. The correspondence is the composition with the
morphism `S ⊗ K → K × S`. -/
def sheafProductHomIso (hS : S.IsSheaf) (hT : T.IsSheaf) :
    (sheafProduct hS).op ⋙ yoneda.obj T ≅ (copower S).op ⋙ yoneda.obj T :=
  NatIso.ofComponents
    (fun K => (Equiv.ofBijective _ (bijective_toSheafProduct_comp hS hT K.unop)).toIso)
    fun {K K'} α => by
      ext f
      exact ((toSheafProduct hS).naturality_assoc α.unop f).symm

theorem sheafProductHomIso_hom_app (hS : S.IsSheaf) (hT : T.IsSheaf) (K : SSet.{u})
    (f : (sheafProduct hS).obj K ⟶ T) :
    (sheafProductHomIso hS hT).hom.app (op K) f = (toSheafProduct hS).app K ≫ f := rfl

/-- Let `S` and `T` be simplicial sheaves over `M`. The mapping space from `S` to `T` is the
simplicial set `[n] ↦ Hom(Δ[n] × S, T)` of the morphisms over `M`, where the products are formed in
the category of simplicial sheaves. -/
def mappingIsoSheafProduct (hS : S.IsSheaf) (hT : T.IsSheaf) :
    mapping S T ≅ (SSet.stdSimplex ⋙ sheafProduct hS).op ⋙ yoneda.obj T :=
  mappingIso S T ≪≫ Functor.isoWhiskerLeft SSet.stdSimplex.op (sheafProductHomIso hS hT).symm

/-- The `n`-simplex `Φ` of the mapping space which corresponds to a morphism `f : Δ[n] × S → T` is
given by `Φ(σ, τ) = f(z)`, where `z` is the image of the pair `(σ, τ)` in the product in simplicial
sheaves. -/
theorem app_mappingIsoSheafProduct_inv (hS : S.IsSheaf) (hT : T.IsSheaf) {n p : ℕ} {U : TestOpen}
    (f : (sheafProduct hS).obj Δ[n] ⟶ T) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    MappingSimplex.app ((mappingIsoSheafProduct hS hT).inv.app (op ⦋n⦌) f) σ τ =
      Hom.app f (Hom.app ((toSheafProduct hS).app Δ[n])
        (show ((copower S).obj Δ[n]).Simplex U p from (σ, τ))) := rfl

end Manifold

end GlobalResolutions.SimplicialPresheaf
