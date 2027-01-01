module

public import GlobalResolutions.SheafMapping
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Products of simplicial sheaves with simplicial sets

Let `S` be a simplicial sheaf on the site of the open subsets `U` of the spaces `ℝ^d`, and let `K`
be a simplicial set. The pairs `(σ, k)` of a `p`-simplex `σ` of `S` over `U` and a `p`-simplex `k`
of `K` form a simplicial presheaf. In general it is not a sheaf. The product `S ⊗ K` in simplicial
sheaves is its sheafification in each degree `p`. So a `p`-simplex of `S ⊗ K` over `U` is locally a
pair `(σ, k)`, and the label `k` can depend on the component of `U`.

In Section 5.3 of the paper the simplicial category of the simplicial sheaves is defined with the
mapping spaces

`Map(S, T)_n = Hom(S ⊗ Δ[n], T)`.

The simplicial objects of any category form a simplicial category by an instance of Mathlib, and
`GlobalResolutions.SheafMapping` describes this simplicial category for the category of sheaves. An
`n`-simplex `Ψ` of its mapping space from `S` to `T` has the values `Ψ(σ, τ)` for the pairs `(σ, τ)`
of a `p`-simplex `σ` of `S` over `U` and an operator `τ : [p] → [n]`. In this file we prove that
both simplicial categories are the same. Because `T` is a sheaf, a morphism `f : S ⊗ Δ[n] → T` is
determined by its values on the pairs, and these values can be prescribed. The simplex `Ψ`
corresponds to the morphism `f` with `f(σ, τ) = Ψ(σ, τ)`. This is an isomorphism of simplicial sets,
which is compatible with the identities and with the composition. For the mapping spaces of the
paper the identity of `S` is the projection `S ⊗ Δ[n] → S`, and the composition of
`f : S ⊗ Δ[n] → T` and `g : T ⊗ Δ[n] → R` is the morphism `(σ, τ) ↦ g(f(σ, τ), τ)`.

## Main definitions

* `SimplicialPresheaf.presheafCopower S`: the product of `S` with a simplicial set in simplicial
  presheaves.
* `SimplicialPresheaf.sheafCopower S`: the product `S ⊗ K` in simplicial sheaves, as a functor
  of `K`.
* `SimplicialPresheaf.sheafCopowerMk σ k`: the simplex of `S ⊗ K` which belongs to a pair.
* `SimplicialPresheaf.sheafMappingEquiv S T n`: the morphism `S ⊗ Δ[n] → T` which belongs to an
  `n`-simplex of the mapping space from `S` to `T`.
* `SimplicialPresheaf.sheafCopowerFst`: the projection `S ⊗ K → S`.
* `SimplicialPresheaf.sheafCopowerGraph f`: the morphism `(σ, k) ↦ (f(σ, k), k)` from `S ⊗ K` to
  `T ⊗ K`.

## Main results

* `SimplicialPresheaf.exists_map_incl_eq_sheafCopowerMk`: the simplices of `S ⊗ K` are locally
  pairs.
* `SimplicialPresheaf.sheafCopower_hom_ext`, `SimplicialPresheaf.sheafCopowerHomEquiv`: the
  morphisms from `S ⊗ K` to a simplicial sheaf are the compatible families of values on the pairs.
* `SimplicialPresheaf.sheafMappingIso`: the mapping space from `S` to `T` in the simplicial category
  of Mathlib is the simplicial set `[n] ↦ Hom(S ⊗ Δ[n], T)`. By
  `SimplicialPresheaf.sheafMappingEquiv_mk` the isomorphism does not change the values.
* `SimplicialPresheaf.sheafMappingEquiv_unitAt`, `SimplicialPresheaf.sheafMappingEquiv_compose`,
  `SimplicialPresheaf.sheafMappingEquiv_homEquiv'`: the identities, the composition and the
  vertices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Kernel.Bar.TestOpen (mem_testTopology testTopology)
open Coherent

universe u

namespace SimplicialPresheaf

/-! ### The product with a simplicial set -/

section Product

variable (S : SimplicialObject (Sheaf testTopology (Type u)))

/-- The product of a simplicial sheaf `S` with a simplicial set `K` in simplicial presheaves, as a
functor of `K`. Its `p`-simplices over `U` are the pairs of a `p`-simplex of `S` over `U` and a
`p`-simplex of `K`. In general this is not a simplicial sheaf. -/
def presheafCopower : SSet.{u} ⥤ SimplicialObject (TestOpenᵒᵖ ⥤ Type u) :=
  (SimplicialObject.whiskering _ _).obj (Functor.const TestOpenᵒᵖ) ⋙
    tensorLeft (S ⋙ sheafToPresheaf testTopology (Type u))

/-- **The product `S ⊗ K` of a simplicial sheaf `S` with a simplicial set `K`** in simplicial
sheaves, as a functor of `K`. This is the sheafification of the product of presheaves in each
degree. -/
def sheafCopower : SSet.{u} ⥤ SimplicialObject (Sheaf testTopology (Type u)) :=
  presheafCopower S ⋙
    (SimplicialObject.whiskering _ _).obj (presheafToSheaf testTopology (Type u))

end Product

variable {S T R : SimplicialObject (Sheaf testTopology (Type u))} {K L : SSet.{u}}
  {U U' : TestOpen} {n p q : ℕ}

/-- The `p`-simplex of `S ⊗ K` over `U` which belongs to the pair of a `p`-simplex `σ` of `S` over
`U` and a `p`-simplex `k` of `K`. -/
def sheafCopowerMk (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (k : K _⦋p⦌) :
    (((sheafCopower S).obj K).obj (op ⦋p⦌)).obj.obj (op U) :=
  (toSheafify testTopology (((presheafCopower S).obj K).obj (op ⦋p⦌))).app (op U) (σ, k)

/-- The simplicial operators act on both entries of a pair. -/
theorem sheafCopower_obj_map_mk (θ : ⦋q⦌ ⟶ ⦋p⦌) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U))
    (k : K _⦋p⦌) : (((sheafCopower S).obj K).map θ.op).hom.app (op U) (sheafCopowerMk σ k) =
      sheafCopowerMk ((S.map θ.op).hom.app (op U) σ) (K.map θ.op k) := by
  have h := toSheafify_naturality testTopology (((presheafCopower S).obj K).map θ.op)
  exact (congrArg (fun φ => φ.app (op U) (σ, k)) h).symm

/-- The smooth maps `U' → U` act on the first entry of a pair. -/
theorem sheafCopower_obj_parameter_mk (φ : U' ⟶ U) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U))
    (k : K _⦋p⦌) : (((sheafCopower S).obj K).obj (op ⦋p⦌)).obj.map φ.op (sheafCopowerMk σ k) =
      sheafCopowerMk ((S.obj (op ⦋p⦌)).obj.map φ.op σ) k := by
  let z : (((presheafCopower S).obj K).obj (op ⦋p⦌)).obj (op U) := (σ, k)
  exact ((toSheafify testTopology (((presheafCopower S).obj K).obj (op ⦋p⦌))).naturality_apply
    φ.op z).symm

/-- The morphisms `α : K → L` act on the second entry of a pair. -/
theorem sheafCopower_map_mk (α : K ⟶ L) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (k : K _⦋p⦌) :
    (((sheafCopower S).map α).app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k) =
      sheafCopowerMk σ (α.app (op ⦋p⦌) k) := by
  have h := toSheafify_naturality testTopology (((presheafCopower S).map α).app (op ⦋p⦌))
  exact (congrArg (fun φ => φ.app (op U) (σ, k)) h).symm

/-- A section of the sheafification of a presheaf `P` is locally a section of `P`. -/
private theorem sieveOfSection_range_toSheafify_mem (P : TestOpenᵒᵖ ⥤ Type u)
    (s : (sheafify testTopology P).obj (op U)) :
    (Subfunctor.range (toSheafify testTopology P)).sieveOfSection s ∈ testTopology U := by
  -- The sections which are locally sections of `P` form a sheaf `G`.
  have hP : Presheaf.IsSheaf testTopology (sheafify testTopology P) :=
    ((presheafToSheaf testTopology (Type u)).obj P).property
  let G := (Subfunctor.range (toSheafify testTopology P)).sheafify testTopology
  have hG : Presheaf.IsSheaf testTopology G.toFunctor := (isSheaf_iff_isSheaf_of_type _ _).mpr
    (Subfunctor.sheafify_isSheaf _ ((isSheaf_iff_isSheaf_of_type _ _).mp hP))
  -- So the identity of the sheafification factors through `G`.
  let r := sheafifyLift testTopology (Subfunctor.toRangeSheafify testTopology _) hG
  have h : r ≫ G.ι = 𝟙 _ := by
    refine sheafify_hom_ext testTopology _ _ hP ?_
    rw [← Category.assoc, toSheafify_sheafifyLift]
    rfl
  have e : (r.app (op U) s).val = s := congrArg (fun φ => φ.app (op U) s) h
  exact e ▸ (r.app (op U) s).property

/-- **The simplices of `S ⊗ K` are locally pairs.** Let `z` be a `p`-simplex of `S ⊗ K` over `U`.
Each point `x` of `U` has an open neighborhood `W` such that the restriction of `z` to `U ∩ W` is
the pair of a `p`-simplex `σ` of `S` over `U ∩ W` and a `p`-simplex `k` of `K`. -/
theorem exists_map_incl_eq_sheafCopowerMk
    (z : (((sheafCopower S).obj K).obj (op ⦋p⦌)).obj.obj (op U)) {x : Fin U.dim → ℝ}
    (hx : x ∈ U.domain) : ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) (_ : x ∈ W)
      (σ : (S.obj (op ⦋p⦌)).obj.obj (op (U.cut W ho))) (k : K _⦋p⦌),
        (((sheafCopower S).obj K).obj (op ⦋p⦌)).obj.map (U.incl W ho).op z =
          sheafCopowerMk σ k := by
  obtain ⟨W, ho, hxW, ⟨σ, k⟩, h⟩ := mem_testTopology.mp
    (sieveOfSection_range_toSheafify_mem (((presheafCopower S).obj K).obj (op ⦋p⦌)) z) x hx
  exact ⟨W, ho, hxW, σ, k, h.symm⟩

/-! ### The universal property -/

/-- Two morphisms from `S ⊗ K` to a simplicial sheaf are equal if they have the same values on the
pairs. -/
theorem sheafCopower_hom_ext {f g : (sheafCopower S).obj K ⟶ T}
    (h : ∀ (U : TestOpen) (p : ℕ) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (k : K _⦋p⦌),
      (f.app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k) =
        (g.app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k)) : f = g :=
  NatTrans.ext <| funext fun c => Sheaf.hom_ext <|
    sheafify_hom_ext testTopology _ _ (T.obj c).property <| NatTrans.ext <| funext fun U =>
      ConcreteCategory.hom_ext _ _ fun z => h U.unop c.unop.len z.1 z.2

/-- The morphism from `S ⊗ K` to a simplicial sheaf `T` with given values on the pairs. The values
are a family of morphisms of sheaves `Ψ(-, k) : S_p → T_p`, for the `p`-simplices `k` of `K`, which
is compatible with the simplicial operators. -/
def sheafCopowerDesc (Ψ : S.HomObj T K) : (sheafCopower S).obj K ⟶ T :=
  (((sheafificationAdjunction testTopology (Type u)).whiskerRight SimplexCategoryᵒᵖ).homEquiv
    ((presheafCopower S).obj K) T).symm
    { app := fun c =>
        { app := fun U => ↾fun z : (S.obj c).obj.obj U × K.obj c => (Ψ.app c z.2).hom.app U z.1
          naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun z =>
            (Ψ.app c z.2).hom.naturality_apply φ z.1 }
      naturality := fun c d θ => NatTrans.ext <| funext fun U =>
        ConcreteCategory.hom_ext _ _ fun z =>
          congrArg (fun φ : S.obj c ⟶ T.obj d => φ.hom.app U z.1) (Ψ.naturality θ z.2) }

theorem sheafCopowerDesc_mk (Ψ : S.HomObj T K) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U))
    (k : K _⦋p⦌) : ((sheafCopowerDesc Ψ).app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k) =
      (Ψ.app (op ⦋p⦌) k).hom.app (op U) σ := by
  have h := ((sheafificationAdjunction testTopology (Type u)).whiskerRight
    SimplexCategoryᵒᵖ).homEquiv_unit (f := sheafCopowerDesc Ψ)
  rw [sheafCopowerDesc, Equiv.apply_symm_apply] at h
  exact (congrArg (fun φ => (φ.app (op ⦋p⦌)).app (op U) (σ, k)) h).symm

/-- **The universal property of the product `S ⊗ K`.** The morphisms from `S ⊗ K` to a simplicial
sheaf `T` are the same as the families of morphisms of sheaves `Ψ(-, k) : S_p → T_p`, for the
`p`-simplices `k` of `K`, which are compatible with the simplicial operators. The morphism `f`
belongs to the family `Ψ(σ, k) = f(σ, k)`. -/
def sheafCopowerHomEquiv : S.HomObj T K ≃ ((sheafCopower S).obj K ⟶ T) where
  toFun := sheafCopowerDesc
  invFun f :=
    { app := fun c k => ObjectProperty.homMk
        { app := fun U => ↾fun σ =>
            (f.app c).hom.app U (sheafCopowerMk (U := U.unop) (p := c.unop.len) σ k)
          naturality := fun _ V φ => ConcreteCategory.hom_ext _ _ fun σ => by
            refine (congrArg ((f.app c).hom.app V)
              (sheafCopower_obj_parameter_mk φ.unop σ k).symm).trans ?_
            exact (f.app c).hom.naturality_apply φ _ }
      naturality := fun {c d} θ k => Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
        ConcreteCategory.hom_ext _ _ fun σ => by
          refine (congrArg ((f.app d).hom.app U)
            (sheafCopower_obj_map_mk θ.unop σ k).symm).trans ?_
          exact congrArg (fun φ : ((sheafCopower S).obj K).obj c ⟶ T.obj d => φ.hom.app U
            (sheafCopowerMk (U := U.unop) (p := c.unop.len) σ k)) (f.naturality θ) }
  left_inv Ψ := Functor.HomObj.ext <| funext fun c => funext fun k => Sheaf.hom_ext <|
    NatTrans.ext <| funext fun U => ConcreteCategory.hom_ext _ _ fun σ =>
      sheafCopowerDesc_mk (U := U.unop) (p := c.unop.len) Ψ σ k
  right_inv _ := sheafCopower_hom_ext fun _ _ σ k => sheafCopowerDesc_mk _ σ k

theorem sheafCopowerHomEquiv_symm_app (f : (sheafCopower S).obj K ⟶ T)
    (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (k : K _⦋p⦌) :
    ((sheafCopowerHomEquiv.symm f).app (op ⦋p⦌) k).hom.app (op U) σ =
      (f.app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k) := rfl

/-! ### The mapping spaces -/

/-- The `n`-simplices of the mapping space from `S` to `T` in the simplicial category of Mathlib are
the families of morphisms of sheaves `Ψ(-, τ) : S_p → T_p`, for the `p`-simplices `τ` of `Δ[n]`,
which are compatible with the simplicial operators. -/
def sheafSimplexEquiv (n : ℕ) : (sHom S T) _⦋n⦌ ≃ S.HomObj T (Δ[n] : SSet.{u}) where
  toFun Ψ :=
    { app := fun c k => Functor.HomObj.app Ψ c (SSet.stdSimplex.objEquiv k).op
      naturality := fun θ k => Functor.HomObj.naturality Ψ θ (SSet.stdSimplex.objEquiv k).op }
  invFun Ψ := Functor.HomObj.mk (fun c a => Ψ.app c (SSet.stdSimplex.objEquiv.symm a.unop))
    fun θ a => Ψ.naturality θ (SSet.stdSimplex.objEquiv.symm a.unop)
  left_inv _ := rfl
  right_inv _ := rfl

variable (S T) in
/-- **The `n`-simplices of the mapping space from `S` to `T` are the morphisms from `S ⊗ Δ[n]` to
`T`.** The simplex `Ψ` belongs to the morphism `f` with `f(σ, τ) = Ψ(σ, τ)` for all pairs
`(σ, τ)`. -/
def sheafMappingEquiv (n : ℕ) : (sHom S T) _⦋n⦌ ≃ ((sheafCopower S).obj Δ[n] ⟶ T) :=
  (sheafSimplexEquiv n).trans sheafCopowerHomEquiv

/-- The morphism which belongs to a simplex `Ψ` of the mapping space has the values `Ψ(σ, τ)`. -/
theorem sheafMappingEquiv_mk (Ψ : (sHom S T) _⦋n⦌) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U))
    (τ : Δ[n] _⦋p⦌) :
    ((sheafMappingEquiv S T n Ψ).app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ τ) =
      sheafValue Ψ σ τ :=
  sheafCopowerDesc_mk (sheafSimplexEquiv n Ψ) σ τ

/-- A morphism `f : S ⊗ Δ[n] → T` belongs to the simplex `Ψ` of the mapping space if and only if its
values on the pairs are the values of `Ψ`. -/
theorem sheafMappingEquiv_eq_iff {Ψ : (sHom S T) _⦋n⦌} {f : (sheafCopower S).obj Δ[n] ⟶ T} :
    sheafMappingEquiv S T n Ψ = f ↔
      ∀ (U : TestOpen) (p : ℕ) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌),
        (f.app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ τ) = sheafValue Ψ σ τ := by
  constructor
  · rintro rfl U p σ τ
    exact sheafMappingEquiv_mk Ψ σ τ
  · exact fun h => sheafCopower_hom_ext fun U p σ τ =>
      (sheafMappingEquiv_mk Ψ σ τ).trans (h U p σ τ).symm

variable (S T) in
/-- **The mapping spaces of the paper.** The mapping space from `S` to `T` in the simplicial
category of the simplicial objects of the category of sheaves is the simplicial set
`[n] ↦ Hom(S ⊗ Δ[n], T)`. An operator `α : [m] → [n]` acts on a morphism `S ⊗ Δ[n] → T` by the
composition with `S ⊗ Δ[m] → S ⊗ Δ[n]`. -/
def sheafMappingIso : sHom S T ≅ (SSet.stdSimplex ⋙ sheafCopower S).op ⋙ yoneda.obj T :=
  NatIso.ofComponents (fun n => (sheafMappingEquiv S T n.unop.len).toIso) fun {n _} α =>
    ConcreteCategory.hom_ext _ _ fun Ψ => sheafMappingEquiv_eq_iff.mpr fun U p σ τ => by
      refine (congrArg (((sheafMappingEquiv S T n.unop.len Ψ).app (op ⦋p⦌)).hom.app (op U))
        (sheafCopower_map_mk (SSet.stdSimplex.map α.unop) σ τ)).trans ?_
      exact sheafMappingEquiv_mk (n := n.unop.len) Ψ σ _

theorem sheafMappingIso_hom_app (Ψ : (sHom S T) _⦋n⦌) :
    (sheafMappingIso S T).hom.app (op ⦋n⦌) Ψ = sheafMappingEquiv S T n Ψ := rfl

/-! ### Identities and composition -/

variable (S K) in
/-- The projection `S ⊗ K → S`, `(σ, k) ↦ σ`. -/
def sheafCopowerFst : (sheafCopower S).obj K ⟶ S := sheafCopowerDesc (Functor.HomObj.id K)

theorem sheafCopowerFst_mk (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (k : K _⦋p⦌) :
    ((sheafCopowerFst S K).app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k) = σ :=
  sheafCopowerDesc_mk _ σ k

/-- The morphism `S ⊗ K → T ⊗ K`, `(σ, k) ↦ (f(σ, k), k)`, which belongs to a morphism
`f : S ⊗ K → T`. -/
def sheafCopowerGraph (f : (sheafCopower S).obj K ⟶ T) :
    (sheafCopower S).obj K ⟶ (sheafCopower T).obj K :=
  sheafCopowerDesc ((sheafCopowerHomEquiv.symm f).comp
    (sheafCopowerHomEquiv.symm (𝟙 ((sheafCopower T).obj K))))

theorem sheafCopowerGraph_mk (f : (sheafCopower S).obj K ⟶ T)
    (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (k : K _⦋p⦌) :
    ((sheafCopowerGraph f).app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k) =
      sheafCopowerMk ((f.app (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ k)) k :=
  sheafCopowerDesc_mk _ σ k

/-- The identity simplices of the mapping space from `S` to `S` belong to the projections
`S ⊗ Δ[n] → S`. -/
theorem sheafMappingEquiv_unitAt :
    sheafMappingEquiv S S n (unitAt S (op ⦋n⦌)) = sheafCopowerFst S Δ[n] :=
  sheafMappingEquiv_eq_iff.mpr fun _ _ σ τ => sheafCopowerFst_mk σ τ

/-- **The composition of the mapping spaces.** Let the simplices `Ψ` and `Ψ'` belong to the
morphisms `f : S ⊗ Δ[n] → T` and `g : T ⊗ Δ[n] → R`. Then the composition of `Ψ` and `Ψ'` belongs to
the morphism `(σ, τ) ↦ g(f(σ, τ), τ)`. -/
theorem sheafMappingEquiv_compose (Ψ : (sHom S T) _⦋n⦌) (Ψ' : (sHom T R) _⦋n⦌) :
    sheafMappingEquiv S R n (compose Ψ Ψ') =
      sheafCopowerGraph (sheafMappingEquiv S T n Ψ) ≫ sheafMappingEquiv T R n Ψ' :=
  sheafMappingEquiv_eq_iff.mpr fun U p σ τ => by
    refine (congrArg (((sheafMappingEquiv T R n Ψ').app (op ⦋p⦌)).hom.app (op U))
      (sheafCopowerGraph_mk _ σ τ)).trans ?_
    rw [sheafMappingEquiv_mk, sheafMappingEquiv_mk]
    rfl

/-- The vertex of the mapping space which belongs to a morphism `f : S → T` of simplicial sheaves
belongs to the composition of the projection `S ⊗ Δ[0] → S` with `f`. -/
theorem sheafMappingEquiv_homEquiv' (f : S ⟶ T) :
    sheafMappingEquiv S T 0 (homEquiv' S T f) = sheafCopowerFst S Δ[0] ≫ f :=
  sheafMappingEquiv_eq_iff.mpr fun U p σ τ =>
    congrArg ((f.app (op ⦋p⦌)).hom.app (op U)) (sheafCopowerFst_mk σ τ)

end SimplicialPresheaf

end GlobalResolutions
