module

public import GlobalResolutions.SimplicialFunctors
public import GlobalResolutions.SimplicialPresheaves

/-!
# The simplicial category of simplicial presheaves over a manifold

Let `S` and `T` be simplicial presheaves over the manifold `M` (`SimplicialPresheaf`). An
`n`-simplex `Φ` of the mapping space from `S` to `T` assigns to a `p`-simplex `σ` of `S` over `U`
and to a `p`-simplex `τ` of `Δ[n]` a `p`-simplex `Φ(σ, τ)` of `T` over `U`. It is compatible with
the simplicial operators, which act on both arguments, it is natural in `U`, and it does not change
the maps `U → M` of the vertices. So `Φ` is a morphism of simplicial presheaves over `M` from the
product `S ⊗ Δ[n]` to `T`. An operator `α : [m] → [n]` acts by `(α^* Φ)(σ, τ) = Φ(σ, α ∘ τ)`.

With the composition `(Ψ ∘ Φ)(σ, τ) = Ψ(Φ(σ, τ), τ)` and the identities `(σ, τ) ↦ σ` the simplicial
presheaves over `M` form a simplicial category. The vertex of the mapping space which belongs to a
morphism `f` is `(σ, τ) ↦ f(σ)`.

In Section 5.3 of the paper the mapping spaces are formed for simplicial sheaves, and the product
with `Δ[n]` is the sheafification of the product here. So there a `p`-simplex of the product over
`U` is a pair of a `p`-simplex of `S` over `U` and a locally constant map from `U` to the
`p`-simplices of `Δ[n]`. If `T` is a sheaf, both products give the same maps to `T`, because a map
to a sheaf extends uniquely to the sheafification. For simplicial sheaves `S` and `T` over `M` this
is proved in `GlobalResolutions.SheafProducts`. No gluing condition is used here. The simplicial
sheaves of the paper have no fixed map to `M`. Here the compatibility with the maps to `M` is a part
of the definition, so the mapping spaces are simplicial subsets of those without this condition.

## Main definitions

* `SimplicialPresheaf.MappingSimplex`: the simplices of the mapping space.
* `SimplicialPresheaf.mapping`: the mapping space as a simplicial set.
* `SimplicialPresheaf.copower`: the product of a simplicial presheaf with a simplicial set.
* The instance of `SimplicialCategory (SimplicialPresheaf I M)`.
* `SimplicialPresheaf.value`: the value `Φ(σ, τ)` for a simplex `Φ` of a mapping space of this
  simplicial category.

## Main results

* `SimplicialPresheaf.mappingIso`: the mapping space from `S` to `T` is the simplicial set of the
  morphisms from `S ⊗ Δ[n]` to `T`.
* `SimplicialPresheaf.value_map`, `SimplicialPresheaf.value_unitAt`,
  `SimplicialPresheaf.value_compose`, `SimplicialPresheaf.value_homEquiv'`: the formulas for the
  simplicial operators, the identities, the composition and the vertices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Coherent

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SimplicialPresheaf

/-! ### The simplices of the mapping space -/

/-- An `n`-simplex `Φ` of the mapping space from `S` to `T`. It assigns to a `p`-simplex `σ` of `S`
over `U` and to a `p`-simplex `τ` of `Δ[n]` a `p`-simplex `Φ(σ, τ)` of `T` over `U`. This is the
same as a morphism from `S ⊗ Δ[n]` to `T`, see `mappingSimplexEquiv`. In the paper the product
`S ⊗ Δ[n]` is taken in simplicial sheaves, and the condition `base_app` is not imposed. If `T` is a
sheaf, then the maps from the product in simplicial sheaves to `T` which satisfy this condition are
the same as the simplices here. -/
@[ext] structure MappingSimplex (S T : SimplicialPresheaf.{u} I M) (n : ℕ) where
  /-- The simplex `Φ(σ, τ)` of `T` over `U`. -/
  app : ∀ {U : TestOpen} {p : ℕ}, S.Simplex U p → Δ[n] _⦋p⦌ → T.Simplex U p
  /-- The map is compatible with the simplicial operators: `Φ(θ^* σ, θ^* τ) = θ^* Φ(σ, τ)`. -/
  app_map : ∀ {U : TestOpen} {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌),
    app ((S.toFunctor.obj (op U)).map θ.op σ) (Δ[n].map θ.op τ) =
      (T.toFunctor.obj (op U)).map θ.op (app σ τ)
  /-- The map is natural in `U`: `Φ(φ^* σ, τ) = φ^* Φ(σ, τ)` for smooth maps `φ : U' → U`. -/
  app_pull : ∀ {U U' : TestOpen} {p : ℕ} (φ : U' ⟶ U) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌),
    app (pull φ σ) τ = pull φ (app σ τ)
  /-- The maps `U → M` of the vertices are not changed. -/
  base_app : ∀ {U : TestOpen} (x : S.Simplex U 0) (τ : Δ[n] _⦋0⦌), T.base (app x τ) = S.base x

variable {S T R : SimplicialPresheaf.{u} I M} {U U' : TestOpen} {m n p : ℕ}

/-- The simplicial set `Δ[0]` has only one simplex in each dimension. -/
private theorem point_unique (τ τ' : Δ[0] _⦋p⦌) : τ = τ' :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

namespace MappingSimplex

/-- Each vertex of `Φ(σ, τ)` has the same map `U → M` as the vertex of `σ` with the same number. -/
theorem vertex_app (Φ : MappingSimplex S T n) (j : Fin (p + 1)) (σ : S.Simplex U p)
    (τ : Δ[n] _⦋p⦌) : vertex j (Φ.app σ τ) = vertex j σ := by
  rw [vertex, ← Φ.app_map, Φ.base_app, vertex]

/-- The composition `(σ, τ) ↦ Φ(σ, α(τ))` with a map `α : Δ[m] ⟶ Δ[n]`. -/
@[simps] def restrict (Φ : MappingSimplex S T n) (α : Δ[m] ⟶ Δ[n]) : MappingSimplex S T m where
  app σ τ := Φ.app σ (α.app _ τ)
  app_map θ σ τ := by rw [← Φ.app_map, α.naturality_apply]
  app_pull φ σ τ := Φ.app_pull φ σ _
  base_app x τ := Φ.base_app x _

/-- The composition `(Ψ ∘ Φ)(σ, τ) = Ψ(Φ(σ, τ), τ)`. -/
@[simps] def comp (Φ : MappingSimplex S T n) (Ψ : MappingSimplex T R n) : MappingSimplex S R n where
  app σ τ := Ψ.app (Φ.app σ τ) τ
  app_map θ σ τ := by rw [Φ.app_map, Ψ.app_map]
  app_pull φ σ τ := by rw [Φ.app_pull, Ψ.app_pull]
  base_app x τ := (Ψ.base_app _ τ).trans (Φ.base_app x τ)

/-- The simplex `(σ, τ) ↦ f(σ)` which belongs to a morphism `f`. -/
@[simps] def const (f : S ⟶ T) (n : ℕ) : MappingSimplex S T n where
  app σ _ := Hom.app f σ
  app_map θ σ _ := ((Hom.toNatTrans f).app _).naturality_apply θ.op σ
  app_pull φ σ _ := Hom.app_pull f φ σ
  base_app x _ := Hom.base_app f x

/-- The map of simplicial sets `S(U) ⊗ Δ[n] ⟶ T(U)` of a simplex `Φ` of the mapping space. -/
def toHom (Φ : MappingSimplex S T n) (U : TestOpen) :
    S.toFunctor.obj (op U) ⊗ Δ[n] ⟶ T.toFunctor.obj (op U) where
  app _ := ↾fun z => Φ.app z.1 z.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => Φ.app_map θ.unop z.1 z.2

theorem toHom_app (Φ : MappingSimplex S T n) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    (Φ.toHom U).app _ (σ, τ) = Φ.app σ τ := rfl

/-- Maps of simplicial sets `S(U) ⊗ Δ[n] ⟶ T(U)` for all `U` give a simplex of the mapping space if
they are natural in `U` and do not change the maps `U → M` of the vertices. -/
@[simps] def ofHom (h : ∀ U : TestOpen, S.toFunctor.obj (op U) ⊗ Δ[n] ⟶ T.toFunctor.obj (op U))
    (natural : ∀ {U U' : TestOpen} {p : ℕ} (φ : U' ⟶ U) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌),
      (h U').app _ (pull φ σ, τ) = pull φ ((h U).app _ (σ, τ)))
    (base : ∀ {U : TestOpen} (x : S.Simplex U 0) (τ : Δ[n] _⦋0⦌),
      T.base ((h U).app _ (x, τ)) = S.base x) : MappingSimplex S T n where
  app {U _} σ τ := (h U).app _ (σ, τ)
  app_map {U p _} θ σ τ :=
    let z : (S.toFunctor.obj (op U) ⊗ Δ[n]) _⦋p⦌ := (σ, τ)
    (h U).naturality_apply θ.op z
  app_pull := natural
  base_app := base

end MappingSimplex

/-! ### The mapping space and the products with simplicial sets -/

variable (S T) in
/-- The mapping space from `S` to `T`. Its `n`-simplices are the maps `(σ, τ) ↦ Φ(σ, τ)` of
`MappingSimplex S T n`, and an operator `α : [m] → [n]` acts by `(α^* Φ)(σ, τ) = Φ(σ, α ∘ τ)`. -/
def mapping : SSet.{u} where
  obj n := MappingSimplex S T n.unop.len
  map α := ↾fun Φ => Φ.restrict (SSet.stdSimplex.map α.unop)
  map_id n := ConcreteCategory.hom_ext _ _ fun Φ => MappingSimplex.ext <| by
    funext U p σ τ
    exact congrArg (Φ.app σ) congr($(SSet.stdSimplex.map_id n.unop).app _ τ)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun Φ => MappingSimplex.ext <| by
    funext U p σ τ
    exact congrArg (Φ.app σ) congr($(SSet.stdSimplex.map_comp β.unop α.unop).app _ τ)

variable (S) in
/-- The product `S ⊗ K` of a simplicial presheaf over `M` with a simplicial set `K`, as a functor of
`K`. Its simplices over `U` are the pairs of a simplex of `S` over `U` and a simplex of `K`, and the
map to `M` is that of `S`. This is the product of presheaves. -/
def copower : SSet.{u} ⥤ SimplicialPresheaf.{u} I M where
  obj K :=
    { toFunctor := S.toFunctor ⋙ tensorRight K
      base := fun x => S.base x.1
      contMDiff_base := fun x => S.contMDiff_base x.1
      base_map := fun φ x t => S.base_map φ x.1 t }
  map α :=
    { toNatTrans := Functor.whiskerLeft S.toFunctor ((tensoringRight SSet.{u}).map α)
      base_app := fun _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (S T) in
/-- The `n`-simplices of the mapping space from `S` to `T` are the morphisms from `S ⊗ Δ[n]` to
`T`. -/
def mappingSimplexEquiv (n : ℕ) : MappingSimplex S T n ≃ ((copower S).obj Δ[n] ⟶ T) where
  toFun Φ :=
    { toNatTrans :=
        { app := fun U => Φ.toHom U.unop
          naturality := fun _ _ φ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
            Φ.app_pull φ.unop z.1 z.2 }
      base_app := fun x => Φ.base_app x.1 x.2 }
  invFun f := .ofHom (fun U => (Hom.toNatTrans f).app (op U))
    (fun {U _ p} φ σ τ =>
      let z : ((copower S).obj Δ[n]).Simplex U p := (σ, τ)
      Hom.app_pull f φ z)
    (fun {U} x τ =>
      let z : ((copower S).obj Δ[n]).Simplex U 0 := (x, τ)
      Hom.base_app f z)
  left_inv _ := rfl
  right_inv _ := rfl

variable (S T) in
/-- The mapping space from `S` to `T` is the simplicial set `[n] ↦ Hom(S ⊗ Δ[n], T)`. -/
def mappingIso : mapping S T ≅ (SSet.stdSimplex ⋙ copower S).op ⋙ yoneda.obj T :=
  NatIso.ofComponents (fun n => (mappingSimplexEquiv S T n.unop.len).toIso) fun _ => rfl

/-! ### The simplicial category -/

/-- The vertices of the mapping space are the morphisms. A morphism `f` belongs to the vertex
`(σ, τ) ↦ f(σ)`. -/
def vertexEquiv : (S ⟶ T) ≃ (mapping S T) _⦋0⦌ where
  toFun f := MappingSimplex.const f 0
  invFun Φ :=
    { toNatTrans :=
        { app := fun U =>
            { app := fun p => ↾fun σ => MappingSimplex.app Φ σ (SSet.stdSimplex.const 0 0 p)
              naturality := fun p q θ => ConcreteCategory.hom_ext _ _ fun σ =>
                MappingSimplex.app_map Φ θ.unop σ (SSet.stdSimplex.const 0 0 p) }
          naturality := fun U U' φ => SSet.hom_ext fun p => ConcreteCategory.hom_ext _ _ fun σ =>
            MappingSimplex.app_pull Φ φ.unop σ (SSet.stdSimplex.const 0 0 p) }
      base_app := fun x => MappingSimplex.base_app Φ x _ }
  left_inv _ := rfl
  right_inv Φ := MappingSimplex.ext <| by
    funext U p σ τ
    exact congrArg (MappingSimplex.app Φ σ) (point_unique _ _)

/-- The simplicial category of the simplicial presheaves over `M`. The mapping spaces are the
simplicial sets `mapping S T`, the composition is `(Ψ ∘ Φ)(σ, τ) = Ψ(Φ(σ, τ), τ)`, and the identity
of `S` is `(σ, τ) ↦ σ`. -/
instance : SimplicialCategory (SimplicialPresheaf.{u} I M) where
  Hom := mapping
  id S :=
    { app := fun n => ↾fun _ => MappingSimplex.const (𝟙 S) n.unop.len
      naturality := fun _ _ _ => rfl }
  comp _ _ _ :=
    { app := fun _ => ↾fun z => MappingSimplex.comp z.1 z.2
      naturality := fun _ _ _ => rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl
  homEquiv {S T} := vertexEquiv.trans (mapping S T).unitHomEquiv.symm
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- The mapping spaces of the simplicial category are the simplicial sets `mapping S T`. -/
theorem sHom_eq_mapping : sHom S T = mapping S T := rfl

/-- The value `Φ(σ, τ)` of an `n`-simplex `Φ` of the mapping space from `S` to `T`. It is a simplex
of `T` over `U`, for a simplex `σ` of `S` over `U` and a simplex `τ` of `Δ[n]` of the same
dimension. -/
def value (Φ : (sHom S T) _⦋n⦌) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌) : T.Simplex U p :=
  MappingSimplex.app (n := n) Φ σ τ

/-- Two simplices of the mapping space are equal if they have the same values. -/
theorem value_ext {Φ Ψ : (sHom S T) _⦋n⦌}
    (h : ∀ (U : TestOpen) (p : ℕ) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌), value Φ σ τ = value Ψ σ τ) :
    Φ = Ψ :=
  MappingSimplex.ext (x := Φ) (y := Ψ) <| by
    funext U p σ τ
    exact h U p σ τ

/-- An operator `α : [m] → [n]` acts on the mapping space by `(α^* Φ)(σ, τ) = Φ(σ, α ∘ τ)`. -/
theorem value_map (α : ⦋m⦌ ⟶ ⦋n⦌) (Φ : (sHom S T) _⦋n⦌) (σ : S.Simplex U p) (τ : Δ[m] _⦋p⦌) :
    value ((sHom S T).map α.op Φ) σ τ = value Φ σ ((SSet.stdSimplex.map α).app _ τ) := rfl

/-- The identity simplices of the mapping space from `S` to `S` are `(σ, τ) ↦ σ`. -/
theorem value_unitAt (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    value (unitAt S (op ⦋n⦌)) σ τ = σ := rfl

/-- The composition of two simplices is `(Ψ ∘ Φ)(σ, τ) = Ψ(Φ(σ, τ), τ)`. -/
theorem value_compose (Φ : (sHom S T) _⦋n⦌) (Ψ : (sHom T R) _⦋n⦌) (σ : S.Simplex U p)
    (τ : Δ[n] _⦋p⦌) : value (compose Φ Ψ) σ τ = value Ψ (value Φ σ τ) τ := rfl

/-- The vertex of the mapping space which belongs to the morphism `f` is `(σ, τ) ↦ f(σ)`. -/
theorem value_homEquiv' (f : S ⟶ T) (σ : S.Simplex U p) (τ : Δ[0] _⦋p⦌) :
    value (homEquiv' S T f) σ τ = Hom.app f σ := rfl

/-- The degenerate simplices at the morphism `f` are `(σ, τ) ↦ f(σ)`. -/
theorem value_degenerateAt (f : S ⟶ T) (σ : S.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    value (degenerateAt f (op ⦋n⦌)) σ τ = Hom.app f σ := rfl

/-- The morphism `f` which belongs to a vertex `Φ` of the mapping space is given by
`f(σ) = Φ(σ, τ)`, where `τ` is the only simplex of `Δ[0]` in its dimension. -/
theorem app_homEquiv'_symm (Φ : (sHom S T) _⦋0⦌) (σ : S.Simplex U p) (τ : Δ[0] _⦋p⦌) :
    Hom.app ((homEquiv' S T).symm Φ) σ = value Φ σ τ :=
  congrArg (value Φ σ) (point_unique _ τ)

end SimplicialPresheaf

end GlobalResolutions
