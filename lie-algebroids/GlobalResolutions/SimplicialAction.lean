module

public import GlobalResolutions.PresheafMappingOver
public import GlobalResolutions.SheafRepresentations

/-!
# Simplicial functors from actions of mapping spaces

Let `𝒢` be a simplicial category, let `B` be a simplicial presheaf over the manifold `M`, for
example the simplicial presheaf of the smooth simplices of `M`, and let `S X` be a simplicial
presheaf over `B` for each object `X` of `𝒢`. To extend `S` to a simplicial functor one has to give
for each `n`-simplex `K` of the mapping space from `X` to `Y` a family of simplices `Θ_n(K)(σ, τ)`
of `S Y`, where `σ` is a `p`-simplex of `S X` over `U` and `τ` is a `p`-simplex of `Δ[n]`. We show
that it is enough to know these simplices if `n = p` and `τ` is the identity. So the datum is an
*action* of the mapping spaces: a `p`-simplex `σ · K` of `S Y` over `U` for each `p`-simplex `σ` of
`S X` over `U` and each `p`-simplex `K` of the mapping space from `X` to `Y`, of the same dimension
`p`, with the following properties.

* It is compatible with the simplicial operators and natural in `U`:
  `θ^* σ · θ^* K = θ^* (σ · K)` and `φ^* σ · K = φ^* (σ · K)`.
* It is compatible with the morphisms to `B`. For the smooth simplices of `M` this means that
  `σ · K` has the same base map as `σ`.
* It is compatible with the identities and with the composition: `σ · id = σ` and
  `(σ · K) · L = σ · (L ∘ K)`.

The simplicial functor is `Θ_n(K)(σ, τ) = σ · τ^* K`. In this way the actions correspond to the
simplicial functors with the values `S X` on objects.

In Theorem 5.3 of the paper `𝒢` is a simplicial category of `L∞`-algebroids over `M`, `S X` is the
full smooth integration of `X`, and `σ · K` is the value of the family `K` of `L∞`-morphisms on `σ`,
where the parameters of the family are the coordinates of the simplex. This action is constructed in
`GlobalResolutions.SimplicialIntegration` (`integrationAction`), which proves Theorem 5.3. In the
paper the target of the simplicial functor is the simplicial category of the simplicial sheaves, and
its mapping spaces contain all maps. Here the mapping spaces contain only the maps over `B`, see
also `GlobalResolutions.PresheafMapping`.

Let `F` be a functor from `𝒢` to the simplicial presheaves over `B`, and let an action on the
simplicial presheaves `F X` extend `F`, which means that the degenerate simplices at a morphism `f`
act by `F(f)`. Let the action be relative to the constant simplices. Then an edge of the mapping
space from `f` to `g` gives a relative homotopy from `F(f)` to `F(g)` which is compatible with the
morphisms to `B`. So if `f` has an inverse up to edges, then `F(f)` is a homotopy equivalence in
this sense, and the pull-back along `F(f)` is a quasi-equivalence of the dg categories of
representations up to homotopy, by Theorem 8.3. Over the smooth simplices of `M` the homotopies
preserve the base maps. In this case `M` lies in the universe of the simplices.

## Main definitions

* `SimplicialAction`: actions of the mapping spaces.
* `SimplicialAction.functor`: the simplicial functor of an action.
* `SimplicialAction.ofFunctor`: the action of a simplicial functor.
* `SimplicialAction.Extends`: the actions which extend a given functor.
* `SimplicialAction.IsRelative`: the actions which are relative to the constant simplices.
* `SimplicialAction.Extends.homotopy`: the homotopy which belongs to an edge.

## Main results

* `SimplicialAction.overValue_functor`: the formula `Θ_n(K)(σ, τ) = σ · τ^* K`.
* `SimplicialAction.functor_ofFunctor`, `SimplicialAction.ofFunctor_functor`: actions and simplicial
  functors correspond to each other.
* `SimplicialAction.extends_iff`: an action extends `F` if and only if `F` is the underlying functor
  of its simplicial functor.
* `SimplicialAction.isRelative_iff`, `SimplicialAction.isRelative_iff_of_hasManifoldVertices`: the
  action is relative to the constant simplices if and only if all simplices `Θ_n(K)` are. If the
  vertices of all `S X` are the smooth maps to `M`, this means that `σ · K` is a constant simplex
  for each constant simplex `σ`.
* `SimplicialAction.IsRelative.overValue_functor_constant`: in this case the simplices `Θ_n(K)` send
  the constant simplex at a smooth map `U → M` to the constant simplex at the same map.
* `SimplicialAction.isRelative_ofFunctor`: the action of a simplicial functor is relative to the
  constant simplices if and only if all simplices in the image of the functor are.
* `SimplicialAction.isQuasiEquivalence_pullback`,
  `SimplicialAction.isQuasiEquivalence_pullback_regular`: let an action extend `F` and be relative
  to the constant simplices. If a morphism `f` has an inverse up to edges, then the pull-back along
  `F(f)` is a quasi-equivalence of the dg categories of representations up to homotopy, and of the
  full subcategories of the regular ones.
* `SimplicialAction.exists_homotopyInverse`: under the same hypotheses, over the smooth simplices of
  `M`, the morphism `F(f)` has an inverse up to relative homotopies which preserve the base maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Coherent SimplicialPresheaf

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {𝒢 : Type w} [Category.{u} 𝒢] [SimplicialCategory 𝒢]

section Action

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {B : SimplicialPresheaf.{u} I M}

/-- An action of the mapping spaces of the simplicial category `𝒢` on the simplicial presheaves
`S X` over `B`. The simplex `act σ K` is denoted by `σ · K` in the explanations. An action is the
same as a simplicial functor from `𝒢` to the simplicial presheaves over `B` with the values `S X` on
objects, see `SimplicialAction.functor` and `SimplicialAction.ofFunctor`. -/
@[ext] structure SimplicialAction (S : 𝒢 → Over B) where
  /-- The simplex `σ · K` of `S Y` over `U`, for a simplex `σ` of `S X` over `U` and a simplex `K`
  of the mapping space from `X` to `Y` of the same dimension. -/
  act : ∀ {X Y : 𝒢} {U : TestOpen} {p : ℕ},
    (S X).left.Simplex U p → (sHom X Y) _⦋p⦌ → (S Y).left.Simplex U p
  /-- The action is compatible with the simplicial operators: `θ^* σ · θ^* K = θ^* (σ · K)`. -/
  act_map : ∀ {X Y : 𝒢} {U : TestOpen} {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (σ : (S X).left.Simplex U p)
    (K : (sHom X Y) _⦋p⦌),
    act (((S X).left.toFunctor.obj (op U)).map θ.op σ) ((sHom X Y).map θ.op K) =
      ((S Y).left.toFunctor.obj (op U)).map θ.op (act σ K)
  /-- The action is natural in `U`: `φ^* σ · K = φ^* (σ · K)` for smooth maps `φ : U' → U`. -/
  act_pull : ∀ {X Y : 𝒢} {U U' : TestOpen} {p : ℕ} (φ : U' ⟶ U) (σ : (S X).left.Simplex U p)
    (K : (sHom X Y) _⦋p⦌), act (pull φ σ) K = pull φ (act σ K)
  /-- The simplices `σ · K` and `σ` have the same image in `B`. -/
  hom_act : ∀ {X Y : 𝒢} {U : TestOpen} {p : ℕ} (σ : (S X).left.Simplex U p)
    (K : (sHom X Y) _⦋p⦌), Hom.app (S Y).hom (act σ K) = Hom.app (S X).hom σ
  /-- The identity simplices act as identities. -/
  act_unitAt : ∀ {X : 𝒢} {U : TestOpen} {p : ℕ} (σ : (S X).left.Simplex U p),
    act σ (unitAt X (op ⦋p⦌)) = σ
  /-- The action is compatible with the composition: `σ · (L ∘ K) = (σ · K) · L`. Here
  `compose K L` is the composition of `K` from `X` to `Y` and `L` from `Y` to `Z`. -/
  act_compose : ∀ {X Y Z : 𝒢} {U : TestOpen} {p : ℕ} (σ : (S X).left.Simplex U p)
    (K : (sHom X Y) _⦋p⦌) (L : (sHom Y Z) _⦋p⦌), act σ (compose K L) = act (act σ K) L

namespace SimplicialAction

variable {S : 𝒢 → Over B} (A : SimplicialAction S) {X Y : 𝒢} {U : TestOpen} {n p : ℕ}

/-! ### The simplicial functor of an action -/

/-- The simplex `Θ_n(K)` of the mapping space from `S X` to `S Y` which belongs to an `n`-simplex
`K` of the mapping space from `X` to `Y`. Its values are `Θ_n(K)(σ, τ) = σ · τ^* K`. -/
def simplex (K : (sHom X Y) _⦋n⦌) : MappingSimplex (S X).left (S Y).left n where
  app σ τ := A.act σ ((sHom X Y).map (SSet.stdSimplex.objEquiv τ).op K)
  app_map θ σ τ := by
    rw [← A.act_map, ← Functor.map_comp_apply]
    rfl
  app_pull φ σ τ := A.act_pull φ σ _
  base_app x τ := by
    rw [← Hom.base_app (S Y).hom, ← Hom.base_app (S X).hom]
    exact congrArg B.base (A.hom_act x _)

/-- The simplicial functor of an action. On objects it is `X ↦ S X`, and on the mapping spaces it is
`Θ_n(K)(σ, τ) = σ · τ^* K`. -/
def functor : EnrichedFunctor SSet.{u} 𝒢 (Over B) where
  obj := S
  map X Y :=
    { app := fun n => ↾fun K => overSimplex (n := n.unop.len) (A.simplex K) fun _ _ σ _ =>
        A.hom_act σ _
      naturality := fun m n α => ConcreteCategory.hom_ext _ _ fun K => by
        refine overValue_ext (n := n.unop.len) fun U p σ τ => congrArg (A.act σ) ?_
        exact ((sHom X Y).map_comp_apply α (SSet.stdSimplex.objEquiv τ).op K).symm }
  map_id X := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => by
    refine overValue_ext (n := n.unop.len) fun U p σ τ => ?_
    exact (congrArg (A.act σ) (map_unitAt (m := n) _ X)).trans (A.act_unitAt σ)
  map_comp X Y Z := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => by
    refine overValue_ext (n := n.unop.len) fun U p σ τ => ?_
    exact (congrArg (A.act σ) (map_compose (m := n) _ z.1 z.2)).trans (A.act_compose σ _ _)

theorem functor_obj (X : 𝒢) : A.functor.obj X = S X := rfl

/-- The formula for the simplicial functor of an action: `Θ_n(K)(σ, τ) = σ · τ^* K` for an
`n`-simplex `K` of the mapping space from `X` to `Y`, a `p`-simplex `σ` of `S X` over `U` and a
`p`-simplex `τ` of `Δ[n]`, considered as an operator `[p] → [n]`. -/
theorem overValue_functor (K : (sHom X Y) _⦋n⦌) (σ : (S X).left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    overValue (X := S X) (Y := S Y) ((A.functor.map X Y).app (op ⦋n⦌) K) σ τ =
      A.act σ ((sHom X Y).map (SSet.stdSimplex.objEquiv τ).op K) := rfl

/-- The action is determined by its simplicial functor: `σ · K = Θ_p(K)(σ, id)`. -/
theorem overValue_functor_id (K : (sHom X Y) _⦋p⦌) (σ : (S X).left.Simplex U p) :
    overValue (X := S X) (Y := S Y) ((A.functor.map X Y).app (op ⦋p⦌) K) σ
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) = A.act σ K := by
  refine (A.overValue_functor K σ _).trans (congrArg (A.act σ) ?_)
  rw [Equiv.apply_symm_apply, op_id, (sHom X Y).map_id]
  rfl

/-- The action of a simplicial functor `G`: a `p`-simplex `K` of the mapping space acts on the
`p`-simplex `σ` by `σ · K = G(K)(σ, id)`, where `G(K)` is the image of `K` under the map of `G` on
the mapping spaces. -/
def ofFunctor (G : EnrichedFunctor SSet.{u} 𝒢 (Over B)) : SimplicialAction G.obj where
  act {X Y _ p} σ K :=
    overValue ((G.map X Y).app (op ⦋p⦌) K) σ (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  act_map {X Y U p q} θ σ K := by
    rw [(G.map X Y).naturality_apply θ.op K]
    refine Eq.trans ?_ (MappingSimplex.app_map (n := p) ((G.map X Y).app (op ⦋p⦌) K).1 θ σ _)
    refine (overValue_map θ _ _ _).trans (congrArg (overValue _ _) ?_)
    rw [← SSet.stdSimplex.objEquiv_symm_comp, SSet.stdSimplex.map_objEquiv_symm, Category.id_comp,
      Quiver.Hom.unop_op, Category.comp_id]
  act_pull {X Y U U' p} φ σ K :=
    MappingSimplex.app_pull (n := p) ((G.map X Y).app (op ⦋p⦌) K).1 φ σ _
  hom_act σ K := hom_overValue _ σ _
  act_unitAt {X U p} σ := by
    have h := congr($(G.map_id X).app (op ⦋p⦌) PUnit.unit)
    exact congrArg (fun Φ => overValue (X := G.obj X) (Y := G.obj X) (n := p) Φ σ _) h
  act_compose {X Y Z U p} σ K L := by
    let z : (sHom X Y ⊗ sHom Y Z) _⦋p⦌ := (K, L)
    have h := congr($(G.map_comp X Y Z).app (op ⦋p⦌) z)
    exact congrArg (fun Φ => overValue (X := G.obj X) (Y := G.obj Z) (n := p) Φ σ _) h

/-- Each simplicial functor is the simplicial functor of its action. -/
theorem functor_ofFunctor (G : EnrichedFunctor SSet.{u} 𝒢 (Over B)) :
    (ofFunctor G).functor = G := by
  refine enriched_ext (fun _ => rfl) fun X Y n K => heq_of_eq ?_
  refine overValue_ext (X := G.obj X) (Y := G.obj Y) (n := n.unop.len) fun U p σ τ => ?_
  refine (congrArg (fun Φ => overValue (X := G.obj X) (Y := G.obj Y) (n := p) Φ σ
    (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      ((G.map X Y).naturality_apply (SSet.stdSimplex.objEquiv τ).op K)).trans ?_
  refine (overValue_map (n := n.unop.len) (SSet.stdSimplex.objEquiv τ) _ σ _).trans ?_
  refine congrArg (overValue (n := n.unop.len) _ σ) ?_
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp]
  exact SSet.stdSimplex.objEquiv.symm_apply_apply τ

/-- Each action is the action of its simplicial functor. -/
theorem ofFunctor_functor : ofFunctor A.functor = A := by
  refine SimplicialAction.ext ?_
  funext X Y U p σ K
  exact A.overValue_functor_id K σ

/-! ### The underlying functor -/

/-- The underlying functor of the simplicial functor of an action sends a morphism `f` to the
morphism `σ ↦ σ · f`, where the vertex `f` of the mapping space is considered as a degenerate
simplex of the dimension of `σ`. -/
theorem app_underlying_functor_map (f : X ⟶ Y) (σ : (S X).left.Simplex U p) :
    Hom.app ((underlying A.functor).map f).left σ = A.act σ (degenerateAt f (op ⦋p⦌)) := by
  have τ : Δ[0] _⦋p⦌ := SSet.stdSimplex.const 0 0 _
  have h := congrArg (fun Φ => overValue (X := S X) (Y := S Y) (n := 0) Φ σ τ)
    (map_app_degenerateAt (G := A.functor) f (op ⦋0⦌))
  exact h.symm.trans (congrArg (A.act σ) (map_degenerateAt _ f))

/-- An action on the simplicial presheaves `F X` extends the functor `F` if the degenerate simplices
at a morphism `f` of `𝒢` act by `F(f)`, that is `σ · f = F(f)(σ)`. -/
def Extends (F : 𝒢 ⥤ Over B) (A : SimplicialAction F.obj) : Prop :=
  ∀ ⦃X Y : 𝒢⦄ (f : X ⟶ Y) ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (σ : (F.obj X).left.Simplex U p),
    A.act σ (degenerateAt f (op ⦋p⦌)) = Hom.app (F.map f).left σ

/-- Each action extends the underlying functor of its simplicial functor. -/
theorem extends_underlying : A.Extends (underlying A.functor) :=
  fun _ _ f _ _ σ => (A.app_underlying_functor_map f σ).symm

/-- The action of a simplicial functor extends its underlying functor. -/
theorem extends_ofFunctor (G : EnrichedFunctor SSet.{u} 𝒢 (Over B)) :
    (ofFunctor G).Extends (underlying G) :=
  fun X Y f _ p σ => congrArg (fun Φ => overValue (X := G.obj X) (Y := G.obj Y) (n := p) Φ σ _)
    (map_app_degenerateAt (G := G) f (op ⦋p⦌))

/-- If an action extends the functor `F`, then its simplicial functor sends the vertex `f` to the
vertex `F(f)`. -/
theorem Extends.functor_map_homEquiv' {F : 𝒢 ⥤ Over B} {A : SimplicialAction F.obj}
    (h : A.Extends F) (f : X ⟶ Y) :
    (A.functor.map X Y).app (op ⦋0⦌) (homEquiv' X Y f) =
      homEquiv' (F.obj X) (F.obj Y) (F.map f) := by
  refine overValue_ext (X := F.obj X) (Y := F.obj Y) fun _ p σ τ => Eq.trans ?_ (h f σ)
  exact congrArg (A.act σ) (map_homEquiv' (SSet.stdSimplex.objEquiv τ) f)

/-- An action on the simplicial presheaves `F X` extends the functor `F` if and only if `F` is the
underlying functor of its simplicial functor. -/
theorem extends_iff {F : 𝒢 ⥤ Over B} {A : SimplicialAction F.obj} :
    A.Extends F ↔ underlying A.functor = F := by
  constructor
  · intro h
    refine Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
    exact (Equiv.symm_apply_eq _).mpr (h.functor_map_homEquiv' f)
  · intro h X Y f U p σ
    have e : HEq ((underlying A.functor).map f) (F.map f) := by rw [h]
    exact (A.app_underlying_functor_map f σ).symm.trans
      (congrArg (fun k : F.obj X ⟶ F.obj Y => Hom.app k.left σ) (eq_of_heq e))

/-! ### Relative actions -/

/-- An action is relative to the constant simplices if `θ^* x · K = θ^* (x · i^* K)` for each vertex
`x` of `S X` over `U`, the operator `θ : [p] → [0]`, each `p`-simplex `K` of the mapping space and
each operator `i : [0] → [p]`. So a constant simplex `θ^* x` is sent to a constant simplex, and the
vertex of this simplex is `x · i^* K` for each vertex `i^* K` of `K`. -/
def IsRelative (A : SimplicialAction S) : Prop :=
  ∀ ⦃X Y : 𝒢⦄ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : (S X).left.Simplex U 0) (θ : ⦋p⦌ ⟶ ⦋0⦌) (i : ⦋0⦌ ⟶ ⦋p⦌)
    (K : (sHom X Y) _⦋p⦌), A.act (((S X).left.toFunctor.obj (op U)).map θ.op x) K =
      ((S Y).left.toFunctor.obj (op U)).map θ.op (A.act x ((sHom X Y).map i.op K))

/-- An action is relative to the constant simplices if and only if all simplices `Θ_n(K)` in the
image of its simplicial functor are relative to the constant simplices. -/
theorem isRelative_iff : A.IsRelative ↔ ∀ ⦃X Y : 𝒢⦄ ⦃n : ℕ⦄ (K : (sHom X Y) _⦋n⦌),
    IsRelativeOver (X := S X) (Y := S Y) (n := n) ((A.functor.map X Y).app (op ⦋n⦌) K) := by
  constructor
  · intro h X Y n K U p x θ τ τ₀
    let i : ⦋0⦌ ⟶ ⦋p⦌ := SimplexCategory.const _ _ 0
    have hi : (sHom X Y).map i.op ((sHom X Y).map (SSet.stdSimplex.objEquiv τ).op K) =
        (sHom X Y).map (i ≫ SSet.stdSimplex.objEquiv τ).op K := by
      rw [← Functor.map_comp_apply, op_comp]
    refine (h x θ i _).trans (congrArg (((S Y).left.toFunctor.obj (op U)).map θ.op) ?_)
    rw [hi]
    let t : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
    have e := (h x t (i ≫ SSet.stdSimplex.objEquiv τ) K).symm.trans
      (h x t (SSet.stdSimplex.objEquiv τ₀) K)
    have e' := congrArg (((S Y).left.toFunctor.obj (op U)).map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) e
    rwa [map_map_vertex, map_map_vertex] at e'
  · intro h X Y U p x θ i K
    refine (A.overValue_functor_id K _).symm.trans ((h K x θ _
      (SSet.stdSimplex.objEquiv.symm i)).trans ?_)
    exact congrArg (fun k => ((S Y).left.toFunctor.obj (op U)).map θ.op
      (A.act x ((sHom X Y).map k.op K))) (Equiv.apply_symm_apply _ i)

/-- The action of a simplicial functor `G` is relative to the constant simplices if and only if all
simplices in the image of `G` are relative to the constant simplices. -/
theorem isRelative_ofFunctor {G : EnrichedFunctor SSet.{u} 𝒢 (Over B)} :
    (ofFunctor G).IsRelative ↔ ∀ ⦃X Y : 𝒢⦄ ⦃n : ℕ⦄ (K : (sHom X Y) _⦋n⦌),
      IsRelativeOver (X := G.obj X) (Y := G.obj Y) (n := n) ((G.map X Y).app (op ⦋n⦌) K) := by
  have h {S : 𝒢 → Over B} (A : SimplicialAction S) (e : A.functor = G) : A.IsRelative ↔
      ∀ ⦃X Y : 𝒢⦄ ⦃n : ℕ⦄ (K : (sHom X Y) _⦋n⦌),
        IsRelativeOver (X := G.obj X) (Y := G.obj Y) (n := n) ((G.map X Y).app (op ⦋n⦌) K) := by
    subst e
    exact A.isRelative_iff
  exact h _ (functor_ofFunctor G)

/-- Let the vertices of all simplicial presheaves `S X` be the smooth maps to `M`. An action is
relative to the constant simplices if and only if `θ^* x · K` is a constant simplex for each vertex
`x` of `S X` over `U`, the operator `θ : [p] → [0]` and each `p`-simplex `K` of the mapping space.
The vertex `y` of this constant simplex `θ^* y` is then determined by the map `U → M` of `x`. -/
theorem isRelative_iff_of_hasManifoldVertices (hS : ∀ X, (S X).left.HasManifoldVertices) :
    A.IsRelative ↔ ∀ ⦃X Y : 𝒢⦄ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : (S X).left.Simplex U 0)
      (θ : ⦋p⦌ ⟶ ⦋0⦌) (K : (sHom X Y) _⦋p⦌), ∃ y : (S Y).left.Simplex U 0,
        A.act (((S X).left.toFunctor.obj (op U)).map θ.op x) K =
          ((S Y).left.toFunctor.obj (op U)).map θ.op y :=
  ⟨fun h _ _ _ _ x θ K => ⟨_, h x θ (SimplexCategory.const _ _ 0) K⟩, fun h =>
    A.isRelative_iff.mpr fun X Y _ _ => (isRelativeOver_iff_of_hasManifoldVertices
      (X := S X) (Y := S Y) (hS Y)).mpr fun _ _ x θ _ => h x θ _⟩

variable {A} in
/-- Let the vertices of `S Y` be the smooth maps to `M`, and let the vertices `x` of `S X` and `y`
of `S Y` over `U` have the same map `U → M`. If the action is relative to the constant simplices,
then `Θ_n(K)(θ^* x, τ) = θ^* y` for each `n`-simplex `K` of the mapping space from `X` to `Y`. If
the vertices of `S X` are the smooth maps to `M` too, this means in the notation of Theorem 5.3 of
the paper that all simplices `Θ_n(K)` fix the subsheaf `c(yM)`. -/
theorem IsRelative.overValue_functor_constant (h : A.IsRelative)
    (hY : (S Y).left.HasManifoldVertices) {x : (S X).left.Simplex U 0} {y : (S Y).left.Simplex U 0}
    (hxy : (S Y).left.base y = (S X).left.base x) (θ : ⦋p⦌ ⟶ ⦋0⦌) (K : (sHom X Y) _⦋n⦌)
    (τ : Δ[n] _⦋p⦌) :
    overValue (X := S X) (Y := S Y) ((A.functor.map X Y).app (op ⦋n⦌) K)
      (((S X).left.toFunctor.obj (op U)).map θ.op x) τ =
        ((S Y).left.toFunctor.obj (op U)).map θ.op y :=
  IsRelativeOver.overValue_constant (X := S X) (Y := S Y) (A.isRelative_iff.mp h K) hY hxy θ τ

end SimplicialAction

end Action

/-! ### Morphisms with an inverse up to edges -/

namespace SimplicialAction

section Invariance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {B : SimplicialPresheaf.{u} I M}
  {F : 𝒢 ⥤ Over B} {A : SimplicialAction F.obj} {X Y : 𝒢} {f g : X ⟶ Y} {U : TestOpen} {p : ℕ}

/-- The image of an edge from `f` to `g` under the simplicial functor of an action which extends
`F`. It is an edge from `F(f)` to `F(g)`. -/
def Extends.edge (hF : A.Extends F) (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g)) :
    SSet.Edge (homEquiv' (F.obj X) (F.obj Y) (F.map f))
      (homEquiv' (F.obj X) (F.obj Y) (F.map g)) :=
  .mk ((A.functor.map X Y).app (op ⦋1⦌) e.edge)
    ((e.map (A.functor.map X Y)).src_eq.trans (hF.functor_map_homEquiv' f))
    ((e.map (A.functor.map X Y)).tgt_eq.trans (hF.functor_map_homEquiv' g))

/-- Let an action extend the functor `F` and be relative to the constant simplices. An edge `e` of
the mapping space from `f` to `g` gives the relative homotopy `(σ, τ) ↦ σ · τ^* e` from `F(f)` to
`F(g)`. -/
def Extends.homotopy (hF : A.Extends F) (hr : A.IsRelative)
    (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g)) :
    RelativeHomotopy (F.map f).left (F.map g).left :=
  overEdgeHomotopy (hF.edge e) (A.isRelative_iff.mp hr e.edge)

theorem Extends.homotopy_apply (hF : A.Extends F) (hr : A.IsRelative)
    (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g)) (σ : (F.obj X).left.Simplex U p)
    (τ : Δ[1] _⦋p⦌) : ((hF.homotopy hr e).homotopy U).h.app _ (σ, τ) =
      A.act σ ((sHom X Y).map (SSet.stdSimplex.objEquiv τ).op e.edge) := rfl

/-- The relative homotopy `H` of an edge is compatible with the morphisms to `B`: the simplices
`H(σ, τ)` and `σ` have the same image in `B`. -/
theorem Extends.hom_homotopy (hF : A.Extends F) (hr : A.IsRelative)
    (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g)) (σ : (F.obj X).left.Simplex U p)
    (τ : Δ[1] _⦋p⦌) : Hom.app (F.obj Y).hom (((hF.homotopy hr e).homotopy U).h.app _ (σ, τ)) =
      Hom.app (F.obj X).hom σ :=
  hom_overEdgeHomotopy _ _ σ τ

/-- Let an action extend the functor `F` and be relative to the constant simplices. If `f : X ⟶ Y`
has an inverse up to edges, then there is a morphism `g : Y ⟶ X` such that both compositions of
`F(f)` and `F(g)` have relative homotopies to the identities. -/
private theorem exists_relativeHomotopies (hF : A.Extends F) (hr : A.IsRelative)
    (hf : HasInverseEdges f) : ∃ g : Y ⟶ X,
      Nonempty (RelativeHomotopy ((F.map g).left ≫ (F.map f).left) (𝟙 (F.obj Y).left)) ∧
      Nonempty (RelativeHomotopy ((F.map f).left ≫ (F.map g).left) (𝟙 (F.obj X).left)) := by
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := hf
  have h := hF.homotopy hr e'
  have h' := hF.homotopy hr e
  rw [F.map_comp, F.map_id] at h h'
  exact ⟨g, ⟨h⟩, ⟨h'⟩⟩

/-- Let an action extend the functor `F` and be relative to the constant simplices. If a morphism
`f : X ⟶ Y` of `𝒢` has an inverse up to edges, then the pull-back along `F(f)` is a
quasi-equivalence from the dg category of the representations up to homotopy of `F Y` to that of
`F X`. For full smooth integration, Corollaries 8.4 and 8.5 of the paper assert this for the weak
equivalences of geometric `L∞`-algebroids and for the morphisms of geometric resolutions; they are
proved in `GlobalResolutions.IntegrationInvariance`. Here the action and the inverse of `f` up to
single edges are hypotheses, and the complexes of morphisms are not sheafified over `M`. -/
theorem isQuasiEquivalence_pullback (hF : A.Extends F) (hr : A.IsRelative)
    (hf : HasInverseEdges f) :
    (SheafRep.pullbackFunctor.{u, v} (F.map f).left).IsQuasiEquivalence := by
  obtain ⟨g, ⟨h⟩, ⟨h'⟩⟩ := exists_relativeHomotopies hF hr hf
  exact SheafRep.isQuasiEquivalence_pullback h h'

/-- Let an action extend the functor `F` and be relative to the constant simplices, and let the
vertices of `F X` and of `F Y` be the smooth maps to `M`. If a morphism `f : X ⟶ Y` of `𝒢` has an
inverse up to edges, then the pull-back along `F(f)` is a quasi-equivalence from the dg category of
the regular representations up to homotopy of `F Y` to that of `F X`. -/
theorem isQuasiEquivalence_pullback_regular (hF : A.Extends F) (hr : A.IsRelative)
    (hf : HasInverseEdges f) (hX : (F.obj X).left.HasManifoldVertices)
    (hY : (F.obj Y).left.HasManifoldVertices) :
    ((SheafRep.pullbackFunctor.{u, v} (F.map f).left).restrict (P := SheafRep.IsRegular hY)
      (Q := SheafRep.IsRegular hX)
        fun _ => SheafRep.IsRegular.pullback (F.map f).left hX hY).IsQuasiEquivalence := by
  obtain ⟨g, ⟨h⟩, ⟨h'⟩⟩ := exists_relativeHomotopies hF hr hf
  exact SheafRep.isQuasiEquivalence_pullback_regular h h' hX hY

end Invariance

/-! ### Homotopies over the smooth simplices -/

section SmoothSimplices

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : 𝒢 ⥤ Over (smoothSimplices I M)} {A : SimplicialAction F.obj} {X Y : 𝒢} {f g : X ⟶ Y}

/-- Over the smooth simplices of `M` the relative homotopy of an edge preserves the base maps. -/
theorem Extends.preservesBase_homotopy (hF : A.Extends F) (hr : A.IsRelative)
    (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g)) : (hF.homotopy hr e).PreservesBase :=
  preservesBase_overEdgeHomotopy _ _

/-- Let an action over the smooth simplices of `M` extend the functor `F` and be relative to the
constant simplices. Let `f : X ⟶ Y` be a morphism of `𝒢` which has an inverse up to edges. Then
there is a morphism `g : Y ⟶ X` with relative homotopies from `F(f) ∘ F(g)` to the identity of `F Y`
and from `F(g) ∘ F(f)` to the identity of `F X`, and both homotopies preserve the base maps. In
particular `F(f)` is a homotopy equivalence of simplicial sets over each open set `U`, with an
inverse and homotopies which are natural in `U`. If `F` is full smooth integration and `f` is a weak
equivalence of geometric `L∞`-algebroids, then this is the first assertion of Theorem 4.5 of the
paper, see `exists_homotopyInverse_integrationMap` in `GlobalResolutions.IntegrationInvariance`. In
the paper the inverse of a weak equivalence, up to finite chains of edges, comes from Theorem 3.9.
Here the action and the inverse of `f` up to single edges are hypotheses. -/
theorem exists_homotopyInverse (hF : A.Extends F) (hr : A.IsRelative) (hf : HasInverseEdges f) :
    ∃ g : Y ⟶ X,
      (∃ h : RelativeHomotopy (F.map g ≫ F.map f).left (𝟙 (F.obj Y) : F.obj Y ⟶ F.obj Y).left,
        h.PreservesBase) ∧
      ∃ h' : RelativeHomotopy (F.map f ≫ F.map g).left (𝟙 (F.obj X) : F.obj X ⟶ F.obj X).left,
        h'.PreservesBase := by
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := hf
  refine ⟨g, ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    exact ⟨hF.homotopy hr e', hF.preservesBase_homotopy hr e'⟩
  · rw [← F.map_comp, ← F.map_id]
    exact ⟨hF.homotopy hr e, hF.preservesBase_homotopy hr e⟩

end SmoothSimplices

end SimplicialAction

end GlobalResolutions
