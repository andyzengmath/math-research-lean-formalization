module

public import GlobalResolutions.CochainIntegration
public import GlobalResolutions.FamilyIntegration
public import GlobalResolutions.SheafCopower
public import GlobalResolutions.SimplicialAction
public import HolFol.KanMapping

/-!
# Full smooth integration as a simplicial functor

Let `M` be a manifold. We consider the `L∞`-algebroids over `M` which are connective and finitely
generated in each degree. The `n`-simplices of the mapping space from `X` to `Y` are the families of
`L∞`-morphisms from `X` to `Y` with the polynomial forms on `Δ^n` as parameters. With these mapping
spaces the `L∞`-algebroids form a simplicial category. Here we prove Theorem 5.3 of the paper: full
smooth integration `X ↦ Int(X)` extends to a simplicial functor from this category to the simplicial
sheaves. An `n`-simplex `K` of the mapping space from `X` to `Y` is sent to the `n`-simplex `Θ_n(K)`
of the mapping space from `Int(X)` to `Int(Y)` with the values

`Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)`, where `(λ_τ t)_j = ∑_{τ(i) = j} t_i`,

for a `p`-simplex `σ` of `Int(X)` over an open subset `U` of some `ℝ^d` and an operator
`τ : [p] → [n]`. These values are constructed in `GlobalResolutions.FamilyIntegration`. Each simplex
`Θ_n(K)` fixes the subsheaf `c(yM)` of the constant simplices.

**The source.** The theorem holds for all connective `L∞`-algebroids over `C^∞(M)` which are
finitely generated in each degree (`HolFol.FiniteTypeAlgebroid`). The source in the paper is the
full subcategory of the geometric objects, whose modules are in addition projective in each degree
(`HolFol.GeometricAlgebroid`). By the theorem of Serre and Swan these modules are the modules of the
sections of vector bundles of finite rank, if `M` is a connected second countable Hausdorff manifold
of finite dimension. In `GlobalResolutions.BundleSections` it is proved that the modules of sections
are finitely generated and projective. The converse is not proved here. The functor is restricted to
this category by the inclusion `HolFol.geometricInclusion`, which is the identity on the mapping
spaces. In this case the composition in the formula for `Θ_n(K)(σ, τ)` can be taken literally: the
homomorphism of the simplex `Θ_n(K)(σ, τ)` is the composition of the homomorphism
`K^* : CE(Y) → Ω_n ⊗ CE(X)` with the pull-back of functions along the pair `(σ, T[1]λ_τ)`.

**The target.** The simplex `Θ_n(K)(σ, τ)` has the same base map `U × Δ^p → M` as `σ`. So we obtain
more than in the paper: the simplices `Θ_n(K)` belong to the mapping spaces over the simplicial
sheaf of the smooth simplices of `M`. The functor `simplicialIntegration` has values in the
simplicial category `Over (smoothSimplices I M)`, whose mapping spaces consist of the simplices with
this property. All simplicial presheaves `Int(X)` are simplicial sheaves (Lemma 4.1). In the paper
the target is the simplicial category of all simplicial sheaves with the mapping spaces
`Map(S, T)_n = Hom(S ⊗ Δ[n], T)`, where `S ⊗ Δ[n]` is the sheafification of the product of
presheaves. By `SimplicialPresheaf.sheafMappingIso` in `GlobalResolutions.SheafCopower` this is the
simplicial category `SimplicialObject (Sheaf testTopology Type)` of Mathlib. The composition with
the functor which forgets the morphisms to the smooth simplices of `M` is the functor
`sheafIntegration` with values in this category. So `geometricIntegration` is the simplicial functor
`Int_Δ` of Theorem 5.3. The morphism from `Int(X) ⊗ Δ[n]` to `Int(Y)` which belongs to the simplex
`Θ_n(K)` sends the pair of `σ` and `τ` to `K ∘ (σ, T[1]λ_τ)`
(`geometricIntegration_sheafMappingEquiv`).

## Main definitions

* `integrationSpace`: the map from the mapping space from `X` to `Y` to the mapping space from
  `Int(X)` to `Int(Y)`. Here only `X` has to be connective and finitely generated in each degree.
* `HolFol.isFiniteType`, `HolFol.FiniteTypeAlgebroid`: the simplicial category of the connective
  `L∞`-algebroids which are finitely generated in each degree.
* `HolFol.geometricInclusion`: the inclusion of the geometric `L∞`-algebroids.
* `integrationAction`: the action of the mapping spaces on the simplices of full smooth integration.
* `simplicialIntegration`: **full smooth integration as a simplicial functor** over the smooth
  simplices of `M`.
* `sheafIntegration`: the same functor with values in the simplicial category of simplicial sheaves.
* `geometricIntegration`: the functor on the geometric `L∞`-algebroids, as in the paper.

## Main results

* `underlying_simplicialIntegration`: the underlying functor of `simplicialIntegration` is the
  functor `integrationFunctor`, so the simplicial functor extends full smooth integration.
* `integrationEquiv_overValue_simplicialIntegration`: the formula for the values.
* `isRelative_integrationAction`, `overValue_simplicialIntegration_constantSimplex`: each simplex
  `Θ_n(K)` fixes the constant simplices.
* `geometricIntegration_value_base`, `geometricIntegration_value_map`,
  `geometricIntegration_sheafMappingEquiv`, `geometricIntegration_value_constant`: the assertions of
  Theorem 5.3 for the functor `geometricIntegration`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory HolFol Opposite
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.TestOpen (testTopology)
open GlobalResolutions.Kernel.CE
open GlobalResolutions.Coherent
open GlobalResolutions.SimplicialPresheaf (Hom IsRelativeOver overSimplex overValue overValue_ext
  pull sheafCopowerMk sheafForget sheafMappingEquiv sheafMappingEquiv_mk sheafValue
  sheafValue_sheafForget sheavesOver smoothSimplices)
open scoped ContDiff Manifold Simplicial

noncomputable section

/-! ### The simplicial categories of `L∞`-algebroids -/

namespace HolFol

universe u

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- **The `L∞`-algebroids of finite type** over the commutative algebra `A`: the connective
`L∞`-algebroids whose parts of fixed degree are finitely generated modules over `A`. So the module
of such an `L∞`-algebroid lies in the degrees `i < 0` of the shifted grading, which are the
nonnegative homological degrees. The modules need not be projective, and the degrees need not be
bounded. -/
def isFiniteType : ObjectProperty (LInfAlgebroidCat.{u} (Cdga.ofComm k A)) :=
  fun X => X.IsConnective ∧ X.IsDegreewiseFinite

/-- The category of the connective `L∞`-algebroids over `A` which are finitely generated in each
degree, with the `L∞`-morphisms. As a full subcategory of a simplicial category it is a simplicial
category with the same mapping spaces. -/
abbrev FiniteTypeAlgebroid : Type (u + 1) := (isFiniteType k A).FullSubcategory

/-- **The geometric `L∞`-algebroids are of finite type.** The inclusion of the simplicial category
of the geometric `L∞`-algebroids, whose parts of fixed degree are finitely generated projective
modules over `A`, into the simplicial category of the connective `L∞`-algebroids which are finitely
generated in each degree. It is the identity on the mapping spaces. -/
def geometricInclusion :
    EnrichedFunctor SSet.{u} (GeometricAlgebroid k A) (FiniteTypeAlgebroid k A) where
  obj X := ⟨X.obj.obj.obj, X.obj.obj.property, X.property⟩
  map X Y := 𝟙 (sHom X.obj.obj.obj Y.obj.obj.obj)
  map_id _ := Category.comp_id _
  map_comp _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end HolFol

namespace GlobalResolutions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The map on a mapping space -/

section MappingSpace

variable {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)} (hX : X.IsConnective)
  (hX' : X.IsDegreewiseFinite) {U : TestOpen} {n p : ℕ}

/-- **The simplex `Θ_n(K)`** of the mapping space from `Int(X)` to `Int(Y)` over the smooth
simplices of `M`, for an `n`-simplex `K` of the mapping space from `X` to `Y`. Its values are the
simplices `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)` of `GlobalResolutions.FamilyIntegration`. Here `X` is
connective and finitely generated in each degree, and `Y` is arbitrary. -/
def integrationSimplex (K : (sHom X Y) _⦋n⦌) : (sHom (integration X) (integration Y)) _⦋n⦌ :=
  overSimplex (X := integration X) (Y := integration Y)
    { app := fun {U p} σ τ => (integrationEquiv Y U p).symm
        ((integrationEquiv X U p σ).actAlong hX hX' K (SSet.stdSimplex.objEquiv τ))
      app_map := fun {U p _} θ σ τ =>
        ((integrationEquiv X U p σ).pullback_actAlong hX hX' K (SSet.stdSimplex.objEquiv τ) θ).symm
      app_pull := fun {U _ p} φ σ _ =>
        ((integrationEquiv X U p σ).change_actAlong hX hX' K _ φ.smooth).symm
      base_app := fun _ _ => rfl }
    fun _ _ _ _ => rfl

theorem integrationEquiv_overValue_integrationSimplex (K : (sHom X Y) _⦋n⦌)
    (σ : (integration X).left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    integrationEquiv Y U p (overValue (integrationSimplex hX hX' K) σ τ) =
      (integrationEquiv X U p σ).actAlong hX hX' K (SSet.stdSimplex.objEquiv τ) := rfl

/-- **Full smooth integration on a mapping space.** The map of simplicial sets `K ↦ Θ_n(K)` from the
mapping space from `X` to `Y` to the mapping space from `Int(X)` to `Int(Y)` over the smooth
simplices of `M`. Here `X` is connective and finitely generated in each degree, and `Y` is
arbitrary. -/
def integrationSpace (Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)) :
    sHom X Y ⟶ sHom (integration X) (integration Y) where
  app n := ↾fun K => integrationSimplex hX hX' (n := n.unop.len) K
  naturality m n α := ConcreteCategory.hom_ext _ _ fun K => by
    refine overValue_ext (X := integration X) (Y := integration Y) (n := n.unop.len)
      fun U p σ τ => ?_
    exact (integrationEquiv X U p σ).actAlong_sHom_map (n := m.unop.len) (m := n.unop.len) hX hX' K
      α.unop (SSet.stdSimplex.objEquiv τ)

/-- The vertex `F` of the mapping space from `X` to `Y` is sent to the vertex `Int(F)`. -/
theorem integrationSimplex_homEquiv' (F : X ⟶ Y) : integrationSimplex hX hX' (homEquiv' X Y F) =
    homEquiv' (integration X) (integration Y) (integrationMap F) := by
  refine overValue_ext (X := integration X) (Y := integration Y) fun U p σ τ => ?_
  refine ((integrationEquiv X U p σ).actAlong_eq_act hX hX' _ _).trans ?_
  exact (integrationEquiv X U p σ).act_map_homEquiv' hX hX' _ F

/-- The simplices `Θ_n(K)` are relative to the constant simplices: `Θ_n(K)(θ^* x, τ) = θ^* F(x)` for
each vertex `x` of `Int(X)` over `U`, the operator `θ : [p] → [0]` and each `τ : [p] → [n]`, where
`F` is any vertex of `Θ_n(K)`. -/
theorem isRelativeOver_integrationSimplex (K : (sHom X Y) _⦋n⦌) :
    IsRelativeOver (X := integration X) (Y := integration Y) (integrationSimplex hX hX' K) := by
  intro U p x θ τ τ₀
  let v := integrationEquiv X U 0 x
  exact ((v.pullback (SSet.stdSimplex.objEquiv.symm θ)).actAlong_eq_act hX hX' K _).trans
    ((v.pullback_vertex_act hX hX' θ _ ((sHom X Y).map (SSet.stdSimplex.objEquiv τ₀).op K)).trans
      (congrArg (CochainSimplex.pullback · _) (v.actAlong_eq_act hX hX' K _)).symm)

end MappingSpace

/-! ### The action of the mapping spaces -/

section Action

variable (I M) in
/-- **The action of the mapping spaces on full smooth integration.** A `p`-simplex `K` of the
mapping space from `X` to `Y` acts on a `p`-simplex `σ` of `Int(X)` over `U` by the value `σ · K` of
the family `K` on `σ`, where the parameters of the family are the coordinates of the simplex. Here
`X` and `Y` are connective and finitely generated in each degree. The action is compatible with the
simplicial operators, natural in `U`, and compatible with the identities and the composition, and
`σ · K` has the base map of `σ`. -/
def integrationAction :
    SimplicialAction fun X : FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯ => integration X.obj where
  act {X Y U p} σ K := (integrationEquiv Y.obj U p).symm
    ((integrationEquiv X.obj U p σ).act X.property.1 X.property.2 K)
  act_map {X _ U p _} θ σ K :=
    ((integrationEquiv X.obj U p σ).pullback_act X.property.1 X.property.2 K θ).symm
  act_pull {X _ U _ p} φ σ K :=
    ((integrationEquiv X.obj U p σ).change_act X.property.1 X.property.2 K φ.smooth).symm
  hom_act _ _ := rfl
  act_unitAt {X U p} σ :=
    (integrationEquiv X.obj U p σ).act_eId X.property.1 X.property.2 PUnit.unit
  act_compose {X Y _ U p} σ K L := (integrationEquiv X.obj U p σ).act_sHomComp X.property.1
    X.property.2 Y.property.1 Y.property.2 K L

variable (I M) in
/-- The action extends full smooth integration: the degenerate simplices at an `L∞`-morphism `F` act
by `Int(F)`. -/
theorem extends_integrationAction : (integrationAction I M).Extends
    ((isFiniteType ℝ C^∞⟮I, M; ℝ⟯).ι ⋙ integrationFunctor I M) := fun X _ F U p σ =>
  (integrationEquiv X.obj U p σ).act_map_homEquiv' X.property.1 X.property.2
    (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0) F.hom

variable (I M) in
/-- The action is relative to the constant simplices: it sends the constant simplex at a vertex `x`
to a constant simplex, and the vertex of this simplex is `x · K₀` for each vertex `K₀` of the
simplex of the mapping space. -/
theorem isRelative_integrationAction : (integrationAction I M).IsRelative := fun X _ U _ x θ _ _ =>
  (integrationEquiv X.obj U 0 x).pullback_vertex_act X.property.1 X.property.2 θ _ _

end Action

/-! ### The simplicial functor -/

section Functor

variable (I M) in
/-- **Theorem 5.3: full smooth integration as a simplicial functor.** The source is the simplicial
category of the connective `L∞`-algebroids over `M` which are finitely generated in each degree, and
the target is the simplicial category of the simplicial presheaves over the smooth simplices of `M`.
On objects it is `X ↦ Int(X)`, and on the mapping spaces it is `K ↦ Θ_n(K)`, see
`simplicialIntegration_map` and `integrationEquiv_overValue_simplicialIntegration`. -/
def simplicialIntegration : EnrichedFunctor SSet.{0} (FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯)
    (Over (smoothSimplices I M)) := (integrationAction I M).functor

theorem simplicialIntegration_obj (X : FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯) :
    (simplicialIntegration I M).obj X = integration X.obj := rfl

variable {X Y : FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯} {U : TestOpen} {n p : ℕ}

variable (X Y) in
/-- On the mapping spaces the simplicial functor is the map `K ↦ Θ_n(K)`. -/
theorem simplicialIntegration_map : (simplicialIntegration I M).map X Y =
    integrationSpace X.property.1 X.property.2 Y.obj := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun K => ?_
  refine overValue_ext (X := integration X.obj) (Y := integration Y.obj) (n := n.unop.len)
    fun U p σ τ => ?_
  exact ((integrationEquiv X.obj U p σ).actAlong_eq_act X.property.1 X.property.2 K _).symm

variable (I M) in
/-- **The simplicial functor extends full smooth integration.** The underlying functor of the
simplicial functor is the restriction of the functor `integrationFunctor` to the connective
`L∞`-algebroids which are finitely generated in each degree. -/
theorem underlying_simplicialIntegration : underlying (simplicialIntegration I M) =
    (isFiniteType ℝ C^∞⟮I, M; ℝ⟯).ι ⋙ integrationFunctor I M :=
  SimplicialAction.extends_iff.mp (extends_integrationAction I M)

/-- **The formula for the values.** Let `K` be an `n`-simplex of the mapping space from `X` to `Y`,
`σ` a `p`-simplex of `Int(X)` over `U`, and `τ` an operator from `[p]` to `[n]`. The value of the
simplex `Θ_n(K)` on `σ` and `τ` is the simplex `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)` of `Int(Y)` over
`U`: its base map is the base map of `σ`, and its homomorphism is the evaluation of the family `K`
along the pull-back of polynomial forms along `λ_τ` and along the homomorphism of `σ`, see
`Kernel.CE.CochainSimplex.actAlong`. -/
theorem integrationEquiv_overValue_simplicialIntegration (K : (sHom X Y) _⦋n⦌)
    (σ : (integration X.obj).left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    integrationEquiv Y.obj U p (overValue (X := integration X.obj) (Y := integration Y.obj)
      (((simplicialIntegration I M).map X Y).app (op ⦋n⦌) K) σ τ) =
        (integrationEquiv X.obj U p σ).actAlong X.property.1 X.property.2 K
          (SSet.stdSimplex.objEquiv τ) := by
  rw [simplicialIntegration_map]
  rfl

/-- **The mapping simplices fix the constant simplices.** Let `y : U → M` be a smooth map, and let
`c_y` denote the constant `p`-simplex at `y` in `Int(X)` and in `Int(Y)`. Then
`Θ_n(K)(c_y, τ) = c_y` for each `n`-simplex `K` of the mapping space from `X` to `Y` and each `τ`.
In the notation of the paper this means that `Θ_n(K)` fixes the subsheaf `c(yM)`. -/
theorem overValue_simplicialIntegration_constantSimplex (K : (sHom X Y) _⦋n⦌)
    (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯) (τ : Δ[n] _⦋p⦌) :
    overValue (X := integration X.obj) (Y := integration Y.obj)
      (((simplicialIntegration I M).map X Y).app (op ⦋n⦌) K)
      (CochainSimplex.constantSimplex (isConnected_ceFunctions X.obj.str X.property.1) y p) τ =
        CochainSimplex.constantSimplex (isConnected_ceFunctions Y.obj.str Y.property.1) y p :=
  (integrationEquiv_overValue_simplicialIntegration K _ τ).trans
    (CochainSimplex.constant_actAlong X.property.1 X.property.2 (.of_vertex p y) Y.property.1 K _)

end Functor

/-! ### The functor to the simplicial sheaves -/

section Sheaves

variable (I M) in
/-- Full smooth integration as a simplicial functor to the simplicial sheaves over the smooth
simplices of `M`. The sheaf condition is Lemma 4.1 of the paper. -/
def simplicialIntegrationOver : EnrichedFunctor SSet.{0} (FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯)
    (sheavesOver (smoothSimplices I M)).FullSubcategory where
  obj X := ⟨integration X.obj, integration_isSheaf X.obj⟩
  map := (simplicialIntegration I M).map
  map_id := (simplicialIntegration I M).map_id
  map_comp := (simplicialIntegration I M).map_comp

variable (I M) in
/-- The functor `simplicialIntegrationOver` is the functor `simplicialIntegration`, where the target
is restricted to the full subcategory of the simplicial sheaves. -/
theorem simplicialIntegrationOver_comp_fullInclusion :
    (simplicialIntegrationOver I M).comp SSet (fullInclusion (sheavesOver (smoothSimplices I M))) =
      simplicialIntegration I M := rfl

variable (I M) in
/-- **Full smooth integration as a simplicial functor to the simplicial sheaves.** The target is the
simplicial category of all simplicial sheaves on the site of the open subsets of the spaces `ℝ^d`.
This is the composition of `simplicialIntegration` with the functor which forgets the morphisms to
the smooth simplices of `M`. -/
def sheafIntegration : EnrichedFunctor SSet.{0} (FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯)
    (SimplicialObject (Sheaf testTopology Type)) :=
  (simplicialIntegrationOver I M).comp SSet (sheafForget (smoothSimplices I M))

/-- On objects the functor `sheafIntegration` is the simplicial sheaf of the simplices of the
Chevalley–Eilenberg algebra. -/
theorem sheafIntegration_obj (X : FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯) :
    (sheafIntegration I M).obj X = CochainSimplex.simplicialSheaf (ceFunctions X.obj.str) := rfl

/-- The `p`-simplices over `U` of the simplicial sheaf `Int(X)` are the simplices
`CochainSimplex (ceFunctions X.str) U p`. -/
def sheafIntegrationEquiv (X : FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯) (U : TestOpen) (p : ℕ) :
    (((sheafIntegration I M).obj X).obj (op ⦋p⦌)).obj.obj (op U) ≃
      CochainSimplex (ceFunctions X.obj.str) U.domain p := .refl _

/-- The formula for the values of the functor to the simplicial sheaves. The value of the simplex
which belongs to `K` on `σ` and `τ` is the simplex `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)`. -/
theorem sheafIntegrationEquiv_sheafValue {X Y : FiniteTypeAlgebroid ℝ C^∞⟮I, M; ℝ⟯} {U : TestOpen}
    {n p : ℕ} (K : (sHom X Y) _⦋n⦌)
    (σ : (((sheafIntegration I M).obj X).obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    sheafIntegrationEquiv Y U p
      (sheafValue (((sheafIntegration I M).map X Y).app (op ⦋n⦌) K) σ τ) =
        (sheafIntegrationEquiv X U p σ).actAlong X.property.1 X.property.2 K
          (SSet.stdSimplex.objEquiv τ) :=
  (sheafValue_sheafForget (X := (simplicialIntegrationOver I M).obj X)
    (Y := (simplicialIntegrationOver I M).obj Y)
      (((simplicialIntegration I M).map X Y).app (op ⦋n⦌) K) σ τ).trans
        (integrationEquiv_overValue_simplicialIntegration K σ τ)

variable (I M) in
/-- Full smooth integration as an ordinary functor from the category of the `L∞`-algebroids over `M`
with the `L∞`-morphisms to the category of the simplicial sheaves. An `L∞`-morphism `F` is sent to
the morphism which composes the homomorphisms of the simplices with the pull-back of cochains along
`F`. This is the functor `integrationFunctor` without the morphisms to the smooth simplices of `M`,
see `sheafIntegrationFunctor_obj` and `sheafIntegrationFunctor_map_apply`. -/
def sheafIntegrationFunctor :
    LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯) ⥤ SimplicialObject (Sheaf testTopology Type) where
  obj X := CochainSimplex.simplicialSheaf (ceFunctions X.str)
  map F := CochainSimplex.simplicialSheafMap (cePull F) (cePull_isOver F)
  map_id X := by
    have h : cePull (𝟙 X) = .id (ceCdga X.str) := cePull_id X.str
    simp only [h]
    rfl
  map_comp F G := by
    have h : cePull (F ≫ G) = (cePull F).comp (cePull G) := cePull_comp G F
    simp only [h]
    rfl

/-- On objects `sheafIntegrationFunctor` is the simplicial presheaf `Int(X)`, as a simplicial
sheaf. -/
theorem sheafIntegrationFunctor_obj (X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)) :
    (sheafIntegrationFunctor I M).obj X = (integration_isSheaf X).simplicialSheaf := rfl

/-- On morphisms `sheafIntegrationFunctor` is the map `Int(F)` of the simplices. -/
theorem sheafIntegrationFunctor_map_apply {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)}
    (F : X ⟶ Y) (U : TestOpen) (p : ℕ) (σ : (integration X).left.Simplex U p) :
    (((sheafIntegrationFunctor I M).map F).app (op ⦋p⦌)).hom.app (op U) σ =
      Hom.app (integrationMap F).left σ := rfl

variable (I M) in
/-- The simplicial functor `sheafIntegration` extends full smooth integration: its underlying
functor is the restriction of the functor `sheafIntegrationFunctor`. -/
theorem underlying_sheafIntegration : underlying (sheafIntegration I M) =
    (isFiniteType ℝ C^∞⟮I, M; ℝ⟯).ι ⋙ sheafIntegrationFunctor I M := by
  refine Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq ((Equiv.symm_apply_eq _).mpr ?_)
  refine SimplicialPresheaf.sheafValue_ext fun U p σ τ => ?_
  refine (sheafIntegrationEquiv_sheafValue (homEquiv' X Y F) σ τ).trans ?_
  refine ((sheafIntegrationEquiv X U p σ).actAlong_eq_act X.property.1 X.property.2 _ _).trans ?_
  exact (sheafIntegrationEquiv X U p σ).act_map_homEquiv' X.property.1 X.property.2 _ F.hom

end Sheaves

/-! ### Geometric `L∞`-algebroids -/

section Geometric

variable (I M) in
/-- **Theorem 5.3 for the geometric `L∞`-algebroids: the simplicial functor `Int_Δ`.** The source is
the simplicial category of the connective `L∞`-algebroids over `M` whose parts of fixed degree are
finitely generated projective modules over `C^∞(M)`, with the polynomial mapping spaces. The target
is the simplicial category of the simplicial sheaves on the site of the open subsets of the spaces
`ℝ^d`. The functor extends full smooth integration (`underlying_geometricIntegration`). Its values
on the mapping spaces are described by `geometricIntegration_value_base` and
`geometricIntegration_value_map`, and by `geometricIntegration_value_constant` all simplices in its
image fix the constant simplices. -/
def geometricIntegration : EnrichedFunctor SSet.{0} (GeometricAlgebroid ℝ C^∞⟮I, M; ℝ⟯)
    (SimplicialObject (Sheaf testTopology Type)) :=
  (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).comp SSet (sheafIntegration I M)

/-- On objects the functor `geometricIntegration` is the simplicial sheaf of the simplices of the
Chevalley–Eilenberg algebra. -/
theorem geometricIntegration_obj (X : GeometricAlgebroid ℝ C^∞⟮I, M; ℝ⟯) :
    (geometricIntegration I M).obj X =
      CochainSimplex.simplicialSheaf (ceFunctions X.obj.obj.obj.str) := rfl

/-- The `p`-simplices over `U` of the simplicial sheaf `Int(X)` are the simplices
`CochainSimplex (ceFunctions X.str) U p`. -/
def geometricIntegrationEquiv (X : GeometricAlgebroid ℝ C^∞⟮I, M; ℝ⟯) (U : TestOpen) (p : ℕ) :
    (((geometricIntegration I M).obj X).obj (op ⦋p⦌)).obj.obj (op U) ≃
      CochainSimplex (ceFunctions X.obj.obj.obj.str) U.domain p := .refl _

variable (I M) in
/-- **The simplicial functor `Int_Δ` extends full smooth integration**: its underlying functor is
the restriction of the functor `sheafIntegrationFunctor` to the geometric `L∞`-algebroids. -/
theorem underlying_geometricIntegration : underlying (geometricIntegration I M) =
    (isGeometric ℝ C^∞⟮I, M; ℝ⟯).ι ⋙ (isProjective ℝ C^∞⟮I, M; ℝ⟯).ι ⋙
      (isConnective ℝ C^∞⟮I, M; ℝ⟯).ι ⋙ sheafIntegrationFunctor I M := by
  rw [geometricIntegration, underlying_comp, underlying_sheafIntegration]
  refine Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq ?_
  exact congrArg (sheafIntegrationFunctor I M).map
    ((homEquiv' X.obj.obj.obj Y.obj.obj.obj).symm_apply_apply F.hom.hom.hom)

variable {X Y : GeometricAlgebroid ℝ C^∞⟮I, M; ℝ⟯} {U : TestOpen} {n p : ℕ}

/-- The value of the simplex `Θ_n(K)` on `σ` and `τ` has the same base map `U × Δ^p → M` as `σ`. -/
theorem geometricIntegration_value_base (K : (sHom X Y) _⦋n⦌)
    (σ : (((geometricIntegration I M).obj X).obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    (geometricIntegrationEquiv Y U p
      (sheafValue (((geometricIntegration I M).map X Y).app (op ⦋n⦌) K) σ τ)).base =
        (geometricIntegrationEquiv X U p σ).base :=
  congrArg CochainSimplex.base (sheafIntegrationEquiv_sheafValue
    (X := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj X)
    (Y := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj Y) K σ τ)

/-- **The formula `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)` of Theorem 5.3.** Let `X` and `Y` be geometric
`L∞`-algebroids over `M`, and let `K` be an `n`-simplex of the mapping space from `X` to `Y`. Let
`K^* : CE(Y) → Ω_n ⊗ CE(X)` be the homomorphism of dg algebras which belongs to `K` by the
polynomial dictionary, where `Ω_n` denotes the polynomial forms on `Δ^n`. Let `σ` be a `p`-simplex
of `Int(X)` over `U` and `τ` an operator from `[p]` to `[n]`. The homomorphism of the value of
`Θ_n(K)` on `σ` and `τ` is the composition of `K^*` with the homomorphism `η ⊗ ξ ↦ λ_τ^* η · φ(ξ)`,
where `φ` is the homomorphism of `σ`. This is the pull-back of functions along the pair
`(σ, T[1]λ_τ)`, see `Kernel.CE.CochainSimplex.pairHom_tm`. -/
theorem geometricIntegration_value_map (K : (sHom X Y) _⦋n⦌)
    (σ : (((geometricIntegration I M).obj X).obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    (geometricIntegrationEquiv Y U p
      (sheafValue (((geometricIntegration I M).map X Y).app (op ⦋n⦌) K) σ τ)).map =
        ((geometricIntegrationEquiv X U p σ).pairHom (SSet.stdSimplex.objEquiv τ)).comp
          (Subtype.val ((LInfAlgebroidCat.mapSSetIsoTensor X.obj.obj.property X.property
            Y.obj.obj.property Y.property).hom.app (op ⦋n⦌) K)) :=
  (congrArg CochainSimplex.map (sheafIntegrationEquiv_sheafValue
    (X := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj X)
    (Y := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj Y) K σ τ)).trans
      (CochainSimplex.actAlong_map_eq X.obj.obj.property X.property Y.obj.obj.property Y.property
        (geometricIntegrationEquiv X U p σ) K _)

/-- **The simplex `Θ_n(K)` as a morphism from `Int(X) ⊗ Δ[n]` to `Int(Y)`.** In the paper the
`n`-simplices of the mapping space from `Int(X)` to `Int(Y)` are the morphisms of simplicial sheaves
from `Int(X) ⊗ Δ[n]` to `Int(Y)`, see `SimplicialPresheaf.sheafMappingIso`. The morphism which
belongs to `Θ_n(K)` sends the pair of `σ` and `τ` to the simplex `K ∘ (σ, T[1]λ_τ)`. This determines
the morphism, because the simplices of `Int(X) ⊗ Δ[n]` are locally pairs. -/
theorem geometricIntegration_sheafMappingEquiv (K : (sHom X Y) _⦋n⦌)
    (σ : (((geometricIntegration I M).obj X).obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    geometricIntegrationEquiv Y U p
      (((sheafMappingEquiv _ _ n (((geometricIntegration I M).map X Y).app (op ⦋n⦌) K)).app
        (op ⦋p⦌)).hom.app (op U) (sheafCopowerMk σ τ)) =
          (geometricIntegrationEquiv X U p σ).actAlong X.obj.obj.property X.property K
            (SSet.stdSimplex.objEquiv τ) :=
  (congrArg (geometricIntegrationEquiv Y U p) (sheafMappingEquiv_mk _ σ τ)).trans
    (sheafIntegrationEquiv_sheafValue (X := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj X)
      (Y := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj Y) K σ τ)

/-- **The functor `Int_Δ` fixes the constant simplices**, as asserted in Theorem 5.3. For a smooth
map `y : U → M` let `c_y` be the constant `p`-simplex at `y` in `Int(X)` and in `Int(Y)`. These
simplices form the subsheaf `c(yM)`. Then `Θ_n(K)(c_y, τ) = c_y` for each `n`-simplex `K` of the
mapping space from `X` to `Y` and each `τ`. -/
theorem geometricIntegration_value_constant (K : (sHom X Y) _⦋n⦌)
    (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯) (τ : Δ[n] _⦋p⦌) :
    sheafValue (((geometricIntegration I M).map X Y).app (op ⦋n⦌) K)
      ((geometricIntegrationEquiv X U p).symm
        (.constant (isConnected_ceFunctions X.obj.obj.obj.str X.obj.obj.property) (.of_vertex p y)))
      τ = (geometricIntegrationEquiv Y U p).symm
        (.constant (isConnected_ceFunctions Y.obj.obj.obj.str Y.obj.obj.property)
          (.of_vertex p y)) :=
  (sheafIntegrationEquiv_sheafValue (X := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj X)
    (Y := (geometricInclusion ℝ C^∞⟮I, M; ℝ⟯).obj Y) K _ τ).trans
      (CochainSimplex.constant_actAlong X.obj.obj.property X.property (.of_vertex p y)
        Y.obj.obj.property K _)

end Geometric

end GlobalResolutions
