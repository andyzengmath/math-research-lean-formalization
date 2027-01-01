module

public import GlobalResolutions.PresheafMappingOver
public import GlobalResolutions.SimplicialSheaves
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# The simplicial category of simplicial sheaves

The simplicial sheaves on the site of the open subsets `U` of the spaces `ℝ^d` are the simplicial
objects in the category `Sheaf testTopology (Type u)`. As the category of the simplicial objects of
any category they form a simplicial category, by an instance of Mathlib. An `n`-simplex `Ψ` of the
mapping space from `S` to `T` assigns to each operator `τ : [p] → [n]` a morphism of sheaves
`Ψ(-, τ) : S_p → T_p`, such that `Ψ(θ^* σ, τ θ) = θ^* Ψ(σ, τ)` for the operators `θ : [q] → [p]`.

In Section 5.3 of the paper the mapping spaces of simplicial sheaves are defined by
`Map(S, T)_n = Hom(S ⊗ Δ[n], T)`, where `S ⊗ Δ[n]` is the sheafification of the product of
presheaves. In `GlobalResolutions.SheafCopower` we prove that these are the mapping spaces of the
simplicial category of Mathlib, with the same composition and the same identities. On a disconnected
open set the operator `τ` of a simplex of `S ⊗ Δ[n]` can depend on the component. Because `T` is a
sheaf, the values `Ψ(σ, τ)` for constant `τ` determine the others.

Let `B` be a simplicial presheaf over the manifold `M`, for example the simplicial sheaf of the
smooth simplices of `M`. A simplicial sheaf over `B` is an object of `Over B` which satisfies the
sheaf condition `SimplicialPresheaf.IsSheaf`. Here we describe the simplicial functor to the
simplicial category of simplicial sheaves which forgets the morphisms to `B`. It is injective on the
simplices of the mapping spaces, and its image consists of the simplices `Ψ` which are compatible
with the morphisms to `B`, that is, `Ψ(σ, τ)` and `σ` have the same image in `B` for all `σ` and
`τ`.

## Main definitions

* `SimplicialPresheaf.sheavesOver`: the simplicial sheaves over `B`, as a property of the objects of
  `Over B`.
* `SimplicialPresheaf.sheafForget`: the simplicial functor to the simplicial category of simplicial
  sheaves which forgets the morphisms to `B`.
* `SimplicialPresheaf.sheafValue`: the value `Ψ(σ, τ)` of a simplex `Ψ` of a mapping space of
  simplicial sheaves.

## Main results

* `SimplicialPresheaf.sheafValue_sheafForget`: the functor does not change the values.
* `SimplicialPresheaf.sheafForget_map_injective`,
  `SimplicialPresheaf.exists_sheafForget_map_eq_iff`: the mapping spaces over `B` are simplicial
  subsets of the mapping spaces of simplicial sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Kernel.Bar.TestOpen (testTopology)
open Coherent

universe u

namespace SimplicialPresheaf

/-! ### The values of the simplices of a mapping space -/

section Values

variable {S T R : SimplicialObject (Sheaf testTopology (Type u))} {U : TestOpen} {m n p : ℕ}

/-- The value `Ψ(σ, τ)` of an `n`-simplex `Ψ` of the mapping space from `S` to `T` in the simplicial
category of simplicial sheaves. It is a `p`-simplex of `T` over `U`, for a `p`-simplex `σ` of `S`
over `U` and a `p`-simplex `τ` of `Δ[n]`. -/
def sheafValue (Ψ : (sHom S T) _⦋n⦌) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U))
    (τ : (Δ[n] : SSet.{u}) _⦋p⦌) : (T.obj (op ⦋p⦌)).obj.obj (op U) :=
  (Functor.HomObj.app Ψ (op ⦋p⦌) (SSet.stdSimplex.objEquiv τ).op).hom.app (op U) σ

/-- Two simplices of the mapping space are equal if they have the same values. -/
theorem sheafValue_ext {Ψ Ψ' : (sHom S T) _⦋n⦌}
    (h : ∀ (U : TestOpen) (p : ℕ) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌),
      sheafValue Ψ σ τ = sheafValue Ψ' σ τ) : Ψ = Ψ' :=
  Functor.functorHom_ext fun c a => Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
    ConcreteCategory.hom_ext _ _ fun σ => by
      have h := h U.unop c.unop.len σ (SSet.stdSimplex.objEquiv.symm a.unop)
      rw [sheafValue, sheafValue, Equiv.apply_symm_apply] at h
      exact h

/-- The values of a simplex of the mapping space are compatible with the simplicial operators:
`Ψ(θ^* σ, θ^* τ) = θ^* Ψ(σ, τ)`. -/
theorem sheafValue_naturality (Ψ : (sHom S T) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋p⦌)
    (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    sheafValue Ψ ((S.map θ.op).hom.app (op U) σ) (Δ[n].map θ.op τ) =
      (T.map θ.op).hom.app (op U) (sheafValue Ψ σ τ) :=
  congrArg (fun φ : S.obj (op ⦋p⦌) ⟶ T.obj (op ⦋m⦌) => φ.hom.app (op U) σ)
    (Functor.HomObj.naturality Ψ θ.op (SSet.stdSimplex.objEquiv τ).op)

/-- The values of a simplex of the mapping space are natural in `U`. -/
theorem sheafValue_parameter (Ψ : (sHom S T) _⦋n⦌) {U' : TestOpen} (φ : U' ⟶ U)
    (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    sheafValue Ψ ((S.obj (op ⦋p⦌)).obj.map φ.op σ) τ =
      (T.obj (op ⦋p⦌)).obj.map φ.op (sheafValue Ψ σ τ) :=
  NatTrans.naturality_apply (Functor.HomObj.app Ψ (op ⦋p⦌) (SSet.stdSimplex.objEquiv τ).op).hom φ.op
    σ

/-- An operator `α : [m] → [n]` acts on the mapping space by `(α^* Ψ)(σ, τ) = Ψ(σ, α ∘ τ)`. -/
theorem sheafValue_map (α : ⦋m⦌ ⟶ ⦋n⦌) (Ψ : (sHom S T) _⦋n⦌)
    (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[m] _⦋p⦌) :
    sheafValue ((sHom S T).map α.op Ψ) σ τ = sheafValue Ψ σ ((SSet.stdSimplex.map α).app _ τ) := rfl

/-- The identity simplices of the mapping space from `S` to `S` are `(σ, τ) ↦ σ`. -/
theorem sheafValue_unitAt (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    sheafValue (unitAt S (op ⦋n⦌)) σ τ = σ := rfl

/-- The composition of two simplices is `(Ψ' ∘ Ψ)(σ, τ) = Ψ'(Ψ(σ, τ), τ)`. -/
theorem sheafValue_compose (Ψ : (sHom S T) _⦋n⦌) (Ψ' : (sHom T R) _⦋n⦌)
    (σ : (S.obj (op ⦋p⦌)).obj.obj (op U)) (τ : Δ[n] _⦋p⦌) :
    sheafValue (compose Ψ Ψ') σ τ = sheafValue Ψ' (sheafValue Ψ σ τ) τ := rfl

/-- The vertex of the mapping space which belongs to the morphism `f` of simplicial sheaves is
`(σ, τ) ↦ f(σ)`. -/
theorem sheafValue_homEquiv' (f : S ⟶ T) (σ : (S.obj (op ⦋p⦌)).obj.obj (op U))
    (τ : Δ[0] _⦋p⦌) :
    sheafValue (homEquiv' S T f) σ τ = (f.app (op ⦋p⦌)).hom.app (op U) σ := rfl

end Values

/-! ### The functor which forgets the morphisms to `B` -/

section Forget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : SimplicialPresheaf.{u} I M}

variable (B) in
/-- **The simplicial sheaves over `B`.** These are the objects `X` of `Over B` such that the
`n`-simplices of `X` form a sheaf on the site of the open subsets of the spaces `ℝ^d`, for each `n`.
The full subcategory of these objects is a simplicial category with the mapping spaces of
`Over B`. -/
def sheavesOver : ObjectProperty (Over B) := fun X => X.left.IsSheaf

section Simplex

variable {X Y : Over B} (hX : X.left.IsSheaf) (hY : Y.left.IsSheaf) {n : ℕ}

/-- A simplex of a mapping space over `B` as a simplex of the mapping space of simplicial
sheaves. -/
def sheafSimplex (Φ : (sHom X Y) _⦋n⦌) :
    (sHom hX.simplicialSheaf hY.simplicialSheaf) _⦋n⦌ :=
  Functor.HomObj.mk
    (fun c a => ObjectProperty.homMk
      { app := fun U => ↾fun σ : X.left.Simplex U.unop c.unop.len =>
          overValue Φ σ (SSet.stdSimplex.objEquiv.symm a.unop)
        naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun σ =>
          MappingSimplex.app_pull (n := n) Φ.1 φ.unop σ (SSet.stdSimplex.objEquiv.symm a.unop) })
    fun θ a => Sheaf.hom_ext <| NatTrans.ext <| funext fun _ =>
      ConcreteCategory.hom_ext _ _ fun σ =>
        MappingSimplex.app_map (n := n) Φ.1 θ.unop σ (SSet.stdSimplex.objEquiv.symm a.unop)

theorem sheafValue_sheafSimplex (Φ : (sHom X Y) _⦋n⦌) {U : TestOpen} {p : ℕ}
    (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    sheafValue (sheafSimplex hX hY Φ) σ τ = overValue Φ σ τ :=
  congrArg (overValue Φ σ) (SSet.stdSimplex.objEquiv.symm_apply_apply τ)

end Simplex

variable (B) in
/-- **The simplicial functor from the simplicial sheaves over `B` to the simplicial category of
simplicial sheaves** which forgets the morphisms to `B`. It does not change the values of the
simplices of the mapping spaces. -/
def sheafForget : EnrichedFunctor SSet.{u} (sheavesOver B).FullSubcategory
    (SimplicialObject (Sheaf testTopology (Type u))) where
  obj X := IsSheaf.simplicialSheaf X.property
  map X Y :=
    { app := fun n => ↾fun Φ => sheafSimplex X.property Y.property (n := n.unop.len) Φ
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {X Y : (sheavesOver B).FullSubcategory} {n p : ℕ}

/-- The simplicial functor which forgets the morphisms to `B` does not change the values of the
simplices of the mapping spaces. -/
theorem sheafValue_sheafForget (Φ : (sHom X Y) _⦋n⦌) {U : TestOpen} (σ : X.obj.left.Simplex U p)
    (τ : Δ[n] _⦋p⦌) :
    sheafValue (((sheafForget B).map X Y).app (op ⦋n⦌) Φ) σ τ =
      overValue (X := X.obj) (Y := Y.obj) Φ σ τ :=
  sheafValue_sheafSimplex X.property Y.property Φ σ τ

/-- The mapping spaces over `B` are mapped injectively to the mapping spaces of simplicial
sheaves. -/
theorem sheafForget_map_injective :
    Function.Injective (((sheafForget B).map X Y).app (op ⦋n⦌)) := fun Φ Ψ h =>
  overValue_ext (X := X.obj) (Y := Y.obj) fun _ _ σ τ =>
    (sheafValue_sheafForget Φ σ τ).symm.trans
      ((congrArg (fun Φ => sheafValue Φ σ τ) h).trans (sheafValue_sheafForget Ψ σ τ))

/-- **The image of a mapping space over `B`.** A simplex `Ψ` of the mapping space of simplicial
sheaves comes from a simplex of the mapping space over `B` if and only if it is compatible with the
morphisms to `B`: the simplices `Ψ(σ, τ)` and `σ` have the same image in `B` for all `σ` and
`τ`. -/
theorem exists_sheafForget_map_eq_iff
    (Ψ : (sHom ((sheafForget B).obj X) ((sheafForget B).obj Y)) _⦋n⦌) :
    (∃ Φ, ((sheafForget B).map X Y).app (op ⦋n⦌) Φ = Ψ) ↔
      ∀ (U : TestOpen) (p : ℕ) (σ : X.obj.left.Simplex U p) (τ : Δ[n] _⦋p⦌),
        Hom.app Y.obj.hom (sheafValue Ψ σ τ) = Hom.app X.obj.hom σ := by
  constructor
  · rintro ⟨Φ, rfl⟩ U p σ τ
    exact (congrArg (Hom.app Y.obj.hom) (sheafValue_sheafForget Φ σ τ)).trans
      (hom_overValue (X := X.obj) (Y := Y.obj) Φ σ τ)
  · intro h
    refine ⟨overSimplex (X := X.obj) (Y := Y.obj)
      { app := fun σ τ => sheafValue Ψ σ τ
        app_map := fun θ σ τ => sheafValue_naturality Ψ θ σ τ
        app_pull := fun φ σ τ => sheafValue_parameter Ψ φ σ τ
        base_app := fun {U} x τ => (Hom.base_app Y.obj.hom _).symm.trans
          ((congrArg B.base (h U 0 x τ)).trans (Hom.base_app X.obj.hom x)) } h,
      sheafValue_ext fun U p σ τ => ?_⟩
    exact sheafValue_sheafForget (X := X) (Y := Y) _ σ τ

end Forget

end SimplicialPresheaf

end GlobalResolutions
