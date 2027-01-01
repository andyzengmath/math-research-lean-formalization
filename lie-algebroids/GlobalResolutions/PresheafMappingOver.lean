module

public import GlobalResolutions.PresheafMapping
public import GlobalResolutions.SmoothSimplices

/-!
# Mapping spaces over the smooth simplices of a manifold

Let `B` be a simplicial presheaf over the manifold `M`, for example the simplicial presheaf
`smoothSimplices I M` of the smooth simplices of `M`. Let `X` and `Y` be simplicial presheaves with
morphisms `b_X : X → B` and `b_Y : Y → B`. The simplices `Φ` of the mapping space from `X` to `Y`
with `b_Y (Φ(σ, τ)) = b_X σ` for all `σ` and `τ` form a simplicial subset. They are closed under the
composition and contain the identities. So the simplicial presheaves over `B`, the objects of
`Over B`, form a simplicial category. For the smooth simplices of `M` the condition says that the
simplex `Φ(σ, τ)` has the same base map `U × Δ^p → M` as `σ`.

A simplex `Φ` of a mapping space is *relative to the constant simplices* if
`Φ(θ^* x, τ) = θ^* Φ(x, τ₀)` for each vertex `x` over `U`, the operator `θ : [p] → [0]`, each
`p`-simplex `τ` of `Δ[n]` and each vertex `τ₀` of `Δ[n]`. So on the constant simplices `θ^* x` the
simplex `Φ` does not depend on `τ`. If the vertices of both simplicial presheaves are the smooth
maps to `M`, then the constant simplices form the subsheaf `c(yM)` of the paper, and the condition
says that `Φ` fixes this subsheaf, as in Theorem 5.3. The relative simplices form a simplicial
subset of the mapping space. They are closed under the composition, and the identities and all
vertices are relative.

An edge of the mapping space from `f` to `g` consists of homotopies from `f` to `g` on the
simplicial sets over the open sets `U`, and they are natural in `U`. The edges whose simplex is
relative are the relative homotopies of `SimplicialPresheaf.RelativeHomotopy`. An edge of a mapping
space over `B` gives a homotopy which is compatible with the morphisms to `B`. Over the smooth
simplices of `M` the relative edges are the relative homotopies which preserve the base maps. The
smooth simplices of `M` are maps to `M`, so in this case `M` lies in the universe of the simplices.

## Main definitions

* `SimplicialPresheaf.overMapping`: the mapping space of two objects over `B`, as a simplicial
  subset of the mapping space of the simplicial presheaves.
* The instance of `SimplicialCategory (Over B)` for a simplicial presheaf `B` over `M`.
* `SimplicialPresheaf.overForget`: the functor which forgets the morphisms to `B`, as a simplicial
  functor.
* `SimplicialPresheaf.overValue`: the value `Φ(σ, τ)` for a simplex `Φ` of a mapping space over `B`.
* `SimplicialPresheaf.IsRelative`, `SimplicialPresheaf.IsRelativeOver`: the simplices which are
  relative to the constant simplices, for simplicial presheaves and for objects over `B`.
* `SimplicialPresheaf.relativeMapping`, `SimplicialPresheaf.relativeOverMapping`: the simplicial
  subsets of the relative simplices.

## Main results

* `SimplicialPresheaf.overValue_map`, `SimplicialPresheaf.overValue_unitAt`,
  `SimplicialPresheaf.overValue_compose`, `SimplicialPresheaf.overValue_homEquiv'`: the formulas for
  the simplicial operators, the identities, the composition and the vertices.
* `SimplicialPresheaf.isRelativeOver_iff_of_hasManifoldVertices`: if the vertices of the target are
  the smooth maps to `M`, then `Φ` is relative if and only if it sends the constant simplices to
  constant simplices.
* `SimplicialPresheaf.IsRelativeOver.overValue_constant`: in this case the relative simplices send a
  constant simplex to the constant simplex at the same smooth map `U → M`.
* `SimplicialPresheaf.edgeEquiv`, `SimplicialPresheaf.overEdgeEquiv`: the correspondence between
  the relative edges and the relative homotopies.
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
  {I : ModelWithCorners ℝ E H}

namespace SimplicialPresheaf

/-! ### The simplicial category of the objects over `B` -/

section Over

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {B : SimplicialPresheaf.{u} I M}
  {X Y Z : Over B} {U : TestOpen} {m n p : ℕ}

/-- The mapping space from `X` to `Y` over `B`. It is the simplicial subset of the simplices `Φ` of
the mapping space of the simplicial presheaves with `b_Y (Φ(σ, τ)) = b_X σ` for all `σ` and `τ`,
where `b_X` and `b_Y` are the morphisms to `B`. -/
def overMapping (X Y : Over B) : (sHom X.left Y.left).Subcomplex where
  obj n := {Φ | ∀ (U : TestOpen) (p : ℕ) (σ : X.left.Simplex U p) (τ : Δ[n.unop.len] _⦋p⦌),
    Hom.app Y.hom (value (n := n.unop.len) Φ σ τ) = Hom.app X.hom σ}
  map _ _ h U p σ _ := h U p σ _

/-- The vertices of the mapping space from `X` to `Y` over `B` are the morphisms over `B`. -/
def overVertexEquiv : (X ⟶ Y) ≃ (overMapping X Y : SSet.{u}) _⦋0⦌ where
  toFun f := ⟨homEquiv' X.left Y.left f.left, fun _ _ σ _ =>
    congrArg (fun h : X.left ⟶ B => Hom.app h σ) (Over.w f)⟩
  invFun Φ := Over.homMk ((homEquiv' X.left Y.left).symm Φ.1) <| Hom.ext <| NatTrans.ext <| by
    funext U
    exact SSet.hom_ext fun p => ConcreteCategory.hom_ext _ _ fun σ => Φ.2 U.unop p.unop.len σ _
  left_inv _ := rfl
  right_inv Φ := Subtype.ext ((homEquiv' X.left Y.left).apply_symm_apply Φ.1)

/-- The simplicial category of the simplicial presheaves over `B`, in particular over the smooth
simplices of `M`. The mapping spaces are the simplicial sets `overMapping X Y`. The composition and
the identities are those of the simplicial category of simplicial presheaves over `M`. -/
instance : SimplicialCategory (Over B) where
  Hom X Y := (overMapping X Y : SSet.{u})
  id X :=
    { app := fun n => ↾fun _ => ⟨unitAt X.left n, fun _ _ _ _ => rfl⟩
      naturality := fun _ _ _ => rfl }
  comp _ _ _ :=
    { app := fun _ => ↾fun z => ⟨compose z.1.1 z.2.1, fun U p σ τ =>
        (z.2.2 U p _ τ).trans (z.1.2 U p σ τ)⟩
      naturality := fun _ _ _ => rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl
  homEquiv {X Y} := overVertexEquiv.trans (overMapping X Y : SSet.{u}).unitHomEquiv.symm
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- The mapping spaces of the simplicial category of the objects over `B` are the simplicial sets
`overMapping X Y`. -/
theorem sHom_eq_overMapping : sHom X Y = (overMapping X Y : SSet.{u}) := rfl

/-- The simplicial functor which forgets the morphisms to `B`. On the mapping spaces it is the
inclusion of the simplicial subset. -/
def overForget (B : SimplicialPresheaf.{u} I M) :
    EnrichedFunctor SSet.{u} (Over B) (SimplicialPresheaf.{u} I M) where
  obj X := X.left
  map X Y := (overMapping X Y).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The underlying functor of the simplicial functor which forgets the morphisms to `B` is the
forgetful functor `Over.forget B`. -/
theorem underlying_overForget : underlying (overForget B) = Over.forget B :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The value `Φ(σ, τ)` of an `n`-simplex `Φ` of the mapping space from `X` to `Y` over `B`. It is a
simplex of `Y` over `U`, for a simplex `σ` of `X` over `U` and a simplex `τ` of `Δ[n]` of the same
dimension. -/
def overValue (Φ : (sHom X Y) _⦋n⦌) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    Y.left.Simplex U p :=
  value (((overForget B).map X Y).app _ Φ) σ τ

/-- Two simplices of the mapping space over `B` are equal if they have the same values. -/
theorem overValue_ext {Φ Ψ : (sHom X Y) _⦋n⦌}
    (h : ∀ (U : TestOpen) (p : ℕ) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌),
      overValue Φ σ τ = overValue Ψ σ τ) : Φ = Ψ :=
  Subtype.ext (value_ext h)

/-- The simplices of the mapping space over `B` are compatible with the morphisms to `B`:
`b_Y (Φ(σ, τ)) = b_X σ`. -/
theorem hom_overValue (Φ : (sHom X Y) _⦋n⦌) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    Hom.app Y.hom (overValue Φ σ τ) = Hom.app X.hom σ := Φ.2 U p σ τ

/-- A simplex `Φ` of the mapping space of the simplicial presheaves with `b_Y (Φ(σ, τ)) = b_X σ`, as
a simplex of the mapping space over `B`. -/
def overSimplex (Φ : MappingSimplex X.left Y.left n)
    (h : ∀ (U : TestOpen) (p : ℕ) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌),
      Hom.app Y.hom (Φ.app σ τ) = Hom.app X.hom σ) : (sHom X Y) _⦋n⦌ := ⟨Φ, h⟩

theorem overValue_overSimplex (Φ : MappingSimplex X.left Y.left n)
    (h : ∀ (U : TestOpen) (p : ℕ) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌),
      Hom.app Y.hom (Φ.app σ τ) = Hom.app X.hom σ) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    overValue (overSimplex Φ h) σ τ = Φ.app σ τ := rfl

/-- An operator `α : [m] → [n]` acts on the mapping space over `B` by
`(α^* Φ)(σ, τ) = Φ(σ, α ∘ τ)`. -/
theorem overValue_map (α : ⦋m⦌ ⟶ ⦋n⦌) (Φ : (sHom X Y) _⦋n⦌) (σ : X.left.Simplex U p)
    (τ : Δ[m] _⦋p⦌) :
    overValue ((sHom X Y).map α.op Φ) σ τ = overValue Φ σ ((SSet.stdSimplex.map α).app _ τ) := rfl

/-- The identity simplices of the mapping space from `X` to `X` over `B` are `(σ, τ) ↦ σ`. -/
theorem overValue_unitAt (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    overValue (unitAt X (op ⦋n⦌)) σ τ = σ := rfl

/-- The composition of two simplices over `B` is `(Ψ ∘ Φ)(σ, τ) = Ψ(Φ(σ, τ), τ)`. -/
theorem overValue_compose (Φ : (sHom X Y) _⦋n⦌) (Ψ : (sHom Y Z) _⦋n⦌) (σ : X.left.Simplex U p)
    (τ : Δ[n] _⦋p⦌) : overValue (compose Φ Ψ) σ τ = overValue Ψ (overValue Φ σ τ) τ := rfl

/-- The vertex of the mapping space which belongs to the morphism `f` over `B` is
`(σ, τ) ↦ f(σ)`. -/
theorem overValue_homEquiv' (f : X ⟶ Y) (σ : X.left.Simplex U p) (τ : Δ[0] _⦋p⦌) :
    overValue (homEquiv' X Y f) σ τ = Hom.app f.left σ := rfl

/-- The degenerate simplices at the morphism `f` over `B` are `(σ, τ) ↦ f(σ)`. -/
theorem overValue_degenerateAt (f : X ⟶ Y) (σ : X.left.Simplex U p) (τ : Δ[n] _⦋p⦌) :
    overValue (degenerateAt f (op ⦋n⦌)) σ τ = Hom.app f.left σ := rfl

end Over

/-! ### Simplices which are relative to the constant simplices -/

section Relative

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Each vertex of the constant simplex `θ^* x` at `x` is `x`. -/
theorem map_map_vertex (K : SSet.{u}) {p : ℕ} (i : ⦋0⦌ ⟶ ⦋p⦌) (θ : ⦋p⦌ ⟶ ⦋0⦌) (x : K _⦋0⦌) :
    K.map i.op (K.map θ.op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.isTerminalZero.hom_ext (i ≫ θ) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id]
  rfl

section Presheaves

variable {S T R : SimplicialPresheaf.{u} I M} {m n : ℕ}

/-- An `n`-simplex `Φ` of the mapping space from `S` to `T` is relative to the constant simplices if
`Φ(θ^* x, τ) = θ^* Φ(x, τ₀)` for each vertex `x` of `S` over `U`, the operator `θ : [p] → [0]`, each
`p`-simplex `τ` of `Δ[n]` and each vertex `τ₀` of `Δ[n]`. So the vertex `Φ(x, τ₀)` is the same for
all `τ₀`, and `Φ` sends the constant simplex at `x` to the constant simplex at this vertex, for all
`τ`. -/
def IsRelative (Φ : (sHom S T) _⦋n⦌) : Prop :=
  ∀ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : S.Simplex U 0) (θ : ⦋p⦌ ⟶ ⦋0⦌) (τ : Δ[n] _⦋p⦌) (τ₀ : Δ[n] _⦋0⦌),
    value Φ ((S.toFunctor.obj (op U)).map θ.op x) τ =
      (T.toFunctor.obj (op U)).map θ.op (value Φ x τ₀)

/-- A simplex `Φ` of the mapping space is relative to the constant simplices if and only if its
values `Φ(θ^* x, τ)` on the constant simplices do not depend on `τ`. -/
theorem isRelative_iff {Φ : (sHom S T) _⦋n⦌} : IsRelative Φ ↔
    ∀ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : S.Simplex U 0) (θ : ⦋p⦌ ⟶ ⦋0⦌) (τ τ' : Δ[n] _⦋p⦌),
      value Φ ((S.toFunctor.obj (op U)).map θ.op x) τ =
        value Φ ((S.toFunctor.obj (op U)).map θ.op x) τ' := by
  refine ⟨fun h U p x θ τ τ' => ?_, fun h U p x θ τ τ₀ => ?_⟩
  · have τ₀ : Δ[n] _⦋0⦌ := SSet.stdSimplex.const n 0 _
    rw [h x θ τ τ₀, h x θ τ' τ₀]
  · exact (h x θ τ (Δ[n].map θ.op τ₀)).trans (MappingSimplex.app_map (n := n) Φ θ x τ₀)

variable (S T) in
/-- The simplicial subset of the mapping space from `S` to `T` which consists of the simplices
relative to the constant simplices. -/
def relativeMapping : (sHom S T).Subcomplex where
  obj n := {Φ | IsRelative (n := n.unop.len) Φ}
  map _ _ h _ _ x θ _ _ := h x θ _ _

theorem mem_relativeMapping {Φ : (sHom S T) _⦋n⦌} :
    Φ ∈ (relativeMapping S T).obj (op ⦋n⦌) ↔ IsRelative Φ := Iff.rfl

/-- The degenerate simplices at a morphism are relative to the constant simplices. In particular the
vertices of the mapping space and the identities are relative. -/
theorem isRelative_degenerateAt (f : S ⟶ T) : IsRelative (degenerateAt f (op ⦋n⦌)) :=
  fun _ _ x θ _ _ => ((Hom.toNatTrans f).app _).naturality_apply θ.op x

theorem isRelative_homEquiv' (f : S ⟶ T) : IsRelative (homEquiv' S T f) :=
  fun _ _ x θ _ _ => ((Hom.toNatTrans f).app _).naturality_apply θ.op x

theorem isRelative_unitAt : IsRelative (unitAt S (op ⦋n⦌)) := fun _ _ _ _ _ _ => rfl

theorem IsRelative.map {Φ : (sHom S T) _⦋n⦌} (h : IsRelative Φ) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    IsRelative ((sHom S T).map α.op Φ) := fun _ _ x θ _ _ => h x θ _ _

/-- The composition of two simplices which are relative to the constant simplices is relative. -/
theorem IsRelative.compose {Φ : (sHom S T) _⦋n⦌} {Ψ : (sHom T R) _⦋n⦌} (h : IsRelative Φ)
    (h' : IsRelative Ψ) : IsRelative (compose Φ Ψ) := fun _ _ x θ τ τ₀ =>
  (congrArg (fun y => value Ψ y τ) (h x θ τ τ₀)).trans (h' (value Φ x τ₀) θ τ τ₀)

/-- Let the vertices of `T` be the smooth maps to `M`. A simplex `Φ` of the mapping space from `S`
to `T` is relative to the constant simplices if and only if it sends the constant simplices of `S`
to constant simplices of `T`. The vertex of the constant simplex `Φ(θ^* x, τ)` is then determined by
the map `U → M` of `x`, because `Φ` does not change this map. -/
theorem isRelative_iff_of_hasManifoldVertices (hT : T.HasManifoldVertices) {Φ : (sHom S T) _⦋n⦌} :
    IsRelative Φ ↔ ∀ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : S.Simplex U 0) (θ : ⦋p⦌ ⟶ ⦋0⦌) (τ : Δ[n] _⦋p⦌),
      ∃ y : T.Simplex U 0, value Φ ((S.toFunctor.obj (op U)).map θ.op x) τ =
        (T.toFunctor.obj (op U)).map θ.op y := by
  refine ⟨fun h U p x θ τ => ⟨_, h x θ τ (SSet.stdSimplex.const n 0 _)⟩, fun h U p x θ τ τ₀ => ?_⟩
  obtain ⟨y, hy⟩ := h x θ τ
  have hb (z : Δ[n] _⦋0⦌) : T.base (value Φ x z) = S.base x :=
    MappingSimplex.base_app (n := n) Φ x z
  let i : ⦋0⦌ ⟶ ⦋p⦌ := SimplexCategory.const _ _ 0
  have hy' : value Φ x (Δ[n].map i.op τ) = y := by
    refine (congrArg (fun z => value Φ z (Δ[n].map i.op τ)) (map_map_vertex _ i θ x)).symm.trans ?_
    refine (MappingSimplex.app_map (n := n) Φ i _ τ).trans ?_
    exact (congrArg ((T.toFunctor.obj (op U)).map i.op) hy).trans (map_map_vertex _ i θ y)
  rw [hy, ← hy', (hT U ⟨S.base x, S.contMDiff_base x⟩).unique (hb _) (hb τ₀)]

/-- Let the vertices of `T` be the smooth maps to `M`, and let the vertices `x` of `S` and `y` of
`T` over `U` have the same map `U → M`. A simplex `Φ` of the mapping space which is relative to the
constant simplices sends the constant simplices at `x` to the constant simplices at `y`. So if the
vertices of `S` are the smooth maps to `M` too, then `Φ` fixes the sheaf of the smooth maps to `M`,
considered as constant simplices of `S` and of `T`. -/
theorem IsRelative.value_constant {Φ : (sHom S T) _⦋n⦌} (h : IsRelative Φ)
    (hT : T.HasManifoldVertices) {U : TestOpen} {p : ℕ} {x : S.Simplex U 0} {y : T.Simplex U 0}
    (hxy : T.base y = S.base x) (θ : ⦋p⦌ ⟶ ⦋0⦌) (τ : Δ[n] _⦋p⦌) :
    value Φ ((S.toFunctor.obj (op U)).map θ.op x) τ = (T.toFunctor.obj (op U)).map θ.op y := by
  have hb : T.base (value Φ x (SSet.stdSimplex.const n 0 _)) = S.base x :=
    MappingSimplex.base_app (n := n) Φ x _
  rw [h x θ τ (SSet.stdSimplex.const n 0 _),
    (hT U ⟨S.base x, S.contMDiff_base x⟩).unique hb hxy]

end Presheaves

section Over

variable {B : SimplicialPresheaf.{u} I M} {X Y Z : Over B} {m n : ℕ}

/-- An `n`-simplex `Φ` of the mapping space from `X` to `Y` over `B` is relative to the constant
simplices if `Φ(θ^* x, τ) = θ^* Φ(x, τ₀)` for each vertex `x` of `X` over `U`, the operator
`θ : [p] → [0]`, each `p`-simplex `τ` of `Δ[n]` and each vertex `τ₀` of `Δ[n]`. -/
def IsRelativeOver (Φ : (sHom X Y) _⦋n⦌) : Prop :=
  ∀ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : X.left.Simplex U 0) (θ : ⦋p⦌ ⟶ ⦋0⦌) (τ : Δ[n] _⦋p⦌)
    (τ₀ : Δ[n] _⦋0⦌), overValue Φ ((X.left.toFunctor.obj (op U)).map θ.op x) τ =
      (Y.left.toFunctor.obj (op U)).map θ.op (overValue Φ x τ₀)

/-- A simplex of the mapping space over `B` is relative to the constant simplices if and only if it
is so as a simplex of the mapping space of the simplicial presheaves. -/
theorem isRelativeOver_iff {Φ : (sHom X Y) _⦋n⦌} :
    IsRelativeOver Φ ↔ IsRelative (((overForget B).map X Y).app _ Φ) := Iff.rfl

variable (X Y) in
/-- The simplicial subset of the mapping space from `X` to `Y` over `B` which consists of the
simplices relative to the constant simplices. -/
def relativeOverMapping : (sHom X Y).Subcomplex where
  obj n := {Φ | IsRelativeOver (n := n.unop.len) Φ}
  map _ _ h _ _ x θ _ _ := h x θ _ _

theorem mem_relativeOverMapping {Φ : (sHom X Y) _⦋n⦌} :
    Φ ∈ (relativeOverMapping X Y).obj (op ⦋n⦌) ↔ IsRelativeOver Φ := Iff.rfl

/-- The degenerate simplices at a morphism over `B` are relative to the constant simplices. In
particular the vertices of the mapping space and the identities are relative. -/
theorem isRelativeOver_degenerateAt (f : X ⟶ Y) : IsRelativeOver (degenerateAt f (op ⦋n⦌)) :=
  isRelative_degenerateAt (n := n) f.left

theorem isRelativeOver_homEquiv' (f : X ⟶ Y) : IsRelativeOver (homEquiv' X Y f) :=
  isRelative_homEquiv' f.left

theorem isRelativeOver_unitAt : IsRelativeOver (unitAt X (op ⦋n⦌)) := fun _ _ _ _ _ _ => rfl

theorem IsRelativeOver.map {Φ : (sHom X Y) _⦋n⦌} (h : IsRelativeOver Φ) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    IsRelativeOver ((sHom X Y).map α.op Φ) := fun _ _ x θ _ _ => h x θ _ _

/-- The composition of two simplices over `B` which are relative to the constant simplices is
relative. -/
theorem IsRelativeOver.compose {Φ : (sHom X Y) _⦋n⦌} {Ψ : (sHom Y Z) _⦋n⦌} (h : IsRelativeOver Φ)
    (h' : IsRelativeOver Ψ) : IsRelativeOver (compose Φ Ψ) :=
  IsRelative.compose (isRelativeOver_iff.mp h) (isRelativeOver_iff.mp h')

/-- Let the vertices of `Y` be the smooth maps to `M`. A simplex `Φ` of the mapping space from `X`
to `Y` over `B` is relative to the constant simplices if and only if it sends the constant simplices
of `X` to constant simplices of `Y`. -/
theorem isRelativeOver_iff_of_hasManifoldVertices (hY : Y.left.HasManifoldVertices)
    {Φ : (sHom X Y) _⦋n⦌} : IsRelativeOver Φ ↔
      ∀ ⦃U : TestOpen⦄ ⦃p : ℕ⦄ (x : X.left.Simplex U 0) (θ : ⦋p⦌ ⟶ ⦋0⦌) (τ : Δ[n] _⦋p⦌),
        ∃ y : Y.left.Simplex U 0, overValue Φ ((X.left.toFunctor.obj (op U)).map θ.op x) τ =
          (Y.left.toFunctor.obj (op U)).map θ.op y :=
  isRelativeOver_iff.trans (isRelative_iff_of_hasManifoldVertices hY)

/-- Let the vertices of `Y` be the smooth maps to `M`, and let the vertices `x` of `X` and `y` of
`Y` over `U` have the same map `U → M`. A simplex `Φ` of the mapping space over `B` which is
relative to the constant simplices sends the constant simplices at `x` to the constant simplices at
`y`. If the vertices of `X` are the smooth maps to `M` too, this means in the notation of Theorem
5.3 of the paper that `Φ` fixes the subsheaf `c(yM)`. -/
theorem IsRelativeOver.overValue_constant {Φ : (sHom X Y) _⦋n⦌} (h : IsRelativeOver Φ)
    (hY : Y.left.HasManifoldVertices) {U : TestOpen} {p : ℕ} {x : X.left.Simplex U 0}
    {y : Y.left.Simplex U 0} (hxy : Y.left.base y = X.left.base x) (θ : ⦋p⦌ ⟶ ⦋0⦌)
    (τ : Δ[n] _⦋p⦌) : overValue Φ ((X.left.toFunctor.obj (op U)).map θ.op x) τ =
      (Y.left.toFunctor.obj (op U)).map θ.op y :=
  (isRelativeOver_iff.mp h).value_constant hY hxy θ τ

end Over

end Relative

/-! ### Edges and homotopies -/

section Edges

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S T : SimplicialPresheaf.{u} I M}
  {f g : S ⟶ T} {U : TestOpen} {n p : ℕ}

/-- The value of an edge from `f` to `g` at the vertex `0` of `Δ[1]` is `f`. -/
theorem value_edge_zero (e : SSet.Edge (homEquiv' S T f) (homEquiv' S T g)) (σ : S.Simplex U p) :
    value e.edge σ (SSet.stdSimplex.const 1 0 _) = Hom.app f σ := by
  refine Eq.trans (congrArg (value e.edge σ) ?_)
    (congrArg (fun Φ : (sHom S T) _⦋0⦌ => value Φ σ (SSet.stdSimplex.const 0 0 _)) e.src_eq)
  exact congr($(SSet.stdSimplex.δ_one_eq_const).app _ (SSet.stdSimplex.const 0 0 _)).symm

/-- The value of an edge from `f` to `g` at the vertex `1` of `Δ[1]` is `g`. -/
theorem value_edge_one (e : SSet.Edge (homEquiv' S T f) (homEquiv' S T g)) (σ : S.Simplex U p) :
    value e.edge σ (SSet.stdSimplex.const 1 1 _) = Hom.app g σ := by
  refine Eq.trans (congrArg (value e.edge σ) ?_)
    (congrArg (fun Φ : (sHom S T) _⦋0⦌ => value Φ σ (SSet.stdSimplex.const 0 0 _)) e.tgt_eq)
  exact congr($(SSet.stdSimplex.δ_zero_eq_const).app _ (SSet.stdSimplex.const 0 0 _)).symm

/-- An edge of the mapping space from `f` to `g` whose simplex is relative to the constant simplices
gives a relative homotopy from `f` to `g`. The homotopy has the same values `(σ, τ) ↦ Φ(σ, τ)` as
the simplex of the edge. -/
def edgeHomotopy (e : SSet.Edge (homEquiv' S T f) (homEquiv' S T g)) (he : IsRelative e.edge) :
    RelativeHomotopy f g where
  homotopy U :=
    { h := MappingSimplex.toHom (n := 1) e.edge U
      h₀ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ => value_edge_zero e σ
      h₁ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ => value_edge_one e σ
      rel := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim }
  natural φ _ σ τ := MappingSimplex.app_pull (n := 1) e.edge φ σ τ
  relative x τ θ := (he x θ τ (SSet.stdSimplex.const 1 0 _)).trans
    (congrArg _ (value_edge_zero e x))

theorem edgeHomotopy_apply (e : SSet.Edge (homEquiv' S T f) (homEquiv' S T g))
    (he : IsRelative e.edge) (σ : S.Simplex U p) (τ : Δ[1] _⦋p⦌) :
    ((edgeHomotopy e he).homotopy U).h.app _ (σ, τ) = value e.edge σ τ := rfl

/-- A relative homotopy from `f` to `g` gives an edge of the mapping space from `f` to `g`, with the
same values. -/
def homotopyEdge (h : RelativeHomotopy f g) : SSet.Edge (homEquiv' S T f) (homEquiv' S T g) :=
  .mk (MappingSimplex.ofHom (fun U => (h.homotopy U).h) (fun φ σ τ => h.natural φ σ τ) fun x τ => by
      have e := h.relative x τ (𝟙 ⦋0⦌)
      rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at e
      exact (congrArg T.base e).trans (Hom.base_app f x))
    (value_ext fun U p σ τ => by
      refine Eq.trans ?_ (congrArg (fun k : S.toFunctor.obj (op U) ⟶ T.toFunctor.obj (op U) =>
        k.app _ σ) (h.homotopy U).h₀)
      exact congrArg (fun z : Δ[1] _⦋p⦌ => (h.homotopy U).h.app _ (σ, z))
        congr($(SSet.stdSimplex.δ_one_eq_const).app _ τ))
    (value_ext fun U p σ τ => by
      refine Eq.trans ?_ (congrArg (fun k : S.toFunctor.obj (op U) ⟶ T.toFunctor.obj (op U) =>
        k.app _ σ) (h.homotopy U).h₁)
      exact congrArg (fun z : Δ[1] _⦋p⦌ => (h.homotopy U).h.app _ (σ, z))
        congr($(SSet.stdSimplex.δ_zero_eq_const).app _ τ))

theorem value_homotopyEdge (h : RelativeHomotopy f g) (σ : S.Simplex U p) (τ : Δ[1] _⦋p⦌) :
    value (homotopyEdge h).edge σ τ = (h.homotopy U).h.app _ (σ, τ) := rfl

/-- The edge of a relative homotopy is relative to the constant simplices. -/
theorem isRelative_homotopyEdge (h : RelativeHomotopy f g) : IsRelative (homotopyEdge h).edge :=
  isRelative_iff.mpr fun _ _ x θ τ τ' => (h.relative x τ θ).trans (h.relative x τ' θ).symm

variable (f g) in
/-- The edges of the mapping space from `f` to `g` whose simplices are relative to the constant
simplices correspond to the relative homotopies from `f` to `g`. -/
def edgeEquiv : {e : SSet.Edge (homEquiv' S T f) (homEquiv' S T g) // IsRelative e.edge} ≃
    RelativeHomotopy f g where
  toFun e := edgeHomotopy e.1 e.2
  invFun h := ⟨homotopyEdge h, isRelative_homotopyEdge h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Edges

section OverEdges

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {B : SimplicialPresheaf.{u} I M}
  {X Y : Over B} {f g : X ⟶ Y} {U : TestOpen} {p : ℕ}

/-- Let `f` and `g` be morphisms over `B`. An edge of the mapping space from `f` to `g` whose
simplex is relative to the constant simplices gives a relative homotopy from `f` to `g`, with the
same values `(σ, τ) ↦ Φ(σ, τ)` as the simplex of the edge. -/
def overEdgeHomotopy (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g))
    (he : IsRelativeOver e.edge) : RelativeHomotopy f.left g.left :=
  edgeHomotopy (e.map ((overForget _).map X Y)) (isRelativeOver_iff.mp he)

theorem overEdgeHomotopy_apply (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g))
    (he : IsRelativeOver e.edge) (σ : X.left.Simplex U p) (τ : Δ[1] _⦋p⦌) :
    ((overEdgeHomotopy e he).homotopy U).h.app _ (σ, τ) = overValue e.edge σ τ := rfl

/-- The homotopy `H` of an edge over `B` is compatible with the morphisms to `B`:
`b_Y (H(σ, τ)) = b_X σ`. -/
theorem hom_overEdgeHomotopy (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g))
    (he : IsRelativeOver e.edge) (σ : X.left.Simplex U p) (τ : Δ[1] _⦋p⦌) :
    Hom.app Y.hom (((overEdgeHomotopy e he).homotopy U).h.app _ (σ, τ)) = Hom.app X.hom σ :=
  hom_overValue e.edge σ τ

end OverEdges

section SmoothSimplices

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {X Y : Over (smoothSimplices I M)}
  {f g : X ⟶ Y} {U : TestOpen} {p : ℕ}

/-- The homotopy of an edge over the smooth simplices of `M` preserves the base maps. -/
theorem preservesBase_overEdgeHomotopy (e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g))
    (he : IsRelativeOver e.edge) : (overEdgeHomotopy e he).PreservesBase :=
  hom_overEdgeHomotopy e he

/-- A relative homotopy from `f` to `g` which preserves the base maps gives an edge from `f` to `g`
of the mapping space over the smooth simplices of `M`, with the same values. -/
def overHomotopyEdge (h : RelativeHomotopy f.left g.left) (hb : h.PreservesBase) :
    SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g) :=
  .mk (overSimplex (homotopyEdge h).edge fun _ _ σ τ => hb σ τ)
    (Subtype.ext (homotopyEdge h).src_eq) (Subtype.ext (homotopyEdge h).tgt_eq)

theorem overValue_overHomotopyEdge (h : RelativeHomotopy f.left g.left) (hb : h.PreservesBase)
    (σ : X.left.Simplex U p) (τ : Δ[1] _⦋p⦌) :
    overValue (overHomotopyEdge h hb).edge σ τ = (h.homotopy U).h.app _ (σ, τ) := rfl

/-- The edge of a relative homotopy which preserves the base maps is relative to the constant
simplices. -/
theorem isRelativeOver_overHomotopyEdge (h : RelativeHomotopy f.left g.left)
    (hb : h.PreservesBase) : IsRelativeOver (overHomotopyEdge h hb).edge :=
  isRelativeOver_iff.mpr (isRelative_homotopyEdge h)

variable (f g) in
/-- Let `f` and `g` be morphisms from `X` to `Y` over the smooth simplices of `M`. The edges of the
mapping space from `f` to `g` whose simplices are relative to the constant simplices correspond to
the relative homotopies from `f` to `g` which preserve the base maps. -/
def overEdgeEquiv :
    {e : SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g) // IsRelativeOver e.edge} ≃
      {h : RelativeHomotopy f.left g.left // h.PreservesBase} where
  toFun e := ⟨overEdgeHomotopy e.1 e.2, preservesBase_overEdgeHomotopy e.1 e.2⟩
  invFun h := ⟨overHomotopyEdge h.1 h.2, isRelativeOver_overHomotopyEdge h.1 h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SmoothSimplices

end SimplicialPresheaf

end GlobalResolutions
