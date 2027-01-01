module

public import GlobalResolutions.MCJointPullback
public import GlobalResolutions.SimplicialPresheaves
public import Mathlib.CategoryTheory.Comma.Over.Basic
import GlobalResolutions.BarSimplexCollapse

/-!
# The simplicial presheaf of smooth simplices

Let `M` be a manifold. A smooth family of `n`-simplices of `M` over an open subset `U` of some `ℝ^d`
is a map `σ : U × Δ^n → M` which is smooth up to the boundary of the simplex: near each point of
`U × Δ^n` it is the restriction of a smooth map with values in `M` which is defined on an open
subset of `ℝ^d × ℝ^n`. These families form a simplicial presheaf over `M`. Its vertices are the
smooth maps from `U` to `M`. In the paper this simplicial presheaf is denoted by `S_sm(M)`
(Section 4.5). It is a simplicial sheaf, see `SimplicialPresheaf.isSheaf_smoothSimplices` in
`GlobalResolutions.SimplicialSheaves`.

The simplex `Δ^n` is realized as the set `ordered n` of the points `x` of `ℝ^n` with
`1 ≥ x_0 ≥ ⋯ ≥ x_{n-1} ≥ 0`. The vertex `i` is the point which begins with `i` ones and continues
with zeros, see `GlobalResolutions.BarOrderedCoordinates`.

In the paper `M` has no boundary. For a manifold with boundary the condition on `σ` is stronger than
smoothness in charts, because the extension of `σ` has values in `M`. For example, the identity of
`[0, 1]` is not a smooth `1`-simplex of `[0, 1]`.

A simplex of full smooth integration contains such a family, its base map. So full smooth
integration is a simplicial presheaf with a morphism to the simplicial presheaf of the smooth
simplices of `M`. We describe this situation by the category `Over (smoothSimplices I M)`. A
relative homotopy `H` between two morphisms of this category preserves the base maps if the simplex
`H(σ, τ)` has the same base map as `σ`, for each simplex `σ` of the source and each simplex `τ` of
`Δ[1]` of the same dimension.

## Main definitions

* `SimplicialPresheaf.smoothSimplices`: the simplicial presheaf of the smooth simplices of `M`.
* `SimplicialPresheaf.RelativeHomotopy.PreservesBase`: the relative homotopies which preserve the
  base maps.

## Main results

* `SimplicialPresheaf.hasManifoldVertices_smoothSimplices`: the vertices of the simplicial presheaf
  of smooth simplices are the smooth maps to `M`.
-/

@[expose] public section

open CategoryTheory Opposite Set
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel Kernel.Bar Kernel.Bar.TestOpen Kernel.Bar.MCFunctions

universe u

namespace Kernel.Bar

/-- The only point of the zero-dimensional simplex. -/
def center : ordered 0 := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

instance : Subsingleton (ordered 0) := ⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩

end Kernel.Bar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

section Vertices

variable {U : TestOpen}

/-- A smooth family of zero-dimensional simplices over `U` is a smooth map from `U` to `M`. -/
theorem Kernel.Bar.MCFunctions.Joint.contMDiff_center {σ : U.domain → ordered 0 → M}
    (h : Joint I σ) : ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) I ∞ fun t => σ t center := by
  intro t
  obtain ⟨W, g, ho, hm, hg, he⟩ := h t center
  have hg' : ContMDiffAt 𝓘(ℝ, (Fin U.dim → ℝ) × Times 0) I ∞ g (t.val, center.val) :=
    hg.contMDiffAt (ho.mem_nhds hm)
  have hi : ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, (Fin U.dim → ℝ) × Times 0) ∞
      fun s : Fin U.dim → ℝ => (s, center.val) := (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) I ∞ (fun s : Fin U.dim → ℝ => g (s, center.val)) t.val :=
    hg'.comp t.val hi.contMDiffAt
  refine (contMDiffAt_subtype_iff (U := U.toChart.opens) (x := t) |>.mpr h).congr_of_eventuallyEq ?_
  have hc : Continuous fun s : U.domain => (s.val, (center : ordered 0).val) :=
    continuous_subtypeVal.prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with s hs
  exact he s center hs

/-- A smooth map from `U` to `M` gives a smooth family of constant simplices over `U`. -/
theorem Kernel.Bar.MCFunctions.Joint.of_vertex (p : ℕ)
    (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯) :
    Joint I fun (t : U.domain) (_ : ordered p) => y t := by
  classical
  intro x s
  let e : (Fin U.dim → ℝ) → M := fun z => if h : z ∈ U.domain then y ⟨z, h⟩ else y x
  have he : ∀ z : U.domain, e z.1 = y z := fun z => dite_eq_left z.2
  refine ⟨U.domain ×ˢ univ, fun z => e z.1, U.isOpen.prod isOpen_univ, ⟨x.2, trivial⟩, ?_,
    fun t _ _ => (he t).symm⟩
  rintro ⟨z, r⟩ ⟨hz, -⟩
  have h : ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) I ∞ e z := by
    refine contMDiffAt_subtype_iff (U := U.toChart.opens) (x := ⟨z, hz⟩) |>.mp ?_
    exact (y.contMDiff ⟨z, hz⟩).congr_of_eventuallyEq (.of_forall fun t => he t)
  have hf : ContMDiff 𝓘(ℝ, (Fin U.dim → ℝ) × Times p) 𝓘(ℝ, Fin U.dim → ℝ) ∞
      (Prod.fst : (Fin U.dim → ℝ) × Times p → _) := contDiff_fst.contMDiff
  exact (ContMDiffAt.comp (z, r) (by exact h) hf.contMDiffAt).contMDiffWithinAt

end Vertices

namespace SimplicialPresheaf

variable (I M)

/-- The smooth families of `n`-simplices of `M` over `U`: the maps `U × Δ^n → M` which are smooth up
to the boundary of the simplex. -/
abbrev SmoothSimplex (U : TestOpen) (n : ℕ) : Type u := {σ : U.domain → ordered n → M // Joint I σ}

variable {I M}

/-- The simplicial presheaf of the smooth simplices of `M`. An operator `[m] → [n]` acts by the
affine map `Δ^m → Δ^n` which it induces, and a smooth map `U' → U` acts by substitution. -/
def smoothSimplices (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M]
    [ChartedSpace H M] : SimplicialPresheaf.{u} I M where
  toFunctor :=
    { obj U :=
        { obj n := SmoothSimplex I M (unop U) (unop n).len
          map θ := ↾fun σ => ⟨_, σ.2.simplex (SSet.stdSimplex.objEquiv.symm θ.unop)⟩
          map_id n := by
            refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
            funext t s
            exact congrArg (σ.1 t) (Subtype.ext (SimplexMap.map_top s.1))
          map_comp θ θ' := by
            refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
            funext t s
            exact congrArg (σ.1 t) (Subtype.ext (SimplexMap.map_comp
              (SSet.stdSimplex.objEquiv.symm θ.unop) (SSet.stdSimplex.objEquiv.symm θ'.unop) s.1)) }
      map φ := { app := fun n => ↾fun σ => ⟨_, σ.2.change φ.unop.smooth⟩ }
      map_id U := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine Subtype.ext (funext fun t => congrArg σ.1 (Subtype.ext ?_))
        exact ambient_id (unop U) t.2
      map_comp φ φ' := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine Subtype.ext (funext fun t => congrArg σ.1 (Subtype.ext ?_))
        exact ambient_comp φ'.unop φ.unop t.2 }
  base σ t := σ.1 t center
  contMDiff_base σ := σ.2.contMDiff_center
  base_map φ σ t := congrArg (fun x => σ.1 x center) (Subtype.ext (ambient_apply φ t.2))

/-- The vertices of the simplicial presheaf of the smooth simplices of `M` are the smooth maps to
`M`. -/
theorem hasManifoldVertices_smoothSimplices : (smoothSimplices I M).HasManifoldVertices := by
  intro U y
  refine ⟨(⟨fun t _ => y t, .of_vertex 0 y⟩ : SmoothSimplex I M U 0), rfl, fun σ hσ => ?_⟩
  change SmoothSimplex I M U 0 at σ
  refine Subtype.ext (funext fun t => funext fun s => ?_)
  rw [Subsingleton.elim s center]
  exact congrFun hσ t

/-- The values of the smooth simplex which belongs to an operator. -/
theorem smoothSimplices_map_apply {U : TestOpen} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : SmoothSimplex I M U n) (t : U.domain) (s : ordered m) :
    (show SmoothSimplex I M U m from
      ((smoothSimplices I M).toFunctor.obj (op U)).map θ.op σ).1 t s =
        σ.1 t ⟨SimplexMap.map (p := n) (q := m) (SSet.stdSimplex.objEquiv.symm θ) s,
          SimplexMap.mapsTo_ordered _ s.2⟩ := rfl

/-- The values of a smooth simplex at a parameter after a change of parameters. -/
theorem pull_smoothSimplices_apply {U U' : TestOpen} {n : ℕ} (φ : U' ⟶ U)
    (σ : SmoothSimplex I M U n) (t : U'.domain) (s : ordered n) :
    (show SmoothSimplex I M U' n from
      pull (S := smoothSimplices I M) φ σ).1 t s = σ.1 (φ.toFun t) s :=
  congrArg (fun x => σ.1 x s) (Subtype.ext (ambient_apply φ t.2))

variable {X Y : Over (smoothSimplices I M)}

/-- The homotopy `H` preserves the base maps: the simplex `H(σ, τ)` has the same base map to `M` as
`σ`, for each simplex `σ` of `X` and each simplex `τ` of `Δ[1]` of the same dimension. This is the
condition in the proof of Corollary 8.4 of the paper that the homotopies preserve the entire base
simplex. -/
def RelativeHomotopy.PreservesBase {f g : X ⟶ Y} (h : RelativeHomotopy f.left g.left) : Prop :=
  ∀ {U : TestOpen} {n : ℕ} (σ : X.left.Simplex U n) (τ : Δ[1] _⦋n⦌),
    Hom.app Y.hom ((h.homotopy U).h.app _ (σ, τ)) = Hom.app X.hom σ

end SimplicialPresheaf

end GlobalResolutions
