module

public import GlobalResolutions.BundleCochainAlgebra

/-!
# The prism operator on cochains with values in graded bundles

Let `f`, `g : S → T` be morphisms of smooth simplicial sets over `M`, and let `H : S × Δ[1] → T` be
a homotopy with `H(-, 0) = f` and `H(-, 1) = g`. For an `n`-simplex `σ` of `S` and `0 ≤ i ≤ n` let
`h_i(σ) = H(s_i σ, τ_i)`, where `τ_i` is the simplex of `Δ[1]` whose vertices are `0` up to the
vertex `i` and `1` afterwards. The first and the last vertex of `h_i(σ)` have the same points in `M`
as those of `σ`. Therefore the prism operator `(P_H α)(σ) = ∑_{i=0}^{n} (-1)^i α(h_i(σ))` maps the
cochains on `T` with values in the linear maps from `V` to `W` to such cochains on `S`. It lowers
the total degree by one, and it has the properties of Lemma 8.1:

* `δ P_H + P_H δ = 0`,
* `P_H(α ⋆ β) = P_H α ⋆ g^* β + (-1)^m f^* α ⋆ P_H β` for `α` of total degree `m`,
* `P_H` preserves the smooth cochains and the normalized cochains.

They are deduced from the corresponding properties of cochains with values in a graded ring by
means of the matrices of the cochains.

## Main definitions

* `SmoothSimplicialSet.PointedHomotopy`: smooth homotopies relative to the vertices.
* `SmoothSimplicialSet.PointedHomotopy.simplex`: the simplices `h_i(σ)`.
* `BundleCochain.prism`: the prism operator.

## Main results

* `Raw.pointed_iff_constant`: the condition `Raw.Pointed`, which concerns only the edges
  `H(s_0 x, τ_0)` at the vertices `x`, holds if and only if the homotopy is constant on all constant
  simplices at the vertices.
* `SmoothSimplicialSet.PointedHomotopy.app_vertex`: the two maps agree on the vertices.
* `SmoothSimplicialSet.vertex_homotopy`: the vertices of `H(σ, τ)` have the same points as those of
  `σ`.
* `BundleCochain.differential_prism`, `BundleCochain.prism_conv`: the two identities.
* `BundleCochain.prism_mem_morphisms`: the prism operator on smooth normalized cochains.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Raw (OpenChart)

universe u v w

private theorem map_to_zero {X : SSet.{u}} {n : ℕ} (θ θ' : ⦋n⦌ ⟶ ⦋0⦌) (x : X _⦋0⦌) :
    X.map θ.op x = X.map θ'.op x := by
  rw [SimplexCategory.eq_const_to_zero θ, SimplexCategory.eq_const_to_zero θ']

/-- A homotopy `H` from `f` to `g` is pointed if and only if it is constant on the constant
simplices at the vertices, that is `H(θ^* x, τ) = θ^* f(x)` for each vertex `x`, the operator `θ`
from the vertices to the `n`-simplices, and all `n`-simplices `τ` of `Δ[1]`. This is the condition
that the homotopy is relative to the constant simplicial subset on the vertices. -/
theorem Raw.pointed_iff_constant {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Raw.Pointed H ↔ ∀ (n : ℕ) (x : X _⦋0⦌) (τ : Δ[1] _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋0⦌),
      H.h.app _ (X.map θ.op x, τ) = Y.map θ.op (f.app _ x) := by
  constructor
  · intro h n x τ θ
    have h' := h x
    rw [Prism.prismSimplex_eq] at h'
    let ρ : ⦋n⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv τ
    have e := congrArg (Y.map ρ.op) h'
    rw [← H.h.naturality_apply] at e
    refine (congrArg (H.h.app _) (Prod.ext ?_ ?_)).trans (e.trans ?_)
    · change _ = X.map ρ.op (X.map (SimplexCategory.σ 0).op x)
      rw [← types_comp_apply, ← Functor.map_comp, ← op_comp]
      exact map_to_zero _ _ x
    · ext t : 1
      change τ t = SSet.stdSimplex.objMk₁.{u} (0 : Fin 1).succ.castSucc (τ t)
      generalize τ t = s
      revert s
      decide
    · change Y.map ρ.op (Y.map (SimplexCategory.σ 0).op _) = _
      rw [← types_comp_apply, ← Functor.map_comp, ← op_comp]
      exact map_to_zero _ _ _
  · intro h x
    rw [Prism.prismSimplex_eq]
    exact h 1 x _ (SimplexCategory.σ 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothSimplicialSet

variable {S T : SmoothSimplicialSet.{u} I M}

/-- Each vertex of `Δ[1]` is `0` or `1`. So the value of a homotopy at a pair of vertices is given
by one of the two maps. -/
private theorem homotopy_vertex {X Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g) (x : X _⦋0⦌)
    (τ : Δ[1] _⦋0⦌) : h.h.app _ (x, τ) = f.app _ x ∨ h.h.app _ (x, τ) = g.app _ x := by
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective τ
  fin_cases i
  · exact Or.inl (congrArg (fun φ : X ⟶ Y => φ.app _ x) h.h₀)
  · exact Or.inr (congrArg (fun φ : X ⟶ Y => φ.app _ x) h.h₁)

/-- Let `h` be a homotopy between two simplicial maps which do not change the points of `M`. Then
the vertices of `h(σ, τ)` have the same points as the vertices of `σ`, for each simplex `τ` of
`Δ[1]`. -/
theorem vertex_homotopy {f g : S.space ⟶ T.space} (hf : ∀ x, T.base (f.app _ x) = S.base x)
    (hg : ∀ x, T.base (g.app _ x) = S.base x) (h : SSet.Homotopy f g) {n : ℕ} (τ : Δ[1] _⦋n⦌)
    (j : Fin (n + 1)) (σ : S.space _⦋n⦌) : T.vertex j (h.h.app _ (σ, τ)) = S.vertex j σ := by
  unfold vertex
  rw [← h.h.naturality_apply]
  obtain e | e := homotopy_vertex h (S.space.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ)
    (Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op τ)
  · exact (congrArg T.base e).trans (hf _)
  · exact (congrArg T.base e).trans (hg _)

/-- A smooth homotopy relative to the vertices between two morphisms `f`, `g : S → T` of smooth
simplicial sets over `M`. -/
structure PointedHomotopy (f g : S ⟶ T) where
  /-- The simplicial map `H : S × Δ[1] → T` with `H(-, 0) = f` and `H(-, 1) = g`. -/
  toHomotopy : SSet.Homotopy f.map g.map
  /-- For each fixed simplex `τ` of `Δ[1]` the map `x ↦ H(x, τ)` preserves the smooth families. -/
  smooth : ∀ {U : OpenChart} {n : ℕ} {x : U.domain → S.space _⦋n⦌}, S.IsSmooth x →
    ∀ τ : Δ[1] _⦋n⦌, T.IsSmooth fun t => toHomotopy.h.app _ (x t, τ)
  /-- The homotopy is constant on the vertices: for a vertex `x` the edge of `T` which `H` assigns
  to the constant edge at `x` and to the edge of `Δ[1]` is the constant edge at `f(x)`. By
  `Raw.pointed_iff_constant` the homotopy is then constant on all constant simplices at the
  vertices, which is the condition of the paper. -/
  pointed : Raw.Pointed toHomotopy

namespace PointedHomotopy

variable {f g : S ⟶ T} (h : PointedHomotopy f g) {n : ℕ}

include h in
/-- If there is a pointed homotopy from `f` to `g`, then `f` and `g` agree on the vertices. -/
theorem app_vertex (x : S.space _⦋0⦌) : f.map.app _ x = g.map.app _ x := by
  have e := (Raw.pointed_iff_constant h.toHomotopy).mp h.pointed 0 x
    (SSet.stdSimplex.obj₀Equiv.symm 1) (𝟙 _)
  have e' : h.toHomotopy.h.app _ (x, SSet.stdSimplex.obj₀Equiv.symm 1) = g.map.app _ x :=
    congrArg (fun φ : S.space ⟶ T.space => φ.app _ x) h.toHomotopy.h₁
  simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply] at e
  exact e.symm.trans e'

/-- The simplex `h_i(σ) = H(s_i σ, τ_i)` of dimension `n + 1` for an `n`-simplex `σ`. The first
`i + 1` vertices of `τ_i` are `0`, and the others are `1`. -/
def simplex (i : Fin (n + 1)) (σ : S.space _⦋n⦌) : T.space _⦋n + 1⦌ :=
  h.toHomotopy.h.app _ (S.space.σ i σ, SSet.stdSimplex.objMk₁ i.succ.castSucc)

theorem vertex_simplex (i : Fin (n + 1)) (j : Fin (n + 2)) (σ : S.space _⦋n⦌) :
    T.vertex j (h.simplex i σ) = S.vertex (i.predAbove j) σ :=
  (vertex_homotopy f.base_map g.base_map h.toHomotopy _ j _).trans (vertex_degeneracy i j σ)

/-- The first vertex of `h_i(σ)` has the same point as the first vertex of `σ`. -/
theorem vertex_simplex_zero (i : Fin (n + 1)) (σ : S.space _⦋n⦌) :
    T.vertex 0 (h.simplex i σ) = S.vertex 0 σ := by
  rw [vertex_simplex, Fin.predAbove_right_zero]

/-- The last vertex of `h_i(σ)` has the same point as the last vertex of `σ`. -/
theorem vertex_simplex_last (i : Fin (n + 1)) (σ : S.space _⦋n⦌) :
    T.vertex (Fin.last (n + 1)) (h.simplex i σ) = S.vertex (Fin.last n) σ := by
  rw [vertex_simplex, Fin.predAbove_right_last]

/-- On a vertex the prism consists of the constant edge at the image. -/
theorem simplex_vertex (x : S.space _⦋0⦌) : h.simplex 0 x = T.space.σ 0 (f.map.app _ x) :=
  h.pointed x

/-- A smooth homotopy preserves the framed families of simplices, for every finite family of graded
bundles. -/
theorem cylinder {ι : Type w} [Fintype ι] [DecidableEq ι] (V : ι → GradedBundle.{v} I M) :
    Raw.Plots.Cylinder (S.framedPlots V) (T.framedPlots V) h.toHomotopy :=
  framedPlots_cylinder (fun τ _ hx => h.smooth hx τ)
    (vertex_homotopy f.base_map g.base_map h.toHomotopy)

end PointedHomotopy

end SmoothSimplicialSet

namespace BundleCochain

open GradedBundle SmoothSimplicialSet

variable {S T : SmoothSimplicialSet.{u} I M} {f g : S ⟶ T} (h : PointedHomotopy f g)

section Definition

variable {V W : GradedBundle.{v} I M}

/-- The prism operator `(P α)(σ) = ∑_{i=0}^{n} (-1)^i α(h_i(σ))`, for a simplex `σ` of dimension
`n`. -/
def prism : BundleCochain T V W →ₗ[ℝ] BundleCochain S V W where
  toFun α := ⟨fun n σ => ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
    α.app (h.simplex i σ) (h.vertex_simplex_last i σ) (h.vertex_simplex_zero i σ)⟩
  map_add' α β := by
    ext n σ : 3
    simp only [add_app, smul_add, Finset.sum_add_distrib, add_val]
  map_smul' c α := by
    ext n σ : 3
    simp only [smul_app, Finset.smul_sum, RingHom.id_apply, smul_val, smul_comm c]

theorem prism_val (α : BundleCochain T V W) {n : ℕ} (σ : S.space _⦋n⦌) :
    (prism h α).val n σ = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
      α.app (h.simplex i σ) (h.vertex_simplex_last i σ) (h.vertex_simplex_zero i σ) := rfl

end Definition

section Families

/-! The identities for graded bundles which belong to one finite family. -/

variable {ι : Type w} [Fintype ι] [DecidableEq ι] {V : ι → GradedBundle.{v} I M} {a b c : ι} {m : ℤ}

/-- The matrices of `P α` are given by the prism operator on the matrices of `α`. -/
theorem toMatrix_prism (α : BundleCochain T (V a) (V b)) :
    toMatrix V a b (prism h α) = Raw.prismMap h.toHomotopy (toMatrix V a b α) := by
  ext n σ : 1
  refine (map_sum (blockMatrix V a b _ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul, blockMatrix_app]
  rfl

private theorem family_differential_prism (α : BundleCochain T (V a) (V b)) :
    differential (prism h α) + prism h (differential α) = 0 :=
  toMatrix_injective (by
    simp only [map_add, toMatrix_prism, toMatrix_differential, map_zero, Raw.prismMap_anticomm])

private theorem family_prism_conv {α : BundleCochain T (V b) (V c)}
    (hα : α ∈ grade T (V b) (V c) m) (β : BundleCochain T (V a) (V b)) :
    prism h (α ⋆ β) = prism h α ⋆ pullback g.map g.base_map β +
      koszul m • (pullback f.map f.base_map α ⋆ prism h β) :=
  toMatrix_injective (by
    simp only [toMatrix_prism, toMatrix_conv, toMatrix_pullback, map_add, map_zsmul]
    exact Raw.prismMap_mul h.toHomotopy (toMatrix_mem_grade_iff.mpr hα) _)

private theorem family_prism_mem_grade {α : BundleCochain T (V a) (V b)}
    (hα : α ∈ grade T (V a) (V b) m) : prism h α ∈ grade S (V a) (V b) (m - 1) := by
  rw [← toMatrix_mem_grade_iff, toMatrix_prism]
  exact Raw.prismMap_mem h.toHomotopy (toMatrix_mem_grade_iff.mpr hα)

private theorem family_prism_smooth {α : BundleCochain T (V a) (V b)} (hα : α.IsSmooth) :
    (prism h α).IsSmooth := by
  rw [isSmooth_iff_regular, toMatrix_prism]
  exact (h.cylinder V).prism (isSmooth_iff_regular.mp hα)

private theorem family_prism_normalized {α : BundleCochain T (V a) (V b)}
    (hα : ∀ (n : ℕ) (i : Fin (n + 2)) (σ : T.space _⦋n + 1⦌), α.val (n + 2) (T.space.σ i σ) = 0) :
    (prism h α).IsNormalized := by
  rw [← mem_normalized, ← toMatrix_mem_normalized_iff, toMatrix_prism]
  intro n
  refine Prism.prismCochain_normalized h.toHomotopy _ fun i σ => ?_
  rw [toMatrix_val, hα, map_zero]

end Families

/-- Three graded bundles as a finite family. -/
private def three (V₀ V₁ V₂ : GradedBundle.{v} I M) : Fin 3 → GradedBundle.{v} I M
  | 0 => V₀
  | 1 => V₁
  | 2 => V₂

variable {V W Z : GradedBundle.{v} I M} {m : ℤ}

/-- The prism operator anticommutes with the differential: `δ(P α) + P(δ α) = 0`. -/
theorem differential_prism (α : BundleCochain T V W) :
    differential (prism h α) + prism h (differential α) = 0 :=
  family_differential_prism (V := three V W W) (a := 0) (b := 1) h α

/-- The product rule `P(α ⋆ β) = P α ⋆ g^* β + (-1)^m f^* α ⋆ P β` for a cochain `α` of total degree
`m`. -/
theorem prism_conv {α : BundleCochain T W Z} (hα : α ∈ grade T W Z m) (β : BundleCochain T V W) :
    prism h (α ⋆ β) = prism h α ⋆ pullback g.map g.base_map β +
      koszul m • (pullback f.map f.base_map α ⋆ prism h β) :=
  family_prism_conv (V := three V W Z) (a := 0) (b := 1) (c := 2) h hα β

/-- The prism operator lowers the total degree by one. -/
theorem prism_mem_grade {α : BundleCochain T V W} (hα : α ∈ grade T V W m) :
    prism h α ∈ grade S V W (m - 1) :=
  family_prism_mem_grade (V := three V W W) (a := 0) (b := 1) h hα

/-- The prism operator preserves the smooth cochains. -/
theorem IsSmooth.prism {α : BundleCochain T V W} (hα : α.IsSmooth) :
    (BundleCochain.prism h α).IsSmooth :=
  family_prism_smooth (V := three V W W) (a := 0) (b := 1) h hα

/-- If `α` vanishes on the degenerate simplices of dimension at least two, then `P α` is normalized.
Nothing is assumed about the values of `α` on the degenerate edges. -/
theorem isNormalized_prism {α : BundleCochain T V W}
    (hα : ∀ (n : ℕ) (i : Fin (n + 2)) (σ : T.space _⦋n + 1⦌), α.val (n + 2) (T.space.σ i σ) = 0) :
    (prism h α).IsNormalized :=
  family_prism_normalized (V := three V W W) (a := 0) (b := 1) h hα

/-- The prism operator maps the smooth normalized cochains of total degree `m` to those of total
degree `m - 1`. -/
theorem prism_mem_morphisms {α : BundleCochain T V W} (hα : α ∈ morphisms T V W m) :
    prism h α ∈ morphisms S V W (m - 1) :=
  mem_morphisms.mpr ⟨hα.1.1.prism h, isNormalized_prism h fun n => hα.1.2 (n + 1),
    prism_mem_grade h hα.2⟩

end BundleCochain

end GlobalResolutions
