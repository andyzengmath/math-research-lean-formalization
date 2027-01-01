module

public import GlobalResolutions.RawCochains
public import GlobalResolutions.SmoothMatrices
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Smooth cochains with values in graded vector bundles

Let `S` be a simplicial smooth sheaf with vertex sheaf `M`, and let `V`, `W` be graded vector
bundles of finite rank on `M`. Write `v_i : S_p → M` for the evaluation at the vertex `i`. The
cochains of Section 7 of bidegree `(p, q)` are the smooth sections of `Hom^q(v_p^* V, v_0^* W)`
on `S_p`. They are multiplied by
`(α ⋆ β)(σ) = (-1)^{q r} α(σ[0,…,p]) β(σ[p,…,p+r])` for `α`, `β` of bidegrees `(p, q)`, `(r, s)`,
and `(δα)(σ) = ∑_{i=1}^{p} (-1)^i α(d_i σ)` for `σ ∈ S_{p+1}`. This file contains the definitions.

## Main definitions

* `SmoothSimplicialSet`: a simplicial set with a map from the vertices to `M` and with smooth
  families of simplices. These are the data of a simplicial smooth sheaf which are used here.
  `SmoothSimplicialSet.vertex` is the map `v_j`, and the morphisms form a category.
* `GradedBundle`: a finite family of smooth real vector bundles of finite rank, with a degree for
  each of them. `GradedBundle.Hom V W y z` are the linear maps from the fibre `V_y` to `W_z`.
* `BundleCochain`: a cochain assigns to each simplex `σ` a linear map from the fibre of `V` at the
  last vertex of `σ` to the fibre of `W` at the first vertex of `σ`.
* `BundleCochain.conv` (notation `α ⋆ β`), `BundleCochain.differential` and
  `BundleCochain.pullback`: the product, the differential `δ`, and the pull-back along a simplicial
  map. The identity cochain is `1 : BundleCochain S V V`.
* `BundleCochain.grade`, `BundleCochain.smooth`, `BundleCochain.normalized`: the subspaces of the
  cochains of a given total degree, of the smooth cochains, and of the cochains which vanish on
  degenerate simplices of positive dimension.

The product is defined for all cochains, not only for those of a fixed bidegree. The formula above
for a cochain `α` of bidegree `(p, q)` is `BundleCochain.conv_val_of_bidegree`.

The fibres at two equal points are different types if the points are equal only by a proof. For
example, the vertex `p` of `σ` is the last vertex of `σ[0,…,p]` and the first vertex of
`σ[p,…,p+r]`. Therefore `GradedBundle.Hom.read` reads a linear map between two fibres as a map
between the fibres at two given points which are equal to the original ones, and `BundleCochain.app`
does this for the value of a cochain on a simplex.
-/

@[expose] public section

open Bundle CategoryTheory
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Raw (OpenChart splits)
open Prism (slice sliceMap)

universe u v

namespace Raw.OpenChart

/-- The domain of a chart as an element of the lattice of open subsets of `ℝ^d`. -/
def opens (U : OpenChart) : TopologicalSpace.Opens (Fin U.dim → ℝ) := ⟨U.domain, U.isOpen⟩

/-- The domain of a chart is a manifold, as an open subset of `ℝ^d`. -/
instance (U : OpenChart) : ChartedSpace (Fin U.dim → ℝ) U.domain :=
  inferInstanceAs (ChartedSpace (Fin U.dim → ℝ) U.opens)

end Raw.OpenChart

section Structures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth simplicial set over the manifold `M`: a simplicial set, a map from its vertices to `M`,
and for each `n` the smooth families of `n`-simplices with parameters in an open subset `U` of some
`ℝ^d`.

A simplicial smooth sheaf `S` with vertex sheaf `M` gives such data. The simplices are the elements
of `S_n(pt)`, the points of `M` are `S_0(pt)`, and the smooth families with parameters in `U` are
the maps `t ↦ t^* σ` for `σ ∈ S_n(U)`. A section over `S_n` assigns to each `σ ∈ S_n(T)` a smooth
section on the test manifold `T`, naturally in `T`. By naturality its value at the point `t` of `T`
is the value on the element `t^* σ` of `S_n(pt)`. Hence the section is the same as a function on the
simplices over the point which is smooth along all smooth families. Smoothness is a local condition,
so it is sufficient to consider open subsets of the spaces `ℝ^d` as test manifolds. For presheaves
on the category of these open subsets this comparison is proved in
`SimplicialPresheaf.cochainEquiv`, for the smooth simplicial set
`SimplicialPresheaf.toSmoothSimplicialSet`.

Only the properties which are used in the proofs are required. In particular it is not required that
constant families are smooth, that the smoothness of a family is a local condition, or that `base`
is bijective. If there are no smooth families, or if all of them are constant, then every cochain is
smooth, and the theorems are statements about all cochains. -/
structure SmoothSimplicialSet (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The simplicial set of the simplices over the point. -/
  space : SSet.{u}
  /-- The point of `M` which belongs to a vertex. -/
  base : space _⦋0⦌ → M
  /-- The smooth families of `n`-simplices with parameters in an open subset of some `ℝ^d`. -/
  IsSmooth : ∀ {U : OpenChart} {n : ℕ}, (U.domain → space _⦋n⦌) → Prop
  /-- Simplicial operators, applied for each parameter, preserve smooth families. -/
  smooth_map : ∀ {U : OpenChart} {n : ℕ} {x : U.domain → space _⦋n⦌}, IsSmooth x →
    ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), IsSmooth fun t => space.map θ.op (x t)
  /-- A smooth change of the parameters preserves smooth families. -/
  smooth_comp : ∀ {U : OpenChart} {n : ℕ} {x : U.domain → space _⦋n⦌}, IsSmooth x →
    ∀ {U' : OpenChart} {φ : U'.domain → U.domain},
      ContMDiff 𝓘(ℝ, Fin U'.dim → ℝ) 𝓘(ℝ, Fin U.dim → ℝ) ∞ φ → IsSmooth fun t => x (φ t)
  /-- The points of `M` which belong to a smooth family of vertices depend smoothly on the
  parameters. -/
  smooth_base : ∀ {U : OpenChart} {x : U.domain → space _⦋0⦌}, IsSmooth x →
    ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) I ∞ fun t => base (x t)

/-- A graded vector bundle on `M` which is bounded and of finite rank: a finite family of smooth
real vector bundles in the sense of Mathlib, each with a finite-dimensional model space and with a
degree. The summand of degree `q` is the direct sum of the bundles of degree `q`. Several bundles
can have the same degree. The rank in each degree is constant. If `M` is connected, this is no
restriction. If `M` has several components, then the paper also admits graded bundles whose ranks
depend on the component; they are not covered here. -/
structure GradedBundle (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The finite set of indices of the vector bundles. -/
  Index : Type v
  [fintypeIndex : Fintype Index]
  /-- The degree of the vector bundle with the given index. -/
  degree : Index → ℤ
  /-- The model space of the fibres of the vector bundle with the given index. -/
  Model : Index → Type v
  [normedModel : ∀ i, NormedAddCommGroup (Model i)]
  [normedSpaceModel : ∀ i, NormedSpace ℝ (Model i)]
  [finiteModel : ∀ i, FiniteDimensional ℝ (Model i)]
  /-- The fibre of the vector bundle with the given index at a point of `M`. -/
  Fiber : Index → M → Type v
  [groupFiber : ∀ i y, AddCommGroup (Fiber i y)]
  [moduleFiber : ∀ i y, Module ℝ (Fiber i y)]
  [topologyFiber : ∀ i y, TopologicalSpace (Fiber i y)]
  [topologyTotal : ∀ i, TopologicalSpace (TotalSpace (Model i) (Fiber i))]
  [fiberBundle : ∀ i, FiberBundle (Model i) (Fiber i)]
  [vectorBundle : ∀ i, VectorBundle ℝ (Model i) (Fiber i)]
  [smoothBundle : ∀ i, ContMDiffVectorBundle ∞ (Model i) (Fiber i) I]

attribute [instance] GradedBundle.fintypeIndex GradedBundle.normedModel
  GradedBundle.normedSpaceModel GradedBundle.finiteModel GradedBundle.groupFiber
  GradedBundle.moduleFiber GradedBundle.topologyFiber GradedBundle.topologyTotal
  GradedBundle.fiberBundle GradedBundle.vectorBundle GradedBundle.smoothBundle

end Structures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothSimplicialSet

/-- A morphism of smooth simplicial sets over `M`: a simplicial map which does not change the
points of `M` and which maps smooth families to smooth families. -/
@[ext] structure Hom (S T : SmoothSimplicialSet.{u} I M) where
  /-- The map of simplicial sets. -/
  map : S.space ⟶ T.space
  /-- The map does not change the points of `M` which belong to the vertices. -/
  base_map : ∀ x : S.space _⦋0⦌, T.base (map.app _ x) = S.base x
  /-- Smooth families are mapped to smooth families. -/
  smooth : ∀ {U : OpenChart} {n : ℕ} {x : U.domain → S.space _⦋n⦌}, S.IsSmooth x →
    T.IsSmooth fun t => map.app _ (x t)

/-- The category of smooth simplicial sets over `M`. -/
instance : Category (SmoothSimplicialSet.{u} I M) where
  Hom := Hom
  id S := ⟨𝟙 S.space, fun _ => rfl, fun h => h⟩
  comp f g := ⟨f.map ≫ g.map, fun x => (g.base_map _).trans (f.base_map x),
    fun h => g.smooth (f.smooth h)⟩

@[simp] theorem id_map (S : SmoothSimplicialSet.{u} I M) : Hom.map (𝟙 S) = 𝟙 S.space := rfl

@[simp] theorem comp_map {S T R : SmoothSimplicialSet.{u} I M} (f : S ⟶ T) (g : T ⟶ R) :
    Hom.map (f ≫ g) = f.map ≫ g.map := rfl

variable (S : SmoothSimplicialSet.{u} I M) {T : SmoothSimplicialSet.{u} I M}

/-- The map `v_j : S_n → M` which evaluates an `n`-simplex at the vertex `j`. -/
def vertex {n : ℕ} (j : Fin (n + 1)) (σ : S.space _⦋n⦌) : M :=
  S.base (S.space.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ)

variable {S}

theorem vertex_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) (σ : S.space _⦋n⦌) :
    S.vertex j (S.space.map θ.op σ) = S.vertex (θ.toOrderHom j) σ := by
  unfold vertex
  rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]

/-- The vertex of a zero-dimensional simplex. -/
theorem vertex_zero (σ : S.space _⦋0⦌) : S.vertex 0 σ = S.base σ := by
  unfold vertex
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply]

theorem vertex_face {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (σ : S.space _⦋n + 1⦌) :
    S.vertex j (S.space.δ i σ) = S.vertex (i.succAbove j) σ :=
  vertex_map (SimplexCategory.δ i) j σ

theorem vertex_degeneracy {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (σ : S.space _⦋n⦌) :
    S.vertex j (S.space.σ i σ) = S.vertex (i.predAbove j) σ :=
  vertex_map (SimplexCategory.σ i) j σ

/-- The vertices of `σ[k, …, k + m]` are the vertices `k, …, k + m` of `σ`. -/
theorem vertex_slice {n k m : ℕ} (h : k + m ≤ n) (j : Fin (m + 1)) (σ : S.space _⦋n⦌) :
    S.vertex j (slice k m h σ) = S.vertex ⟨k + j.val, by omega⟩ σ :=
  vertex_map (sliceMap k m h) j σ

section Cut

variable {p r n : ℕ} (h : p + r = n) (σ : S.space _⦋n⦌)

/-- The first vertex of the front block `σ[0, …, p]` is the first vertex of `σ`. -/
theorem vertex_front_zero : S.vertex 0 (slice 0 p (by omega) σ) = S.vertex 0 σ :=
  vertex_slice _ 0 σ

/-- The last vertex of the front block `σ[0, …, p]` is the vertex `p` of `σ`. -/
theorem vertex_front_last :
    S.vertex (Fin.last p) (slice 0 p (by omega) σ) = S.vertex ⟨p, by omega⟩ σ :=
  (vertex_slice _ _ σ).trans (congrArg (S.vertex · σ) (Fin.ext (Nat.zero_add p)))

/-- The first vertex of the back block `σ[p, …, p + r]` is the vertex `p` of `σ`. -/
theorem vertex_back_zero : S.vertex 0 (slice p r h.le σ) = S.vertex ⟨p, by omega⟩ σ :=
  vertex_slice _ 0 σ

/-- The last vertex of the back block `σ[p, …, p + r]` is the last vertex of `σ`. -/
theorem vertex_back_last : S.vertex (Fin.last r) (slice p r h.le σ) = S.vertex (Fin.last n) σ :=
  (vertex_slice _ _ σ).trans (congrArg (S.vertex · σ) (Fin.ext h))

end Cut

/-- An inner face has the same first vertex. -/
theorem vertex_inner_zero {p : ℕ} (i : Fin p) (σ : S.space _⦋p + 1⦌) :
    S.vertex 0 (S.space.δ i.castSucc.succ σ) = S.vertex 0 σ :=
  (vertex_face _ _ σ).trans
    (congrArg (S.vertex · σ) (Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i.castSucc)))

/-- An inner face has the same last vertex. -/
theorem vertex_inner_last {p : ℕ} (i : Fin p) (σ : S.space _⦋p + 1⦌) :
    S.vertex (Fin.last p) (S.space.δ i.castSucc.succ σ) = S.vertex (Fin.last (p + 1)) σ :=
  (vertex_face _ _ σ).trans (congrArg (S.vertex · σ) (Fin.succAbove_ne_last_last (by
    rw [← Fin.succ_last]
    exact fun h => i.castSucc_lt_last.ne (Fin.succ_injective _ h))))

/-- A simplicial map over `M` does not change the points of the vertices of a simplex. -/
theorem vertex_app {f : S.space ⟶ T.space} (hf : ∀ x, T.base (f.app _ x) = S.base x) {n : ℕ}
    (j : Fin (n + 1)) (σ : S.space _⦋n⦌) : T.vertex j (f.app _ σ) = S.vertex j σ := by
  unfold vertex
  rw [← f.naturality_apply, hf]

/-- The vertices of a smooth family of simplices depend smoothly on the parameters. -/
theorem contMDiff_vertex {U : OpenChart} {n : ℕ} {x : U.domain → S.space _⦋n⦌}
    (hx : S.IsSmooth x) (j : Fin (n + 1)) :
    ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) I ∞ fun t => S.vertex j (x t) :=
  S.smooth_base (S.smooth_map hx _)

end SmoothSimplicialSet

namespace GradedBundle

variable (V W Z : GradedBundle.{v} I M)

instance : DecidableEq V.Index := Classical.decEq _

instance (i : V.Index) (y : M) : IsTopologicalAddGroup (V.Fiber i y) :=
  let e := VectorBundle.continuousLinearEquivAt ℝ (V.Model i) (V.Fiber i) y
  Topology.IsInducing.isTopologicalAddGroup e e.toHomeomorph.isInducing

instance (i : V.Index) (y : M) : ContinuousSMul ℝ (V.Fiber i y) :=
  let e := VectorBundle.continuousLinearEquivAt ℝ (V.Model i) (V.Fiber i) y
  Topology.IsInducing.continuousSMul (g := e) e.toHomeomorph.isInducing continuous_id
    (map_smul e _ _)

/-- The linear maps from the fibre `V_y` to the fibre `W_z`. Such a map is a matrix with the
component `f j i` from the fibre of the bundle `V i` to the fibre of `W j`. The internal degree of
this component is `W.degree j - V.degree i`. -/
abbrev Hom (y z : M) : Type v :=
  ∀ (j : W.Index) (i : V.Index), V.Fiber i y →L[ℝ] W.Fiber j z

/-- The identity of the fibre `V_y`. -/
def idHom (y : M) : V.Hom V y y := fun j i =>
  Pi.single (M := fun j => V.Fiber i y →L[ℝ] V.Fiber j y) i (ContinuousLinearMap.id ℝ _) j

variable {V W Z} {x y z : M}

/-- A linear map `f : V_y → W_z` is homogeneous of degree `q` if its component from the fibre of
`V i` to the fibre of `W j` is zero unless `deg W_j - deg V_i = q`. -/
def IsHomogeneous (f : V.Hom W y z) (q : ℤ) : Prop :=
  ∀ j i, W.degree j - V.degree i ≠ q → f j i = 0

/-- A linear map from the fibre `V_y` to the fibre `W_z`, read as a linear map from `V_{y'}` to
`W_{z'}`, if `y = y'` and `z = z'`. -/
def Hom.read {y' z' : M} (hy : y = y') (hz : z = z') (f : V.Hom W y z) : V.Hom W y' z' :=
  hy ▸ hz ▸ f

section Read

variable {y' z' : M} (hy : y = y') (hz : z = z') (f f' : V.Hom W y z)

theorem Hom.read_rfl : f.read rfl rfl = f := rfl

theorem Hom.read_add : (f + f').read hy hz = f.read hy hz + f'.read hy hz := by
  subst hy hz
  rfl

theorem Hom.read_smul (c : ℝ) : (c • f).read hy hz = c • f.read hy hz := by
  subst hy hz
  rfl

theorem Hom.read_zero : (0 : V.Hom W y z).read hy hz = 0 := by
  subst hy hz
  rfl

theorem Hom.read_read {y'' z'' : M} (hy' : y' = y'') (hz' : z' = z'') :
    (f.read hy hz).read hy' hz' = f.read (hy.trans hy') (hz.trans hz') := by
  subst hy hz hy' hz'
  rfl

end Read

/-- The composition of linear maps `V_x → W_y → Z_z`. -/
def comp (g : W.Hom Z y z) (f : V.Hom W x y) : V.Hom Z x z :=
  fun k i => ∑ j, (g k j).comp (f j i)

/-- Multiply the component of internal degree `q` by the sign `(-1)^{q r}`, for all `q`. -/
def twist (r : ℕ) (f : V.Hom W y z) : V.Hom W y z :=
  fun j i => koszul ((W.degree j - V.degree i) * r) • f j i

@[simp] theorem comp_idHom (f : V.Hom W y z) : comp f (V.idHom y) = f := by
  funext k i
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h).trans ?_
  · rw [idHom, Pi.single_eq_of_ne hj, ContinuousLinearMap.comp_zero]
  · rw [idHom, Pi.single_eq_same, ContinuousLinearMap.comp_id]

@[simp] theorem idHom_comp (f : V.Hom W y z) : comp (W.idHom z) f = f := by
  funext k i
  refine (Finset.sum_eq_single k (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ k) h).trans ?_
  · rw [idHom, Pi.single_eq_of_ne hj.symm, ContinuousLinearMap.zero_comp]
  · rw [idHom, Pi.single_eq_same, ContinuousLinearMap.id_comp]

@[simp] theorem zero_comp (f : V.Hom W x y) : comp (0 : W.Hom Z y z) f = 0 := by
  funext k i
  exact Finset.sum_eq_zero fun j _ => ContinuousLinearMap.zero_comp _

@[simp] theorem comp_zero (g : W.Hom Z y z) : comp g (0 : V.Hom W x y) = 0 := by
  funext k i
  exact Finset.sum_eq_zero fun j _ => ContinuousLinearMap.comp_zero _

theorem zsmul_comp (c : ℤ) (g : W.Hom Z y z) (f : V.Hom W x y) :
    comp (c • g) f = c • comp g f := by
  funext k i
  simp only [comp, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by ext; simp

/-- If `f` is homogeneous of degree `q`, then the sign is `(-1)^{q r}`. -/
theorem twist_of_degree {f : V.Hom W y z} {q : ℤ} (h : IsHomogeneous f q) (r : ℕ) :
    twist r f = koszul (q * r) • f := by
  funext j i
  by_cases hq : W.degree j - V.degree i = q
  · simp only [twist, hq, Pi.smul_apply]
  · simp only [twist, h j i hq, smul_zero, Pi.smul_apply]

end GradedBundle

/-- A cochain on `S` with values in the linear maps from `V` to `W`. It assigns to each `n`-simplex
`σ` a linear map from the fibre of `V` at the last vertex `v_n σ` to the fibre of `W` at the first
vertex `v_0 σ`. All simplicial degrees `n` and all internal degrees are allowed at the same time. -/
@[ext] structure BundleCochain (S : SmoothSimplicialSet.{u} I M) (V W : GradedBundle.{v} I M) where
  /-- The value on an `n`-simplex. -/
  val : ∀ (n : ℕ) (σ : S.space _⦋n⦌), V.Hom W (S.vertex (Fin.last n) σ) (S.vertex 0 σ)

namespace BundleCochain

open GradedBundle SmoothSimplicialSet

variable {S T : SmoothSimplicialSet.{u} I M} {V W Z : GradedBundle.{v} I M}

theorem val_injective : Function.Injective (val : BundleCochain S V W → _) :=
  fun _ _ => BundleCochain.ext

instance : Zero (BundleCochain S V W) := ⟨⟨0⟩⟩
instance : Add (BundleCochain S V W) := ⟨fun α β => ⟨α.val + β.val⟩⟩
instance : Neg (BundleCochain S V W) := ⟨fun α => ⟨-α.val⟩⟩
instance : Sub (BundleCochain S V W) := ⟨fun α β => ⟨α.val - β.val⟩⟩
instance : SMul ℕ (BundleCochain S V W) := ⟨fun c α => ⟨c • α.val⟩⟩
instance : SMul ℤ (BundleCochain S V W) := ⟨fun c α => ⟨c • α.val⟩⟩
instance : SMul ℝ (BundleCochain S V W) := ⟨fun c α => ⟨c • α.val⟩⟩

instance : AddCommGroup (BundleCochain S V W) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The cochains form a real vector space with the pointwise operations. -/
instance : Module ℝ (BundleCochain S V W) :=
  val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

section Values

variable (α β : BundleCochain S V W) {n : ℕ} (σ : S.space _⦋n⦌)

@[simp] theorem zero_val : (0 : BundleCochain S V W).val n σ = 0 := rfl

@[simp] theorem add_val : (α + β).val n σ = α.val n σ + β.val n σ := rfl

@[simp] theorem sub_val : (α - β).val n σ = α.val n σ - β.val n σ := rfl

@[simp] theorem neg_val : (-α).val n σ = -α.val n σ := rfl

@[simp] theorem smul_val (c : ℝ) : (c • α).val n σ = c • α.val n σ := rfl

@[simp] theorem zsmul_val (c : ℤ) : (c • α).val n σ = c • α.val n σ := rfl

/-- The value `α(σ)`, read as a linear map from the fibre `V_y` to the fibre `W_z`, if `y` and `z`
are the points of the last and of the first vertex of `σ`. -/
def app {y z : M} (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z) : V.Hom W y z :=
  (α.val n σ).read hy hz

@[simp] theorem app_rfl : α.app σ rfl rfl = α.val n σ := rfl

variable {y z : M} (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z)

@[simp] theorem zero_app : (0 : BundleCochain S V W).app σ hy hz = 0 := Hom.read_zero hy hz

@[simp] theorem add_app : (α + β).app σ hy hz = α.app σ hy hz + β.app σ hy hz :=
  Hom.read_add hy hz _ _

@[simp] theorem smul_app (c : ℝ) : (c • α).app σ hy hz = c • α.app σ hy hz :=
  Hom.read_smul hy hz _ c

variable {α σ} in
/-- A value which vanishes also vanishes if it is read between other names of the vertices. -/
theorem app_eq_zero (h : α.val n σ = 0) : α.app σ hy hz = 0 := by
  subst hy hz
  exact h

end Values

section Operations

/-- The product of cochains, `(α ⋆ β)(σ) = ∑_{p + r = n} (-1)^{q r} α(σ[0,…,p]) β(σ[p,…,n])` for an
`n`-simplex `σ`. Here `q` is the internal degree of `α(σ[0,…,p])`. If this value is not homogeneous,
then the sign is applied to each of its components, see `GradedBundle.twist`. The two factors are
composed at the fibre of `W` at the vertex `p` of `σ`. -/
def conv (α : BundleCochain S W Z) (β : BundleCochain S V W) : BundleCochain S V Z where
  val n σ := splits n fun p r h => comp
    (twist r (α.app (slice 0 p (by omega) σ) (vertex_front_last h σ) (vertex_front_zero h σ)))
    (β.app (slice p r h.le σ) (vertex_back_last h σ) (vertex_back_zero h σ))

@[inherit_doc] scoped infixl:70 " ⋆ " => BundleCochain.conv

/-- The identity cochain of `V`: the identity of the fibre on vertices, and zero on simplices of
positive dimension. -/
instance : One (BundleCochain S V V) where
  one := ⟨fun
    | 0, σ => V.idHom (S.vertex 0 σ)
    | _ + 1, _ => 0⟩

theorem one_val_zero (σ : S.space _⦋0⦌) :
    (1 : BundleCochain S V V).val 0 σ = V.idHom (S.vertex 0 σ) := rfl

@[simp] theorem one_val_succ {n : ℕ} (σ : S.space _⦋n + 1⦌) :
    (1 : BundleCochain S V V).val (n + 1) σ = 0 := rfl

/-- The differential `(δα)(σ) = ∑_{i=1}^{p} (-1)^i α(d_i σ)` for a simplex `σ` of dimension `p + 1`.
The sum is taken over the inner faces, which have the same first and the same last vertex as `σ`.
The value on vertices is zero. -/
def differential : BundleCochain S V W →ₗ[ℝ] BundleCochain S V W where
  toFun α := ⟨fun
    | 0, _ => 0
    | p + 1, σ => ∑ i : Fin p, (-1 : ℤ) ^ (i.val + 1) •
        α.app (S.space.δ i.castSucc.succ σ) (vertex_inner_last i σ) (vertex_inner_zero i σ)⟩
  map_add' α β := by
    ext n σ : 3
    cases n with
    | zero => exact (add_zero _).symm
    | succ n => simp only [add_app, smul_add, Finset.sum_add_distrib, add_val]
  map_smul' c α := by
    ext n σ : 3
    cases n with
    | zero => exact (smul_zero (A := V.Hom W _ _) c).symm
    | succ n =>
      simp only [smul_app, Finset.smul_sum, RingHom.id_apply, smul_val, smul_comm c]

@[simp] theorem differential_val_zero (α : BundleCochain S V W) (σ : S.space _⦋0⦌) :
    (differential α).val 0 σ = 0 := rfl

theorem differential_val_succ (α : BundleCochain S V W) {p : ℕ} (σ : S.space _⦋p + 1⦌) :
    (differential α).val (p + 1) σ = ∑ i : Fin p, (-1 : ℤ) ^ (i.val + 1) •
      α.app (S.space.δ i.castSucc.succ σ) (vertex_inner_last i σ) (vertex_inner_zero i σ) := rfl

/-- The pull-back `(f^* α)(σ) = α(f σ)` along a simplicial map which does not change the points of
`M`. The fibres at the vertices of `f σ` and of `σ` are the same. -/
def pullback (f : S.space ⟶ T.space) (hf : ∀ x, T.base (f.app _ x) = S.base x) :
    BundleCochain T V W →ₗ[ℝ] BundleCochain S V W where
  toFun α := ⟨fun _ σ => α.app (f.app _ σ) (vertex_app hf _ σ) (vertex_app hf _ σ)⟩
  map_add' _ _ := BundleCochain.ext (funext fun _ => funext fun _ => add_app ..)
  map_smul' _ _ := BundleCochain.ext (funext fun _ => funext fun _ => smul_app ..)

end Operations

section Conditions

/-- A cochain `α` is smooth if for each smooth family `x` of simplices with parameters `t ∈ U` the
maps `α(x t)` form a smooth map of vector bundles from `(v_n x)^* V` to `(v_0 x)^* W` on `U`. This
means that near each parameter `t₀` the components of `α(x t)` depend smoothly on `t`, when they are
written in the trivializations of `V` at `v_n (x t₀)` and of `W` at `v_0 (x t₀)`. -/
def IsSmooth (α : BundleCochain S V W) : Prop :=
  ∀ ⦃U : OpenChart⦄ ⦃n : ℕ⦄ ⦃x : U.domain → S.space _⦋n⦌⦄, S.IsSmooth x →
    ∀ (t₀ : U.domain) (j : W.Index) (i : V.Index),
      ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, V.Model i →L[ℝ] W.Model j) ∞
        (fun t => ContinuousLinearMap.inCoordinates
          (V.Model i) (V.Fiber i) (W.Model j) (W.Fiber j)
          (S.vertex (Fin.last n) (x t₀)) (S.vertex (Fin.last n) (x t))
          (S.vertex 0 (x t₀)) (S.vertex 0 (x t)) (α.val n (x t) j i)) t₀

/-- A cochain is normalized if it vanishes on the degenerate simplices of positive dimension. -/
def IsNormalized (α : BundleCochain S V W) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)) (σ : S.space _⦋n⦌), α.val (n + 1) (S.space.σ i σ) = 0

variable (S V W)

/-- The cochains of total degree `m`. On simplices of dimension `n` only their components of
internal degree `m - n` are different from zero. -/
def grade (m : ℤ) : Submodule ℝ (BundleCochain S V W) where
  carrier := {α | ∀ (n : ℕ) (σ : S.space _⦋n⦌), IsHomogeneous (α.val n σ) (m - n)}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' hα hβ n σ j i h :=
    (congrArg₂ (· + ·) (hα n σ j i h) (hβ n σ j i h)).trans (add_zero _)
  smul_mem' c _ hα n σ j i h := (congrArg (c • ·) (hα n σ j i h)).trans (smul_zero c)

/-- The normalized cochains. -/
def normalized : Submodule ℝ (BundleCochain S V W) where
  carrier := {α | α.IsNormalized}
  zero_mem' _ _ _ := rfl
  add_mem' hα hβ n i σ :=
    (congrArg₂ (· + ·) (hα n i σ) (hβ n i σ)).trans (add_zero _)
  smul_mem' c _ hα n i σ := (congrArg (c • ·) (hα n i σ)).trans (smul_zero c)

/-- The smooth cochains. -/
def smooth : Submodule ℝ (BundleCochain S V W) where
  carrier := {α | α.IsSmooth}
  zero_mem' U n x _ t₀ j i := by
    refine contMDiffAt_const (c := (0 : V.Model i →L[ℝ] W.Model j)) |>.congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp [ContinuousLinearMap.inCoordinates]
  add_mem' {α β} hα hβ U n x hx t₀ j i := by
    refine ((hα hx t₀ j i).add (hβ hx t₀ j i)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [ContinuousLinearMap.inCoordinates]
  smul_mem' c α hα U n x hx t₀ j i := by
    have hc : ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : U.domain => c) t₀ :=
      contMDiffAt_const
    refine (hc.smul (hα hx t₀ j i)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [ContinuousLinearMap.inCoordinates]

variable {S V W} {α : BundleCochain S V W} {m : ℤ}

theorem mem_grade : α ∈ grade S V W m ↔
    ∀ (n : ℕ) (σ : S.space _⦋n⦌), IsHomogeneous (α.val n σ) (m - n) := Iff.rfl

@[simp] theorem mem_normalized : α ∈ normalized S V W ↔ α.IsNormalized := Iff.rfl

@[simp] theorem mem_smooth : α ∈ smooth S V W ↔ α.IsSmooth := Iff.rfl

end Conditions

section Homogeneous

variable {α : BundleCochain S W Z} (β : BundleCochain S V W)

theorem app_of_mem_grade {m : ℤ} (hα : α ∈ grade S W Z m) {n : ℕ} (σ : S.space _⦋n⦌) {y z : M}
    (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z) :
    IsHomogeneous (α.app σ hy hz) (m - n) := by
  subst hy hz
  exact hα n σ

/-- The product for a cochain `α` of total degree `m`. The value of `α` on `p`-simplices has the
internal degree `m - p`, and this degree determines the sign. -/
theorem conv_val_of_mem_grade {m : ℤ} (hα : α ∈ grade S W Z m) {n : ℕ} (σ : S.space _⦋n⦌) :
    (α ⋆ β).val n σ = splits n fun p r h => koszul ((m - p) * r) • comp
      (α.app (slice 0 p (by omega) σ) (vertex_front_last h σ) (vertex_front_zero h σ))
      (β.app (slice p r h.le σ) (vertex_back_last h σ) (vertex_back_zero h σ)) :=
  Raw.splits_congr fun p r h => by
    rw [twist_of_degree (app_of_mem_grade hα _ _ _), zsmul_comp]

/-- The product for a cochain `α` of bidegree `(p, q)`. On a simplex `σ` of dimension `p + r` it is
`(α ⋆ β)(σ) = (-1)^{q r} α(σ[0,…,p]) β(σ[p,…,p+r])`. -/
theorem conv_val_of_bidegree {p r : ℕ} {q : ℤ} (hα : α ∈ grade S W Z (p + q))
    (h₀ : ∀ n ≠ p, ∀ σ : S.space _⦋n⦌, α.val n σ = 0) (σ : S.space _⦋p + r⦌) :
    (α ⋆ β).val (p + r) σ = koszul (q * r) • comp
      (α.app (slice 0 p (by omega) σ) (vertex_front_last rfl σ) (vertex_front_zero rfl σ))
      (β.app (slice p r le_rfl σ) (vertex_back_last rfl σ) (vertex_back_zero rfl σ)) := by
  rw [conv_val_of_mem_grade β hα, Raw.splits_eq_single (p := p) (r := r) rfl, add_sub_cancel_left]
  intro p' r' h hp
  rw [app_eq_zero _ _ (h₀ p' hp _), zero_comp, smul_zero]

end Homogeneous

end BundleCochain

end GlobalResolutions
