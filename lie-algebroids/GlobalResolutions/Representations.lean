module

public import GlobalResolutions.BundleCochainAlgebra
public import GlobalResolutions.DGCategory
import GlobalResolutions.BarInputCochainSum

/-!
# Representations up to homotopy on graded vector bundles

Let `S` be a smooth simplicial set over `M`. A representation up to homotopy of `S` is a graded
vector bundle `V` on `M` with a smooth cochain `r = ∑_{p ≥ 0} r_p` of total degree one with values
in the endomorphisms of `V`, which satisfies the Maurer–Cartan equation `δ r + r ⋆ r = 0`. It has to
be strictly unital, that is `r_1(s_0 x) = id` and `r_p(s_i σ) = 0` for `p ≥ 2`. The value `r_0(x)`
on a vertex `x` is a differential on the fibre of `V` at the point of `x`, and the value `r_1(σ)` on
an edge `σ` is a chain map from the fibre at the last vertex to the fibre at the first vertex. It is
required that this chain map is a quasi-isomorphism.

The morphisms of degree `m` between two representations are the smooth normalized cochains `α` of
total degree `m`, with the differential `D α = δ α + r_B ⋆ α - (-1)^m α ⋆ r_A` and the composition
`⋆`. This gives a dg category (Proposition 7.3). A morphism `f : S → T` of smooth simplicial sets
over `M` gives the dg functor `f^*` from the representations of `T` to the representations of `S`.
It does not change the graded vector bundle.

## Main definitions

* `GradedBundle.TotalFiber`, `GradedBundle.act`: the sum of the fibres of the bundles of a graded
  bundle, and the action of linear maps on its vectors.
* `GradedBundle.IsQuasiIso`: quasi-isomorphisms between fibres with differentials.
* `BundleCochain.atVertex`: the value of a cochain on a vertex.
* `Rep`: representations up to homotopy.
* `Rep.D`, `Rep.homComplex`: the twisted differential and the complex of morphisms.
* The instance of `DGCategory ℝ (Rep S)`: the dg category of representations.
* `Rep.pullback`, `Rep.pullbackFunctor`: the pull-back of representations, on objects and as a dg
  functor.
* `Rep.twisting`: the matrices of the cochains `r` of finitely many representations, in block
  diagonal form.

## Main results

* `Rep.internal_comp_internal`, `Rep.internal_comp_transport`: the Maurer–Cartan equation on
  vertices and on edges.
* `Rep.D_D`, `Rep.D_conv`, `Rep.D_one`: the square of `D` is zero, the Leibniz rule, and the
  identities are closed.
* `Rep.D_mem_morphisms`: `D` preserves the smooth normalized cochains.
* `Rep.pullback_D`: the pull-back is a chain map.
* `Rep.pullbackFunctor_id`, `Rep.pullbackFunctor_comp`: the pull-back is functorial.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace GradedBundle

variable {V W Z : GradedBundle.{v} I M} {x y z : M}

variable (V) in
/-- The total fibre of `V` at `y`. A vector `v` is a family of vectors `v i` in the fibres at `y` of
the bundles `V i`. -/
abbrev TotalFiber (y : M) : Type v := ∀ i, V.Fiber i y

/-- The action of a linear map `f : V_y → W_z`, which is given by its components, on the vectors of
the total fibre: `(f v)_j = ∑_i f_{ji} v_i`. -/
def act (f : V.Hom W y z) : V.TotalFiber y →ₗ[ℝ] W.TotalFiber z where
  toFun v j := ∑ i, f j i (v i)
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem act_apply (f : V.Hom W y z) (v : V.TotalFiber y) (j : W.Index) :
    act f v j = ∑ i, f j i (v i) := rfl

@[simp] theorem act_zero (v : V.TotalFiber y) : act (0 : V.Hom W y z) v = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => rfl

/-- The composition of linear maps acts by the composition of the actions. -/
theorem act_comp (g : W.Hom Z y z) (f : V.Hom W x y) (v : V.TotalFiber x) :
    act (comp g f) v = act g (act f v) := by
  funext k
  simp only [act_apply, comp, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

@[simp] theorem act_idHom (v : V.TotalFiber y) : act (V.idHom y) v = v := by
  funext j
  refine (Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans ?_
  · rw [idHom, Pi.single_eq_of_ne hi.symm, _root_.zero_apply]
  · rw [idHom, Pi.single_eq_same, ContinuousLinearMap.id_apply]

/-- Let `d` and `d'` be differentials on the fibres `V_y` and `W_z`, and let `T : V_y → W_z` be a
linear map with `T d = d' T`. Then `T` is a quasi-isomorphism if the induced map from the cohomology
of `d` to the cohomology of `d'` is bijective. This is stated for vectors of the total fibres. -/
structure IsQuasiIso (d : V.Hom V y y) (d' : W.Hom W z z) (T : V.Hom W y z) : Prop where
  /-- Injectivity on cohomology: if `d v = 0` and if `T v` is in the image of `d'`, then `v` is in
  the image of `d`. -/
  injective : ∀ v, act d v = 0 → (∃ w, act T v = act d' w) → ∃ u, v = act d u
  /-- Surjectivity on cohomology: each `w` with `d' w = 0` is of the form `T v + d' u` with
  `d v = 0`. -/
  surjective : ∀ w, act d' w = 0 → ∃ v, act d v = 0 ∧ ∃ u, w = act T v + act d' u

end GradedBundle

namespace SmoothSimplicialSet

variable {S : SmoothSimplicialSet.{u} I M}

/-- The vertices of the constant edge at the vertex `x` have the same point as `x`. -/
theorem vertex_constant_edge (x : S.space _⦋0⦌) (j : Fin 2) :
    S.vertex j (S.space.σ 0 x) = S.base x := by
  rw [vertex_degeneracy, ← vertex_zero x]
  exact congrArg (S.vertex · x) (Subsingleton.elim (α := Fin 1) _ _)

/-- The face `d_0 σ` of an edge `σ` is its last vertex. -/
theorem base_face_zero (σ : S.space _⦋1⦌) :
    S.base (S.space.δ 0 σ) = S.vertex (Fin.last 1) σ := by
  rw [← vertex_zero]
  exact vertex_face 0 0 σ

/-- The face `d_1 σ` of an edge `σ` is its first vertex. -/
theorem base_face_one (σ : S.space _⦋1⦌) : S.base (S.space.δ 1 σ) = S.vertex 0 σ := by
  rw [← vertex_zero]
  exact vertex_face 1 0 σ

end SmoothSimplicialSet

namespace BundleCochain

open GradedBundle SmoothSimplicialSet

variable {S T : SmoothSimplicialSet.{u} I M} {V W : GradedBundle.{v} I M}

/-- The value of a cochain on simplices which are equal. -/
theorem app_congr (α : BundleCochain S V W) {n : ℕ} {σ τ : S.space _⦋n⦌} (h : σ = τ) {y z : M}
    (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z) :
    α.app σ hy hz = α.app τ (h ▸ hy) (h ▸ hz) := by
  subst h
  rfl

/-- The value `α(x)` on a vertex `x`, read as a linear map from the fibre `V_y` to the fibre `W_y`,
if `y` is the point of `x`. -/
def atVertex (α : BundleCochain S V W) (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) :
    V.Hom W y y :=
  α.app x ((vertex_zero x).trans h) ((vertex_zero x).trans h)

theorem atVertex_congr (α : BundleCochain S V W) {x x' : S.space _⦋0⦌} (e : x = x') {y : M}
    (h : S.base x = y) : α.atVertex x h = α.atVertex x' (e ▸ h) := by
  subst e
  rfl

/-- A cochain `r` with values in the endomorphisms of `V` is strictly unital if `r_1(s_0 x)` is the
identity of the fibre for each vertex `x`, and if `r_p(s_i σ) = 0` for all `p ≥ 2` and all
degenerate simplices `s_i σ` of dimension `p`. -/
structure IsStrictlyUnital (r : BundleCochain S V V) : Prop where
  /-- The value on the constant edge at a vertex is the identity. -/
  edge : ∀ x : S.space _⦋0⦌, r.app (S.space.σ 0 x) (vertex_constant_edge x _)
    (vertex_constant_edge x _) = V.idHom (S.base x)
  /-- The values on degenerate simplices of dimension at least two are zero. -/
  higher : ∀ (n : ℕ) (i : Fin (n + 2)) (σ : S.space _⦋n + 1⦌), r.val (n + 2) (S.space.σ i σ) = 0

/-- The condition that for each edge `σ` the map `r_1(σ)` is a quasi-isomorphism from the fibre at
the last vertex `d_0 σ` with the differential `r_0(d_0 σ)` to the fibre at the first vertex `d_1 σ`
with the differential `r_0(d_1 σ)`. -/
def IsQuasiIsoOnEdges (r : BundleCochain S V V) : Prop :=
  ∀ σ : S.space _⦋1⦌, IsQuasiIso (r.atVertex (S.space.δ 0 σ) (base_face_zero σ))
    (r.atVertex (S.space.δ 1 σ) (base_face_one σ)) (r.val 1 σ)

/-- The value of a pull-back is the value on the image simplex. -/
theorem pullback_app {f : S.space ⟶ T.space} (hf : ∀ x, T.base (f.app _ x) = S.base x)
    (α : BundleCochain T V W) {n : ℕ} (σ : S.space _⦋n⦌) {y z : M}
    (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z) :
    (pullback f hf α).app σ hy hz =
      α.app (f.app _ σ) ((vertex_app hf _ σ).trans hy) ((vertex_app hf _ σ).trans hz) := by
  subst hy hz
  rfl

theorem pullback_atVertex {f : S.space ⟶ T.space} (hf : ∀ x, T.base (f.app _ x) = S.base x)
    (α : BundleCochain T V W) (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) :
    (pullback f hf α).atVertex x h = α.atVertex (f.app _ x) ((hf x).trans h) :=
  pullback_app hf α x _ _

variable {r : BundleCochain T V V}

/-- The unit law for a constant edge, with an arbitrary name of the point of the vertex. -/
theorem IsStrictlyUnital.edge_app (hr : r.IsStrictlyUnital) (x : T.space _⦋0⦌) {y : M}
    (h : T.base x = y) : r.app (T.space.σ 0 x) ((vertex_constant_edge x _).trans h)
      ((vertex_constant_edge x _).trans h) = V.idHom y := by
  subst h
  exact hr.edge x

/-- The condition on an edge, with arbitrary names of the points of its vertices. -/
theorem IsQuasiIsoOnEdges.isQuasiIso_app (hr : r.IsQuasiIsoOnEdges) (σ : T.space _⦋1⦌) {y z : M}
    (hy : T.vertex (Fin.last 1) σ = y) (hz : T.vertex 0 σ = z) :
    IsQuasiIso (r.atVertex (T.space.δ 0 σ) ((base_face_zero σ).trans hy))
      (r.atVertex (T.space.δ 1 σ) ((base_face_one σ).trans hz)) (r.app σ hy hz) := by
  subst hy hz
  exact hr σ

/-- The pull-back of a cochain which acts by quasi-isomorphisms on the edges has the same property.
-/
theorem IsQuasiIsoOnEdges.pullback (hr : r.IsQuasiIsoOnEdges) {f : S.space ⟶ T.space}
    (hf : ∀ x, T.base (f.app _ x) = S.base x) : (pullback f hf r).IsQuasiIsoOnEdges := by
  intro σ
  rw [pullback_atVertex, pullback_atVertex, atVertex_congr r (SSet.δ_naturality_apply f 0 σ),
    atVertex_congr r (SSet.δ_naturality_apply f 1 σ)]
  exact hr.isQuasiIso_app (f.app _ σ) (vertex_app hf (Fin.last 1) σ) (vertex_app hf 0 σ)

/-- The pull-back of a strictly unital cochain is strictly unital. -/
theorem IsStrictlyUnital.pullback (hr : r.IsStrictlyUnital) {f : S.space ⟶ T.space}
    (hf : ∀ x, T.base (f.app _ x) = S.base x) : (pullback f hf r).IsStrictlyUnital where
  edge x := by
    rw [pullback_app, app_congr r (SSet.σ_naturality_apply f 0 x)]
    exact hr.edge_app (f.app _ x) (hf x)
  higher n i σ := by
    refine app_eq_zero _ _ ?_
    rw [SSet.σ_naturality_apply]
    exact hr.higher n i _

end BundleCochain

open GradedBundle SmoothSimplicialSet BundleCochain

/-- A representation up to homotopy of the smooth simplicial set `S` on a graded vector bundle
(Definition 7.2). For the notion in the sense of sheaves and the comparison see `SheafRep` and
`SheafRep.isIsomorphism_toRepFunctor`. The trivial representation is `Rep.trivial`. -/
structure Rep (S : SmoothSimplicialSet.{u} I M) where
  /-- The graded vector bundle `V` on `M`. -/
  bundle : GradedBundle.{v} I M
  /-- The cochain `r = ∑_p r_p` with values in the endomorphisms of `V`. -/
  r : BundleCochain S bundle bundle
  /-- The cochain `r` is smooth. -/
  smooth : r.IsSmooth
  /-- The cochain `r` has the total degree one: the values on `p`-simplices have the internal degree
  `1 - p`. -/
  degree : r ∈ grade S bundle bundle 1
  /-- The Maurer–Cartan equation `δ r + r ⋆ r = 0`. -/
  maurerCartan : differential r + r ⋆ r = 0
  /-- Strict unitality: `r_1(s_0 x) = id`, and `r_p(s_i σ) = 0` for `p ≥ 2`. -/
  unital : r.IsStrictlyUnital
  /-- Each edge acts by a quasi-isomorphism from the fibre at its last vertex to the fibre at its
  first vertex. -/
  quasiIso : r.IsQuasiIsoOnEdges

namespace Rep

variable {S T R : SmoothSimplicialSet.{u} I M}

section LowDegrees

variable (A : Rep.{u, v} S)

/-- The internal differential `r_0(x)` on the fibre at the point `y` of the vertex `x`. -/
def internal (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) : A.bundle.Hom A.bundle y y :=
  A.r.atVertex x h

/-- The transport `r_1(σ)` along the edge `σ`, from the fibre at the last vertex to the fibre at the
first vertex. -/
def transport (σ : S.space _⦋1⦌) :
    A.bundle.Hom A.bundle (S.vertex (Fin.last 1) σ) (S.vertex 0 σ) := A.r.val 1 σ

/-- The Maurer–Cartan equation on vertices: the square of the internal differential is zero. -/
theorem internal_comp_internal (x : S.space _⦋0⦌) {y : M} (h : S.base x = y) :
    comp (A.internal x h) (A.internal x h) = 0 := by
  obtain rfl : S.vertex 0 x = y := (vertex_zero x).trans h
  have e : (A.r ⋆ A.r).val 0 x = 0 :=
    (zero_add _).symm.trans (congrArg (fun α => α.val 0 x) A.maurerCartan)
  rw [conv_val_of_mem_grade A.r A.degree, Raw.splits_zero_degree] at e
  simp only [Nat.cast_zero, mul_zero, koszul_zero, one_smul] at e
  rw [app_congr A.r (Raw.slice_full x)] at e
  exact e

/-- The Maurer–Cartan equation on edges: the transport along an edge commutes with the internal
differentials at the two vertices. -/
theorem internal_comp_transport (σ : S.space _⦋1⦌) :
    comp (A.internal (S.space.δ 1 σ) (base_face_one σ)) (A.transport σ) =
      comp (A.transport σ) (A.internal (S.space.δ 0 σ) (base_face_zero σ)) := by
  have e : (differential A.r).val 1 σ + (A.r ⋆ A.r).val 1 σ = 0 :=
    congrArg (fun α => α.val 1 σ) A.maurerCartan
  have h₀ : Prism.slice 0 0 (by omega) σ = S.space.δ 1 σ :=
    congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => S.space.map θ.op σ) (by ext j; fin_cases j; rfl)
  have h₁ : Prism.slice 1 0 (by omega) σ = S.space.δ 0 σ :=
    congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => S.space.map θ.op σ) (by ext j; fin_cases j; rfl)
  rw [differential_val_succ, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    conv_val_of_mem_grade A.r A.degree, Raw.splits_succ_left, Raw.splits_zero_degree] at e
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, sub_self, sub_zero, mul_one,
    koszul_zero, koszul_one, one_smul, neg_smul] at e
  rw [app_congr A.r h₀, app_congr A.r h₁, app_congr A.r (Raw.slice_full σ)] at e
  exact neg_add_eq_zero.mp e

end LowDegrees

section Differential

variable (A B : Rep.{u, v} S)

/-- The differential `D α = δ α + r_B ⋆ α - (-1)^m α ⋆ r_A` on the cochains `α` of total degree `m`
with values in the linear maps from the bundle of `A` to the bundle of `B`. -/
def D (m : ℤ) : BundleCochain S A.bundle B.bundle →ₗ[ℝ] BundleCochain S A.bundle B.bundle where
  toFun α := differential α + B.r ⋆ α - koszul m • (α ⋆ A.r)
  map_add' α β := by
    simp only [map_add, conv_add, add_conv, smul_add]
    abel
  map_smul' c α := by
    simp only [map_smul, conv_smul, smul_conv, smul_sub, smul_add, RingHom.id_apply,
      smul_comm c (koszul m)]

theorem D_apply (m : ℤ) (α : BundleCochain S A.bundle B.bundle) :
    D A B m α = differential α + B.r ⋆ α - koszul m • (α ⋆ A.r) := rfl

variable {A B} {C : Rep.{u, v} S} {m n : ℤ} {α : BundleCochain S A.bundle B.bundle}

/-- The differential `D` raises the total degree by one. -/
theorem D_mem_grade (hα : α ∈ grade S A.bundle B.bundle m) :
    D A B m α ∈ grade S A.bundle B.bundle (m + 1) := by
  refine Submodule.sub_mem _ (Submodule.add_mem _ (differential_mem_grade hα) ?_)
    (zsmul_mem (conv_mem_grade hα A.degree) _)
  rw [add_comm]
  exact conv_mem_grade B.degree hα

/-- The square of `D` is zero, because the Maurer–Cartan equation holds for both representations. -/
theorem D_D (hα : α ∈ grade S A.bundle B.bundle m) : D A B (m + 1) (D A B m α) = 0 := by
  rw [D_apply, D_apply, map_sub, map_add, map_zsmul, differential_differential,
    differential_conv B.degree, differential_conv hα,
    eq_neg_of_add_eq_zero_left B.maurerCartan, eq_neg_of_add_eq_zero_left A.maurerCartan]
  simp only [koszul_add_one, koszul_one, neg_smul, one_smul, conv_sub, sub_conv, conv_add,
    add_conv, conv_neg, neg_conv, conv_zsmul, zsmul_conv, conv_assoc, smul_sub, smul_add, smul_neg,
    neg_mul, koszul_sq, smul_smul]
  abel

/-- The Leibniz rule `D(β ⋆ α) = D β ⋆ α + (-1)^m β ⋆ D α` for `β` of total degree `m` and `α` of
total degree `n`. -/
theorem D_conv {β : BundleCochain S B.bundle C.bundle} (hβ : β ∈ grade S B.bundle C.bundle m)
    (α : BundleCochain S A.bundle B.bundle) :
    D A C (m + n) (β ⋆ α) = D B C m β ⋆ α + koszul m • (β ⋆ D A B n α) := by
  simp only [D_apply, differential_conv hβ, koszul_add, conv_sub, sub_conv, conv_add, add_conv,
    conv_zsmul, zsmul_conv, conv_assoc, smul_sub, smul_add, smul_smul]
  abel

variable (A) in
/-- The identity cochain is closed. -/
theorem D_one : D A A 0 1 = 0 := by
  rw [D_apply, differential_one, conv_one, one_conv, koszul_zero, one_smul, zero_add, sub_self]

/-- The differential `D` preserves the smooth cochains. -/
theorem isSmooth_D (m : ℤ) (hα : α.IsSmooth) : (D A B m α).IsSmooth :=
  Submodule.sub_mem (BundleCochain.smooth S _ _)
    (Submodule.add_mem _ hα.differential (B.smooth.conv hα))
    (zsmul_mem (hα.conv A.smooth) _)

end Differential

section Twisting

variable {ι : Type w} [Fintype ι] [DecidableEq ι] (A : ι → Rep.{u, v} S)

/-- The graded vector bundles of a family of representations. -/
abbrev bundles (a : ι) : GradedBundle.{v} I M := (A a).bundle

/-- The sum of the matrices of the cochains `r` of a finite family of representations. This is the
matrix of the cochain of the direct sum in block diagonal form. -/
def totalMatrix :
    Raw.Cochain S.space (Matrix (BlockIndex (bundles A)) (BlockIndex (bundles A)) ℝ) :=
  ∑ a, toMatrix (bundles A) a a (A a).r

theorem totalMatrix_mul {a b : ι} (α : BundleCochain S (bundles A a) (bundles A b)) :
    totalMatrix A * toMatrix (bundles A) a b α = toMatrix (bundles A) a b ((A b).r ⋆ α) := by
  rw [totalMatrix, Finset.sum_mul, Finset.sum_eq_single b]
  · exact (toMatrix_conv _ _).symm
  · exact fun c _ hc => toMatrix_mul_of_ne hc _ _
  · exact fun h => absurd (Finset.mem_univ b) h

theorem mul_totalMatrix {a b : ι} (α : BundleCochain S (bundles A a) (bundles A b)) :
    toMatrix (bundles A) a b α * totalMatrix A = toMatrix (bundles A) a b (α ⋆ (A a).r) := by
  rw [totalMatrix, Finset.mul_sum, Finset.sum_eq_single a]
  · exact (toMatrix_conv _ _).symm
  · exact fun c _ hc => toMatrix_mul_of_ne hc.symm _ _
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The twisting cochain with values in matrices of the direct sum of a finite family of
representations. -/
def twisting : TwistedPrism.Twisting
    (Raw.algebra S.space (Matrix (BlockIndex (bundles A)) (BlockIndex (bundles A)) ℝ)) where
  r := totalMatrix A
  degree := AddSubgroup.sum_mem _ fun a _ => toMatrix_mem_grade_iff.mpr (A a).degree
  mc := by
    change Raw.differential (totalMatrix A) + totalMatrix A * totalMatrix A = 0
    conv_lhs => enter [2, 2]; rw [totalMatrix]
    rw [Finset.mul_sum]
    conv_lhs => enter [1, 2]; rw [totalMatrix]
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [totalMatrix_mul, ← toMatrix_differential, ← map_add, (A a).maurerCartan, map_zero]

/-- The matrices of a finite family of representations form an admissible twisting cochain: the
coefficients are regular for the framed families, and the cochain is strictly unital. -/
theorem twisting_admissible : (S.framedPlots (bundles A)).Admissible (twisting A) where
  regular := (S.framedPlots (bundles A)).regular.sum_mem fun a _ =>
    isSmooth_iff_regular.mp (A a).smooth
  unit := by
    refine ⟨fun x => ?_, fun n i σ => ?_⟩
    · change (totalMatrix A).val 1 (S.space.σ 0 x) = 1
      rw [totalMatrix, Raw.Cochain.sum_val, ← sum_blockMatrix_idHom (bundles A) (S.base x)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← blockMatrix_app _ _ (vertex_constant_edge x _) (vertex_constant_edge x _)]
      exact congrArg _ ((A a).unital.edge x)
    · change (totalMatrix A).val (n + 2) (S.space.σ i σ) = 0
      rw [totalMatrix, Raw.Cochain.sum_val]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [toMatrix_val, (A a).unital.higher, map_zero]

/-- The matrix of `D α` is the twisted differential of the matrix of `α`. -/
theorem toMatrix_D {a b : ι} (m : ℤ) (α : BundleCochain S (bundles A a) (bundles A b)) :
    toMatrix (bundles A) a b (D (A a) (A b) m α) =
      (Raw.algebra S.space (Matrix (BlockIndex (bundles A)) (BlockIndex (bundles A)) ℝ)).D
        (twisting A) (twisting A) m (toMatrix (bundles A) a b α) := by
  refine Eq.trans ?_ (TwistedPrism.Cochains.D_apply ..).symm
  change _ = Raw.differential _ + totalMatrix A * _ - koszul m • (_ * totalMatrix A)
  rw [totalMatrix_mul, mul_totalMatrix, ← toMatrix_differential, D_apply, map_sub, map_add,
    map_zsmul]

private theorem family_isNormalized_D {a b : ι} {m : ℤ}
    {α : BundleCochain S (bundles A a) (bundles A b)} (hα : α ∈ grade S _ _ m)
    (hn : α.IsNormalized) : (D (A a) (A b) m α).IsNormalized := by
  refine (toMatrix_mem_normalized_iff (V := bundles A) (a := a) (b := b)).mp ?_
  rw [toMatrix_D]
  exact Raw.normalized_stable (twisting_admissible A).unit (twisting_admissible A).unit
    (toMatrix_mem_grade_iff.mpr hα) (toMatrix_mem_normalized_iff.mpr hn)

end Twisting

section Complex

variable {A B C : Rep.{u, v} S} {m n : ℤ} {α : BundleCochain S A.bundle B.bundle}

/-- The differential `D` preserves the normalized cochains, because the cochains `r` of the two
representations are strictly unital. -/
theorem isNormalized_D (hα : α ∈ grade S A.bundle B.bundle m) (hn : α.IsNormalized) :
    (D A B m α).IsNormalized :=
  family_isNormalized_D (fun b : Bool => cond b B A) (a := false) (b := true) hα hn

/-- The differential `D` maps the smooth normalized cochains of total degree `m` to such cochains of
total degree `m + 1`. -/
theorem D_mem_morphisms (hα : α ∈ morphisms S A.bundle B.bundle m) :
    D A B m α ∈ morphisms S A.bundle B.bundle (m + 1) :=
  mem_morphisms.mpr ⟨isSmooth_D m hα.1.1, isNormalized_D hα.2 hα.1.2, D_mem_grade hα.2⟩

variable (A B) in
/-- The complex of morphisms from `A` to `B`. In degree `m` it consists of the smooth normalized
cochains of total degree `m` with values in the linear maps from the bundle of `A` to the bundle of
`B`. Its differential is `D α = δ α + r_B ⋆ α - (-1)^m α ⋆ r_A`. -/
def homComplex : CochainComplex (ModuleCat.{max u v} ℝ) ℤ where
  X m := ModuleCat.of ℝ (morphisms S A.bundle B.bundle m)
  d m n := if h : m + 1 = n then ModuleCat.ofHom
    ((D A B m).restrict fun _ hα => h ▸ D_mem_morphisms hα) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    obtain rfl : i + 1 = j := hij
    obtain rfl : i + 1 + 1 = k := hjk
    rw [dite_eq_left rfl, dite_eq_left rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext (D_D α.2.2))

/-- The differential of the complex of morphisms is `D`. -/
theorem homComplex_d_apply (h : m + 1 = n) (α : (homComplex A B).X m) :
    ((homComplex A B).d m n α).1 = D A B m α.1 := by
  change ((if h : m + 1 = n then ModuleCat.ofHom
    ((D A B m).restrict fun _ hα => h ▸ D_mem_morphisms hα) else 0 :
      ModuleCat.of ℝ (morphisms S A.bundle B.bundle m) ⟶
        ModuleCat.of ℝ (morphisms S A.bundle B.bundle n)) α).1 = _
  rw [dite_eq_left h]
  rfl

/-- The representations up to homotopy of `S` form a dg category over `ℝ`. The composition is the
product `⋆` of cochains, and the identity morphisms are the identity cochains. -/
instance : DGCategory.{max u v} ℝ (Rep.{u, v} S) where
  homComplex := homComplex
  comp {A B C m n l} h := LinearMap.mk₂ ℝ
    (fun (β : morphisms S B.bundle C.bundle m) (α : morphisms S A.bundle B.bundle n) =>
      (⟨β.1 ⋆ α.1, h ▸ conv_mem_morphisms β.2 α.2⟩ : morphisms S A.bundle C.bundle l))
    (fun _ _ _ => Subtype.ext (add_conv _ _ _)) (fun _ _ _ => Subtype.ext (smul_conv _ _ _))
    (fun _ _ _ => Subtype.ext (conv_add _ _ _)) (fun _ _ _ => Subtype.ext (conv_smul _ _ _))
  one _ := (⟨1, one_mem_morphisms⟩ : morphisms S _ _ 0)
  assoc _ _ _ := Subtype.ext (conv_assoc _ _ _)
  one_comp _ := Subtype.ext (one_conv _)
  comp_one _ := Subtype.ext (conv_one _)
  leibniz {A B C m n} β α := by
    refine Subtype.ext ((homComplex_d_apply rfl _).trans ((D_conv β.2.2 α.1).trans ?_))
    exact congrArg₂ (fun x y => x ⋆ α.1 + koszul m • (β.1 ⋆ y)) (homComplex_d_apply rfl β).symm
      (homComplex_d_apply rfl α).symm

end Complex

section Pullback

variable (f : S ⟶ T)

/-- The pull-back `f^* A` of a representation `A` of `T` along a morphism `f : S → T` of smooth
simplicial sets over `M`. It has the same graded vector bundle as `A`, and its cochain is `f^* r_A`.
-/
abbrev pullback (A : Rep.{u, v} T) : Rep.{u, v} S where
  bundle := A.bundle
  r := BundleCochain.pullback f.map f.base_map A.r
  smooth := A.smooth.pullback f
  degree := pullback_mem_grade _ _ A.degree
  maurerCartan := by
    rw [← pullback_differential, ← pullback_conv, ← map_add, A.maurerCartan, map_zero]
  unital := A.unital.pullback f.base_map
  quasiIso := A.quasiIso.pullback f.base_map

variable {A B : Rep.{u, v} T}

/-- The pull-back of cochains is compatible with the twisted differentials. -/
theorem pullback_D (m : ℤ) (α : BundleCochain T A.bundle B.bundle) :
    BundleCochain.pullback f.map f.base_map (D A B m α) =
      D (pullback f A) (pullback f B) m (BundleCochain.pullback f.map f.base_map α) := by
  rw [D_apply, map_sub, map_add, map_zsmul, pullback_differential, pullback_conv, pullback_conv]
  rfl

/-- The pull-back `f^*` as a dg functor from the representations of `T` to the representations of
`S`. -/
def pullbackFunctor : DGFunctor ℝ (Rep.{u, v} T) (Rep.{u, v} S) where
  obj := pullback f
  map A B :=
    { f := fun m => ModuleCat.ofHom ((BundleCochain.pullback f.map f.base_map).restrict
        fun _ hα => pullback_mem_morphisms f hα)
      comm' := by
        rintro m _ rfl
        refine ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext ?_)
        refine (homComplex_d_apply rfl _).trans ((pullback_D f m α.1).symm.trans ?_)
        exact congrArg _ (homComplex_d_apply rfl α).symm }
  map_one _ := Subtype.ext (pullback_one f.map f.base_map)
  map_comp _ _ _ := Subtype.ext (pullback_conv f.map f.base_map _ _)

@[simp] theorem pullbackFunctor_obj (A : Rep.{u, v} T) :
    (pullbackFunctor f).obj A = pullback f A := rfl

theorem pullbackFunctor_map_apply {m : ℤ} (α : (DGCategory.homComplex ℝ A B).X m) :
    (((pullbackFunctor f).map A B).f m α).1 = BundleCochain.pullback f.map f.base_map α.1 := rfl

/-- The pull-back along the identity is the identity functor. -/
theorem pullbackFunctor_id :
    pullbackFunctor (𝟙 S) = DGFunctor.id ℝ (Rep.{u, v} S) :=
  DGFunctor.ext_of_heq (fun _ => rfl) fun _ _ _ _ => HEq.rfl

/-- Two representations on the same graded bundle are equal if their cochains `r` are equal. -/
private theorem mk_congr {V : GradedBundle.{v} I M} {r r' : BundleCochain S V V} (h : r = r')
    (h₁ : r.IsSmooth) (h₂ : r ∈ grade S V V 1) (h₃ : differential r + r ⋆ r = 0)
    (h₄ : r.IsStrictlyUnital) (h₅ : r.IsQuasiIsoOnEdges) :
    (⟨V, r, h₁, h₂, h₃, h₄, h₅⟩ : Rep.{u, v} S) =
      ⟨V, r', h ▸ h₁, h ▸ h₂, h ▸ h₃, h ▸ h₄, h ▸ h₅⟩ := by
  subst h
  rfl

/-- The pull-back of representations along a composition. -/
theorem pullback_comp (g : T ⟶ R) (A : Rep.{u, v} R) :
    pullback (f ≫ g) A = pullback f (pullback g A) :=
  mk_congr (BundleCochain.pullback_comp f.map f.base_map g.map g.base_map A.r) _ _ _ _ _

/-- The pull-back along a composition is the composition of the pull-backs. -/
theorem pullbackFunctor_comp (g : T ⟶ R) :
    (pullbackFunctor (f ≫ g) : DGFunctor ℝ (Rep.{u, v} R) (Rep.{u, v} S)) =
      (pullbackFunctor g).comp (pullbackFunctor f) :=
  DGFunctor.ext_of_heq (pullback_comp f g) fun _ _ _ α =>
    heq_of_eq (Subtype.ext
      (BundleCochain.pullback_comp f.map f.base_map g.map g.base_map α.1))

end Pullback

end Rep

end GlobalResolutions
