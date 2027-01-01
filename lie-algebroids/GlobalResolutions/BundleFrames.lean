module

public import GlobalResolutions.BundleMatrices
public import GlobalResolutions.MatrixComparison

/-!
# Smooth cochains with values in graded bundles and regular matrices

Let `V` be a finite family of graded vector bundles on `M`. The matrices of a cochain with values in
the linear maps between these bundles are written in bases of the fibres which in general do not
depend continuously on the point of `M`. So the entries of the matrices of a smooth cochain need not
be smooth along a smooth family of simplices. They become smooth after a change of the bases at the
two end points of the simplices.

A framed family of `n`-simplices consists of a smooth family `x` of simplices, with parameters `t`
in an open subset `U` of some `ℝ^d`, and of points `y_0, …, y_n` of `M` such that the vertex
`v_j (x t)` lies in the domains of the trivializations of the bundles at `y_j`, for all `t` and `j`.
Let `g_j t` be the matrix which expresses the coordinates in these trivializations in terms of the
coordinates in the chosen bases at `v_j (x t)`. It is invertible, block diagonal and of degree zero.
These data are closed under simplicial operators, so they are plots with frames in the sense of
`Raw.Plots`. A cochain is smooth if and only if its matrices `z` are regular for these plots. This
means that for all framed families the entries of the matrices `g_0 t * z (x t) * (g_n t)⁻¹` are
smooth functions on `U`.

## Main definitions

* `Raw.OpenChart.restrict`: the restriction of a chart to an open subset of its domain.
* `GradedBundle.frameChange`, `GradedBundle.frameUnit`: the changes of the frames of the fibres of
  all bundles at a point, as a matrix and as an invertible matrix.
* `SmoothSimplicialSet.framedPlots`: the framed families.

## Main results

* `BundleCochain.isSmooth_iff_regular`: smoothness of a cochain is regularity of its matrices.
* `SmoothSimplicialSet.framedPlots_maps`, `SmoothSimplicialSet.framedPlots_cylinder`: morphisms of
  smooth simplicial sets over `M`, and smooth homotopies over `M`, preserve the framed families.
* `Raw.mem_smoothMatrices_iff`, `contMDiffAt_iff_repr`,
  `GradedBundle.contMDiffAt_matrixAt_idHom`: smoothness of a family of linear maps in terms of the
  entries of its matrices, and the smoothness of the changes of frames.
-/

@[expose] public section

open Bundle CategoryTheory
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Raw (OpenChart)

universe u v w

namespace Raw

/-- A family of matrices on an open subset of `ℝ^d` belongs to the smooth matrices if and only if
its entries are smooth functions. -/
theorem mem_smoothMatrices_iff {J : Type*} [Fintype J] [DecidableEq J] {U : OpenChart}
    {a : U.domain → Matrix J J ℝ} : a ∈ smoothMatrices J U ↔
      ∀ i j, ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, ℝ) ∞ fun t => a t i j := by
  constructor
  · rintro ⟨b, hb, hs⟩ i j t
    have h : ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => b t i j) (t : Fin U.dim → ℝ) :=
      contMDiffAt_iff_contDiffAt.mpr ((hs i j).contDiffAt (U.isOpen.mem_nhds t.2))
    refine (contMDiffAt_subtype_iff (U := U.opens) (x := t) |>.mpr h).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    exact congrFun (congrFun (hb t).symm i) j
  · intro h
    classical
    refine ⟨fun t => if ht : t ∈ U.domain then a ⟨t, ht⟩ else 0, fun t => dite_eq_left t.2,
      fun i j t ht => ContDiffAt.contDiffWithinAt ?_⟩
    refine contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff (U := U.opens) (x := ⟨t, ht⟩)
      |>.mp ((h i j ⟨t, ht⟩).congr_of_eventuallyEq (.of_forall fun s => ?_)))
    exact congrFun (congrFun (dite_eq_left (c := (s : Fin U.dim → ℝ) ∈ U.domain) s.2) i) j

namespace OpenChart

variable (U : OpenChart) (W : Set U.domain) (hW : IsOpen W)

/-- The restriction of a chart to an open subset of its domain. -/
def restrict : OpenChart where
  dim := U.dim
  domain := Subtype.val '' W
  isOpen := U.isOpen.isOpenMap_subtypeVal W hW

theorem restrict_le : (U.restrict W hW).opens ≤ U.opens := by
  rintro _ ⟨t, _, rfl⟩
  exact t.2

/-- The inclusion of the domain of the restricted chart. -/
def inclusion : (U.restrict W hW).domain → U.domain :=
  TopologicalSpace.Opens.inclusion (U.restrict_le W hW)

theorem inclusion_mem (t : (U.restrict W hW).domain) : U.inclusion W hW t ∈ W := by
  obtain ⟨_, s, hs, rfl⟩ := t
  exact hs

theorem contMDiff_inclusion : ContMDiff 𝓘(ℝ, Fin (U.restrict W hW).dim → ℝ)
    𝓘(ℝ, Fin U.dim → ℝ) ∞ (U.inclusion W hW) :=
  _root_.contMDiff_inclusion (U.restrict_le W hW)

/-- Smoothness at a point can be tested on the restriction to an open neighbourhood. -/
theorem contMDiffAt_comp_inclusion_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : U.domain → N} {t : (U.restrict W hW).domain} :
    ContMDiffAt 𝓘(ℝ, Fin (U.restrict W hW).dim → ℝ) I' ∞ (fun s => f (U.inclusion W hW s)) t ↔
      ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) I' ∞ f (U.inclusion W hW t) :=
  ((contDiffWithinAt_localInvariantProp ∞).liftPropAt_iff_comp_inclusion
    (U.restrict_le W hW) f t).symm

end OpenChart

end Raw

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {t₀ : N}

/-- A family of linear maps between finite-dimensional spaces is smooth if and only if the entries
of its matrices in two fixed bases are smooth. -/
theorem contMDiffAt_iff_repr {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {κ κ' : Type*} [Fintype κ] [Fintype κ'] (b : Module.Basis κ ℝ F) (b' : Module.Basis κ' ℝ F')
    {φ : N → F →L[ℝ] F'} : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F') ∞ φ t₀ ↔
      ∀ k l, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun t => b'.repr (φ t (b l)) k) t₀ := by
  constructor
  · intro h k l
    exact (LinearMap.toContinuousLinearMap (b'.coord k)).contMDiffAt.comp t₀
      (h.clm_apply contMDiffAt_const)
  · intro h
    have hs : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F') ∞ (fun t => ∑ k, ∑ l, b'.repr (φ t (b l)) k •
        (LinearMap.toContinuousLinearMap (b.coord l)).smulRight (b' k)) t₀ :=
      ContMDiffAt.sum fun k _ => ContMDiffAt.sum fun l _ => (h k l).smul contMDiffAt_const
    refine hs.congr_of_eventuallyEq (.of_forall fun t => ?_)
    refine ContinuousLinearMap.coe_injective (b.ext fun l => ?_)
    classical
    simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [Module.Basis.sum_repr]

/-- The product of two families of matrices with smooth entries has smooth entries. -/
theorem contMDiffAt_mul_apply {κ κ' κ'' : Type*} [Fintype κ'] {A : N → Matrix κ κ' ℝ}
    {B : N → Matrix κ' κ'' ℝ} (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun t => A t i j) t₀)
    (hB : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun t => B t i j) t₀) (i : κ) (k : κ'') :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun t => (A t * B t) i k) t₀ := by
  simp only [Matrix.mul_apply]
  exact ContMDiffAt.sum fun j _ => (hA i j).smul (hB j k)

end Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace GradedBundle

section Change

variable {V W : GradedBundle.{v} I M} {y z : M}

theorem matrixAt_idHom_of_ne {y₀ y₁ : M} {s t : V.FrameIndex} (h : s.1 ≠ t.1) :
    matrixAt y₀ y₁ (V.idHom y) s t = 0 := by
  rw [matrixAt_apply, idHom, Pi.single_eq_of_ne h, _root_.zero_apply, map_zero]

/-- The matrix of a linear map in other frames is obtained by multiplication with the changes of
frames at the two end points. -/
theorem matrixAt_change {y₀ y₁ z₀ z₁ : M} (hy : y ∈ V.domain y₀) (hz : z ∈ W.domain z₀)
    (f : V.Hom W y z) : matrixAt y₁ z₁ f =
      matrixAt z₀ z₁ (W.idHom z) * matrixAt y₀ z₀ f * matrixAt y₁ y₀ (V.idHom y) := by
  rw [← matrixAt_comp hz, ← matrixAt_comp hy, idHom_comp, comp_idHom]

/-- The change between the frames of the fibre `V_y` which are given by the trivializations at `y₀`
and at `y₁` depends smoothly on `y`. -/
theorem contMDiffAt_matrixAt_idHom {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {h : N → M} {t₀ : N} (hh : ContMDiffAt I' I ∞ h t₀)
    {y₀ y₁ : M} (h₀ : h t₀ ∈ V.domain y₀) (h₁ : h t₀ ∈ V.domain y₁) (s t : V.FrameIndex) :
    ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ (fun u => matrixAt y₀ y₁ (V.idHom (h u)) s t) t₀ := by
  by_cases hst : s.1 = t.1
  · obtain ⟨j, k⟩ := s
    obtain ⟨i, l⟩ := t
    obtain rfl : j = i := hst
    refine (contMDiffAt_iff_repr (V.modelBasis j) (V.modelBasis j) |>.mp
      (hh.coordChangeL (h₀ j) (h₁ j)) k l).congr_of_eventuallyEq ?_
    filter_upwards [hh.continuousAt.eventually_mem
      (((V.isOpen_domain y₀).inter (V.isOpen_domain y₁)).mem_nhds ⟨h₀, h₁⟩)] with u hu
    rw [matrixAt_apply, idHom, Pi.single_eq_same, ContinuousLinearMap.id_apply]
    change (V.modelBasis j).repr ((trivializationAt (V.Model j) (V.Fiber j) y₁)
      |>.continuousLinearMapAt ℝ (h u) ((trivializationAt (V.Model j) (V.Fiber j) y₀)
        |>.symmL ℝ (h u) (V.modelBasis j l))) k = _
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (hu.2 j),
      Trivialization.symmL_apply _ (hu.1 j)]
    exact congrArg (fun v => (V.modelBasis j).repr v k)
      (Trivialization.coordChangeL_apply (R := ℝ) _ _ ⟨hu.1 j, hu.2 j⟩ _).symm
  · simp only [matrixAt_idHom_of_ne hst]
    exact contMDiffAt_const

end Change

section FrameChange

variable {ι : Type w} (V : ι → GradedBundle.{v} I M)

/-- The set of the points at which the trivializations at `y₀` of all bundles of all graded bundles
of the family are defined. -/
def familyDomain (y₀ : M) : Set M := {y | ∀ c, y ∈ (V c).domain y₀}

theorem mem_familyDomain_self (y : M) : y ∈ familyDomain V y := fun c => (V c).mem_domain_self y

theorem isOpen_familyDomain [Finite ι] (y₀ : M) : IsOpen (familyDomain V y₀) := by
  simp only [familyDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun c => (V c).isOpen_domain y₀

variable [Fintype ι] [DecidableEq ι]

/-- The change of the frames of the fibres at `y`. This matrix maps the coordinates in the frames
which are given by the trivializations at `y₀` to the coordinates in the frames which are given by
the trivializations at `y₁`. -/
def frameChange (y₀ y₁ y : M) : Matrix (BlockIndex V) (BlockIndex V) ℝ :=
  ∑ c, blockMatrix V c c y₀ y₁ ((V c).idHom y)

variable {V} {a b : ι} {y₀ y₁ y₂ z₀ z₁ y z : M}

/-- The block of a graded bundle in the change of frames is the matrix of the identity map. -/
theorem frameChange_apply (s t : (V a).FrameIndex) :
    frameChange V y₀ y₁ y ⟨a, s⟩ ⟨a, t⟩ = matrixAt y₀ y₁ ((V a).idHom y) s t := by
  rw [frameChange, Matrix.sum_apply, Finset.sum_eq_single a]
  · exact blockMatrix_apply _ s t
  · exact fun c _ hc => blockMatrix_apply_of_ne _ (Or.inl hc.symm)
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The change of frames is block diagonal. -/
theorem frameChange_apply_of_ne {s t : BlockIndex V} (h : s.1 ≠ t.1) :
    frameChange V y₀ y₁ y s t = 0 := by
  rw [frameChange, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun c _ => blockMatrix_apply_of_ne _ ?_
  by_cases hc : s.1 = c
  · exact Or.inr fun ht => h (hc.trans ht.symm)
  · exact Or.inl hc

/-- The change of frames has the internal degree zero. -/
theorem frameChange_mem_grade : frameChange V y₀ y₁ y ∈ Raw.Coeff.grade 0 := by
  intro s t hst
  by_cases h : s.1 = t.1
  · obtain ⟨c, s⟩ := s
    obtain ⟨c', t⟩ := t
    obtain rfl : c = c' := h
    rw [frameChange_apply]
    exact matrixAt_idHom_of_ne fun h => hst (sub_eq_zero.mpr (congrArg (V c).degree h))
  · exact frameChange_apply_of_ne h

/-- A change of frames at the target of a linear map. -/
theorem frameChange_mul_blockMatrix (hz : z ∈ familyDomain V z₀) (f : (V a).Hom (V b) y z) :
    frameChange V z₀ z₁ z * blockMatrix V a b y₀ z₀ f = blockMatrix V a b y₀ z₁ f := by
  rw [frameChange, Finset.sum_mul, Finset.sum_eq_single b]
  · rw [← blockMatrix_comp (hz b), idHom_comp]
  · exact fun c _ hc => blockAt_mul_of_ne hc _ _
  · exact fun h => absurd (Finset.mem_univ b) h

/-- A change of frames at the source of a linear map. -/
theorem blockMatrix_mul_frameChange (hy : y ∈ familyDomain V y₀) (f : (V a).Hom (V b) y z) :
    blockMatrix V a b y₀ z₀ f * frameChange V y₁ y₀ y = blockMatrix V a b y₁ z₀ f := by
  rw [frameChange, Finset.mul_sum, Finset.sum_eq_single a]
  · rw [← blockMatrix_comp (hy a), comp_idHom]
  · exact fun c _ hc => blockAt_mul_of_ne hc.symm _ _
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The composition of two changes of frames is a change of frames. -/
theorem frameChange_mul (hy : y ∈ familyDomain V y₁) :
    frameChange V y₁ y₂ y * frameChange V y₀ y₁ y = frameChange V y₀ y₂ y := by
  conv_lhs => rw [frameChange.eq_def V y₀ y₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => frameChange_mul_blockMatrix hy _

/-- The change from a frame to itself is the identity matrix. -/
theorem frameChange_self (hy : y ∈ familyDomain V y₀) : frameChange V y₀ y₀ y = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) sum_blockAt_one
  rw [blockMatrix_eq, matrixAt_idHom (hy c)]

variable (V) in
/-- The invertible matrix which expresses the coordinates of the fibres at `y` in the
trivializations at `y₀` in terms of the coordinates in the chosen bases at `y`. -/
def frameUnit (h : y ∈ familyDomain V y₀) : (Matrix (BlockIndex V) (BlockIndex V) ℝ)ˣ where
  val := frameChange V y y₀ y
  inv := frameChange V y₀ y y
  val_inv := (frameChange_mul (mem_familyDomain_self V y)).trans (frameChange_self h)
  inv_val := (frameChange_mul h).trans (frameChange_self (mem_familyDomain_self V y))

/-- The changes of frames at the two end points turn the matrix of a linear map in the chosen bases
into its matrix in the trivializations at the given points. -/
theorem coords_blockMatrix (hy : y ∈ familyDomain V y₀)
    {g h : (Matrix (BlockIndex V) (BlockIndex V) ℝ)ˣ}
    (hg : (g : Matrix (BlockIndex V) (BlockIndex V) ℝ) = frameChange V z z₀ z)
    (hh : (h : Matrix (BlockIndex V) (BlockIndex V) ℝ) = frameChange V y y₀ y)
    (f : (V a).Hom (V b) y z) :
    Raw.Plots.coords g h (blockMatrix V a b y z f) = blockMatrix V a b y₀ z₀ f := by
  rw [Raw.Plots.coords_apply, hg, frameChange_mul_blockMatrix (mem_familyDomain_self V z),
    Units.mul_inv_eq_iff_eq_mul, hh, blockMatrix_mul_frameChange hy]

end FrameChange

end GradedBundle

open GradedBundle

namespace SmoothSimplicialSet

variable {S T : SmoothSimplicialSet.{u} I M} {ι : Type w} [Fintype ι] [DecidableEq ι]
  (V : ι → GradedBundle.{v} I M)

variable (S) in
/-- The framed families of simplices of `S`, for a finite family `V` of graded bundles. A framed
family of `n`-simplices consists of a smooth family `x` with parameters `t ∈ U` and of invertible
matrices `g_j t` such that there are points `y_0, …, y_n` of `M` with the following properties. The
vertex `v_j (x t)` lies in the domains of the trivializations of all bundles at `y_j`, and the
matrix `g_j t` expresses the coordinates of the fibres at `v_j (x t)` in these trivializations in
terms of the coordinates in the chosen bases at `v_j (x t)`. -/
def framedPlots : Raw.Plots.MatrixPlots (weight V) S.space :=
  letI := Raw.matrixCoeff ℝ (weight V)
  { family := fun U n x g => S.IsSmooth (U := U) x ∧ ∃ y : Fin (n + 1) → M, ∀ j t,
      S.vertex j (x t) ∈ familyDomain V (y j) ∧
        (g j t : Matrix (BlockIndex V) (BlockIndex V) ℝ) =
          frameChange V (S.vertex j (x t)) (y j) (S.vertex j (x t))
    degree := by
      rintro U n x g ⟨-, y, h⟩ j t
      rw [(h j t).2]
      exact frameChange_mem_grade
    restrict := by
      rintro U n x g ⟨hx, y, h⟩ m θ
      refine ⟨S.smooth_map hx θ, fun j => y (θ.toOrderHom j), fun j t => ?_⟩
      rw [vertex_map]
      exact h _ t }

variable {V}

theorem framedPlots_family_iff {U : OpenChart} {n : ℕ} {x : U.domain → S.space _⦋n⦌}
    {g : Fin (n + 1) → U.domain → (Matrix (BlockIndex V) (BlockIndex V) ℝ)ˣ} :
    (S.framedPlots V).family U n x g ↔ S.IsSmooth x ∧ ∃ y : Fin (n + 1) → M, ∀ j t,
      S.vertex j (x t) ∈ familyDomain V (y j) ∧
        (g j t : Matrix (BlockIndex V) (BlockIndex V) ℝ) =
          frameChange V (S.vertex j (x t)) (y j) (S.vertex j (x t)) := Iff.rfl

/-- A map between simplices which preserves the smooth families and the vertices maps framed
families to framed families with the same matrices. -/
theorem framedPlots_family_comp {n : ℕ} {F : S.space _⦋n⦌ → T.space _⦋n⦌}
    (hs : ∀ {U : OpenChart} {x : U.domain → S.space _⦋n⦌}, S.IsSmooth x →
      T.IsSmooth fun t => F (x t))
    (hv : ∀ j σ, T.vertex j (F σ) = S.vertex j σ) {U : OpenChart} {x : U.domain → S.space _⦋n⦌}
    {g : Fin (n + 1) → U.domain → (Matrix (BlockIndex V) (BlockIndex V) ℝ)ˣ}
    (h : (S.framedPlots V).family U n x g) :
    (T.framedPlots V).family U n (fun t => F (x t)) g := by
  obtain ⟨hx, y, h⟩ := h
  refine ⟨hs hx, y, fun j t => ?_⟩
  rw [hv]
  exact h j t

/-- A morphism of smooth simplicial sets over `M` maps framed families to framed families. -/
theorem framedPlots_maps (f : S ⟶ T) :
    Raw.Plots.Maps (S.framedPlots V) (T.framedPlots V) f.map :=
  fun _ _ _ _ h => framedPlots_family_comp f.smooth (vertex_app f.base_map) h

/-- Let `H` be a simplicial homotopy such that for each fixed simplex `τ` of `Δ[1]` the map
`x ↦ H(x, τ)` preserves the smooth families and the vertices. Then these maps preserve the framed
families. -/
theorem framedPlots_cylinder {f g : S.space ⟶ T.space} {H : SSet.Homotopy f g}
    (hs : ∀ {U : OpenChart} {n : ℕ} (τ : Δ[1] _⦋n⦌) {x : U.domain → S.space _⦋n⦌}, S.IsSmooth x →
      T.IsSmooth fun t => H.h.app _ (x t, τ))
    (hv : ∀ {n : ℕ} (τ : Δ[1] _⦋n⦌) (j : Fin (n + 1)) (σ : S.space _⦋n⦌),
      T.vertex j (H.h.app _ (σ, τ)) = S.vertex j σ) :
    Raw.Plots.Cylinder (S.framedPlots V) (T.framedPlots V) H :=
  fun _ _ _ _ h τ => framedPlots_family_comp (F := fun σ => H.h.app _ (σ, τ)) (hs τ) (hv τ) h

end SmoothSimplicialSet

namespace BundleCochain

open SmoothSimplicialSet

variable {S : SmoothSimplicialSet.{u} I M}

section Trivializations

variable {V W : GradedBundle.{v} I M} {α : BundleCochain S V W}

/-- A cochain is smooth if and only if the entries of its matrices are smooth near each parameter
`t₀`, when they are written in the trivializations at the vertices of the simplex `x t₀`. -/
theorem isSmooth_iff_matrixAt : α.IsSmooth ↔
    ∀ ⦃U : OpenChart⦄ ⦃n : ℕ⦄ ⦃x : U.domain → S.space _⦋n⦌⦄, S.IsSmooth x →
      ∀ t₀ s t', ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, ℝ) ∞ (fun t =>
        matrixAt (S.vertex (Fin.last n) (x t₀)) (S.vertex 0 (x t₀)) (α.val n (x t)) s t') t₀ := by
  constructor
  · rintro h U n x hx t₀ ⟨j, k⟩ ⟨i, l⟩
    exact (contMDiffAt_iff_repr (V.modelBasis i) (W.modelBasis j)).mp (h hx t₀ j i) k l
  · intro h U n x hx t₀ j i
    exact (contMDiffAt_iff_repr (V.modelBasis i) (W.modelBasis j)).mpr fun k l =>
      h hx t₀ ⟨j, k⟩ ⟨i, l⟩

/-- The matrices of a smooth cochain, written in the trivializations at arbitrary points of `M`,
depend smoothly on the parameters of a smooth family, as long as the vertices of the simplices lie
in the domains of these trivializations. -/
theorem IsSmooth.contMDiffAt_matrixAt (hα : α.IsSmooth) {U : OpenChart} {n : ℕ}
    {x : U.domain → S.space _⦋n⦌} (hx : S.IsSmooth x) {t₀ : U.domain} {y₀ z₀ : M}
    (hy : S.vertex (Fin.last n) (x t₀) ∈ V.domain y₀) (hz : S.vertex 0 (x t₀) ∈ W.domain z₀)
    (s : W.FrameIndex) (t' : V.FrameIndex) :
    ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t => matrixAt y₀ z₀ (α.val n (x t)) s t') t₀ := by
  have hv := contMDiff_vertex hx (Fin.last n) t₀
  have hw := contMDiff_vertex hx 0 t₀
  refine (contMDiffAt_mul_apply (contMDiffAt_mul_apply
    (contMDiffAt_matrixAt_idHom hw (W.mem_domain_self _) hz) (isSmooth_iff_matrixAt.mp hα hx t₀))
    (contMDiffAt_matrixAt_idHom hv hy (V.mem_domain_self _)) s t').congr_of_eventuallyEq ?_
  filter_upwards [hv.continuousAt.eventually_mem
      ((V.isOpen_domain _).mem_nhds (V.mem_domain_self _)),
    hw.continuousAt.eventually_mem ((W.isOpen_domain _).mem_nhds (W.mem_domain_self _))] with t h h'
  exact congrFun (congrFun (matrixAt_change h h' _) s) t'

end Trivializations

variable {ι : Type w} [Fintype ι] [DecidableEq ι] {V : ι → GradedBundle.{v} I M} {a b : ι}

/-- The matrix of the value of a cochain on a simplex, after the change of frames at the two end
points of the simplex, is its matrix in the trivializations at the given points. -/
theorem coords_toMatrix {n : ℕ} {σ : S.space _⦋n⦌} {y₀ z₀ : M}
    (hy : S.vertex (Fin.last n) σ ∈ familyDomain V y₀)
    {g h : (Matrix (BlockIndex V) (BlockIndex V) ℝ)ˣ}
    (hg : (g : Matrix (BlockIndex V) (BlockIndex V) ℝ) =
      frameChange V (S.vertex 0 σ) z₀ (S.vertex 0 σ))
    (hh : (h : Matrix (BlockIndex V) (BlockIndex V) ℝ) =
      frameChange V (S.vertex (Fin.last n) σ) y₀ (S.vertex (Fin.last n) σ))
    (α : BundleCochain S (V a) (V b)) :
    Raw.Plots.coords g h ((toMatrix V a b α).val n σ) = blockMatrix V a b y₀ z₀ (α.val n σ) :=
  coords_blockMatrix hy hg hh _

/-- A cochain with values in graded bundles is smooth if and only if its matrices are regular for
the framed families. This means that the entries of the matrices become smooth functions after the
changes of frames at the two end points of the simplices. -/
theorem isSmooth_iff_regular {α : BundleCochain S (V a) (V b)} :
    α.IsSmooth ↔ Raw.Plots.Regular (S.framedPlots V) (toMatrix V a b α) := by
  constructor
  · rintro h (U : OpenChart) n x g ⟨hx, y, hg⟩
    refine Raw.mem_smoothMatrices_iff.mpr fun s t' => ?_
    have e (t : U.domain) : Raw.Plots.coords (g 0 t) (g (Fin.last n) t)
        ((toMatrix V a b α).val n (x t)) =
          blockMatrix V a b (y (Fin.last n)) (y 0) (α.val n (x t)) :=
      coords_toMatrix (hg _ t).1 (hg _ t).2 (hg _ t).2 α
    simp only [e]
    intro t₀
    by_cases hst : s.1 = b ∧ t'.1 = a
    · obtain ⟨b', s⟩ := s
      obtain ⟨a', t'⟩ := t'
      obtain ⟨rfl, rfl⟩ := hst
      simp only [blockMatrix_apply]
      exact h.contMDiffAt_matrixAt hx ((hg _ t₀).1 _) ((hg _ t₀).1 _) s t'
    · simp only [blockMatrix_apply_of_ne _ (not_and_or.mp hst)]
      exact contMDiffAt_const
  · intro h
    rw [isSmooth_iff_matrixAt]
    intro U n x hx t₀ s t'
    let W : Set U.domain := {t | ∀ j, S.vertex j (x t) ∈ familyDomain V (S.vertex j (x t₀))}
    have hW : IsOpen W := by
      simp only [W, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        (isOpen_familyDomain V _).preimage (contMDiff_vertex hx j).continuous
    have ht₀ : t₀ ∈ W := fun j => mem_familyDomain_self V _
    let g : Fin (n + 1) → (U.restrict W hW).domain →
        (Matrix (BlockIndex V) (BlockIndex V) ℝ)ˣ :=
      fun j t => frameUnit V (U.inclusion_mem W hW t j)
    have hf : (S.framedPlots V).family (U.restrict W hW) n (fun t => x (U.inclusion W hW t)) g :=
      ⟨S.smooth_comp hx (U.contMDiff_inclusion W hW), fun j => S.vertex j (x t₀),
        fun j t => ⟨U.inclusion_mem W hW t j, rfl⟩⟩
    refine (U.contMDiffAt_comp_inclusion_iff W hW (t := ⟨t₀.1, t₀, ht₀, rfl⟩)).mp ?_
    refine (Raw.mem_smoothMatrices_iff.mp (h hf) ⟨b, s⟩ ⟨a, t'⟩ _).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    have e := coords_toMatrix (g := g 0 t) (h := g (Fin.last n) t)
      (U.inclusion_mem W hW t (Fin.last n)) rfl rfl α
    exact ((congrFun (congrFun e ⟨b, s⟩) ⟨a, t'⟩).trans (blockMatrix_apply _ s t')).symm

end BundleCochain

end GlobalResolutions
