module

public import GlobalResolutions.VectorFieldDerivations
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Derivations of the algebra of smooth functions

Let `M` be a Hausdorff manifold of finite dimension without boundary. By `vectorFieldEquiv` in
`GlobalResolutions.VectorFieldDerivations` the derivations of the algebra `C^∞(M)` are the smooth
vector fields on `M`. In this file we describe them with finitely many functions.

**Locality.** Let `D` be a derivation, and let the differential of a function `f` at a point `y`
vanish. Then `(D f)(y) = 0`, because `D` belongs to a vector field.

**Finiteness.** If `M` is in addition `σ`-compact, then the derivations form a finitely generated
projective module over `C^∞(M)`, because they are the sections of the tangent bundle.

**Coordinates.** Let `x i` be finitely many smooth functions whose differentials separate the
tangent vectors at each point. This means that they are the components of an immersion of `M` in the
space `ℝ^n`. Then `∑ i, d(x i) ⊗ d(x i)` is a Riemannian metric, and the gradients `D i` of the
functions `x i` with respect to this metric are smooth vector fields with

`df = ∑ i, (D i f) d(x i)` for each smooth function `f`, and
`D = ∑ i, D(x i) D i` for each derivation `D`.

Here `D i` also denotes the derivation which belongs to the vector field. The existence of an
immersion is proved in `GlobalResolutions.ManifoldImmersions`.

## Main definitions

* `SeparatesTangents x`: the differentials of the functions `x i` separate the tangent vectors.
* `coordinateSection hx i`, `coordinateDerivation hx i`: the vector fields `D i`, and the
  derivations which belong to them.

## Main results

* `eq_of_forall_contMDiffMap`: the smooth functions separate the points of `M`.
* `derivation_apply_eq_zero`: derivations are local of first order.
* `finite_derivation`, `projective_derivation`: the module of the derivations is finitely generated
  and projective.
* `contMDiff_coordinateField`: the vector fields `D i` are smooth.
* `mvfderiv_eq_sum`, `derivation_eq_sum`: the two expansions.
-/

@[expose] public section

open Bundle Filter Set
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions

/-! ### Families of linear forms which separate the vectors -/

section LinearForms

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]

/-- The symmetric bilinear form `(v, w) ↦ ∑ i, l i v * l i w` which belongs to finitely many linear
forms `l i`, as a linear map from `V` to the dual space. -/
def gram (l : ι → V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ := ∑ i, (l i).smulRight (l i)

theorem gram_apply (l : ι → V →L[ℝ] ℝ) (v : V) : gram l v = ∑ i, l i v • l i := by
  rw [gram, _root_.sum_apply]
  rfl

theorem gram_apply_apply (l : ι → V →L[ℝ] ℝ) (v w : V) : gram l v w = ∑ i, l i v * l i w := by
  rw [gram_apply, _root_.sum_apply]
  rfl

theorem gram_injective {l : ι → V →L[ℝ] ℝ} (h : ∀ v, (∀ i, l i v = 0) → v = 0) :
    Function.Injective (gram l) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => h v fun i => ?_
  have hs : ∑ i, l i v * l i v = 0 := (gram_apply_apply l v v).symm.trans (congrArg (· v) hv)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (l i v)).mp hs i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

/-- The vector which the bilinear form `gram l` assigns to the linear form `l i`. If the linear
forms `l i` separate the vectors of `V`, then these vectors are a dual family: each vector `v` is
the sum of the vectors `l i v • dualVector l i`. -/
def dualVector (l : ι → V →L[ℝ] ℝ) (i : ι) : V := (gram l).inverse (l i)

variable [FiniteDimensional ℝ V] {l : ι → V →L[ℝ] ℝ} (h : ∀ v, (∀ i, l i v = 0) → v = 0)

include h

private theorem exists_gram_eq :
    ∃ e : V ≃L[ℝ] (V →L[ℝ] ℝ), (e : V →L[ℝ] V →L[ℝ] ℝ) = gram l := by
  have hd : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (gram l).toLinearMap (gram_injective h)
    hd).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

theorem gram_dualVector (i : ι) : gram l (dualVector l i) = l i := by
  obtain ⟨e, he⟩ := exists_gram_eq h
  rw [dualVector, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply (l i)

/-- The expansion of a vector with respect to the dual family. -/
theorem sum_dualVector (v : V) : ∑ i, l i v • dualVector l i = v := by
  refine gram_injective h ?_
  rw [map_sum, gram_apply]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
    (congrArg (l i v • ·) (gram_dualVector h i))

/-- The dual family is natural with respect to isomorphisms. -/
theorem map_dualVector (S : W ≃L[ℝ] V) (i : ι) :
    S (dualVector (fun j => (l j).comp (S : W →L[ℝ] V)) i) = dualVector l i := by
  have : FiniteDimensional ℝ W := S.symm.toLinearEquiv.finiteDimensional
  have h' : ∀ w, (∀ i, (l i).comp (S : W →L[ℝ] V) w = 0) → w = 0 := fun w hw =>
    S.map_eq_zero_iff.mp (h (S w) hw)
  refine gram_injective h ((gram_dualVector h i).trans ?_).symm
  refine ContinuousLinearMap.ext fun v => ?_
  have e := congrArg (· (S.symm v)) (gram_dualVector h' i)
  simp only [gram_apply_apply] at e ⊢
  simpa using e.symm

/-- The dual family depends smoothly on the linear forms. -/
theorem contDiffAt_dualVector (i : ι) :
    ContDiffAt ℝ ∞ (fun l : ι → V →L[ℝ] ℝ => dualVector l i) l := by
  obtain ⟨e, he⟩ := exists_gram_eq h
  have hg : ContDiff ℝ ∞ (gram : (ι → V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) := by
    unfold gram
    fun_prop
  have hi : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V →L[ℝ] ℝ) → _) (gram l) :=
    he ▸ contDiffAt_map_inverse e
  exact (hi.comp l hg.contDiffAt).clm_apply (contDiff_apply ℝ _ i).contDiffAt

end LinearForms

/-! ### Smooth functions separate points -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of the smooth functions on `M` at the point `y`, as a linear map. -/
def differentialAt (y : M) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] TangentSpace I y →L[ℝ] ℝ where
  toFun f := mvfderiv I f y
  map_add' f g := mvfderiv_add (f.contMDiff.mdifferentiable (by simp) y)
    (g.contMDiff.mdifferentiable (by simp) y)
  map_smul' r f := mvfderiv_const_smul (I := I) (x := y) r (f := f)

theorem differentialAt_apply (y : M) (f : C^∞⟮I, M; ℝ⟯) :
    differentialAt y f = mvfderiv I f y := rfl

variable [IsManifold I ∞ M]

/-- The smooth functions on a Hausdorff manifold of finite dimension separate its points. -/
theorem eq_of_forall_contMDiffMap [FiniteDimensional ℝ E] [T2Space M] {y z : M}
    (h : ∀ b : C^∞⟮I, M; ℝ⟯, b y = b z) : y = z := by
  by_contra hyz
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.mp
    (isOpen_compl_singleton.mem_nhds hyz)
  have hz : b z = 0 := image_eq_zero_of_notMem_tsupport fun hz => hb hz rfl
  exact one_ne_zero (b.eq_one.symm.trans ((h ⟨b, b.contMDiff⟩).trans hz))

/-! ### Smooth functions in charts -/

section Charts

variable [I.Boundaryless]

/-- A smooth function in a chart is smooth. -/
theorem contDiffAt_chart (f : C^∞⟮I, M; ℝ⟯) (y : M) {z : E} (hz : z ∈ (extChartAt I y).target) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt I y).symm) z :=
  contMDiffAt_iff_contDiffAt.mp <| f.contMDiff.contMDiffAt.comp z <|
    (contMDiffOn_extChartAt_symm y).contMDiffAt ((isOpen_extChartAt_target y).mem_nhds hz)

/-- The differential of a smooth function at a point of a chart. -/
theorem mvfderiv_eq_comp_chart (f : C^∞⟮I, M; ℝ⟯) {y₀ y : M}
    (hy : y ∈ (extChartAt I y₀).source) : (mvfderiv I f y : E →L[ℝ] ℝ) =
      (fderiv ℝ (f ∘ (extChartAt I y₀).symm) (extChartAt I y₀ y)).comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) y : E →L[ℝ] E) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ (extChartAt I y₀).symm) (extChartAt I y₀ y)
      (fderiv ℝ (f ∘ (extChartAt I y₀).symm) (extChartAt I y₀ y)) :=
    ((contDiffAt_chart f y₀ ((extChartAt I y₀).map_source hy)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
  have h₂ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I y₀) y (mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) y) :=
    (mdifferentiableAt_extChartAt ((extChartAt_source I y₀) ▸ hy)).hasMFDerivAt
  have h := (h₁.comp y h₂).congr_of_eventuallyEq (f₁ := f) (by
    filter_upwards [(isOpen_extChartAt_source y₀).mem_nhds hy] with z hz
    exact congrArg f ((extChartAt I y₀).left_inv hz).symm)
  exact h.mfderiv

end Charts

/-! ### The module of the derivations -/

section Module

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- **The derivations of the smooth functions are local of first order.** Let `D` be a derivation of
the algebra of the smooth functions on `M`, and let the differential of `f` at the point `y` vanish.
Then `D f` vanishes at `y`. -/
theorem derivation_apply_eq_zero (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) (f : C^∞⟮I, M; ℝ⟯)
    (y : M) (hf : mvfderiv I f y = 0) : D f y = 0 := by
  obtain ⟨v, rfl⟩ := vectorFieldDerivation_surjective (I := I) (M := M) D
  exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (v y)) hf

variable [SigmaCompactSpace M]

/-- The derivations of the smooth functions on a `σ`-compact Hausdorff manifold of finite dimension
without boundary form a finitely generated module over the smooth functions. -/
theorem finite_derivation :
    Module.Finite C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :=
  have := module_finite_sections I E (TangentSpace I : M → Type _)
  .equiv (vectorFieldEquiv I M)

/-- The derivations of the smooth functions on a `σ`-compact Hausdorff manifold of finite dimension
without boundary form a projective module over the smooth functions. -/
theorem projective_derivation :
    Module.Projective C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :=
  have := module_projective_sections I E (TangentSpace I : M → Type _)
  .of_equiv (vectorFieldEquiv I M)

end Module

/-! ### Functions which separate the tangent vectors -/

section Coordinates

variable {ι : Type*}

omit [IsManifold I ∞ M] in
/-- The differentials of the functions `x i` separate the tangent vectors of `M` at each point. If
there are finitely many functions, this means that the map from `M` to `ℝ^n` with the components
`x i` is an immersion. -/
def SeparatesTangents (x : ι → C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ (y : M) (w : TangentSpace I y), (∀ i, mvfderiv I (x i) y w = 0) → w = 0

variable [Fintype ι] {x : ι → C^∞⟮I, M; ℝ⟯}

omit [IsManifold I ∞ M] in
variable (x) in
/-- The vector field which belongs to the function `x i`: the gradient of `x i` with respect to the
metric `∑ j, d(x j) ⊗ d(x j)`. -/
def coordinateField (i : ι) (y : M) : TangentSpace I y :=
  dualVector (V := E) (fun j => mvfderiv I (x j) y) i

variable [FiniteDimensional ℝ E]

omit [IsManifold I ∞ M] in
/-- The expansion of a tangent vector with respect to the vector fields `coordinateField x i`. -/
theorem sum_coordinateField (hx : SeparatesTangents x) (y : M) (w : TangentSpace I y) :
    ∑ i, mvfderiv I (x i) y w • coordinateField x i y = w :=
  sum_dualVector (V := E) (l := fun j => mvfderiv I (x j) y) (hx y) w

variable [I.Boundaryless]

/-- The vector fields `coordinateField x i` are smooth. -/
theorem contMDiff_coordinateField (hx : SeparatesTangents x) (i : ι) :
    ContMDiff I I.tangent ∞ fun y => (⟨y, coordinateField x i y⟩ : TangentBundle I M) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  intro y₀
  refine (contMDiffAt_section_iff (F := E) (E := (TangentSpace I : M → Type _)) y₀).mpr ?_
  let φ := extChartAt I y₀
  let l : E → ι → E →L[ℝ] ℝ := fun z j => fderiv ℝ (x j ∘ φ.symm) z
  have hl : ContDiffAt ℝ ∞ l (φ y₀) := contDiffAt_pi.mpr fun j =>
    (contDiffAt_chart (x j) y₀ (mem_extChartAt_target y₀)).fderiv_right (by simp)
  -- The vector field in the chart.
  have key : ∀ y ∈ (chartAt H y₀).source, (∀ v, (∀ j, l (φ y) j v = 0) → v = 0) ∧
      (trivializationAt E (TangentSpace I) y₀ ⟨y, coordinateField x i y⟩).2 =
        dualVector (l (φ y)) i := by
    intro y hy
    have hy' : y ∈ φ.source := (extChartAt_source I y₀).symm ▸ hy
    obtain ⟨S, hS⟩ := isInvertible_mfderiv_extChartAt (I := I) (x := y₀) hy'
    let T : E ≃L[ℝ] E := S
    have hT (g : C^∞⟮I, M; ℝ⟯) : (mvfderiv I g y : E →L[ℝ] ℝ) =
        (fderiv ℝ (g ∘ φ.symm) (φ y)).comp (T : E →L[ℝ] E) :=
      (mvfderiv_eq_comp_chart g hy').trans (congrArg _ hS.symm)
    have h : ∀ v, (∀ j, l (φ y) j v = 0) → v = 0 := fun v hv => by
      have h₀ : T.symm v = 0 := hx y (T.symm v) fun j =>
        (congrArg (fun L : E →L[ℝ] ℝ => L (T.symm v)) (hT (x j))).trans <|
          (congrArg (l (φ y) j) (T.apply_symm_apply v)).trans (hv j)
      exact T.symm.map_eq_zero_iff.mp h₀
    refine ⟨h, ?_⟩
    have e : coordinateField x i y = dualVector (fun j => (l (φ y) j).comp (T : E →L[ℝ] E)) i :=
      congrArg (fun m : ι → E →L[ℝ] ℝ => dualVector m i) (funext fun j => hT (x j))
    have hb : y ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    have h₁ : (trivializationAt E (TangentSpace I) y₀ ⟨y, coordinateField x i y⟩).2 =
        T (coordinateField x i y) := by
      refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb _).symm.trans ?_
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hy, ← hS]
      rfl
    exact h₁.trans ((congrArg T e).trans (map_dualVector h T i))
  have hF : ContDiffAt ℝ ∞ (fun z => dualVector (l z) i) (φ y₀) :=
    (contDiffAt_dualVector (key y₀ (mem_chart_source H y₀)).1 i).comp _ hl
  refine (hF.contMDiffAt.comp y₀ (contMDiffAt_extChartAt (I := I) (x := y₀))).congr_of_eventuallyEq
    ?_
  filter_upwards [(chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀)] with y hy
  exact (key y hy).2

/-- The smooth vector field with the values `coordinateField x i`. -/
def coordinateSection (hx : SeparatesTangents x) (i : ι) : SmoothVectorField I M :=
  ⟨coordinateField x i, contMDiff_coordinateField hx i⟩

/-- The derivation of the algebra of the smooth functions which belongs to the vector field
`coordinateSection hx i`. -/
def coordinateDerivation (hx : SeparatesTangents x) (i : ι) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation (coordinateSection hx i)

theorem coordinateDerivation_apply (hx : SeparatesTangents x) (i : ι) (f : C^∞⟮I, M; ℝ⟯) (y : M) :
    coordinateDerivation hx i f y = mvfderiv I f y (coordinateField x i y) := rfl

/-- **The differential of a smooth function in coordinates.** Let the differentials of the functions
`x i` separate the tangent vectors. Then `df = ∑ i, (D i f) d(x i)` for each smooth function `f`,
where `D i` is the derivation `coordinateDerivation hx i`. -/
theorem mvfderiv_eq_sum (hx : SeparatesTangents x) (f : C^∞⟮I, M; ℝ⟯) (y : M)
    (w : TangentSpace I y) :
    mvfderiv I f y w = ∑ i, coordinateDerivation hx i f y * mvfderiv I (x i) y w := by
  conv_lhs => rw [← sum_coordinateField hx y w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)

/-- **The derivations of the smooth functions in coordinates.** Let the differentials of the
functions `x i` separate the tangent vectors. Then `D = ∑ i, D(x i) D i` for each derivation `D` of
the algebra of the smooth functions, where `D i` is the derivation `coordinateDerivation hx i`. -/
theorem derivation_eq_sum [T2Space M] (hx : SeparatesTangents x)
    (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :
    ∑ i, D (x i) • coordinateDerivation hx i = D := by
  refine Derivation.ext fun f => ContMDiffMap.ext fun y => ?_
  let ev : C^∞⟮I, M; ℝ⟯ →+* ℝ :=
    ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (R := ℝ) y
  -- The function `g` has the same differential at `y` as `f`.
  let g : C^∞⟮I, M; ℝ⟯ := ∑ i, coordinateDerivation hx i f y • x i
  have h : D (f - g) y = 0 := by
    refine derivation_apply_eq_zero D _ y ?_
    change differentialAt y (f - g) = 0
    refine ContinuousLinearMap.ext fun w => ?_
    rw [map_sub, map_sum, _root_.sub_apply, _root_.sum_apply, _root_.zero_apply, sub_eq_zero]
    refine (mvfderiv_eq_sum hx f y w).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    rfl
  change ev (D (f - g)) = 0 at h
  rw [map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at h
  change ev _ = ev _
  rw [h, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (mul_comm _ _).trans (congrArg ev (D.map_smul (coordinateDerivation hx i f y) (x i))).symm

end Coordinates

end GlobalResolutions
