module

public import GlobalResolutions.SmoothFunctionDerivations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Immersions of manifolds

Let `M` be a `σ`-compact Hausdorff manifold of dimension `n` without boundary. In this file we prove
that `M` has an immersion in `ℝ^(2 n)`. This is the simplest form of Whitney's theorem. An immersion
is given by its components. These are finitely many smooth functions on `M` whose differentials
separate the tangent vectors at each point.

The proof has three steps.

* For each compact subset `K` of `M` there are finitely many functions which separate the tangent
  vectors at the points of `K`: the coordinates of finitely many charts, multiplied by cut-off
  functions.
* Let `N + 1 > 2 n`, and let `x : M → ℝ^(N + 1)` be a smooth map. The union of the images of the
  differentials of `x` is the image of a manifold of dimension `2 n` under a smooth map. So its
  Hausdorff dimension is at most `2 n`, and there is a vector `a` which is not in this union. If the
  differentials of `x` are injective at the points of `K`, then this remains true for the
  composition of `x` with a linear projection to `ℝ^N` whose kernel is the line of `a`. So one can
  reduce the number of the functions to `2 n`.
* One chooses an exhaustion of `M` by compact sets and applies the first two steps to the layers
  between two consecutive sets. The functions on the layers are multiplied by cut-off functions. The
  supports for the layers `j` and `j'` are disjoint if `|j - j'| ≥ 3`. So one can add the functions
  for all `j` in a residue class modulo three without a change of their differentials on the layers.
  This gives `3 * 2 n` functions on `M`, and their number is reduced to `2 n` by the second step.

## Main definitions

* `SeparatesTangentsOn x K`: the differentials of the functions `x i` separate the tangent vectors
  at the points of `K`.

## Main results

* `exists_separatesTangentsOn_of_isCompact`: the first step.
* `exists_forall_mvfderiv_ne`, `SeparatesTangentsOn.exists_fin`: the second step.
* `exists_separatesTangents`: there are `2 dim M` functions which separate the tangent vectors at
  each point of `M`.
* `exists_injective_mfderiv`: there is an immersion of `M` in the space `ℝ^(2 dim M)`.
-/

@[expose] public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differentials of the functions `x i` separate the tangent vectors at each point of the set
`K`. -/
def SeparatesTangentsOn {ι : Type*} (x : ι → C^∞⟮I, M; ℝ⟯) (K : Set M) : Prop :=
  ∀ y ∈ K, ∀ w : TangentSpace I y, (∀ i, mvfderiv I (x i) y w = 0) → w = 0

/-- The condition does not depend on the names of the indices. -/
theorem SeparatesTangentsOn.comp_equiv {ι κ : Type*} {x : ι → C^∞⟮I, M; ℝ⟯} {K : Set M}
    (hx : SeparatesTangentsOn x K) (e : κ ≃ ι) : SeparatesTangentsOn (x ∘ e) K :=
  fun y hy w hw => hx y hy w fun i =>
    (congrArg (fun j => mvfderiv I (x j) y w) (e.apply_symm_apply i)).symm.trans (hw (e.symm i))

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **A direction which is not tangent.** Let `M` be a `σ`-compact manifold, and let `x` be a smooth
map from `M` to `ℝ^N`, where `N` is greater than `2 dim M`. Then there is a vector in `ℝ^N` which is
not in the image of the differential of `x` at any point of `M`. The reason is that the union of
these images is the image of a manifold of dimension `2 dim M`. -/
theorem exists_forall_mvfderiv_ne [SigmaCompactSpace M] {N : ℕ} (hN : 2 * finrank ℝ E < N)
    (x : Fin N → C^∞⟮I, M; ℝ⟯) :
    ∃ a : Fin N → ℝ, ∀ (y : M) (w : TangentSpace I y), (fun i => mvfderiv I (x i) y w) ≠ a := by
  let F (y₀ : M) (z : E × E) : Fin N → ℝ :=
    fun i => fderiv ℝ (x i ∘ (extChartAt I y₀).symm) z.1 z.2
  let B (y₀ : M) : Set (Fin N → ℝ) := F y₀ '' (extChartAt I y₀).target ×ˢ univ
  have hB (y₀ : M) : dimH (B y₀) ≤ (2 * finrank ℝ E : ℕ) := by
    have hd : DifferentiableOn ℝ (F y₀) ((extChartAt I y₀).target ×ˢ univ) := by
      refine fun z hz => (differentiableAt_pi.mpr fun i => ?_).differentiableWithinAt
      have h : ContDiffAt ℝ 1 (fderiv ℝ (x i ∘ (extChartAt I y₀).symm)) z.1 :=
        (contDiffAt_chart (x i) y₀ hz.1).fderiv_right (by simp)
      exact ((h.differentiableAt (by simp)).comp z differentiableAt_fst).clm_apply
        differentiableAt_snd
    refine hd.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq ?_)
    rw [Real.dimH_univ_eq_finrank, finrank_prod, two_mul]
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun y₀ : M => (extChartAt I y₀).source) fun y₀ => extChartAt_source_mem_nhds y₀
  have hU : dimH (⋃ y₀ ∈ s, B y₀) < finrank ℝ (Fin N → ℝ) := by
    rw [dimH_bUnion hs, finrank_fin_fun]
    exact (iSup₂_le fun y₀ _ => hB y₀).trans_lt (by exact_mod_cast hN)
  obtain ⟨a, ha⟩ := (dense_compl_of_dimH_lt_finrank hU).nonempty
  refine ⟨a, fun y w h => ha ?_⟩
  obtain ⟨y₀, hy₀, hy⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ y)
  refine mem_iUnion₂.mpr ⟨y₀, hy₀, (extChartAt I y₀ y, mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) y w),
    ⟨(extChartAt I y₀).map_source hy, trivial⟩, ?_⟩
  refine .trans (funext fun i => ?_) h
  exact (congrArg (fun L : E →L[ℝ] ℝ => L w) (mvfderiv_eq_comp_chart (x i) hy)).symm

/-- **The reduction of the number of the functions.** Let the differentials of `N + 1` functions
separate the tangent vectors at the points of `K`, and let `2 dim M < N + 1`. Then there are `N`
functions with this property. They are the components of the composition with a linear projection
from `ℝ^(N + 1)` to `ℝ^N` whose kernel is not tangent. -/
theorem SeparatesTangentsOn.exists_pred [SigmaCompactSpace M] {K : Set M} {N : ℕ}
    (hN : 2 * finrank ℝ E < N + 1) {x : Fin (N + 1) → C^∞⟮I, M; ℝ⟯} (hx : SeparatesTangentsOn x K) :
    ∃ x' : Fin N → C^∞⟮I, M; ℝ⟯, SeparatesTangentsOn x' K := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun y => hM.elim y⟩
  obtain ⟨a, ha⟩ := exists_forall_mvfderiv_ne hN x
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    exact ha y₀ 0 (funext fun i => (map_zero _).trans (h i).symm)
  refine ⟨fun j => x (k.succAbove j) - (a (k.succAbove j) / a k) • x k, fun y hy w hw => ?_⟩
  let t := mvfderiv I (x k) y w / a k
  have h₁ (i) : mvfderiv I (x i) y w = t * a i := by
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · exact (div_mul_cancel₀ _ hk).symm
    · have h := hw j
      rw [← differentialAt_apply, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
        sub_eq_zero] at h
      refine h.trans ?_
      change a (k.succAbove j) / a k * mvfderiv I (x k) y w = mvfderiv I (x k) y w / a k * _
      ring
  have ht : t = 0 := by
    by_contra ht
    refine ha y (t⁻¹ • w) (funext fun i => ?_)
    rw [map_smul, h₁, smul_eq_mul, inv_mul_cancel_left₀ ht]
  exact hx y hy w fun i => by rw [h₁, ht, zero_mul]

/-- If finitely many functions separate the tangent vectors at the points of `K`, then there are
`2 dim M` functions with this property. -/
theorem SeparatesTangentsOn.exists_fin [SigmaCompactSpace M] {K : Set M} {N : ℕ}
    {x : Fin N → C^∞⟮I, M; ℝ⟯} (hx : SeparatesTangentsOn x K) :
    ∃ x' : Fin (2 * finrank ℝ E) → C^∞⟮I, M; ℝ⟯, SeparatesTangentsOn x' K := by
  have pad {N : ℕ} (hN : N ≤ 2 * finrank ℝ E) {x : Fin N → C^∞⟮I, M; ℝ⟯}
      (hx : SeparatesTangentsOn x K) :
      ∃ x' : Fin (2 * finrank ℝ E) → C^∞⟮I, M; ℝ⟯, SeparatesTangentsOn x' K := by
    refine ⟨fun i => if h : i.1 < N then x ⟨i.1, h⟩ else 0, fun y hy w hw => hx y hy w fun i => ?_⟩
    have e : (if h : (Fin.castLE hN i).1 < N then x ⟨_, h⟩ else 0) = x i := dite_eq_left i.2
    exact (congrArg (fun f : C^∞⟮I, M; ℝ⟯ => mvfderiv I f y w) e).symm.trans (hw (Fin.castLE hN i))
  induction N with
  | zero => exact pad (Nat.zero_le _) hx
  | succ N ih =>
    rcases le_or_gt (N + 1) (2 * finrank ℝ E) with hN | hN
    · exact pad hN hx
    · obtain ⟨x', hx'⟩ := hx.exists_pred hN
      exact ih hx'

omit [I.Boundaryless] in
/-- **Compact sets.** For each compact subset `K` of a Hausdorff manifold there are finitely many
smooth functions whose differentials separate the tangent vectors at the points of `K`. They are the
coordinates of finitely many charts, multiplied by cut-off functions. -/
theorem exists_separatesTangentsOn_of_isCompact [T2Space M] {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (x : Fin N → C^∞⟮I, M; ℝ⟯), SeparatesTangentsOn x K := by
  classical
  let ψ : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let l (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp (ψ : E →L[ℝ] _)
  have c (y₀ : M) : SmoothBumpFunction I y₀ := Classical.arbitrary _
  have hφ (y₀ : M) : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I y₀) (chartAt H y₀).source :=
    contMDiffOn_extChartAt
  let g (y₀ : M) (i : Fin (finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun z => c y₀ z • l i (extChartAt I y₀ z), (c y₀).contMDiff_smul
      ((l i).contDiff.contMDiff.comp_contMDiffOn (hφ y₀))⟩
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun y₀ => {z | c y₀ =ᶠ[𝓝 z] 1})
    fun y₀ _ => eventually_eventually_nhds.mpr (c y₀).eventuallyEq_one
  suffices h : SeparatesTangentsOn (fun k : s × Fin (finrank ℝ E) => g k.1 k.2) K from
    ⟨_, _, h.comp_equiv (Fintype.equivFin _).symm⟩
  intro y hy w hw
  obtain ⟨y₀, hy₀, h₁⟩ := mem_iUnion₂.mp (hs hy)
  have hy' : y ∈ (chartAt H y₀).source :=
    (c y₀).support_subset_source (ne_of_eq_of_ne h₁.self_of_nhds one_ne_zero)
  obtain ⟨S, hS⟩ := isInvertible_mfderiv_extChartAt (I := I) ((extChartAt_source I y₀).symm ▸ hy')
  let T : E ≃L[ℝ] E := S
  have h (i) : l i (T w) = 0 := by
    have h₂ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I y₀) y (T : E →L[ℝ] E) :=
      hS ▸ (mdifferentiableAt_extChartAt hy').hasMFDerivAt
    have h₃ := ((l i).hasMFDerivAt.comp y h₂).congr_of_eventuallyEq (f₁ := g y₀ i) (by
      filter_upwards [h₁] with z hz
      exact (congrArg (· • l i (extChartAt I y₀ z)) hz).trans (one_smul ℝ _))
    exact (congrArg (fun L : E →L[ℝ] ℝ => L w) h₃.mfderiv).symm.trans (hw (⟨y₀, hy₀⟩, i))
  exact T.map_eq_zero_iff.mp (ψ.map_eq_zero_iff.mp (funext h))

/-- **Whitney's theorem on immersions.** Let `M` be a `σ`-compact Hausdorff manifold of finite
dimension without boundary. Then there are `2 dim M` smooth functions on `M` whose differentials
separate the tangent vectors at each point. So they are the components of an immersion of `M` in the
space `ℝ^(2 dim M)`. -/
theorem exists_separatesTangents [T2Space M] [SigmaCompactSpace M] :
    ∃ x : Fin (2 * finrank ℝ E) → C^∞⟮I, M; ℝ⟯, SeparatesTangents x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K := (CompactExhaustion.choice M).shiftr
  have hK₀ : K 0 = ∅ := rfl
  -- The layers, and neighborhoods of the layers.
  let L (j : ℕ) : Set M := K (j + 1) \ interior (K j)
  let T (j : ℕ) : Set M := K (j + 2) \ K (j - 1)
  have hL (j) : IsCompact (L j) := (K.isCompact _).diff isOpen_interior
  have hLT (j) : L j ⊆ interior (T j) := by
    refine fun y hy => mem_interior.mpr ⟨interior (K (j + 2)) \ K (j - 1),
      sdiff_subset_sdiff_left interior_subset,
      isOpen_interior.sdiff (K.isCompact _).isClosed, K.subset_interior_succ _ hy.1, fun h => ?_⟩
    rcases j with _ | j
    · exact (hK₀ ▸ h : y ∈ (∅ : Set M))
    · exact hy.2 (K.subset_interior_succ j h)
  have hT {j j' : ℕ} (h : j + 3 ≤ j') {y : M} (hy : y ∈ T j) : y ∉ T j' := fun hy' =>
    hy'.2 (K.subset (by omega) hy.1)
  -- The functions on the layers, and the cut-off functions.
  choose N x₀ hx₀ using fun j => exists_separatesTangentsOn_of_isCompact (I := I) (hL j)
  choose x hx using fun j => (hx₀ j).exists_fin
  choose χ hχ₁ hχ₀ _ using fun j =>
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I (hL j).isClosed (hLT j)
  have hfin (r : Fin 3) (i) : LocallyFinite fun q : ℕ =>
      support fun y => χ (3 * q + r) y * x (3 * q + r) i y := by
    intro y
    obtain ⟨m, hm⟩ := K.exists_mem_nhds y
    refine ⟨K m, hm, (finite_Iic m).subset ?_⟩
    rintro q ⟨z, hz, hz'⟩
    have h : z ∈ T (3 * q + r) := by
      by_contra h
      exact hz (mul_eq_zero_of_left (hχ₀ _ z h) _)
    by_contra hq
    exact h.2 (K.subset (by rw [mem_Iic] at hq; omega) hz')
  let F (r : Fin 3) (i : Fin (2 * finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => ∑ᶠ q : ℕ, χ (3 * q + r) y * x (3 * q + r) i y,
      contMDiff_finsum (fun q => (χ _).contMDiff.mul (x _ i).contMDiff) (hfin r i)⟩
  have hF (r : Fin 3) (q : ℕ) (i) {y : M} (hy : y ∈ L (3 * q + r)) :
      F r i =ᶠ[𝓝 y] x (3 * q + r) i := by
    filter_upwards [nhds_le_nhdsSet hy (hχ₁ (3 * q + r)),
      mem_interior_iff_mem_nhds.mp (hLT _ hy)] with z hz hz'
    refine (finsum_eq_single _ q fun q' hq' => ?_).trans ((congrArg (· * _) hz).trans (one_mul _))
    rw [hχ₀ _ z fun h => ?_, zero_mul]
    rcases lt_or_gt_of_ne hq' with h' | h'
    · exact hT (by omega) h hz'
    · exact hT (by omega) hz' h
  have h : SeparatesTangentsOn (fun k : Fin 3 × Fin (2 * finrank ℝ E) => F k.1 k.2) univ := by
    intro y _ w hw
    obtain ⟨j, hj⟩ : ∃ j, y ∈ L j := ⟨_,
      ((CompactExhaustion.choice M).mem_sdiff_shiftr_find y).imp_right (mt (interior_subset ·))⟩
    obtain ⟨q, r, rfl⟩ : ∃ (q : ℕ) (r : Fin 3), 3 * q + r = j :=
      ⟨j / 3, ⟨j % 3, Nat.mod_lt _ (by simp)⟩, Nat.div_add_mod j 3⟩
    exact hx _ y hj w fun i => (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L w)
      (hF r q i hj).mfderiv_eq).symm.trans (hw (r, i))
  obtain ⟨x', hx'⟩ := (h.comp_equiv (Fintype.equivFin _).symm).exists_fin
  exact ⟨x', fun y => hx' y trivial⟩

/-- **Whitney's theorem on immersions**, in terms of smooth maps: a `σ`-compact Hausdorff manifold
`M` of finite dimension without boundary has a smooth map to `ℝ^(2 dim M)` whose differentials are
injective. -/
theorem exists_injective_mfderiv [T2Space M] [SigmaCompactSpace M] :
    ∃ e : M → Fin (2 * finrank ℝ E) → ℝ, ContMDiff I 𝓘(ℝ, Fin (2 * finrank ℝ E) → ℝ) ∞ e ∧
      ∀ y, Injective (mfderiv I 𝓘(ℝ, Fin (2 * finrank ℝ E) → ℝ) e y) := by
  obtain ⟨x, hx⟩ := exists_separatesTangents (I := I) (M := M)
  have he : ContMDiff I 𝓘(ℝ, Fin (2 * finrank ℝ E) → ℝ) ∞ fun y i => x i y :=
    contMDiff_pi_module_iff.mpr fun i => (x i).contMDiff
  refine ⟨_, he, fun y => (injective_iff_map_eq_zero _).mpr fun w hw => hx y w fun i => ?_⟩
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * finrank ℝ E) => ℝ)
    i).hasMFDerivAt.comp y (he.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv
  exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L w) h).trans (congrFun hw i)

end GlobalResolutions
