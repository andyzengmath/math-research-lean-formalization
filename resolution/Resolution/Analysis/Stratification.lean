module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Whitney stratifications

The definition of a Whitney stratification of a closed subset of a finite-dimensional normed space:
a partition into finitely many embedded smooth submanifolds, not necessarily connected, that
satisfies the condition of the frontier and Whitney's conditions (a) and (b). If the strata are
relatively open subsets of linear subspaces, the condition of the frontier implies the two
conditions of Whitney. Embedded submanifolds are locally connected.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The linear subspaces `T n` converge to the subspace `τ`: the Hausdorff distance of their closed
unit balls tends to zero. On the subspaces of a fixed dimension of a finite-dimensional space this
is convergence in the Grassmann manifold. -/
def TendstoSubspace (T : ℕ → Submodule ℝ X) (τ : Submodule ℝ X) : Prop :=
  Tendsto (fun n ↦ Metric.hausdorffEDist ((T n : Set X) ∩ Metric.closedBall 0 1)
    ((τ : Set X) ∩ Metric.closedBall 0 1)) atTop (𝓝 0)

/-- `S` is an embedded smooth submanifold of dimension `d`, and `T x` is its tangent space at the
points `x` of `S`. Near every point of `S` there is a smooth chart `φ` of the ambient space with
smooth inverse that maps `S` to a linear subspace `L` of dimension `d`; the tangent space at `x` is
the preimage of `L` under the derivative of `φ` at `x`. -/
def IsSubmanifold (S : Set X) (d : ℕ) (T : X → Submodule ℝ X) : Prop :=
  ∀ p ∈ S, ∃ (φ : OpenPartialHomeomorph X X) (L : Submodule ℝ X),
    p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      Module.finrank ℝ L = d ∧ (∀ x ∈ φ.source, x ∈ S ↔ φ x ∈ L) ∧
        ∀ x ∈ φ.source, x ∈ S → T x = L.comap (fderiv ℝ φ x : X →ₗ[ℝ] X)

/-- The sets `S i`, with the dimensions `d i` and the tangent spaces `T i`, are a **Whitney
stratification** of the closed set `Z`. The strata need not be connected. The definition is meant
for a finite-dimensional space `X`, where every sequence of subspaces has a convergent
subsequence. -/
structure IsWhitneyStratification {ι : Type} (Z : Set X) (S : ι → Set X) (d : ι → ℕ)
    (T : ι → X → Submodule ℝ X) : Prop where
  /-- There are finitely many strata. -/
  finite : Finite ι
  isClosed : IsClosed Z
  iUnion_eq : ⋃ i, S i = Z
  nonempty : ∀ i, (S i).Nonempty
  disjoint : Pairwise fun i j ↦ Disjoint (S i) (S j)
  submanifold : ∀ i, IsSubmanifold (S i) (d i) (T i)
  /-- The condition of the frontier: a stratum that meets the closure of another one is contained in
  this closure. -/
  subset_closure : ∀ i j, (S i ∩ closure (S j)).Nonempty → S i ⊆ closure (S j)
  /-- Whitney's condition (a): if points of `S j` converge to a point `p` of `S i` and the tangent
  spaces of `S j` at these points converge to `τ`, then `τ` contains the tangent space of `S i` at
  `p`. -/
  whitney_a : ∀ i j, i ≠ j → ∀ p ∈ S i, ∀ x : ℕ → X, (∀ n, x n ∈ S j) → Tendsto x atTop (𝓝 p) →
    ∀ τ : Submodule ℝ X, TendstoSubspace (fun n ↦ T j (x n)) τ → T i p ≤ τ
  /-- Whitney's condition (b): if points `x n` of `S j` and `y n` of `S i` converge to the same
  point of `S i`, the tangent spaces of `S j` at `x n` converge to `τ`, and the lines through `x n`
  and `y n` converge to the line `ℓ`, then `τ` contains `ℓ`. -/
  whitney_b : ∀ i j, i ≠ j → ∀ p ∈ S i, ∀ x y : ℕ → X, (∀ n, x n ∈ S j) → (∀ n, y n ∈ S i) →
    Tendsto x atTop (𝓝 p) → Tendsto y atTop (𝓝 p) → ∀ τ ℓ : Submodule ℝ X,
      TendstoSubspace (fun n ↦ T j (x n)) τ →
        TendstoSubspace (fun n ↦ Submodule.span ℝ {x n - y n}) ℓ → ℓ ≤ τ

/-! ### Limits of subspaces -/

/-- If a nonempty relatively open subset of the subspace `L` is contained in the subspace `M`, then
`L` is contained in `M`. -/
private theorem stratification_le_of_isOpen {L M : Submodule ℝ X} {U : Set X} (hU : IsOpen U)
    {p : X} (hp : p ∈ U ∩ (L : Set X)) (sub : U ∩ (L : Set X) ⊆ M) : L ≤ M :=
  Submodule.comap_subtype_eq_top.mp (Submodule.eq_top_of_nonempty_interior' _
    ⟨⟨p, hp.2⟩, mem_interior.mpr ⟨L.subtype ⁻¹' U, fun x hx ↦ sub ⟨hx, x.2⟩,
      hU.preimage continuous_subtypeVal, hp.1⟩⟩)

/-- A subspace is contained in another one if this holds for its open unit ball. -/
private theorem stratification_le_of_ball {L M : Submodule ℝ X}
    (h : ∀ v ∈ L, v ∈ Metric.ball 0 1 → v ∈ M) : L ≤ M :=
  stratification_le_of_isOpen Metric.isOpen_ball ⟨Metric.mem_ball_self one_pos, L.zero_mem⟩
    fun v hv ↦ h v hv.2 hv.1

/-- A limit of subspaces of `L` is a subspace of `L`. -/
theorem TendstoSubspace.le_of_forall_le [FiniteDimensional ℝ X] {T : ℕ → Submodule ℝ X}
    {τ L : Submodule ℝ X} (h : TendstoSubspace T τ) (le : ∀ n, T n ≤ L) : τ ≤ L := by
  refine stratification_le_of_ball fun v hv ball ↦ ?_
  have bound (n : ℕ) : Metric.infEDist v (L : Set X) ≤
      Metric.hausdorffEDist ((T n : Set X) ∩ Metric.closedBall 0 1)
        ((τ : Set X) ∩ Metric.closedBall 0 1) := by
    rw [Metric.hausdorffEDist_comm]
    exact (Metric.infEDist_anti (Set.inter_subset_left.trans (le n))).trans
      (Metric.infEDist_le_hausdorffEDist_of_mem ⟨hv, Metric.ball_subset_closedBall ball⟩)
  exact (Metric.mem_iff_infEDist_zero_of_closed L.isClosed_of_finiteDimensional).mpr
    (le_antisymm (ge_of_tendsto' h bound) (by simp))

/-- A limit of subspaces that contain `L` contains `L`. -/
theorem TendstoSubspace.ge_of_forall_ge [FiniteDimensional ℝ X] {T : ℕ → Submodule ℝ X}
    {τ L : Submodule ℝ X} (h : TendstoSubspace T τ) (ge : ∀ n, L ≤ T n) : L ≤ τ := by
  refine stratification_le_of_ball fun v hv ball ↦ ?_
  have bound (n : ℕ) : Metric.infEDist v (τ : Set X) ≤
      Metric.hausdorffEDist ((T n : Set X) ∩ Metric.closedBall 0 1)
        ((τ : Set X) ∩ Metric.closedBall 0 1) :=
    (Metric.infEDist_anti Set.inter_subset_left).trans
      (Metric.infEDist_le_hausdorffEDist_of_mem ⟨ge n hv, Metric.ball_subset_closedBall ball⟩)
  exact (Metric.mem_iff_infEDist_zero_of_closed τ.isClosed_of_finiteDimensional).mpr
    (le_antisymm (ge_of_tendsto' h bound) (by simp))

/-! ### Strata in linear subspaces -/

/-- A relatively open subset of a linear subspace `L` is an embedded submanifold with the tangent
space `L` at all points. -/
theorem isSubmanifold_inter_subspace {U : Set X} (hU : IsOpen U) (L : Submodule ℝ X) :
    IsSubmanifold (U ∩ (L : Set X)) (Module.finrank ℝ L) fun _ ↦ L :=
  fun p hp ↦ ⟨OpenPartialHomeomorph.ofSet U hU, L, hp.1, contDiff_id.contDiffOn,
    contDiff_id.contDiffOn, rfl, fun x hx ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩, fun x _ _ ↦ by
      change L = L.comap ((fderiv ℝ id x : X →L[ℝ] X) : X →ₗ[ℝ] X)
      rw [fderiv_id]
      exact (Submodule.comap_id L).symm⟩

/-- An embedded submanifold is locally connected. -/
theorem IsSubmanifold.locallyConnectedSpace {S : Set X} {d : ℕ} {T : X → Submodule ℝ X}
    (h : IsSubmanifold S d T) : LocallyConnectedSpace S := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun p U hU ↦ ?_
  obtain ⟨φ, L, hp, -, -, -, mem, -⟩ := h p p.2
  obtain ⟨W, hW, sub⟩ := (mem_nhds_subtype _ _ _).mp hU
  obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hp))
    ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds (by rwa [φ.left_inv hp])))
  -- the inverse of the chart takes a small ball of `L` to a neighborhood of `p` in `S`
  have target : Metric.ball (φ p) r ∩ L ⊆ φ.target := fun y hy ↦ (ball hy.1).1
  have image := φ.symm_image_eq_source_inter_preimage target
  have range : φ.symm '' (Metric.ball (φ p) r ∩ L) ⊆ Set.range (Subtype.val : S → X) := by
    rw [image, Subtype.range_coe]
    exact fun x hx ↦ (mem x hx.1).mpr hx.2.2
  refine ⟨Subtype.val ⁻¹' (φ.symm '' (Metric.ball (φ p) r ∩ L)), ?_, ?_, ?_⟩
  · filter_upwards [continuousAt_subtypeVal.preimage_mem_nhds (inter_mem
      (φ.open_source.mem_nhds hp)
      ((φ.continuousAt hp).preimage_mem_nhds (Metric.ball_mem_nhds _ pos)))] with x hx
    exact image ▸ ⟨hx.1, hx.2, (mem x hx.1).mp x.2⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image, Set.image_preimage_eq_of_subset range]
    exact ((convex_ball _ _).inter L.convex).isPreconnected.image _
      (φ.continuousOn_symm.mono target)
  · rintro x ⟨y, hy, eq⟩
    exact sub (show (x : X) ∈ W from eq ▸ (ball hy.1).2)

/-- **Strata in linear subspaces.** A partition of a closed set into finitely many relatively open
subsets of linear subspaces is a Whitney stratification if it satisfies the condition of the
frontier. -/
theorem isWhitneyStratification_of_subspaces [FiniteDimensional ℝ X] {ι : Type} [Finite ι]
    {Z : Set X} {S : ι → Set X} (L : ι → Submodule ℝ X) (isClosed : IsClosed Z)
    (iUnion_eq : ⋃ i, S i = Z) (nonempty : ∀ i, (S i).Nonempty)
    (disjoint : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (linear : ∀ i, ∃ U : Set X, IsOpen U ∧ S i = U ∩ (L i : Set X))
    (subset_closure : ∀ i j, (S i ∩ closure (S j)).Nonempty → S i ⊆ closure (S j)) :
    IsWhitneyStratification Z S (fun i ↦ Module.finrank ℝ (L i)) fun i _ ↦ L i := by
  have sub (j : ι) : S j ⊆ L j := by
    obtain ⟨U, -, e⟩ := linear j
    exact e ▸ Set.inter_subset_right
  have incl {i j : ι} {p : X} {x : ℕ → X} (hp : p ∈ S i) (hx : ∀ n, x n ∈ S j)
      (lim : Tendsto x atTop (𝓝 p)) : S i ⊆ L j :=
    (subset_closure i j ⟨p, hp, mem_closure_of_tendsto lim (.of_forall hx)⟩).trans
      (closure_minimal (sub j) (L j).isClosed_of_finiteDimensional)
  refine ⟨inferInstance, isClosed, iUnion_eq, nonempty, disjoint, fun i ↦ ?_, subset_closure,
    ?_, ?_⟩
  · obtain ⟨U, hU, e⟩ := linear i
    rw [e]
    exact isSubmanifold_inter_subspace hU _
  · intro i j _ p hp x hx lim τ h
    obtain ⟨U, hU, e⟩ := linear i
    exact (stratification_le_of_isOpen hU (e ▸ hp) (e ▸ incl hp hx lim)).trans
      (h.ge_of_forall_ge fun _ ↦ le_rfl)
  · intro i j _ p hp x y hx hy lim _ τ ℓ h hℓ
    exact (hℓ.le_of_forall_le fun n ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((L j).sub_mem (sub j (hx n)) (incl hp hx lim (hy n)))).trans
      (h.ge_of_forall_ge fun _ ↦ le_rfl)

/-- The strata contained in a closed union of strata are a Whitney stratification of this union. -/
theorem IsWhitneyStratification.comp {ι κ : Type} {W Z : Set X} {S : ι → Set X} {d : ι → ℕ}
    {T : ι → X → Submodule ℝ X} (h : IsWhitneyStratification W S d T) {f : κ → ι}
    (hf : Function.Injective f) (isClosed : IsClosed Z) (iUnion_eq : ⋃ k, S (f k) = Z) :
    IsWhitneyStratification Z (fun k ↦ S (f k)) (fun k ↦ d (f k)) fun k ↦ T (f k) :=
  have := h.finite
  ⟨.of_injective f hf, isClosed, iUnion_eq, fun _ ↦ h.nonempty _,
    fun _ _ ne ↦ h.disjoint (hf.ne ne),
    fun _ ↦ h.submanifold _, fun _ _ ↦ h.subset_closure _ _,
    fun _ _ ne ↦ h.whitney_a _ _ (hf.ne ne), fun _ _ ne ↦ h.whitney_b _ _ (hf.ne ne)⟩

end Resolution
