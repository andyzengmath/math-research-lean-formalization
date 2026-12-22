module

public import HomDescent.ScaleModule

/-!
# Reconstruction and grading of the smooth free tensor

The shifted tensor completion recovers every compatible tuple in the original
levels. Approximating at one high level controls all earlier evaluations.
Applied to the closed smooth grades, this detects homogeneity at the levels.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace HomDescent

theorem Shifted.tensor_realize (W : Shifted) (i : W.I) {S : Type*}
    [AddCommGroup S] [Module ℂ S] (p : ∀ r, S →ₗ[ℂ] W.E i r)
    (compat : ∀ {m n} (h : n ≤ m) x, W.p i h (p m x) = p n x)
    (dense : ∀ r, DenseRange (p r)) (y : W.blocks.output i) :
    ∃ z : W.tensorCompletion i p, ∀ n, W.tensorEval i p n z = y.val n := by
  have eq := W.blocks.completion_eq i (W.tensorFamily i p)
    (fun t n ↦ (W.tensor i (W.index i (n + 1))).map_project (p (W.index i (n + 1)))
      (W.tensor i (W.index i n)) (W.p i (W.index_mono i (Nat.le_succ n)))
      (p (W.index i n)) (compat (W.index_mono i (Nat.le_succ n))) t)
    (fun n ↦ (W.tensor i (W.index i n)).project_dense (p (W.index i n)) (dense _))
  exact ⟨⟨y.val, eq.ge y.property⟩, fun _ ↦ rfl⟩

namespace FormScale

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)
  (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Restricting the evaluations to the system indices recovers the subtype map. -/
theorem eval_embedding :
    Topology.IsEmbedding (fun x : F.Smooth E ↦ fun n ↦ F.eval E n x) := by
  let p : (∀ n, (F.tensor E n).X) → ∀ n, (F.tensor E ((F.system E).index () n)).X :=
    fun y n ↦ y ((F.system E).index () n)
  have hp : Continuous p := continuous_pi fun n ↦ continuous_apply ((F.system E).index () n)
  have eq : p ∘ (fun x : F.Smooth E ↦ fun n ↦ F.eval E n x) =
      (fun x : F.Smooth E ↦ x.val) := by
    funext x n
    exact DFunLike.congr_fun (F.eval_eq E n) x
  refine Topology.IsEmbedding.of_comp (continuous_pi fun n ↦ (F.eval E n).continuous) hp ?_
  rw [eq]
  exact Topology.IsEmbedding.subtypeVal

/-- A tuple compatible with adjacent tensor transitions comes from a smooth tensor. -/
theorem eval_realize (y : ∀ n, (F.tensor E n).X)
    (h : ∀ n, F.tensorDown E (Nat.le_succ n) (y (n + 1)) = y n) :
    ∃ x, ∀ n, F.eval E n x = y n := by
  let z : (F.system E).blocks.output () :=
    ⟨fun n ↦ y ((F.system E).index () n), fun n ↦ h ((F.system E).index () n)⟩
  obtain ⟨x, hx⟩ := (F.system E).tensor_realize () F.read F.down_read F.dense z
  refine ⟨x, fun n ↦ ?_⟩
  have eq : F.eval E ((F.system E).index () n) x = y ((F.system E).index () n) := by
    rw [F.eval_eq]
    exact hx n
  rwa [F.system_index] at eq

theorem eval_dist_le {m n : ℕ} (h : n ≤ m) (x y : F.Smooth E) :
    dist (F.eval E n x) (F.eval E n y) ≤ dist (F.eval E m x) (F.eval E m y) := by
  have bound : ‖F.tensorDown E h‖ ≤ 1 :=
    ((F.tensor E m).norm_map_le (F.tensor E n) (F.down h)).trans (F.down_norm h)
  rw [dist_eq_norm, dist_eq_norm, ← F.tensorDown_eval E h x, ← F.tensorDown_eval E h y,
    ← map_sub]
  exact ((F.tensorDown E h).le_of_opNorm_le bound _).trans_eq (one_mul _)

/-- Choose approximations at successively higher levels. Contractivity makes
the same sequence converge in every fixed coordinate. -/
theorem mem_closure_of_eval {s : Set (F.Smooth E)} {x : F.Smooth E}
    (h : ∀ n, F.eval E n x ∈ closure (F.eval E n '' s)) : x ∈ closure s := by
  have pos : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have approx (m : ℕ) : ∃ z ∈ s, dist (F.eval E m x) (F.eval E m z) < (1 / 2 : ℝ) ^ m := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (h m) _ (pow_pos pos m)
    exact ⟨z, hz, hd⟩
  choose z hz hd using approx
  have lim : Tendsto z atTop (𝓝 x) := by
    rw [(F.eval_embedding E).tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    change Tendsto (fun m ↦ F.eval E n (z m)) atTop (𝓝 (F.eval E n x))
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have small := tendsto_pow_atTop_nhds_zero_of_lt_one pos.le (half_lt_self zero_lt_one)
    filter_upwards [eventually_ge_atTop n, small.eventually (gt_mem_nhds hε)] with m hm hεm
    rw [dist_comm]
    exact (F.eval_dist_le E hm x (z m)).trans_lt ((hd m).trans hεm)
  exact mem_closure_of_tendsto lim (Eventually.of_forall hz)

namespace Free

variable {F E} {gr : ℤ → Submodule ℂ E} (M : F.Free E gr) [IsTopologicalAddGroup A]
  (ht : F.Defining) (B : F.AlgebraBounds)

/-- Approximate each homogeneous coefficient in a generating pure tensor
while keeping the fiber vector fixed. -/
theorem eval_grade_dense (n : ℕ) (i : ℤ) :
    ((M.conn ht B n).grade i : Set (F.tensor E n).X) ⊆
      closure (F.eval E n '' (M.X.grade i : Set (F.Smooth E))) := by
  let W := (M.X.grade i).map (F.eval E n).toLinearMap
  change (M.conn ht B n).grade i ≤ W.topologicalClosure
  rw [M.grade_piece, Projective.piece]
  refine Submodule.topologicalClosure_minimal _ ?_ W.isClosed_topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨v, e, ⟨q, j, hv, he, hqj⟩, rfl⟩
  refine closure_minimal ?_
    (W.isClosed_topologicalClosure.preimage ((F.tensor E n).tmul.flip e).continuous)
    (F.grade_dense n q hv)
  rintro _ ⟨a, ha, rfl⟩
  change (F.tensor E n).tmul (F.read n a) e ∈ W.topologicalClosure
  apply W.le_topologicalClosure
  refine ⟨F.pureTensor E a e, ?_, F.eval_pure E n a e⟩
  rw [M.grades]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨q, j, hqj, a, ha, e, he, rfl⟩)

/-- A smooth vector whose evaluations all have degree `i` has degree `i`. -/
theorem reflect (i : ℤ) (x : F.Smooth E)
    (hx : ∀ n, F.eval E n x ∈ (M.conn ht B n).grade i) : x ∈ M.X.grade i := by
  have h : x ∈ closure (M.X.grade i : Set (F.Smooth E)) :=
    F.mem_closure_of_eval E fun n ↦ M.eval_grade_dense ht B n i (hx n)
  have closed : IsClosed (M.X.grade i : Set (F.Smooth E)) := by
    rw [M.grades]
    exact Submodule.isClosed_topologicalClosure _
  rwa [closed.closure_eq] at h

end Free
end FormScale
end HomDescent
