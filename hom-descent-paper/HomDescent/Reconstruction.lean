module

public import HomDescent.Shifted
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Reconstruction of a completed tensor from its Banach levels

Lemma 3.1. At one level the projective seminorm is the largest seminorm
satisfying the product bound on pure tensors. We identify it by extending
maps through the coefficient seminorm quotient. For the family of levels
we take the separated completion in the product of Banach spaces. A single
approximation at level `m` controls every coordinate up to `m`.
-/

@[expose] public section

noncomputable section
open Filter Topology
open scoped TensorProduct

namespace HomDescent

namespace Projective

universe a u v w

variable {S : Type a} [AddCommGroup S] [Module ℂ S]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : Type v} [NormedAddCommGroup C] [NormedSpace ℂ C]
  (P : Projective.{u,v,w} E C) (p : S →ₗ[ℂ] E)

/-- The coordinate of an algebraic tensor under the coefficient projection. -/
def project : S ⊗[ℂ] C →ₗ[ℂ] P.X :=
  TensorProduct.lift (P.tmul.toLinearMap₁₂.comp p)

theorem project_tmul (x : S) (c : C) :
    P.project p (x ⊗ₜ[ℂ] c) = P.tmul (p x) c := rfl

theorem map_project {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Q : Projective.{_,v,w} F C) (V : E →L[ℂ] F) (q : S →ₗ[ℂ] F)
    (h : ∀ x, V (p x) = q x) (t : S ⊗[ℂ] C) :
    P.map Q V (P.project p t) = Q.project q t := by
  have eq : (P.map Q V).toLinearMap.comp (P.project p) = Q.project q := by
    apply TensorProduct.ext'
    intro x c
    change P.map Q V (P.tmul (p x) c) = Q.tmul (q x) c
    rw [P.map_tmul, h]
  exact DFunLike.congr_fun eq t

theorem project_dense (hp : DenseRange p) : DenseRange (P.project p) := by
  let M := LinearMap.range (P.project p)
  have span : Submodule.span ℂ (Set.range fun z : E × C ↦ P.tmul z.1 z.2) ≤
      M.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, c⟩, rfl⟩
    change P.tmul x c ∈ M.topologicalClosure
    refine hp.induction_on x ?_ ?_
    · exact M.isClosed_topologicalClosure.preimage (P.tmul.flip c).continuous
    · intro s
      exact M.le_topologicalClosure ⟨s ⊗ₜ[ℂ] c, rfl⟩
  intro z
  exact (Submodule.topologicalClosure_minimal _ span M.isClosed_topologicalClosure) (P.dense z)

/-- Descend through the kernel, then extend from the dense range. -/
private theorem factor_contraction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (hp : DenseRange p) (f : S →ₗ[ℂ] Y) (hf : ∀ x, ‖f x‖ ≤ ‖p x‖) :
    ∃ g : E →L[ℂ] Y, (∀ x, g (p x) = f x) ∧ ‖g‖ ≤ 1 := by
  have hker : LinearMap.ker p ≤ LinearMap.ker f := by
    intro x hx
    have h := hf x
    rw [LinearMap.mem_ker.mp hx, norm_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let L : LinearMap.range p →ₗ[ℂ] Y :=
    ((LinearMap.ker p).liftQ f hker).comp p.quotKerEquivRange.symm.toLinearMap
  have eval (x : S) : L ⟨p x, ⟨x, rfl⟩⟩ = f x :=
    congrArg ((LinearMap.ker p).liftQ f hker)
      (p.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩)
  let F := L.mkContinuous 1 (by
    rintro ⟨_, x, rfl⟩
    rw [eval, one_mul]
    exact hf x)
  let g := F.extend (LinearMap.range p).subtypeL
  have dense : DenseRange (LinearMap.range p).subtypeL := by
    intro y
    refine closure_mono ?_ (hp y)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨p x, ⟨x, rfl⟩⟩, rfl⟩
  have agree (x : S) : g (p x) = f x :=
    (F.extend_eq dense isUniformEmbedding_subtypeVal.isUniformInducing
      ⟨p x, ⟨x, rfl⟩⟩).trans (eval x)
  refine ⟨g, agree, g.opNorm_le_bound zero_le_one ?_⟩
  intro y
  rw [one_mul]
  refine hp.induction_on y (isClosed_le g.continuous.norm continuous_norm) ?_
  intro x
  rw [agree]
  exact hf x

/-- The pure-tensor bound passes to arbitrary algebraic sums. The target may
be the Banach completion in another seminorm satisfying the same bound. -/
theorem project_bound (hp : DenseRange p) {Z : Type w}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (L : S ⊗[ℂ] C →ₗ[ℂ] Z)
    (hL : ∀ x c, ‖L (x ⊗ₜ[ℂ] c)‖ ≤ ‖p x‖ * ‖c‖) (t : S ⊗[ℂ] C) :
    ‖L t‖ ≤ ‖P.project p t‖ := by
  let f : S →ₗ[ℂ] (C →L[ℂ] Z) :=
    { toFun := fun x ↦ (L.comp (TensorProduct.mk ℂ S C x)).mkContinuous ‖p x‖ (hL x)
      map_add' := by
        intro x y
        ext c
        change L ((x + y) ⊗ₜ[ℂ] c) = L (x ⊗ₜ[ℂ] c) + L (y ⊗ₜ[ℂ] c)
        rw [TensorProduct.add_tmul, _root_.map_add]
      map_smul' := by
        intro z x
        ext c
        change L ((z • x) ⊗ₜ[ℂ] c) = z • L (x ⊗ₜ[ℂ] c)
        rw [← TensorProduct.smul_tmul', map_smul] }
  have hf (x : S) : ‖f x‖ ≤ ‖p x‖ := (f x).opNorm_le_bound (norm_nonneg _) (hL x)
  obtain ⟨g, hg, bound⟩ := factor_contraction p hp f hf
  have eq : L = (P.lift g).toLinearMap.comp (P.project p) := by
    apply TensorProduct.ext'
    intro x c
    exact ((P.lift_tmul g (p x) c).trans (DFunLike.congr_fun (hg x) c)).symm
  rw [eq]
  exact ((P.lift g).le_of_opNorm_le ((P.norm_lift_le g).trans bound) _).trans_eq (one_mul _)

def projectedSeminorm : Seminorm ℂ (S ⊗[ℂ] C) :=
  (normSeminorm ℂ P.X).comp (P.project p)

/-- The intrinsic projective seminorm, characterized by maximality. We take
the tensor carrier in the universe of the algebraic tensor so its universal
property applies to the completion of any competing seminorm. -/
theorem projective_isGreatest (Q : Projective.{u,v,max a v} E C) (hp : DenseRange p) :
    IsGreatest {q : Seminorm ℂ (S ⊗[ℂ] C) | ∀ x c, q (x ⊗ₜ[ℂ] c) ≤ ‖p x‖ * ‖c‖}
      (Q.projectedSeminorm p) := by
  refine ⟨fun x c ↦ Q.pure_bound (p x) c, ?_⟩
  intro q hq t
  let _ : SeminormedAddCommGroup (S ⊗[ℂ] C) := q.toSeminormedAddCommGroup
  let _ : NormedSpace ℂ (S ⊗[ℂ] C) :=
    { norm_smul_le := fun z x ↦ (map_smul_eq_mul q z x).le }
  let j : S ⊗[ℂ] C →ₗ[ℂ] UniformSpace.Completion (S ⊗[ℂ] C) :=
    UniformSpace.Completion.toComplₗᵢ.toLinearMap
  have norm_j (z) : ‖j z‖ = q z := UniformSpace.Completion.norm_coe z
  rw [← norm_j]
  refine Q.project_bound p hp j ?_ t
  intro x c
  rw [norm_j]
  exact hq x c

end Projective

namespace Blocks

variable (B : Blocks) (i : B.I)

theorem output_closed : IsClosed (B.output i : Set (∀ n, B.Y i n)) := by
  have eq : (B.output i : Set (∀ n, B.Y i n)) =
      ⋂ n, {x | B.p i (Nat.le_succ n) (x (n + 1)) = x n} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [eq]
  exact isClosed_iInter fun n ↦ isClosed_eq
    ((B.p i (Nat.le_succ n)).continuous.comp (continuous_apply (n + 1))) (continuous_apply n)

theorem output_down {m n : ℕ} (h : n ≤ m) {x : ∀ r, B.Y i r} (hx : x ∈ B.output i) :
    B.p i h (x m) = x n := by
  induction m, h using Nat.le_induction with
  | base => exact B.p_self i _ _
  | succ m h ih =>
    rw [← B.p_comp i h (Nat.le_succ m), hx m, ih]

theorem output_dist_le {m n : ℕ} (h : n ≤ m) {x y : ∀ r, B.Y i r}
    (hx : x ∈ B.output i) (hy : y ∈ B.output i) :
    dist (x n) (y n) ≤ dist (x m) (y m) := by
  rw [dist_eq_norm, dist_eq_norm, ← B.output_down i h hx, ← B.output_down i h hy, ← map_sub]
  exact ((B.p i h).le_of_opNorm_le (B.p_norm i h) _).trans_eq (one_mul _)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (u : V →ₗ[ℂ] ∀ n, B.Y i n)
  (compat : ∀ t, u t ∈ B.output i) (dense : ∀ n, DenseRange fun t ↦ u t n)

include compat dense in
/-- Each compatible tuple can be approximated simultaneously in all coordinates. -/
theorem completion_eq : (LinearMap.range u).topologicalClosure = B.output i := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (B.output_closed i)
    rintro _ ⟨t, rfl⟩
    exact compat t
  intro x hx
  have pos : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have approx (m : ℕ) : ∃ t, dist (x m) (u t m) < (1 / 2 : ℝ) ^ m := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp (dense m (x m)) _ (pow_pos pos m)
    exact ⟨t, ht⟩
  choose t ht using approx
  have lim : Tendsto (fun m ↦ u (t m)) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro n
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have small := tendsto_pow_atTop_nhds_zero_of_lt_one pos.le (half_lt_self zero_lt_one)
    filter_upwards [eventually_ge_atTop n, small.eventually (gt_mem_nhds hε)] with m hm hεm
    rw [dist_comm]
    exact (B.output_dist_le i hm hx (compat (t m))).trans_lt ((ht m).trans hεm)
  change x ∈ closure (Set.range u)
  exact mem_closure_of_tendsto lim (Eventually.of_forall fun m ↦ ⟨t m, rfl⟩)

/-- The separated completion in the projected seminorms, with the subspace
topology from the product of the Banach levels. -/
def completionEquiv : (LinearMap.range u).topologicalClosure ≃L[ℂ] B.output i where
  toFun x := ⟨x.val, (B.completion_eq i u compat dense).le x.property⟩
  invFun x := ⟨x.val, (B.completion_eq i u compat dense).ge x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

end Blocks

namespace Shifted

variable (A : Shifted) (i : A.I) {S : Type*} [AddCommGroup S] [Module ℂ S]
  (p : ∀ r, S →ₗ[ℂ] A.E i r)

/-- The dense coefficient projections of a smooth coefficient space induce
the coordinates of the algebraic tensor on the shifted cofinal tail. -/
def tensorFamily : S ⊗[ℂ] A.C i →ₗ[ℂ] ∀ n, (A.tensor i (A.index i n)).X :=
  LinearMap.pi fun n ↦ (A.tensor i (A.index i n)).project (p (A.index i n))

abbrev tensorCompletion := (LinearMap.range (A.tensorFamily i p)).topologicalClosure

def includeTensor : S ⊗[ℂ] A.C i →ₗ[ℂ] A.tensorCompletion i p :=
  LinearMap.codRestrict _ (A.tensorFamily i p) fun t ↦
    (LinearMap.range (A.tensorFamily i p)).le_topologicalClosure ⟨t, rfl⟩

theorem includeTensor_dense : DenseRange (A.includeTensor i p) := by
  intro x
  rw [closure_subtype]
  have hx : x.val ∈ closure (Set.range (A.tensorFamily i p)) := x.property
  refine closure_mono ?_ hx
  rintro _ ⟨t, rfl⟩
  exact ⟨A.includeTensor i p t, ⟨t, rfl⟩, rfl⟩

theorem includeTensor_tendsto {α : Type*} {l : Filter α} {f : α → S ⊗[ℂ] A.C i}
    {t : S ⊗[ℂ] A.C i} :
    Tendsto (fun a ↦ A.includeTensor i p (f a)) l (𝓝 (A.includeTensor i p t)) ↔
      ∀ n, Tendsto (fun a ↦ (A.tensor i (A.index i n)).projectedSeminorm
        (p (A.index i n)) (f a - t)) l (𝓝 0) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun a ↦ A.tensorFamily i p (f a)) l (𝓝 (A.tensorFamily i p t)) ↔ _
  rw [tendsto_pi_nhds]
  refine forall_congr' fun n ↦ ?_
  let e := (A.tensor i (A.index i n)).project (p (A.index i n))
  change Tendsto (fun a ↦ e (f a)) l (𝓝 (e t)) ↔
    Tendsto (fun a ↦ ‖e (f a - t)‖) l (𝓝 0)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm, map_sub]

variable (compat : ∀ {m n} (h : n ≤ m) x, A.p i h (p m x) = p n x)
  (dense : ∀ r, DenseRange (p r))

/-- Lemma 3.1 identifies `A.tensorCompletion i p` with `A.blocks.output i`.
The latter carries the subspace topology used by `Blocks.completionEquiv`. -/
def tensorEquiv :=
  A.blocks.completionEquiv i (A.tensorFamily i p)
    (fun t n ↦ (A.tensor i (A.index i (n + 1))).map_project (p (A.index i (n + 1)))
      (A.tensor i (A.index i n)) (A.p i (A.index_mono i (Nat.le_succ n)))
      (p (A.index i n)) (compat (A.index_mono i (Nat.le_succ n))) t)
    (fun n ↦ (A.tensor i (A.index i n)).project_dense (p (A.index i n)) (dense _))

theorem tensorEquiv_tmul (x : S) (c : A.C i) (n : ℕ) :
    A.blocks.outputEval i n (A.tensorEquiv i p compat dense
      (A.includeTensor i p (x ⊗ₜ[ℂ] c))) =
        (A.tensor i (A.index i n)).tmul (p (A.index i n) x) c := rfl

end Shifted
end HomDescent
