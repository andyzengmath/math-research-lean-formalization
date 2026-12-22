module

public import HomDescent.LimitOperator
public import HomDescent.OperatorLevels

/-!
# Realizing inverse-limit cochains on smooth modules

Balanced extension sends a homogeneous module map to a compatible tuple of
level operators. Conversely, the level degrees and signed action equations
recover the corresponding conditions on the smooth map. Projecting the
signed commutator identifies the two differentials.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

universe w

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]

/-- The two smooth modules, their completed projections, and reconstruction
of the target from compatible vectors. -/
structure ModuleReadings (W : FreeTower) (X : Curved.Connection D M)
    (Y : Curved.Connection D N) where
  coeff : ∀ n, CoefficientProjection D (W.L.coeff n)
  src : ∀ n, GradedExtension.{w} (coeff n).coeff X (W.L.src n)
  tgt : ∀ n, GradedExtension.{w} (coeff n).coeff Y (W.L.tgt n)
  src_chain : ∀ n z, (W.L.src n).d ((src n).vector z) = (src n).vector (X.d z)
  tgt_chain : ∀ n y, (W.L.tgt n).d ((tgt n).vector y) = (tgt n).vector (Y.d y)
  src_compat : ∀ n z, W.L.p (Nat.le_succ n) ((src (n + 1)).vector z) = (src n).vector z
  tgt_compat : ∀ n y, W.L.q (Nat.le_succ n) ((tgt (n + 1)).vector y) = (tgt n).vector y
  embedding : Topology.IsEmbedding (fun y n ↦ (tgt n).vector y)
  realize : ∀ y : ∀ n, W.L.N n, (∀ n, W.L.q (Nat.le_succ n) (y (n + 1)) = y n) →
    ∃ z, ∀ n, (tgt n).vector z = y n
  reflect : ∀ i y, (∀ n, (tgt n).vector y ∈ (W.L.tgt n).grade i) → y ∈ Y.grade i

namespace ModuleReadings

variable {W : FreeTower} {X : Curved.Connection D M} {Y : Curved.Connection D N}
  (H : W.ModuleReadings X Y)

def vectors : W.VectorReadings M N where
  s n := (H.src n).vector
  t n := (H.tgt n).vector
  src_compat := H.src_compat
  tgt_compat := H.tgt_compat
  dense n := (H.src n).toBalancedExtension.dense (H.coeff n).dense
  embedding := H.embedding
  realize := H.realize

theorem faithful : Function.Injective H.vectors.operator :=
  H.vectors.operator_injective

theorem target_ext {y z : N} (h : ∀ n, (H.tgt n).vector y = (H.tgt n).vector z) : y = z :=
  H.vectors.ext h

theorem operator_eval (x : W.tower.limit) (n : ℕ) (z : M) :
    (H.tgt n).vector (H.vectors.operator x z) =
      W.operator n (W.tower.eval n x) ((H.src n).vector z) :=
  H.vectors.operator_eval x n z

/-- Membership in a limit grade gives the degree and signed action rule
on all smooth vectors. -/
theorem operator_mem {i : ℤ} {x : W.tower.limit} (hx : x ∈ W.tower.limitC.grade i) :
    H.vectors.operator x ∈ X.hom Y i := by
  have level (n : ℕ) :
      W.operator n (W.tower.eval n x) ∈ (W.L.src n).hom (W.L.tgt n) i :=
    W.operator_mem_iff.mpr (W.tower.mem_limitGrade.mp hx n)
  refine ⟨?_, ?_⟩
  · intro j z hz
    apply H.reflect
    intro n
    rw [H.operator_eval]
    exact (level n).1 j _ ((H.src n).vector_grade hz)
  · intro j a ha z
    apply H.target_ext
    intro n
    rw [H.operator_eval, (H.src n).equivariant, map_smul (H.tgt n).vector,
      (H.tgt n).equivariant, H.operator_eval]
    exact (level n).2 j _ ((H.coeff n).grade j a ha) _

/-- The inverse coordinates of the balanced extensions agree on projected
vectors, so they define a single cochain in the inverse limit. -/
theorem realize_hom {i : ℤ} (f : X.hom Y i) :
    ∃ x ∈ W.tower.limitC.grade i, H.vectors.operator x = f.val := by
  let t (n : ℕ) := (H.src n).extend (H.tgt n) (H.coeff n).grade f
  let c (n : ℕ) : W.A.blocks.grade n i := (W.L.coord n i).symm (t n)
  have agree (n : ℕ) (z : M) :
      (H.tgt n).vector (f.val z) = W.operator n (c n).val ((H.src n).vector z) := by
    have hc : W.L.coord n i (c n) = t n := (W.L.coord n i).apply_symm_apply _
    rw [W.operator_grade n i (c n), hc]
    exact ((H.src n).extend_vector (H.tgt n) (H.coeff n).grade f z).symm
  let x : W.tower.limit :=
    ⟨fun n ↦ (c n).val, H.vectors.compatible (fun n ↦ (c n).val) f.val agree⟩
  refine ⟨x, W.tower.mem_limitGrade.mpr (fun n ↦ (c n).property), ?_⟩
  apply ContinuousLinearMap.ext
  intro z
  apply H.target_ext
  intro n
  rw [H.operator_eval]
  exact (agree n z).symm

theorem grade_range (i : ℤ) :
    (W.tower.limitC.grade i).map H.vectors.operator = X.hom Y i := by
  apply Submodule.ext
  intro f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact H.operator_mem hx
  · exact fun hf ↦ H.realize_hom (i := i) ⟨f, hf⟩

theorem eval_d {i : ℤ} {x : W.tower.limit} (hx : x ∈ W.tower.limitC.grade i) :
    H.vectors.operator (W.tower.limitC.d x) = X.homD Y i (H.vectors.operator x) := by
  apply ContinuousLinearMap.ext
  intro z
  apply H.target_ext
  intro n
  rw [H.operator_eval, W.tower.eval_d, W.operator_d n i _ (W.tower.mem_limitGrade.mp hx n),
    Curved.Connection.homD_apply, Curved.Connection.homD_apply, map_sub, map_smul,
    ← H.tgt_chain, H.src_chain, H.operator_eval, H.operator_eval]

end ModuleReadings
end HomDescent.FreeTower
