module

public import HomDescent.OperatorLevels

/-!
# Smooth operators from compatible level operators

Project a source vector and apply the corresponding operator at each
level. The compatible values recover a unique smooth target vector.
Density of the projected source vectors detects equality at each level.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

universe u v

/-- Source projections with dense range and a target realized by compatible tuples. -/
structure VectorReadings (W : FreeTower) (M : Type u) (N : Type v)
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N] where
  s : ∀ n, M →L[ℂ] W.L.M n
  t : ∀ n, N →L[ℂ] W.L.N n
  src_compat : ∀ n z, W.L.p (Nat.le_succ n) (s (n + 1) z) = s n z
  tgt_compat : ∀ n z, W.L.q (Nat.le_succ n) (t (n + 1) z) = t n z
  dense : ∀ n, DenseRange (s n)
  embedding : Topology.IsEmbedding (fun y n ↦ t n y)
  realize : ∀ y : ∀ n, W.L.N n,
    (∀ n, W.L.q (Nat.le_succ n) (y (n + 1)) = y n) → ∃ z, ∀ n, t n z = y n

namespace VectorReadings

variable {W : FreeTower}
  {M : Type u} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  {N : Type v} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  (H : W.VectorReadings M N)

theorem ext {z w : N} (h : ∀ n, H.t n z = H.t n w) : z = w :=
  H.embedding.injective (funext h)

theorem block_ext (n : ℕ) {x y : W.tower.X n}
    (h : ∀ z, W.operator n x (H.s n z) = W.operator n y (H.s n z)) : x = y := by
  apply W.operator_injective n
  exact ContinuousLinearMap.ext (congrFun ((H.dense n).equalizer
    (W.operator n x).continuous (W.operator n y).continuous (funext h)))

theorem operator_step (n : ℕ) (x : W.tower.X (n + 1)) (z : M) :
    W.operator n (W.tower.ρ n x) (H.s n z) =
      W.L.q (Nat.le_succ n) (W.operator (n + 1) x (H.s (n + 1) z)) := by
  rw [← H.src_compat n z]
  exact W.operator_down (Nat.le_succ n) x (H.s (n + 1) z)

/-- Readings of the same smooth operator agree under the adjacent transitions. -/
theorem compatible (x : ∀ n, W.tower.X n) (f : M →L[ℂ] N)
    (h : ∀ n z, H.t n (f z) = W.operator n (x n) (H.s n z)) :
    ∀ n, W.tower.ρ n (x (n + 1)) = x n := by
  intro n
  apply H.block_ext n
  intro z
  rw [H.operator_step, ← h, H.tgt_compat, h]

theorem exists_operator (x : W.tower.limit) :
    ∃ f : M →L[ℂ] N, ∀ n z, H.t n (f z) = W.operator n (x.val n) (H.s n z) := by
  have step (z : M) (n : ℕ) :
      W.L.q (Nat.le_succ n) (W.operator (n + 1) (x.val (n + 1)) (H.s (n + 1) z)) =
        W.operator n (x.val n) (H.s n z) := by
    rw [← H.operator_step, x.property n]
  choose g hg using fun z ↦ H.realize (fun n ↦ W.operator n (x.val n) (H.s n z)) (step z)
  let f : M →ₗ[ℂ] N :=
    { toFun := g
      map_add' := by
        intro z w
        apply H.ext
        intro n
        rw [hg, map_add, map_add, map_add, hg, hg]
      map_smul' := by
        intro c z
        apply H.ext
        intro n
        change H.t n (g (c • z)) = H.t n (c • g z)
        rw [hg, map_smul, map_smul, map_smul, hg] }
  have cont : Continuous f := by
    apply H.embedding.isInducing.continuous_iff.mpr
    refine continuous_pi fun n ↦ ?_
    change Continuous fun z ↦ H.t n (g z)
    simp_rw [hg]
    exact (W.operator n (x.val n)).continuous.comp (H.s n).continuous
  exact ⟨⟨f, cont⟩, fun n z ↦ hg z n⟩

variable [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]

/-- A compatible cochain determines one continuous operator on smooth vectors. -/
def operator : W.tower.limit →ₗ[ℂ] (M →L[ℂ] N) where
  toFun x := (H.exists_operator x).choose
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro z
    apply H.ext
    intro n
    change H.t n ((H.exists_operator (x + y)).choose z) =
      H.t n ((H.exists_operator x).choose z + (H.exists_operator y).choose z)
    rw [map_add, (H.exists_operator (x + y)).choose_spec, (H.exists_operator x).choose_spec,
      (H.exists_operator y).choose_spec]
    change W.operator n (x.val n + y.val n) (H.s n z) = _
    rw [map_add, add_apply]
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro z
    apply H.ext
    intro n
    change H.t n ((H.exists_operator (c • x)).choose z) =
      H.t n (c • (H.exists_operator x).choose z)
    rw [map_smul, (H.exists_operator (c • x)).choose_spec, (H.exists_operator x).choose_spec]
    change W.operator n (c • x.val n) (H.s n z) = _
    rw [map_smul, smul_apply]

theorem operator_eval (x : W.tower.limit) (n : ℕ) (z : M) :
    H.t n (H.operator x z) = W.operator n (x.val n) (H.s n z) :=
  (H.exists_operator x).choose_spec n z

theorem operator_injective : Function.Injective H.operator := by
  intro x y h
  apply W.tower.ext_limit
  intro n
  apply H.block_ext n
  intro z
  rw [W.tower.eval_apply, W.tower.eval_apply, ← H.operator_eval, ← H.operator_eval, h]

end VectorReadings
end HomDescent.FreeTower
