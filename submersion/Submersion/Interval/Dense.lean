module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring

/-!
# Operator-norm smoothness from a dense subspace

We have a tower of bounded evaluation functionals. The tower differentiates
correctly on a linear span and is locally bounded on that span. The quadratic
remainder bound passes to its closure before we take the operator norm.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Asymptotics
open scoped ContDiff

namespace Submersion.Interval

private theorem remainder {u v : ℝ → ℝ} {x y K : ℝ} (p : 0 ≤ K)
    (du : ∀ t ∈ closedBall x ‖y-x‖, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ closedBall x ‖y-x‖, DifferentiableAt ℝ v t)
    (bd : ∀ t ∈ closedBall x ‖y-x‖, ‖deriv v t‖ ≤ K) :
    ‖u y - u x - (y-x) * v x‖ ≤ K * ‖y-x‖ * ‖y-x‖ := by
  have cv := convex_closedBall x ‖y-x‖
  have start := mem_closedBall_self (x := x) (norm_nonneg (y-x))
  let g (t : ℝ) := u t - t * v x
  have dg (t) (ht : t ∈ closedBall x ‖y-x‖) : HasDerivAt g (v t - v x) t := by
    simpa only [one_mul] using (du t ht).fun_sub ((hasDerivAt_id' t).mul_const (v x))
  have bg (t) (ht : t ∈ closedBall x ‖y-x‖) : ‖deriv g t‖ ≤ K * ‖y-x‖ := by
    rw [(dg t ht).deriv]
    have est := cv.norm_image_sub_le_of_norm_deriv_le dv bd start ht
    rw [mem_closedBall, dist_eq_norm] at ht
    exact est.trans (mul_le_mul_of_nonneg_left ht p)
  have stop : y ∈ closedBall x ‖y-x‖ := by rw [mem_closedBall, dist_eq_norm]
  have est := cv.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (dg t ht).differentiableAt) bg start stop
  rwa [show g y - g x = u y - u x - (y-x) * v x by unfold g; ring] at est

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I : Set ℝ} (M : Submodule ℝ H)

def projected (L : ℕ → ℝ → H →L[ℝ] ℝ) (n : ℕ) (x : ℝ) : H →L[ℝ] ℝ :=
  (L n x).comp M.topologicalClosure.starProjection

theorem projected_deriv (op : IsOpen I) {L : ℕ → ℝ → H →L[ℝ] ℝ}
    (diff : ∀ n x, x ∈ I → ∀ v ∈ M, HasDerivAt (fun t ↦ L n t v) (L (n+1) x v) x)
    (bound : ∀ n x, x ∈ I → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ t in 𝓝 x, ∀ v ∈ M, ‖L n t v‖ ≤ K * ‖v‖)
    (n : ℕ) (x : ℝ) (hx : x ∈ I) :
    HasDerivAt (projected M L n) (projected M L (n+1) x) x := by
  obtain ⟨K, p, b⟩ := bound (n+2) x hx
  obtain ⟨δ, hd, sub⟩ := nhds_basis_closedBall.mem_iff.mp (b.and (op.eventually_mem hx))
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε he
  have c : ContinuousAt (fun y ↦ K * ‖y-x‖) x := by fun_prop
  have small : ∀ᶠ y in 𝓝 x, K * ‖y-x‖ < ε := c.eventually (gt_mem_nhds (by simpa using he))
  filter_upwards [closedBall_mem_nhds x hd, small] with y hy hε
  rw [mem_closedBall, dist_eq_norm] at hy
  have inside (t : ℝ) (ht : t ∈ closedBall x ‖y-x‖) :=
    sub (closedBall_subset_closedBall hy ht)
  let R := L n y - L n x - (y-x) • L (n+1) x
  have est (v : H) (hv : v ∈ M) : ‖R v‖ ≤ ε * ‖y-x‖ * ‖v‖ := by
    have hu (t) (ht : t ∈ closedBall x ‖y-x‖) := diff n t (inside t ht).2 v hv
    have hdv (t) (ht : t ∈ closedBall x ‖y-x‖) := diff (n+1) t (inside t ht).2 v hv
    change ‖L n y v - L n x v - (y-x) * L (n+1) x v‖ ≤ _
    refine (remainder (mul_nonneg p (norm_nonneg v)) hu
      (fun t ht ↦ (hdv t ht).differentiableAt) ?_).trans ?_
    · intro t ht
      rw [(hdv t ht).deriv]
      exact (inside t ht).1 _ hv
    · rw [show K * ‖v‖ * ‖y-x‖ * ‖y-x‖ = K * ‖y-x‖ * ‖y-x‖ * ‖v‖ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε.le (norm_nonneg _))
        (norm_nonneg _)
  have closureBound : closure (M : Set H) ⊆ {v | ‖R v‖ ≤ ε * ‖y-x‖ * ‖v‖} :=
    closure_minimal (fun v hv ↦ est v hv)
      (isClosed_le R.continuous.norm (continuous_const.mul continuous_norm))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv := M.topologicalClosure.starProjection_apply_mem v
  change _ ∈ (M.topologicalClosure : Set H) at hv
  rw [Submodule.topologicalClosure_coe] at hv
  exact (show ‖R (M.topologicalClosure.starProjection v)‖ ≤ _ from closureBound hv).trans
    (mul_le_mul_of_nonneg_left (M.topologicalClosure.norm_starProjection_apply_le v)
      (by positivity))

theorem projected_smooth (op : IsOpen I) {L : ℕ → ℝ → H →L[ℝ] ℝ}
    (diff : ∀ n x, x ∈ I → ∀ v ∈ M, HasDerivAt (fun t ↦ L n t v) (L (n+1) x v) x)
    (bound : ∀ n x, x ∈ I → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ t in 𝓝 x, ∀ v ∈ M, ‖L n t v‖ ≤ K * ‖v‖) (n : ℕ) :
    ContDiffOn ℝ ∞ (projected M L n) I := by
  have d := projected_deriv M op diff bound
  have s (k) : DifferentiableOn ℝ (projected M L k) I := fun x hx ↦
    (d k x hx).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing n with
  | zero => simpa using (s n).continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen op]
    exact ⟨s n, by simp, (ih (n+1)).congr fun x hx ↦ (d n x hx).deriv⟩

end Submersion.Interval
