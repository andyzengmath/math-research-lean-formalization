module

public import Submersion.Interval.Monic.Degree

/-!
# Powers of the distance to a Taylor center

One multiplication increases the number of vanishing jets by one.
The mean value estimate is local to the unique segment between the
center and the point of evaluation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Interval.Local

open Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z a B : ℝ} {f : ℝ → V} {k : ℕ}

theorem shift_jets (s : ContDiffAt ℝ ∞ f z) (vanish : ∀ i < k, iteratedDeriv i f z = 0) :
    ∀ i < k+1, iteratedDeriv i (fun t ↦ (t-z) • f t) z = 0 := by
  induction k generalizing f with
  | zero =>
    intro i hi
    simp [show i = 0 by omega]
  | succ k ih =>
    rintro (_ | i) hi
    · simp
    have ds : ContDiffAt ℝ ∞ (deriv f) z := s.derivWithin (by simp)
    have one : ContDiffAt ℝ 1 f z := s.of_le (by simp)
    have eq : deriv (fun t ↦ (t-z) • f t) =ᶠ[𝓝 z] (fun t ↦ (t-z) • deriv f t + f t) := by
      filter_upwards [one.eventually (by simp)] with x hx
      have d := (hasDerivAt_id' x).sub_const z
      rw [deriv_fun_smul d.differentiableAt (hx.differentiableAt one_ne_zero), d.deriv, one_smul]
    rw [iteratedDeriv_succ', eq.iteratedDeriv_eq,
      iteratedDeriv_fun_add (f := fun t ↦ (t-z) • deriv f t)
      ((contDiffAt_id.sub contDiffAt_const).smul (ds.of_le (by simp))) (s.of_le (by simp)),
      ih ds (fun j hj ↦ by rw [← iteratedDeriv_succ']; exact vanish _ (by omega)) i
        (by omega), vanish _ (by omega), zero_add]

theorem taylor_bound (b : Bound (box a) k f B) (hz : z ∈ box a)
    (vanish : ∀ i < k, iteratedDeriv i f z = 0)
    {x : ℝ} (hx : x ∈ box a) (j : ℕ) (hj : j ≤ k) :
    ‖iteratedDeriv j f x‖ ≤ B * ‖x-z‖ ^ (k-j) := by
  suffices ∀ (l i : ℕ), i+l = k → ∀ t ∈ box a,
      ‖iteratedDeriv i f t‖ ≤ B * ‖t-z‖ ^ l from this _ _ (by omega) x hx
  intro l
  induction l with
  | zero =>
    intro i e t ht
    simpa using b.jets.2 t ht i (by omega)
  | succ l ih =>
    intro i eq t ht
    let S := box a ∩ closedBall z ‖t-z‖
    have cv : Convex ℝ S := (convex_Ioo _ _).inter (convex_closedBall _ _)
    have dz (y) (hy : y ∈ S) : DifferentiableAt ℝ (iteratedDeriv i f) y :=
      ((smooth_jet isOpen_Ioo b.on i).contDiffAt
        (isOpen_Ioo.mem_nhds hy.1)).differentiableAt (by simp)
    have bound (y) (hy : y ∈ S) :
        ‖deriv (iteratedDeriv i f) y‖ ≤ B * ‖t-z‖ ^ l := by
      rw [← iteratedDeriv_succ]
      have le : ‖y-z‖ ≤ ‖t-z‖ := by simpa [mem_closedBall, dist_eq_norm] using hy.2
      exact (ih (i+1) (by omega) y hy.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) le l) b.jets.1)
    have e := cv.norm_image_sub_le_of_norm_deriv_le dz bound
      (show z ∈ S from ⟨hz, mem_closedBall_self (norm_nonneg _)⟩)
      (show t ∈ S from ⟨ht, by rw [mem_closedBall, dist_eq_norm]⟩)
    rwa [vanish _ (by omega), sub_zero, mul_assoc, ← pow_succ] at e

end Submersion.Interval.Local
