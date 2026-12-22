module

public import Submersion.Factorization.Rapid
public import Mathlib.Tactic.Module

/-!
# From value and acceleration estimates to rapid second jets

The mean value estimate on the segment between x/2 and x works in a real
normed space. It does not require a finite-dimensional range.
-/

@[expose] public section

noncomputable section

open Filter Set Metric Topology
open scoped ContDiff

namespace Submersion.Factorization

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set ℝ} {u : ℝ → V}

/-- Only the second derivative on the puncture is estimated here. -/
def Acceleration (u : ℝ → V) : Prop :=
  ∀ n : ℕ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖deriv (deriv u) t‖ ≤ ‖t‖ ^ n

/-- Estimate a first derivative using two values and a second derivative bound. -/
theorem velocity_bound {x y K : ℝ} (p : 0 ≤ K)
    (s : ∀ t ∈ uIcc y x, DifferentiableAt ℝ u t)
    (d : ∀ t ∈ uIcc y x, DifferentiableAt ℝ (deriv u) t)
    (bound : ∀ t ∈ uIcc y x, ‖deriv (deriv u) t‖ ≤ K) :
    ‖y-x‖ * ‖deriv u x‖ ≤ ‖u y‖ + ‖u x‖ + K * ‖y-x‖ * ‖y-x‖ := by
  have cv : Convex ℝ (uIcc y x) := convex_uIcc _ _
  let e (t : ℝ) := (t - x) • deriv u x - u t
  have de (t) (ht : t ∈ uIcc y x) : HasDerivAt e (deriv u x - deriv u t) t := by
    simpa only [one_smul] using
      (((hasDerivAt_id' t).sub_const x).smul_const (deriv u x)).fun_sub (s t ht).hasDerivAt
  have control (t) (ht : t ∈ uIcc y x) : ‖deriv e t‖ ≤ K * ‖y-x‖ := by
    rw [(de t ht).deriv, norm_sub_rev]
    refine (cv.norm_image_sub_le_of_norm_deriv_le d bound right_mem_uIcc ht).trans
      (mul_le_mul_of_nonneg_left ?_ p)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    rcases mem_uIcc.mp ht with h | h <;> constructor <;>
      linarith [le_abs_self (y-x), neg_le_abs (y-x)]
  have err := cv.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (de t ht).differentiableAt) control right_mem_uIcc left_mem_uIcc
  rw [show e y - e x = (y-x) • deriv u x - (u y - u x) by unfold e; module] at err
  have est := (norm_sub_norm_le _ _).trans err
  rw [norm_smul] at est
  linarith only [est, norm_sub_le (u y) (u x)]

private theorem half_segment {x t : ℝ} (hx : x ≠ 0) (ht : t ∈ uIcc (x/2) x) :
    t ≠ 0 ∧ ‖t‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  rcases lt_or_gt_of_ne hx with l | r
  · rw [abs_of_neg l]
    rcases mem_uIcc.mp ht with h | h <;> exact ⟨ne_of_lt (by linarith), by constructor <;> linarith⟩
  · rw [abs_of_pos r]
    rcases mem_uIcc.mp ht with h | h <;> exact ⟨ne_of_gt (by linarith), by constructor <;> linarith⟩

theorem rapid_velocity (op : IsOpen I) (h0 : 0 ∈ I)
    (s : ContDiffOn ℝ ∞ u (I \ {0})) (h : Rapid u) (acc : Acceleration u) :
    Rapid (deriv u) := by
  intro n
  obtain ⟨ε, he, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (((h (n+2)).and (eventually_nhdsWithin_iff.mp (acc n))).and (op.eventually_mem h0))
  filter_upwards [closedBall_mem_nhds (0 : ℝ) he,
    closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with x hx hs
  by_cases hz : x = 0
  · subst x
    rw [h.hasDerivAt.deriv, norm_zero]
    positivity
  have le : ‖x‖ ≤ ε := by simpa [mem_closedBall] using hx
  have small : ‖x‖ ≤ 1/8 := by simpa [mem_closedBall] using hs
  let S := uIcc (x/2) x
  have left : x/2 ∈ S := left_mem_uIcc
  have right : x ∈ S := right_mem_uIcc
  have data (t : ℝ) (ht : t ∈ S) := sub (show t ∈ closedBall (0 : ℝ) ε by
    rw [mem_closedBall, dist_zero_right]
    exact (half_segment hz ht).2.trans le)
  have mem (t) (ht : t ∈ S) : I \ {0} ∈ 𝓝 t :=
    (op.sdiff isClosed_singleton).mem_nhds ⟨(data t ht).2, (half_segment hz ht).1⟩
  have d := s.deriv_of_isOpen (op.sdiff isClosed_singleton) (show ∞ + 1 ≤ ∞ by simp)
  have val (t) (ht : t ∈ S) : ‖u t‖ ≤ ‖x‖ ^ (n+2) :=
    (data t ht).1.1.trans (pow_le_pow_left₀ (norm_nonneg _) (half_segment hz ht).2 _)
  have bound (t) (ht : t ∈ S) : ‖deriv (deriv u) t‖ ≤ ‖x‖ ^ n :=
    ((data t ht).1.2 (half_segment hz ht).1).trans
      (pow_le_pow_left₀ (norm_nonneg _) (half_segment hz ht).2 _)
  have estimate := velocity_bound (pow_nonneg (norm_nonneg _) n)
    (fun t ht ↦ (s.contDiffAt (mem t ht)).differentiableAt (by simp))
    (fun t ht ↦ (d.contDiffAt (mem t ht)).differentiableAt (by simp)) bound
  rw [show ‖x/2 - x‖ = ‖x‖ / 2 by
    rw [show x/2 - x = -(x/2) by ring, norm_neg, norm_div]
    norm_num] at estimate
  have diff := add_le_add (val _ left) (val _ right)
  rw [pow_add, sq] at diff
  have scale := mul_le_mul_of_nonneg_left small (show 0 ≤ ‖x‖ ^ n * ‖x‖ by positivity)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [estimate, diff, scale, show 0 ≤ ‖x‖ ^ n * ‖x‖ by positivity]

/-- The regularity and decay of one column in Theorem III. -/
structure SecondJet (I : Set ℝ) (u : ℝ → V) : Prop where
  smooth : ContDiffOn ℝ ∞ u (I \ {0})
  regular : ContDiffOn ℝ 2 u I
  value : Rapid u
  velocity : Rapid (deriv u)
  acceleration : Rapid (deriv (deriv u))

theorem second_jet (op : IsOpen I) (h0 : 0 ∈ I)
    (s : ContDiffOn ℝ ∞ u (I \ {0})) (h : Rapid u) (acc : Acceleration u) :
    SecondJet I u := by
  have v := rapid_velocity op h0 s h acc
  have a : Rapid (deriv (deriv u)) := by
    intro n
    filter_upwards [eventually_nhdsWithin_iff.mp (acc n)] with t ht
    by_cases z : t = 0
    · subst t
      rw [v.hasDerivAt.deriv, norm_zero]
      positivity
    · exact ht z
  refine ⟨s, ?_, h, v, a⟩
  apply extend_order (m := 2) op s
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · simpa using h
  · simpa using v
  · simpa [iteratedDeriv_succ] using a

theorem Rapid.map (L : V →L[ℝ] W) (h : Rapid u) : Rapid (L ∘ u) :=
  rapid_iff.mpr fun n ↦ (L.isBigO_comp u _).trans (rapid_iff.mp h n)

theorem SecondJet.map (L : V →L[ℝ] W) (op : IsOpen I) (h0 : 0 ∈ I)
    (h : SecondJet I u) : SecondJet I (L ∘ u) := by
  have eq : deriv (L ∘ u) =ᶠ[𝓝 0] L ∘ deriv u := by
    filter_upwards [op.eventually_mem h0] with x hx
    have d := ((h.regular.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    exact (L.hasFDerivAt.comp_hasDerivAt x d).deriv
  have d := h.regular.deriv_of_isOpen op (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  refine ⟨L.contDiff.comp_contDiffOn h.smooth, L.contDiff.comp_contDiffOn h.regular,
    h.value.map L, ?_, ?_⟩
  · intro n
    filter_upwards [eq, h.velocity.map L n] with x hx hle
    rwa [hx]
  · intro n
    filter_upwards [op.eventually_mem h0, eq.deriv, h.acceleration.map L n] with x hx e hle
    have dd := ((d.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    rw [e, (L.hasFDerivAt.comp_hasDerivAt x dd).deriv]
    exact hle

end Submersion.Factorization
