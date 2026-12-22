module

public import Submersion.Factorization.FiniteOrder
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat exponential envelopes for the gauge example

The same smooth function supplies the radial factor, both spike
scales and a rapid upper bound on the products.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Real

def base (x : ℝ) := expNegInvGlue (x^2)
def height (x : ℝ) := base x ^ 3
def cap (x : ℝ) := expNegInvGlue (2*x^2)

theorem glue_flat : FlatAt expNegInvGlue 0 := by
  have s : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  intro i
  have c := s.continuous_iteratedDeriv i (by simp)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((c.tendsto 0).mono_left (show 𝓝[<] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (tendsto_const_nhds (x := (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have eq : expNegInvGlue =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [isOpen_Iio.eventually_mem ht] with y hy
    exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
  rw [eq.iteratedDeriv_eq, iteratedDeriv_const]
  simp

theorem cap_rapid : Rapid cap := by
  have h : Rapid expNegInvGlue := by
    simpa using rapid_jet isOpen_univ (mem_univ 0)
      (show ContDiffOn ℝ ∞ expNegInvGlue univ from expNegInvGlue.contDiff.contDiffOn)
      glue_flat 0
  intro N
  have near := (continuous_id.norm.tendsto (0:ℝ))
  rw [id_eq, norm_zero] at near
  filter_upwards [near.eventually (h N), near.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hx small
  simp only [id_eq, norm_norm] at hx small
  have le : 2*x^2 ≤ ‖x‖ := by
    rw [Real.norm_eq_abs] at small ⊢
    nlinarith only [sq_abs x, mul_le_mul_of_nonneg_left small.le (abs_nonneg x)]
  rw [Real.norm_of_nonneg (show 0 ≤ cap x from expNegInvGlue.nonneg _)]
  exact (expNegInvGlue.monotone le).trans ((le_abs_self _).trans hx)

theorem base_smooth : ContDiff ℝ ∞ base :=
  expNegInvGlue.contDiff.comp (contDiff_id.pow 2)

theorem height_smooth : ContDiff ℝ ∞ height := base_smooth.pow 3

theorem base_pos {x : ℝ} (p : 0 < x) : 0 < base x :=
  expNegInvGlue.pos_of_pos (by positivity)

theorem height_pos {x : ℝ} (p : 0 < x) : 0 < height x := pow_pos (base_pos p) _

theorem base_exp {x : ℝ} (p : 0 < x) : base x = exp (-(x^2)⁻¹) := by
  rw [base, expNegInvGlue, ite_eq_right (not_le.mpr (by positivity))]

theorem height_exp {x : ℝ} (p : 0 < x) : height x = exp (-3/x^2) := by
  rw [height, base_exp p, ← exp_natCast_mul]
  congr 1
  norm_num
  ring

theorem height_mono {x y : ℝ} (p : 0 < x) (le : x ≤ y) : height x ≤ height y :=
  pow_le_pow_left₀ (base_pos p).le (expNegInvGlue.monotone
    (pow_le_pow_left₀ p.le le 2)) _

theorem height_cap (x : ℝ) : height x ≤ cap x := by
  have le : base x ≤ 1 := by
    by_cases ne : x = 0
    · simp [base, ne]
    rw [base, expNegInvGlue, ite_eq_right (not_le.mpr (by positivity))]
    exact exp_le_one_iff.mpr (by simp [inv_nonneg, sq_nonneg])
  have a : 0 ≤ base x := expNegInvGlue.nonneg _
  exact (pow_le_of_le_one a le (by decide : 3 ≠ 0)).trans
    (expNegInvGlue.monotone (by nlinarith [sq_nonneg x]))

theorem height_rapid : Rapid height := by
  intro N
  filter_upwards [cap_rapid N] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ height x from pow_nonneg (expNegInvGlue.nonneg _) _)]
  exact (height_cap x).trans ((le_abs_self _).trans hx)

theorem height_flat : FlatAt height 0 := fun j ↦
  (finite_order_decay isOpen_univ (mem_univ 0)
    (height_smooth.contDiffOn.of_le (by simp : (↑j : WithTop ℕ∞) ≤ ∞)) height_rapid).2

theorem height_jet (j : ℕ) : Rapid (iteratedDeriv j height) :=
  rapid_jet isOpen_univ (mem_univ 0) height_smooth.contDiffOn height_flat j

end Submersion.Factorization.Obstruction
