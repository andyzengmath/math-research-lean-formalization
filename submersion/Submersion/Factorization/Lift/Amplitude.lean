module

public import Submersion.Factorization.Lift.Profile

/-!
# The two scalar amplitudes and their pointwise costs

The larger amplitude dominates speed up to a fixed dimensional
constant. The smaller one works for either angular derivative.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ ε x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}

def target (F : Fin p → Fin q → ℝ → ℝ) : ℝ → ℝ :=
  mix (scale p q) (mag F) (energy (vel F))

def large (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) := √(target F x)

def small (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) := mag F x / large F x

theorem target_rev (F : Fin p → Fin q → ℝ → ℝ) : target (rev F) = target F := by
  unfold target scale
  rw [mag_rev, count_rev, show vel (rev F) = rev (vel F) from rfl, energy_rev]

theorem large_rev (F : Fin p → Fin q → ℝ → ℝ) : large (rev F) = large F := by
  funext x
  rw [large, target_rev, large]

theorem small_rev (F : Fin p → Fin q → ℝ → ℝ) : small (rev F) = small F := by
  funext x
  rw [small, large_rev, mag_rev, small]

theorem target_smooth (c : RankOneCurve δ F) : ContDiffOn ℝ ∞ (target F) (Ioo 0 δ) :=
  mix_smooth _ (mag_smooth c) ((energy_smooth (vel_smooth c)).mono (on_tail c))
    fun _ hx ↦ mag_pos c hx

variable [NeZero p] [NeZero q]

theorem target_bounds (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) :
    mag F x ≤ target F x ∧ target F x ≤ mag F x + mag (vel F) x ^ 2 ∧
    mag (vel F) x ^ 2 ≤ scale p q * target F x := by
  rw [mag_sq]
  exact mix_bounds scale_one (mag_pos c hx) (energy_nonneg (vel F) x)

theorem target_pos (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) : 0 < target F x :=
  (mag_pos c hx).trans_le (target_bounds c hx).1

theorem large_pos (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) : 0 < large F x :=
  Real.sqrt_pos.mpr (target_pos c hx)

theorem small_pos (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) : 0 < small F x :=
  div_pos (mag_pos c hx) (large_pos c hx)

theorem amplitudes (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) :
    small F x * large F x = mag F x :=
  div_mul_cancel₀ _ (large_pos c hx).ne'

theorem large_sq (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) :
    large F x ^ 2 = target F x := Real.sq_sqrt (target_pos c hx).le

theorem large_smooth (c : RankOneCurve δ F) : ContDiffOn ℝ ∞ (large F) (Ioo 0 δ) :=
  (target_smooth c).sqrt fun _ hx ↦ (target_pos c hx).ne'

theorem small_smooth (c : RankOneCurve δ F) : ContDiffOn ℝ ∞ (small F) (Ioo 0 δ) :=
  (mag_smooth c).fun_div (large_smooth c) fun _ hx ↦ (large_pos c hx).ne'

theorem small_le (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) : small F x ≤ large F x := by
  apply (mul_le_mul_iff_of_pos_right (large_pos c hx)).mp
  rw [amplitudes c hx, ← sq, large_sq c hx]
  exact (target_bounds c hx).1

theorem speed_large (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) :
    mag (vel F) x ≤ scale p q * large F x := by
  have sa := scale_one (p := p) (q := q)
  apply (sq_le_sq₀ (mag_nonneg _ _) (mul_nonneg (zero_le_one.trans sa) (large_pos c hx).le)).mp
  rw [mul_pow, large_sq c hx]
  exact (target_bounds c hx).2.2.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ sa (by decide)) (target_pos c hx).le)

theorem large_le (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) :
    large F x ≤ small F x + scale p q * mag (vel F) x := by
  apply (mul_le_mul_iff_of_pos_right (large_pos c hx)).mp
  rw [add_mul, amplitudes c hx, ← sq, large_sq c hx]
  linarith only [(target_bounds c hx).2.1,
    mul_le_mul_of_nonneg_left (speed_large c hx) (mag_nonneg (vel F) x)]

theorem value_le (h : Tail F δ ε) (hx : x ∈ Ioo 0 ε) : large F x ≤ 2 * count p q := by
  have b := h.small x (h.half hx)
  have n := count_one (p := p) (q := q)
  have v := mag_upper (F := F) (x := x) zero_le_one (fun i j ↦ (b i j).1)
  have d := mag_upper (F := vel F) (x := x) zero_le_one (fun i j ↦ (b i j).2.1)
  have ds := pow_le_pow_left₀ (mag_nonneg _ _) d 2
  apply (sq_le_sq₀ (large_pos h.curve (h.sub hx)).le (by linarith)).mp
  rw [large_sq h.curve (h.sub hx)]
  nlinarith only [(target_bounds h.curve (h.sub hx)).2.1, v, ds, n]

theorem coincide (h : Tail F δ ε) (hx : x ∈ Ioo 0 ε) (out : x ∉ zone F ε) :
    large F =ᶠ[𝓝 x] small F := by
  have c := h.curve
  have lt : energy (vel F) x < (scale p q - 1) * mag F x := by
    have b : energy (vel F) x ≤ 100 * count p q * mag F x :=
      le_of_not_gt fun g ↦ out ⟨hx, g⟩
    unfold scale
    linarith only [b, mag_pos c (h.sub hx)]
  have se := (energy_smooth (vel_smooth c)).contDiffAt
    (isOpen_Ioo.mem_nhds (on_tail c (h.sub hx)))
  have sm := (mag_smooth c).contDiffAt (isOpen_Ioo.mem_nhds (h.sub hx))
  have near := se.continuousAt.eventually_lt
    (continuousAt_const.mul sm.continuousAt) lt
  filter_upwards [near, isOpen_Ioo.mem_nhds (h.sub hx)] with y le hy
  apply mul_right_cancel₀ (large_pos c hy).ne'
  rw [← sq, large_sq c hy, amplitudes c hy]
  exact mix_low (mag_pos c hy) (le_of_lt le)

variable {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ}

theorem Polar.small_cost (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (j) :
    small F x * |deriv (m j) x| ≤ 2 * count p q * scale p q := by
  apply (mul_le_mul_iff_of_pos_right (large_pos a.curve hx)).mp
  rw [mul_right_comm, amplitudes a.curve hx, mul_assoc]
  exact (a.general hx j).trans (mul_le_mul_of_nonneg_left (speed_large a.curve hx)
    (mul_nonneg (by norm_num) count_pos.le))

theorem Polar.large_cost (a : Polar F δ n m) (hx : x ∈ Ioo 0 δ) (slow : Slow F x) (j) :
    large F x * |deriv (m j) x| ≤
      2 * count p q * scale p q + scale p q * (200 * count p q ^ 2) := by
  have s : 0 ≤ scale p q := zero_le_one.trans scale_one
  linarith only [mul_le_mul_of_nonneg_right (large_le a.curve hx) (abs_nonneg (deriv (m j) x)),
    a.small_cost hx j, mul_le_mul_of_nonneg_left (a.slow hx slow j) s]

end Submersion.Factorization.Lift
