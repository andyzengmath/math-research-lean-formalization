module

public import Submersion.Factorization.Obstruction.Scales

/-!
# Separation and exponential bounds on the spike supports
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Real

def Band (k : ℕ) (t : ℝ) := |t - radius k| ≤ 5 * width k

variable {k l : ℕ} {t : ℝ}

theorem Band.left (k : ℕ) : Band k (radius k) := by
  simp [Band, (width_pos k).le]

theorem Band.right (k : ℕ) : Band k (other k) := by
  rw [Band, abs_le]
  unfold other
  constructor <;> linarith [width_pos k]

theorem Band.bounds (h : Band k t) :
    19/20 * radius k ≤ t ∧ t ≤ 21/20 * radius k := by
  have b := abs_le.mp h
  constructor <;> linarith [width_le k]

theorem Band.pos (h : Band k t) : 0 < t :=
  lt_of_lt_of_le (mul_pos (by norm_num) (radius_pos k)) h.bounds.1

theorem Band.distinct (h : Band k t) (lt : k < l) : ¬ Band l t := by
  intro b
  linarith only [h.bounds.1, b.bounds.2, radius_step lt, radius_pos k]

theorem Band.unique (h : Band k t) (b : Band l t) : k = l := by
  rcases lt_trichotomy k l with lt | eq | gt
  · exact (h.distinct lt b).elim
  · exact eq
  · exact (b.distinct gt h).elim

theorem Band.exponent (h : Band k t) :
    -3/t^2 + 2/radius k^2 ≤ -1/(2*radius k^2) := by
  have r := radius_pos k
  have p := h.pos
  have le := pow_le_pow_left₀ p.le h.bounds.2 2
  field_simp
  linarith only [le, sq_nonneg (radius k)]

theorem Band.damped (h : Band k t) : height t * peak k ≤ cap t := by
  have r := radius_pos k
  have p := h.pos
  rw [height_exp p, peak_exp, ← Real.exp_add, cap, expNegInvGlue,
    ite_eq_right (not_le.mpr (by positivity)), Real.exp_le_exp]
  have le := pow_le_pow_left₀ p.le h.bounds.2 2
  field_simp
  linarith only [le, sq_nonneg (radius k)]

def Centers (a : ℕ → ℝ) := ∀ k, |a k - radius k| ≤ 4 * width k

theorem first_centers : Centers radius := by
  intro k
  simp [(width_pos k).le]

theorem second_centers : Centers other := by
  intro k
  rw [other, add_sub_cancel_left]
  exact (abs_of_nonneg (mul_nonneg (by norm_num) (width_pos k).le)).le

theorem Centers.band {a : ℕ → ℝ} (h : Centers a) (e : |t-a k| ≤ width k) : Band k t := by
  have b := (abs_add_le (t-a k) (a k-radius k)).trans (add_le_add e (h k))
  rw [sub_add_sub_cancel] at b
  exact b.trans (by linarith)

end Submersion.Factorization.Obstruction
