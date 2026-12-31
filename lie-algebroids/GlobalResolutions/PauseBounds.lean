module

public import GlobalResolutions.PauseClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint values of the collapsed time

Both affine branches meet the value on the pause. The start is
positive and the end equals one when the first height vanishes.
-/

open Set

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ} (j : Fin (m + 1))

theorem start_pos : 0 < start j := by
  have h : (j.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast j.isLt
  exact div_pos (sub_pos.mpr h) (by positivity)

theorem start_lt_stop : start j < stop j :=
  div_lt_div_of_pos_right (by linarith) (by positivity)

theorem stop_le_one : stop j ≤ 1 :=
  (div_le_one (by positivity : (0 : ℝ) < m + 2)).mpr (sub_le_self _ (by positivity))

theorem speed_pos (m : ℕ) : 0 < speed m := by
  unfold speed
  positivity

theorem speed_start : speed m * start j = cut j := by
  unfold speed start cut
  field_simp

theorem speed_stop : speed m * stop j - 1 / (m + 1 : ℝ) = cut j := by
  unfold speed stop cut
  field_simp
  ring

theorem speed_end (m : ℕ) : speed m - 1 / (m + 1 : ℝ) = 1 := by
  unfold speed
  field_simp
  ring

theorem cut_mem : cut j ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← speed_start]
    exact (mul_pos (speed_pos _) (start_pos _)).le
  · rw [← speed_stop]
    exact (sub_le_sub (mul_le_of_le_one_right (speed_pos _).le (stop_le_one _)) le_rfl).trans_eq
      (speed_end m)

variable {j} {t : ℝ}

theorem erase_left (h : t < start j) : erase j t = speed m * t :=
  ite_eq_left h

theorem erase_right (h : stop j < t) : erase j t = speed m * t - 1 / (m + 1 : ℝ) := by
  rw [erase, ite_eq_right ((start_lt_stop j).trans h).not_gt, ite_eq_left h]

theorem erase_pause (h : t ∈ Icc (start j) (stop j)) : erase j t = cut j := by
  rw [erase, ite_eq_right h.1.not_gt, ite_eq_right h.2.not_gt]

theorem erase_lt_cut (h : t < start j) : erase j t < cut j := by
  rw [erase_left h, ← speed_start]
  exact mul_lt_mul_of_pos_left h (speed_pos _)

theorem cut_lt_erase (h : stop j < t) : cut j < erase j t := by
  rw [erase_right h, ← speed_stop]
  linarith only [mul_lt_mul_of_pos_left h (speed_pos m)]

end GlobalResolutions.Kernel.Pause
