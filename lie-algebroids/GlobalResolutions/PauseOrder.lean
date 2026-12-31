module

public import GlobalResolutions.PauseBounds
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Order and range outside the pause

Deleting the pause sends the moving parts of the unit interval
bijectively to the complement of the collapsed instant.
-/

open Set

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ} (j : Fin (m + 1))

theorem erase_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : erase j t ∈ Icc (0 : ℝ) 1 := by
  by_cases h : t < start j
  · refine ⟨?_, (erase_lt_cut h).le.trans (cut_mem j).2⟩
    rw [erase_left h]
    exact mul_nonneg (speed_pos _).le ht.1
  by_cases k : stop j < t
  · refine ⟨(cut_mem j).1.trans (cut_lt_erase k).le, ?_⟩
    rw [erase_right k]
    exact (sub_le_sub (mul_le_of_le_one_right (speed_pos _).le ht.2) le_rfl).trans_eq
      (speed_end m)
  rw [erase_pause ⟨le_of_not_gt h, le_of_not_gt k⟩]
  exact cut_mem j

/-- Time inequalities are preserved and reflected when both samples move. -/
theorem strictMonoOn_erase : StrictMonoOn (erase j) (moving j) := by
  intro s hs t ht h
  have hl := mul_lt_mul_of_pos_left h (speed_pos m)
  rcases hs with ha | hb
  · rcases ht with hc | hd
    · rwa [erase_left ha, erase_left hc]
    · exact (erase_lt_cut ha).trans (cut_lt_erase hd)
  · rw [erase_right hb, erase_right (hb.trans h)]
    linarith only [hl]

/-- Every time other than the collapsed instant has a moving preimage. -/
theorem exists_erase {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ cut j) :
    ∃ t ∈ Icc (0 : ℝ) 1, t ∈ moving j ∧ erase j t = s := by
  have hp := speed_pos m
  rcases lt_or_gt_of_ne hne with hl | hr
  · have h : s / speed m < start j := by
      rw [div_lt_iff₀ hp, mul_comm, speed_start]
      exact hl
    refine ⟨s / speed m, ⟨div_nonneg hs.1 hp.le,
      (h.trans (start_lt_stop j)).le.trans (stop_le_one j)⟩, Or.inl h, ?_⟩
    rw [erase_left h, mul_div_cancel₀ _ hp.ne']
  · let b := 1 / (m + 1 : ℝ)
    have h : stop j < (s + b) / speed m := by
      rw [lt_div_iff₀ hp, mul_comm]
      exact sub_lt_iff_lt_add.mp ((speed_stop j).trans_lt hr)
    have hu : (s + b) / speed m ≤ 1 := by
      rw [div_le_iff₀ hp, one_mul]
      exact le_sub_iff_add_le.mp (hs.2.trans_eq (speed_end m).symm)
    refine ⟨(s + b) / speed m, ⟨((start_pos j).trans (start_lt_stop j)).le.trans h.le,
      hu⟩, Or.inr h, ?_⟩
    rw [erase_right h, mul_div_cancel₀ _ hp.ne']
    exact add_sub_cancel_right s b

end GlobalResolutions.Kernel.Pause
