module

public import GlobalResolutions.PauseBounds
public import GlobalResolutions.IgusaHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clipped ramps after removing a zero height

Each retained ramp agrees with its shorter counterpart on the side
of the pause where it moves. Elsewhere both are clipped at the same end.
-/

namespace GlobalResolutions.Kernel.Pause

open Igusa

variable {m : ℕ}

theorem heights_retain (j : Fin (m + 1)) (z : Times m) (k : Fin (m + 1)) :
    heights (j.insertNth 0 z : Times (m + 1)) (j.castSucc.succAbove k) = heights z k := by
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j)]
    simp [heights]
  | cast k =>
    rw [Fin.castSucc_succAbove_castSucc]
    simp [heights]

theorem coordinate_zero (j : Fin (m + 1)) (t : ℝ) (z : Times m) :
    coordinate (t, (j.insertNth 0 z : Times (m + 1))) j.castSucc = 0 := by
  simp [coordinate, heights]

private theorem compare_ramps (j k : Fin (m + 1)) (t : ℝ) :
    let a := ramp t (j.castSucc.succAbove k)
    let b := ramp (erase j t) k
    a = b ∨ (1 ≤ a ∧ 1 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  have h₁ : 0 < (m : ℝ) + 1 := by positivity
  have h₂ : 0 < (m : ℝ) + 2 := by positivity
  dsimp only
  rcases lt_or_ge k j with hk | hk
  · rw [Fin.succAbove_castSucc_of_lt _ _ hk]
    rcases lt_or_ge (stop j) t with ht | ht
    · left
      rw [erase_right ht]
      simp only [ramp, speed, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hu : erase j t ≤ cut j := by
      by_cases h : t < start j
      · exact (erase_lt_cut h).le
      exact (erase_pause ⟨le_of_not_gt h, ht⟩).le
    have hc : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show k.val + 1 ≤ j.val from hk)
    have ha := (le_div_iff₀ h₂).mp ht
    have hb := (le_div_iff₀ h₁).mp hu
    refine Or.inr (Or.inl ?_)
    simp only [ramp, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · rw [Fin.succAbove_castSucc_of_le _ _ hk]
    rcases lt_or_ge t (start j) with ht | ht
    · left
      rw [erase_left ht]
      simp only [ramp, speed, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hu : cut j ≤ erase j t := by
      by_cases h : stop j < t
      · exact (cut_lt_erase h).le
      exact (erase_pause ⟨ht, le_of_not_gt h⟩).ge
    have hc : (j.val : ℝ) ≤ k.val := by exact_mod_cast (show j.val ≤ k.val from hk)
    have ha := (div_le_iff₀ h₂).mp ht
    have hb := (div_le_iff₀ h₁).mp hu
    refine Or.inr (Or.inr ?_)
    simp only [ramp, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

/-- Clipping identifies the retained coordinates at every time, including both knots. -/
theorem coordinate_retain (j : Fin (m + 1)) (t : ℝ) {z : Times m} (hz : z ∈ cube m)
    (k : Fin (m + 1)) :
    coordinate (t, (j.insertNth 0 z : Times (m + 1))) (j.castSucc.succAbove k) =
      coordinate (erase j t, z) k := by
  simp only [coordinate, heights_retain]
  rcases compare_ramps j k t with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [h]
  · have hh := (heights_bounds hz k).2
    rw [min_eq_left (hh.trans (ha.trans (le_max_right _ _))),
      min_eq_left (hh.trans (hb.trans (le_max_right _ _)))]
  · rw [max_eq_left ha, max_eq_left hb]

end GlobalResolutions.Kernel.Pause
