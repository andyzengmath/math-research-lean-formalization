module

public import GlobalResolutions.UpperClock
public import GlobalResolutions.UpperFaces
public import GlobalResolutions.IgusaHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clipped ramps at a height equal to one

On each side of the seam one block runs through its own ramps.
The other block has reached zero or still retains its heights.
-/

namespace GlobalResolutions.Kernel.Upper

open Igusa

variable {a b : ℕ} {x : Times a} {y : Times b} {t : ℝ}

def joinedHeights (x : Times a) (y : Times b) : Times (a + b + 1) :=
  (heightIndex a b).insertNth 1 (Fin.append x y)

theorem heights_front (x : Times a) (y : Times b) (i : Fin (a + 1)) :
    heights (joinedHeights x y) (frontPos b i) = heights x i := by
  cases i using Fin.lastCases with
  | last =>
    rw [show frontPos b (Fin.last a) = (heightIndex a b).castSucc by rfl]
    simp [heights, joinedHeights]
  | cast k =>
    have h : frontPos b k.castSucc =
        ((heightIndex a b).succAbove (Fin.castAdd b k)).castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ k.isLt]
      rfl
    rw [h]
    simp [heights, joinedHeights]

theorem heights_back (x : Times a) (y : Times b) (j : Fin (b + 1)) :
    heights (joinedHeights x y) (backPos a j) = heights y j := by
  cases j using Fin.lastCases with
  | last =>
    have h : backPos a (Fin.last b) = Fin.last (a + b + 1) := by
      apply Fin.ext
      simp only [backPos, Fin.val_last]
      omega
    simp [h, heights]
  | cast k =>
    have h : backPos a k.castSucc =
        ((heightIndex a b).succAbove (Fin.natAdd a k)).castSucc := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_add_right a k.val)]
      apply Fin.ext
      simp only [backPos, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd]
      omega
    rw [h]
    simp [heights, joinedHeights]

private theorem scale_front (a b : ℕ) (t : ℝ) :
    ((a : ℝ) + b + 2) * frontTime (seam a b) t = (b + 1) + (a + 1) * t := by
  have h : (a : ℝ) + b + 2 ≠ 0 := by positivity
  rw [frontTime, front_length, seam, mul_add, ← mul_assoc, mul_div_cancel₀ _ h,
    mul_div_cancel₀ _ h]

private theorem scale_back (a b : ℕ) (t : ℝ) :
    ((a : ℝ) + b + 2) * backTime (seam a b) t = (b + 1) * t := by
  rw [backTime, seam, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

private theorem ramp_join (t : ℝ) (k : Fin (a + b + 2)) :
    ramp t k = (a : ℝ) + b + 2 - k.val - (a + b + 2) * t := by
  simp only [ramp, Nat.cast_add, Nat.cast_one]
  ring

theorem coordinate_front_front (x : Times a) (y : Times b) (t : ℝ) (i : Fin (a + 1)) :
    coordinate (frontTime (seam a b) t, joinedHeights x y) (frontPos b i) =
      coordinate (t, x) i := by
  have hr : ramp (frontTime (seam a b) t) (frontPos b i) = ramp t i := by
    rw [ramp_join, scale_front, ramp]
    simp only [frontPos]
    ring
  simp only [coordinate, heights_front, hr]

theorem coordinate_back_back (x : Times a) (y : Times b) (t : ℝ) (j : Fin (b + 1)) :
    coordinate (backTime (seam a b) t, joinedHeights x y) (backPos a j) =
      coordinate (t, y) j := by
  have hr : ramp (backTime (seam a b) t) (backPos a j) = ramp t j := by
    rw [ramp_join, scale_back, ramp]
    simp only [backPos, Nat.cast_add, Nat.cast_one]
    ring
  simp only [coordinate, heights_back, hr]

theorem coordinate_front_back (x : Times a) (hy : y ∈ cube b) (ht : 0 ≤ t) (j : Fin (b + 1)) :
    coordinate (frontTime (seam a b) t, joinedHeights x y) (backPos a j) = 0 := by
  have hr : ramp (frontTime (seam a b) t) (backPos a j) ≤ 0 := by
    rw [ramp_join, scale_front]
    simp only [backPos, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) j.val, mul_nonneg (show 0 ≤ (a : ℝ) + 1 by positivity) ht]
  simp only [coordinate, heights_back, max_eq_left hr, min_eq_right (heights_bounds hy j).1]

theorem coordinate_back_front (hx : x ∈ cube a) (y : Times b) (ht : t ≤ 1) (i : Fin (a + 1)) :
    coordinate (backTime (seam a b) t, joinedHeights x y) (frontPos b i) = heights x i := by
  have hr : 1 ≤ ramp (backTime (seam a b) t) (frontPos b i) := by
    have hi : (i.val : ℝ) ≤ a := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    rw [ramp_join, scale_back]
    simp only [frontPos]
    linarith [mul_le_of_le_one_right (show 0 ≤ (b : ℝ) + 1 by positivity) ht]
  simp only [coordinate, heights_front]
  exact min_eq_left ((heights_bounds hx i).2.trans (hr.trans (le_max_right _ _)))

end GlobalResolutions.Kernel.Upper
