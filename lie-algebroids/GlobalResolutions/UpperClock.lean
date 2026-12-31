module

public import GlobalResolutions.IgusaPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The two intervals of an upper height

The front and back simplices have dimensions a+1 and b+1. The path
runs through the back first, but the decreasing times list the
front samples first.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Upper

/-- Position of the fixed height among the a+b+1 heights. -/
def heightIndex (a b : ℕ) : Fin (a + b + 1) := ⟨a, by omega⟩

/-- Time at which the two parts of the path meet. -/
def seam (a b : ℕ) : ℝ := ((b : ℝ) + 1) / (a + b + 2)

/-- Parametrize the later times on the front simplex. -/
def frontTime (c t : ℝ) : ℝ := c + (1 - c) * t

/-- Parametrize the earlier times on the back simplex. -/
def backTime (c t : ℝ) : ℝ := c * t

theorem seam_mem (a b : ℕ) : seam a b ∈ Ioo (0 : ℝ) 1 := by
  unfold seam
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) a]

theorem front_length (a b : ℕ) :
    1 - seam a b = ((a : ℝ) + 1) / (a + b + 2) := by
  have h : (a : ℝ) + b + 2 ≠ 0 := by positivity
  rw [seam, sub_eq_iff_eq_add, ← add_div, eq_div_iff h]
  ring

end GlobalResolutions.Kernel.Upper
