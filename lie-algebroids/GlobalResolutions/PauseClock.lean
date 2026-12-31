module

public import GlobalResolutions.IgusaPath

@[expose] public section

/-!
# The interval removed by a zero height

The path on the larger simplex pauses on one closed interval.
Collapsing it expands both moving parts at the same speed.
The pause may run all the way to the final time.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ}

/-- Beginning of the interval with zero height. -/
def start (j : Fin (m + 1)) : ℝ := ((m : ℝ) + 1 - j.val) / (m + 2)

/-- End of the interval with zero height. -/
def stop (j : Fin (m + 1)) : ℝ := ((m : ℝ) + 2 - j.val) / (m + 2)

/-- Time of the omitted interval on the shorter path. -/
def cut (j : Fin (m + 1)) : ℝ := ((m : ℝ) + 1 - j.val) / (m + 1)

/-- Common rescaling on the two moving parts. -/
def speed (m : ℕ) : ℝ := ((m : ℝ) + 2) / (m + 1)

/-- Delete the pause, retaining the order on each side. -/
def erase (j : Fin (m + 1)) (t : ℝ) : ℝ :=
  if t < start j then speed m * t
  else if stop j < t then speed m * t - 1 / (m + 1 : ℝ)
  else cut j

/-- The open set of times strictly outside the pause. -/
def moving (j : Fin (m + 1)) : Set ℝ := {t | t < start j ∨ stop j < t}

end GlobalResolutions.Kernel.Pause
