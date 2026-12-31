module

public import GlobalResolutions.PauseClock
public import GlobalResolutions.KernelIntegral

@[expose] public section

/-!
# Deleting a pause at all time coordinates

Only time variables change. The height coordinates are shared
by all samples and stay in their original order.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ} (N : ℕ)

/-- Shorten every time coordinate and keep all remaining heights. -/
def collapse (j : Fin (m + 1)) (w : Times N × Times m) : Times N × Times m :=
  (erase j ∘ w.1, w.2)

/-- The ordered product domain with every sample strictly off the pause. -/
def active (j : Fin (m + 1)) : Set (Times N × Times m) :=
  {w ∈ domain N m | ∀ i, w.1 i ∈ moving j}

/-- Differential of the time change on the active domain. -/
def scale (m : ℕ) : (Times N × Times m) →L[ℝ] (Times N × Times m) :=
  (speed m • ContinuousLinearMap.id ℝ (Times N)).prodMap (ContinuousLinearMap.id ℝ (Times m))

end GlobalResolutions.Kernel.Pause
