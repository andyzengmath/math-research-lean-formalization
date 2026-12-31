module

public import GlobalResolutions.StokesWordTraces

@[expose] public section

/-!
# Samples on a fixed height face

Insert the fixed coordinate before sampling the path. The derivative
is taken on the space of retained times and heights.
-/

open GlobalResolutions.Kernel.Stokes

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- Slot i with the j-th height fixed at c. -/
def heightSample (p : ℝ × Times (m + 1) → Times (m + 2)) (j : Fin (m + 1))
    (c : ℝ) (i : Fin N) (w : Times N × Times m) : Times (m + 2) :=
  p (sampleTime (m + 1) i (heightFace N j c w))

theorem heightTop_jet (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E) (j : Fin (m + 1))
    (c : ℝ) (w : Times (n + 1) × Times m) :
    heightTop p f r x j c w = jetTop f r x direction
      (fun i => (heightSample p j c i w, fderiv ℝ (heightSample p j c i) w)) := by
  rw [heightTop, restrictedTop]
  apply congrArg (jetTop f r x direction)
  funext i
  simp only [affineSamples, ContinuousLinearMap.comp_apply, ← map_add, ← heightFace_affine]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
