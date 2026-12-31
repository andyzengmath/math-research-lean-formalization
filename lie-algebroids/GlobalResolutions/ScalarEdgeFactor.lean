module

public import GlobalResolutions.ZeroFormSlot

@[expose] public section

/-!
# An edge slot in each ordinary degree

At reversed time, evaluate a function on the empty tuple and a
one-form on the positive unit tangent. In the other degrees the
corresponding component is zero.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {N k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Only a degree-one letter can take the time direction. -/
def one (g : Coefficient E A 0 k) (x : E) : ℝ → A :=
  fun s => if k = 1 then g (x, fun _ => 1 - s) (fun _ => 1) else 0

/-- The value on zero tangent vectors. Only a function can contribute. -/
def value (g : Coefficient E A 0 k) (x : E) : ℝ → A :=
  fun s => g (x, fun _ => 1 - s) 0

def factors {q : Fin N → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E) : Fin N → ℝ → A :=
  fun i => one (f i) x

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
