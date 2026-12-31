module

public import GlobalResolutions.BarOperation
public import GlobalResolutions.BarHomogeneous
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# Homogeneous words in their original order

Each letter records its total degree, selected ordinary degree and
the relative forms of the corresponding input. A list keeps all
three fields together under replacement and splitting.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

abbrev Letter (E A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (d : ℕ) :=
  ℤ × Fin (d + 2) × Forms E A (d + 1)

variable {k d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def letters (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) : List (Letter E A d) :=
  List.ofFn fun b => (slotDegree j m b, a b, f (input j b))

end GlobalResolutions.Kernel.Bar.FunctionWord
