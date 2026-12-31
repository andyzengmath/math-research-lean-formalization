module

public import GlobalResolutions.FunctionLetters

@[expose] public section

/-!
# Changes adjacent to a function

The function may sit at either endpoint. A missing neighbor contributes
zero. The two products use the original forms-first crossing convention.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def derived (t : ℤ) (g : Forms E A (d + 1)) : Letter E A d :=
  (t + 1, 1, differentialPiece g 0)

def mergeLeft (a : Letter E A d) (t : ℤ) (g : Forms E A (d + 1)) : Letter E A d :=
  (a.1 + t, a.2.1, productPiece a.1 a.2.2 g (a.2.1, 0))

def mergeRight (a : Letter E A d) (t : ℤ) (g : Forms E A (d + 1)) : Letter E A d :=
  (t + a.1, a.2.1, productPiece t g a.2.2 (0, a.2.1))

variable (S : List (Letter E A d) → E → A)
    (l r : List (Letter E A d)) (t : ℤ) (g : Forms E A (d + 1)) (x : E)

def preceding : A :=
  if h : l = [] then 0 else S (l.dropLast ++ mergeLeft (l.getLast h) t g :: r) x

def following : A :=
  match r with
  | [] => 0
  | a :: v => S (l ++ mergeRight a t g :: v) x

end GlobalResolutions.Kernel.Bar.FunctionWord
