module

public import GlobalResolutions.ScalarBarEquation

@[expose] public section

/-!
# Scalar word operations on simplices of arbitrary dimension

Differentiate relative to the simplex, merge by ordered wedge and
use every vertex omission in positive dimension. The vertex case
has an empty differential.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {N n p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Differentiate the letter in slot i. -/
def derived {q : Fin N → ℕ} (f : ∀ j, Bar.Form E A p (q j)) (i j : Fin N) :
    Bar.Form E A p (raised q i j) :=
  if hj : j = i then
    cast (congrArg (Bar.Form E A p) ((congrArg (raised q i) hj).trans (raised_self q i)).symm)
      (Bar.exteriorDerivative (f i))
  else cast (congrArg (Bar.Form E A p) (raised_ne q hj).symm) (f j)

/-- Merge slots i and i+1 in their given order. -/
def merged {q : Fin (n + 1) → ℕ} (f : ∀ j, Bar.Form E A p (q j)) (i j : Fin n) :
    Bar.Form E A p (mergedDegree q i j) :=
  if hj : j = i then
    cast (congrArg (Bar.Form E A p)
      ((congrArg (mergedDegree q i) hj).trans (mergedDegree_self q i)).symm)
        (Bar.wedge (f i.castSucc) (f i.succ))
  else cast (congrArg (Bar.Form E A p) (mergedDegree_ne q hj).symm)
    (f (i.succ.succAbove j))

/-- The full simplicial differential, including the two extreme faces. -/
def omissions {q : Fin N → ℕ} (f : ∀ j, Bar.Form E A p (q j)) (x : E) : A := by
  cases p with
  | zero => exact 0
  | succ d =>
    exact ∑ v : Fin (d + 2), (-1 : ℝ) ^ v.val •
      component (fun i => (Bar.Face.omitVertex v).pullForm (f i)) x

theorem derived_succ {q : Fin N → ℕ} (f : ∀ j, Bar.Form E A (p + 1) (q j)) (i : Fin N) :
    derived f i = differentiated f i := rfl

theorem merged_succ {q : Fin (n + 1) → ℕ}
    (f : ∀ j, Bar.Form E A (p + 1) (q j)) (i : Fin n) :
    merged f i = mergedWord f i := rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
