module

public import GlobalResolutions.RaisedArguments
public import GlobalResolutions.BarDifferential

@[expose] public section

/-!
# One relative exterior derivative in a word

Only the chosen letter changes its degree. The order of all the
arguments and the external parameter stay fixed.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d : ℕ} {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {q : Fin N → ℕ} (f : ∀ j, Coefficient E A d (q j))

/-- Differentiate the letter in position `i`, with its full successor degree. -/
def differentiated (i j : Fin N) : Coefficient E A d (raised q i j) :=
  if hj : j = i then
    cast (congrArg (Coefficient E A d) ((congrArg (raised q i) hj).trans (raised_self q i)).symm)
      (Bar.exteriorDerivative (f i))
  else cast (congrArg (Coefficient E A d) (raised_ne q hj).symm) (f j)

private theorem cast_apply {a b : ℕ} (g : Coefficient E A d a) (h : a = b)
    (y : E × Times (d + 1)) (v : Fin b → Times (d + 1)) :
    cast (congrArg (Coefficient E A d) h) g y v = g y (v ∘ Fin.cast h) := by
  subst b
  rfl

theorem differentiated_self (i : Fin N) (y : E × Times (d + 1))
    (v : Fin (raised q i i) → Times (d + 1)) :
    differentiated f i i y v =
      Bar.exteriorDerivative (f i) y (v ∘ raisedPos q i) := by
  rw [differentiated, dite_eq_left rfl, cast_apply _ (raised_self q i).symm]
  rfl

theorem differentiated_ne {i j : Fin N} (hj : j ≠ i) (y : E × Times (d + 1))
    (v : Fin (raised q i j) → Times (d + 1)) :
    differentiated f i j y v = f j y (v ∘ Fin.cast (raised_ne q hj).symm) := by
  rw [differentiated, dite_eq_right hj, cast_apply _ (raised_ne q hj).symm]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {f}

private theorem smooth_cast {a b : ℕ} {g : Coefficient E A d a} (h : a = b)
    (hg : Bar.SmoothForm P g) :
    Bar.SmoothForm P (cast (congrArg (Coefficient E A d) h) g) := by
  subst b
  exact hg

theorem smoothForm_differentiated (hf : ∀ j, Bar.SmoothForm P (f j)) (i j : Fin N) :
    Bar.SmoothForm P (differentiated f i j) := by
  unfold differentiated
  split
  · subst j
    exact smooth_cast (raised_self q i).symm (hf i).exteriorDerivative
  · rename_i hj
    exact smooth_cast (raised_ne q hj).symm (hf j)

end GlobalResolutions.Kernel.TimeShuffle.Raw
