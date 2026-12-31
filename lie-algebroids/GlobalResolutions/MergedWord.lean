module

public import GlobalResolutions.MergedDegrees
public import GlobalResolutions.BarWedge

@[expose] public section

/-!
# Replacing adjacent letters by their wedge

The merged row has the sum of the two ordinary form degrees. Each
other row sees its original tuple of arguments up to a degree cast.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ j, Coefficient E A d (q j))

/-- Replace two adjacent fields by their ordered wedge, keeping the external parameter. -/
def mergedWord (i j : Fin n) : Coefficient E A d (mergedDegree q i j) :=
  if hj : j = i then
    cast (congrArg (Coefficient E A d)
      ((congrArg (mergedDegree q i) hj).trans (mergedDegree_self q i)).symm)
        (Bar.wedge (f i.castSucc) (f i.succ))
  else cast (congrArg (Coefficient E A d) (mergedDegree_ne q hj).symm)
    (f (i.succ.succAbove j))

private theorem cast_degree {a b : ℕ} (g : Coefficient E A d a) (h : a = b)
    (y : E × Times (d + 1)) (v : Fin b → Times (d + 1)) :
    cast (congrArg (Coefficient E A d) h) g y v = g y (v ∘ Fin.cast h) := by
  subst b
  rfl

theorem mergedWord_self (i : Fin n) (y : E × Times (d + 1))
    (v : Fin (mergedDegree q i i) → Times (d + 1)) :
    mergedWord f i i y v =
      Bar.wedge (f i.castSucc) (f i.succ) y (v ∘ mergedPos q i) := by
  rw [mergedWord, dite_eq_left rfl, cast_degree _ (mergedDegree_self q i).symm]
  rfl

theorem mergedWord_ne {i j : Fin n} (hj : j ≠ i) (y : E × Times (d + 1))
    (v : Fin (mergedDegree q i j) → Times (d + 1)) :
    mergedWord f i j y v =
      f (i.succ.succAbove j) y (v ∘ Fin.cast (mergedDegree_ne q hj).symm) := by
  rw [mergedWord, dite_eq_right hj, cast_degree _ (mergedDegree_ne q hj).symm]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {f}

private theorem cast_smoothForm {a b : ℕ} {g : Coefficient E A d a} (h : a = b)
    (hg : Bar.SmoothForm P g) :
    Bar.SmoothForm P (cast (congrArg (Coefficient E A d) h) g) := by
  subst b
  exact hg

theorem smoothForm_mergedWord (hf : ∀ j, Bar.SmoothForm P (f j)) (i j : Fin n) :
    Bar.SmoothForm P (mergedWord f i j) := by
  unfold mergedWord
  split
  · subst j
    exact cast_smoothForm (mergedDegree_self q i).symm ((hf i.castSucc).wedge (hf i.succ))
  · rename_i hj
    exact cast_smoothForm (mergedDegree_ne q hj).symm (hf _)

end GlobalResolutions.Kernel.TimeShuffle.Raw
