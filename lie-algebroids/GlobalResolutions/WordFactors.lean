module

public import GlobalResolutions.WordPullback
public import GlobalResolutions.IgusaWordLimit
public import GlobalResolutions.RaisedArguments
public import GlobalResolutions.OrderedLeibniz

@[expose] public section

/-!
# The ordered factors of a regularized word

Use the same labels for a top coefficient and for a word evaluated
on the basis with one axis omitted.
-/

open Set GlobalResolutions.Kernel.Stokes
open scoped Classical ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d m : ℕ} {q : Fin N → ℕ}
    {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Restrict a weighted sum to the assignments with increasing rows. -/
theorem sum_sortedAssignment (r : ℕ) (F : Assignment q m → A) :
    (∑ e, shuffleWeight r e • F e) =
      ∑ e : SortedAssignment q m, shuffleWeight r e.val • F e.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype Increasing (fun e => shuffleWeight r e • F e)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun e _ => ?_)
  rw [shuffleWeight, ite_eq_right e.property, zero_smul]

/-- Coefficients of a single shuffle, as functions of the times and heights. -/
def smoothFactors (l : ℕ) (f : ∀ i, Coefficient E A d (q i)) (x : E)
    (v : Fin (N + m) → Times N × Times d) (e : Assignment q m) (i : Fin N) :
    Times N × Times d → A :=
  smoothLetter l (f i) x i (v ∘ label e i)

theorem smoothWord_sorted (l : ℕ) (f : ∀ i, Coefficient E A (m + 1) (q i))
    (r : ℕ) (x : E) (w : Times N × Times (m + 1))
    (v : Fin (N + m) → Times N × Times (m + 1)) :
    smoothWord l f r x w v =
      ∑ e : SortedAssignment q m,
        shuffleWeight r e.val • orderedProduct (smoothFactors l f x v e.val) w := by
  rw [smoothWord, jetTop, sum_sortedAssignment]
  rfl

theorem pathTop_sorted (l : ℕ) (f : ∀ i, Coefficient E A d (q i))
    (r : ℕ) (x : E) (w : Times N × Times d) :
    pathTop (smoothTheta l) f r x w =
      ∑ e : SortedAssignment q d, shuffleWeight r e.val •
        orderedProduct (smoothFactors l f x (axes N d) e.val) w := by
  rw [pathTop, jetTop, sum_sortedAssignment]
  simp only [smoothFactors, smoothLetter, axes, label, orderedProduct, Function.comp_apply,
    Equiv.symm_apply_apply]

/-- Differentiate just one factor in one ordered product. -/
def varyFactor (l : ℕ) (f : ∀ i, Coefficient E A d (q i)) (x : E)
    (w : Times N × Times d) (i : Fin N) (v : Fin (N + m) → Times N × Times d)
    (e : Assignment q m) (z : Times N × Times d) : A :=
  let F := smoothFactors l f x v e
  productAt (fun j => F j w) i (fderivWithin ℝ (F i) (cube N ×ˢ cube d) w z)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A (m + 1) (q i)} (hf : ∀ i, Bar.SmoothForm P (f i))
    (hx : x ∈ P) (r l : ℕ) {w : Times N × Times (m + 1)}
    (hw : w ∈ cube N ×ˢ cube (m + 1))

include hf hx hw

theorem fderivWithin_smoothWord (v : Fin (N + m) → Times N × Times (m + 1))
    (z : Times N × Times (m + 1)) :
    fderivWithin ℝ (fun y => smoothWord l f r x y v) (cube N ×ˢ cube (m + 1)) w z =
      ∑ i, ∑ e : SortedAssignment q m,
        shuffleWeight r e.val • varyFactor l f x w i v e.val z := by
  simp only [smoothWord_sorted]
  have h (e : SortedAssignment q m) (i : Fin N) :
      DifferentiableWithinAt ℝ (smoothFactors l f x v e.val i) (cube N ×ˢ cube (m + 1)) w :=
    (contDiffOn_smoothLetter (hf i) hx l i _ w hw).differentiableWithinAt (by simp)
  rw [fderivWithin_sum_orderedProduct (fun e => shuffleWeight r e.val) h
    (uniqueDiffOn_box _ _ w hw) z]
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

/-- Group the coordinate derivative first by the letter that varies. -/
theorem coordinateDerivative_factors :
    coordinateDerivative (smoothWord l f r x) w =
      ∑ i, ∑ a : Fin (N + m + 1), (-1 : ℝ) ^ a.val •
        ∑ e : SortedAssignment q m, shuffleWeight r e.val •
          varyFactor l f x w i (a.removeNth (axes N (m + 1))) e.val (axes N (m + 1) a) := by
  unfold coordinateDerivative
  simp only [fderivWithin_smoothWord hf hx r l hw, Finset.smul_sum]
  exact Finset.sum_comm

end GlobalResolutions.Kernel.TimeShuffle.Raw
