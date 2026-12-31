module

public import GlobalResolutions.StokesWord
public import GlobalResolutions.StokesRestriction

@[expose] public section

/-!
# Boundary integrals of a smooth word

At every smooth index the chain rule identifies each tangential
evaluation with the word on the corresponding face parameters.
-/

open Set MeasureTheory GlobalResolutions.Kernel.Stokes

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- The time-face coefficient uses only n independent times for n+1 letters. -/
def timeTop (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E)
    (k : Fin (n + 2)) (w : Times n × Times (m + 1)) : A :=
  restrictedTop p f r x (timeAxes n m ∘ finSumFinEquiv)
    (timeFace (m + 1) k 0) (timeTangent (m + 1) k) w

/-- The height-face coefficient retains all n+1 times and m heights. -/
def heightTop (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E)
    (j : Fin (m + 1)) (c : ℝ) (w : Times (n + 1) × Times m) : A :=
  restrictedTop p f r x direction (heightFace (n + 1) j c 0) (heightTangent (n + 1) j) w

/-- Differentiate after parametrizing each face, including the collisions. -/
def wordBoundary (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E) : A :=
  (∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val •
    ∫ w, timeTop p f r x k w ∂measure n (m + 1)) +
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ (n + 1 + j.val) •
    ((∫ w, heightTop p f r x j 1 w ∂measure (n + 1) m) -
      ∫ w, heightTop p f r x j 0 w ∂measure (n + 1) m)

theorem timeTrace_smoothWord (l : ℕ) (f : ∀ i, Coefficient E A (m + 1) (q i))
    (r : ℕ) (x : E) (k : Fin (n + 2)) (w : Times n × Times (m + 1)) :
    timeTrace (smoothWord l f r x) k w = timeTop (smoothTheta l) f r x k w := by
  rw [timeTrace, smoothWord, timeTop, restrictedTop_smooth, ← timeFace_affine]
  rfl

theorem heightTrace_smoothWord (l : ℕ) (f : ∀ i, Coefficient E A (m + 1) (q i))
    (r : ℕ) (x : E) (j : Fin (m + 1)) (c : ℝ) (w : Times (n + 1) × Times m) :
    heightTrace (smoothWord l f r x) j c w = heightTop (smoothTheta l) f r x j c w := by
  have h : axes (n + 1) m ∘ finSumFinEquiv = direction := by
    funext i
    simp [axes]
  rw [heightTrace, smoothWord, heightTop, restrictedTop_smooth, ← heightFace_affine,
    Function.comp_assoc, h]
  rfl

/-- At every smooth index the integral of the omitted-axis expression equals
the signed tangential integrals on the actual parameter domains. -/
theorem integral_smoothWord [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r l : ℕ) :
    (∫ w, coordinateDerivative (smoothWord l f r x) w ∂measure (n + 1) (m + 1)) =
      wordBoundary (smoothTheta l) f r x := by
  rw [integral_coordinateDerivative
    (F := smoothWord l f r x) (fun v => (contDiffOn_smoothWord hf hx r l v).of_le (by simp))
    (fun w _ => adds_smoothWord l f r x w)]
  simp only [boundary, wordBoundary, timeTrace_smoothWord, heightTrace_smoothWord]

end GlobalResolutions.Kernel.TimeShuffle.Raw
