module

public import GlobalResolutions.WordFactors
public import GlobalResolutions.DifferentiatedLetter

@[expose] public section

/-!
# The derivative at an inserted argument

Deleting the marked direction recovers the old row. Every other
factor of the ordered product agrees without deleting a direction.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d m : ℕ} {q : Fin N → ℕ} {i : Fin N} {a : Fin (N + m + 1)}
    {h : Fin (q i + 1)} {e : Assignment q m} {u : Assignment (raised q i) (m + 1)}
    {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (l : ℕ) (f : ∀ j, Coefficient E A d (q j)) (x : E) (w : Times N × Times d)
    (v : Fin (N + m + 1) → Times N × Times d)

/-- All directions in the row of the differentiated letter, including the mark. -/
def raisedDirections (i : Fin N) (u : Assignment (raised q i) (m + 1)) :
    Fin (q i + 1) → Times N × Times d :=
  v ∘ label u i ∘ raisedPos q i

theorem Inserts.removeNth (ins : Inserts i a e u h) :
    a.removeNth v ∘ label e i = h.removeNth (raisedDirections v i u) := by
  funext b
  have hb := ins.2 i b
  rw [retainPos_self] at hb
  exact congrArg v hb.symm

theorem Inserts.otherFactor (ins : Inserts i a e u h) {j : Fin N} (hj : j ≠ i) :
    smoothFactors l f x (a.removeNth v) e j w =
      smoothFactors l (differentiated f i) x v u j w := by
  simp only [smoothFactors, smoothLetter, differentiated_ne f hj]
  apply congrArg (f j _)
  funext b
  have hb := ins.2 j b
  rw [retainPos_ne h hj] at hb
  exact congrArg _ (congrArg v hb.symm)

/-- Keep all other factors of the enlarged assignment and omit the mark
only when computing the derivative of the selected letter. -/
def markedDerivative (i : Fin N) (u : Assignment (raised q i) (m + 1))
    (h : Fin (q i + 1)) : A :=
  let b := fun j => smoothFactors l (differentiated f i) x v u j w
  let z := raisedDirections v i u
  productAt b i (fderivWithin ℝ (smoothLetter l (f i) x i (h.removeNth z))
    (cube N ×ˢ cube d) w (z h))

theorem Inserts.varyFactor_eq (ins : Inserts i a e u h) :
    varyFactor l f x w i (a.removeNth v) e (v a) =
      markedDerivative l f x w v i u h := by
  unfold varyFactor markedDerivative
  dsimp only
  rw [productAt_congr (fun _ hj => ins.otherFactor l f x w v hj)]
  have hz : raisedDirections v i u h = v a := congrArg v ins.1
  rw [hz, smoothFactors, ins.removeNth v]

theorem smoothFactors_differentiated (i : Fin N)
    (u : Assignment (raised q i) (m + 1)) :
    smoothFactors l (differentiated f i) x v u i w =
      smoothLetter l (Bar.exteriorDerivative (f i)) x i (raisedDirections v i u) w := by
  simp only [smoothFactors, smoothLetter, differentiated_self]
  rfl

/-- Summing over the marked argument differentiates this one letter. -/
theorem sum_markedDerivative [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {P : Set E} (i : Fin N) (hf : Bar.SmoothForm P (f i))
    (hx : x ∈ P) (hw : w ∈ cube N ×ˢ cube d)
    (u : Assignment (raised q i) (m + 1)) :
    (∑ h : Fin (q i + 1), (-1 : ℝ) ^ h.val • markedDerivative l f x w v i u h) =
      orderedProduct (smoothFactors l (differentiated f i) x v u) w := by
  let b := fun j => smoothFactors l (differentiated f i) x v u j w
  let z := raisedDirections v i u
  let L := productAt b i
  have he := congrArg L (derivative_smoothLetter hf hx l i z hw)
  rw [map_sum] at he
  simp only [map_smul] at he
  refine he.trans ?_
  change productAt b i (smoothLetter l (Bar.exteriorDerivative (f i)) x i
    (raisedDirections v i u) w) = _
  rw [← smoothFactors_differentiated]
  exact productAt_self b i

end GlobalResolutions.Kernel.TimeShuffle.Raw
