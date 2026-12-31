module

public import GlobalResolutions.SignedWordDegree
public import GlobalResolutions.SignedWordFunction

@[expose] public section

/-!
# The scalar bar equation for words of positive-degree forms

On the simplex of dimension 2 plus the total suspended degree, each
proper cut evaluates the two words on faces with a shared vertex.
The formula retains the order of multiplication for algebra-valued forms.
-/

open Set

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)} {x : E}

theorem positiveCupSum_eq (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)
    (hq : ∀ i, 0 < q i) (hm : surplus q = (m : ℤ)) :
    positiveCupSum f x = ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ •
      faceProduct f x (prefixHeight hq hm i.succ.castSucc) i.succ.castSucc := by
  simp only [positiveCupSum, positiveCup_prefixHeight f x hq hm]

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

/-- Section 9, with all vertex omissions and exactly one product per proper cut.
For a one-letter word the proper cuts and the mergers are both empty. -/
theorem positive_bar_equation (hq : ∀ i, 0 < q i) (hm : surplus q = (m : ℤ)) :
    (∑ v : Fin (m + 3), (-1 : ℝ) ^ v.val •
        wordIntegral (fun i => (Bar.Face.omitVertex v).pullForm (f i)) x) +
      (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ •
        faceProduct f x (prefixHeight hq hm i.succ.castSucc) i.succ.castSucc) =
    (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • wordIntegral (differentiated f i) x) +
      ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • wordIntegral (mergedWord f i) x := by
  rw [← sourceBarSum_words, sourceBarSum_eq_full_add_cups hf hx (hq 0) (hq (Fin.last n)),
    positiveCupSum_eq f x hq hm]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
