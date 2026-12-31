module

public import GlobalResolutions.StokesWordTraces
public import GlobalResolutions.StokesEndpoints

@[expose] public section

/-!
# The boundary terms outside the time collisions

Removing the internal time faces leaves the two endpoint integrals
and the signed height faces. A single time has no internal faces.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E)

/-- The signed upper and lower height faces in time-first orientation. -/
def heightBoundary : A :=
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ (n + 1 + j.val) •
    ((∫ w, heightTop p f r x j 1 w ∂measure (n + 1) m) -
      ∫ w, heightTop p f r x j 0 w ∂measure (n + 1) m)

/-- The two time endpoints together with the height faces. -/
def outerBoundary : A :=
  ((∫ w, timeTop p f r x 0 w ∂measure n (m + 1)) +
    (-1 : ℝ) ^ (n + 1) • ∫ w, timeTop p f r x (Fin.last (n + 1)) w ∂measure n (m + 1)) +
  heightBoundary p f r x

theorem wordBoundary_split :
    wordBoundary p f r x = outerBoundary p f r x +
      ∑ i : Fin n, (-1 : ℝ) ^ (i.val + 1) •
        ∫ w, timeTop p f r x i.castSucc.succ w ∂measure n (m + 1) := by
  rw [wordBoundary, outerBoundary, heightBoundary, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Fin.val_zero, pow_zero, one_smul, Fin.succ_last, Fin.val_last]
  simp only [Fin.val_succ, Fin.val_castSucc]
  ac_rfl

theorem outerBoundary_theta (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    outerBoundary theta f r x = heightBoundary theta f r x := by
  rw [outerBoundary, integral_timeTop_first_zero f r x h₀, integral_timeTop_last_zero f r x h₁,
    smul_zero, zero_add, zero_add]

end GlobalResolutions.Kernel.TimeShuffle.Raw
