module

public import GlobalResolutions.IgusaCutoff
public import GlobalResolutions.IgusaHeight
public import GlobalResolutions.IgusaTail

@[expose] public section

/-!
# Regularizing the clipped path inside the ordered simplex

Replace the positive part in each comparison by the one-sided cutoff.
At a tail step the approximation lies between the shorter tail and
the exact maximum of the two arguments. This keeps all heights ordered,
including at knots and ties.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel

variable {d : ℕ}

namespace Igusa

def smoothMax (n : ℕ) (a b : ℝ) : ℝ := a + cutoff n (b - a)

def smoothMin (n : ℕ) (a b : ℝ) : ℝ := a - cutoff n (a - b)

theorem le_smoothMax (n : ℕ) (a b : ℝ) : a ≤ smoothMax n a b :=
  le_add_of_nonneg_right (cutoff_nonneg n _)

theorem smoothMax_le (n : ℕ) (a b : ℝ) : smoothMax n a b ≤ max a b := by
  unfold smoothMax
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact (add_le_add_right (cutoff_le n (sub_nonneg.mpr h)) a).trans_eq (add_sub_cancel ..)
  · rw [max_eq_left h, cutoff_of_nonpos n (sub_nonpos.mpr h), add_zero]

theorem le_smoothMin (n : ℕ) (a b : ℝ) : min a b ≤ smoothMin n a b := by
  unfold smoothMin
  rcases le_total a b with h | h
  · rw [min_eq_left h, cutoff_of_nonpos n (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, le_sub_comm]
    exact cutoff_le n (sub_nonneg.mpr h)

theorem smoothMin_le (n : ℕ) (a b : ℝ) : smoothMin n a b ≤ a :=
  sub_le_self a (cutoff_nonneg n _)

def smoothCoordinate (n : ℕ) (w : ℝ × Times d) (j : Fin (d + 1)) : ℝ :=
  smoothMin n (heights w.2 j) (cutoff n (ramp w.1 j))

theorem smoothCoordinate_mem (n : ℕ) (t : ℝ) {z : Times d} (hz : z ∈ cube d) :
    smoothCoordinate n (t, z) ∈ cube (d + 1) := by
  intro j _
  have h := heights_bounds hz j
  exact ⟨(le_min h.1 (cutoff_nonneg n _)).trans (le_smoothMin n _ _),
    (smoothMin_le n _ _).trans h.2⟩

end Igusa

open Igusa

/-- The smooth approximants use the same time and height variables as `theta`. -/
def smoothTheta (n : ℕ) (w : ℝ × Times d) : Times (d + 1) :=
  foldTail (smoothMax n) (smoothCoordinate n w)

theorem smoothTheta_mem_ordered (n : ℕ) (t : ℝ) {z : Times d} (hz : z ∈ cube d) :
    smoothTheta n (t, z) ∈ ordered (d + 1) :=
  foldTail_mem_ordered (le_smoothMax n) (smoothMax_le n) (smoothCoordinate_mem n t hz)

end GlobalResolutions.Kernel
