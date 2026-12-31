module

public import GlobalResolutions.ZeroFormSlot

@[expose] public section

/-!
# Ordinary degree support for a top integral

An assignment matches all form arguments with the time and height axes.
If the counts disagree, the signed sum is empty at every point.
-/

open MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d : ℕ} {q : Fin N → ℕ}

theorem assignment_degree (e : Assignment q d) : ∑ i, q i = N + d := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr e

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ∀ i, Coefficient E A d (q i)) (s : ℕ) (x : E)

theorem topValue_zero_of_degree (h : (∑ i, q i) ≠ N + d) (w : Times N × Times d) :
    topValue f s x w = 0 :=
  Finset.sum_eq_zero fun e _ => (h (assignment_degree e)).elim

theorem integral_topValue_zero_of_degree (h : (∑ i, q i) ≠ N + d) :
    (∫ w, topValue f s x w ∂measure N d) = 0 := by
  simp [topValue_zero_of_degree f s x h]

theorem degree_of_integral_topValue_ne_zero
    (h : (∫ w, topValue f s x w ∂measure N d) ≠ 0) : ∑ i, q i = N + d := by
  by_contra hq
  exact h (integral_topValue_zero_of_degree f s x hq)

end GlobalResolutions.Kernel.TimeShuffle.Raw
