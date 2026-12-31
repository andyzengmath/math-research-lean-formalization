module

public import GlobalResolutions.SignedHeightBoundary

@[expose] public section

/-!
# Degrees of the words in the signed identity

A differentiation adds one ordinary degree. A merger removes one time.
Both operations increase the suspended degree by one. Thus every term
on the simplex of dimension m+2 requires total suspended degree m.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

namespace Cut

variable {N n : ℕ}

theorem surplus_raised (q : Fin N → ℕ) (i : Fin N) : surplus (raised q i) = surplus q + 1 := by
  have h (j : Fin N) : raised q i j = q j + if j = i then 1 else 0 := by
    by_cases he : j = i
    · simp [he]
    · simp [raised_ne q he, he]
  rw [surplus_eq, surplus_eq]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  omega

theorem surplus_merged (q : Fin (n + 1) → ℕ) (i : Fin n) :
    surplus (mergedDegree q i) = surplus q + 1 := by
  rw [surplus_eq, surplus_eq, sum_mergedDegree]
  omega

end Cut

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

theorem positiveCup_degree (i : Fin n) (h : positiveCup f x i ≠ 0) :
    surplus q = (m : ℤ) := by
  rw [positiveCup] at h
  split at h
  · obtain ⟨hf, hb⟩ := faceProduct_support f x h
    omega
  · exact (h rfl).elim

variable (hm : surplus q ≠ (m : ℤ))

include hm

theorem fullDifferential_zero_of_degree : fullDifferential f x = 0 := by
  refine Finset.sum_eq_zero fun v _ => smul_eq_zero_of_right _ ?_
  by_contra h
  exact hm (wordIntegral_degree h)

theorem positiveCupSum_zero_of_degree : positiveCupSum f x = 0 := by
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_
  by_contra h
  exact hm (positiveCup_degree f x i h)

theorem sourceBarSum_zero_of_degree : sourceBarSum f x = 0 := by
  rw [sourceBarSum_words]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : A))
  · refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_
    by_contra h
    have e := wordIntegral_degree h
    rw [surplus_raised] at e
    omega
  · refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_
    by_contra h
    have e := wordIntegral_degree h
    rw [surplus_merged] at e
    omega

end GlobalResolutions.Kernel.TimeShuffle.Raw
