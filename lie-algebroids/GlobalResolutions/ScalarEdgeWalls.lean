module

public import GlobalResolutions.ScalarEdgeLists
public import GlobalResolutions.ScalarEdgeOperations
public import GlobalResolutions.ScalarEdgeIntegral

@[expose] public section

/-!
# The adjacent products at the two time bounds

The earlier slot has later time. The upper bound therefore joins
a function to its predecessor and the lower bound to its successor.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E)

/-- At the upper time bound, the marked function meets its predecessor. -/
def upper (i : Fin (n + 1)) : A :=
  Bar.Edge.mergeLeft (before (factors f x) i) (value (f i) x) (after (factors f x) i)

/-- At the lower time bound, the marked function meets its successor. -/
def lower (i : Fin (n + 1)) : A :=
  Bar.Edge.mergeRight (before (factors f x) i) (value (f i) x) (after (factors f x) i)

theorem upper_zero : upper f x 0 = 0 := by
  simp [upper, before, Bar.Edge.mergeLeft]

theorem lower_last : lower f x (Fin.last n) = 0 := by
  rw [lower, after, Fin.val_last, List.drop_eq_nil_of_le (by simp only [List.length_ofFn, le_refl])]
  rfl

theorem upper_succ (i : Fin n) :
    upper f x i.succ = Bar.Edge.integral (before (factors f x) i.castSucc ++
      (factors f x i.castSucc * value (f i.succ) x) :: after (factors f x) i.succ) := by
  rw [upper, before_succ]
  simp [Bar.Edge.mergeLeft]

theorem lower_castSucc (i : Fin n) :
    lower f x i.castSucc = Bar.Edge.integral (before (factors f x) i.castSucc ++
      (value (f i.castSucc) x * factors f x i.succ) :: after (factors f x) i.succ) := by
  rw [lower, after_castSucc]
  rfl

private theorem zero_entry (l r : List (ℝ → A)) :
    Bar.Edge.integral (l ++ 0 :: r) = 0 :=
  Bar.Edge.integral_zero_of_mem (by simp)

theorem lower_zero_of_positive (i : Fin n) (h : 0 < q i.castSucc) :
    lower f x i.castSucc = 0 := by
  rw [lower_castSucc, value_zero _ _ h, zero_mul, zero_entry]

/-- At most one of the two descriptions of the merged slot can be nonzero. -/
theorem merged_integral (i : Fin n) :
    wordIntegral (mergedWord f i) x = upper f x i.succ + lower f x i.castSucc := by
  rw [wordIntegral_eq, merged_list (factors f x) _ i
    (fun _ h => factors_merged_ne f x h), factors_merged]
  rcases Nat.eq_zero_or_pos (q i.castSucc) with h | h
  · have hz : factors f x i.castSucc = 0 := one_zero _ _ (by omega)
    rw [upper_succ, lower_castSucc, hz, zero_mul, zero_add, zero_entry, zero_add]
  · rw [lower_zero_of_positive f x i h, add_zero, upper_succ, value_zero _ _ h,
      zero_mul, add_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
