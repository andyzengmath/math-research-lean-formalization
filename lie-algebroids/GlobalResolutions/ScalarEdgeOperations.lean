module

public import GlobalResolutions.ScalarEdgeCalculus
public import GlobalResolutions.DifferentiatedLetter
public import GlobalResolutions.MergedWord

@[expose] public section

/-!
# An edge factor after differentiation or merger

The adjacent merger keeps the two possible products in their
original order. All other factors retain their argument labels.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {N n a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem one_cast (g : Coefficient E A 0 a) (h : a = b) (x : E) :
    one (cast (congrArg (Coefficient E A 0) h) g) x = one g x := by
  subst b
  rfl

/-- A one-form wedge term has a function on exactly one side. -/
theorem one_wedge (g : Coefficient E A 0 a) (h : Coefficient E A 0 b) (x : E) :
    one (Bar.wedge g h) x = one g x * value h x + value g x * one h x := by
  cases a with
  | zero =>
    rw [one_zero g x (by decide), zero_mul, zero_add (value g x * one h x)]
    by_cases hb : b = 1
    · subst b
      funext s
      simp only [one, Pi.mul_apply, value, ite_true, Bar.wedge_zero_left]
    · rw [one_zero h x hb, one_zero _ _ (by omega), mul_zero]
  | succ a =>
    rw [value_zero g x (Nat.succ_pos a), zero_mul, add_zero]
    cases b with
    | zero =>
      funext s
      simp only [one, Pi.mul_apply, value, Nat.add_zero, Bar.wedge_zero_right]
      split <;> simp
    | succ b =>
      rw [value_zero h x (Nat.succ_pos b), one_zero _ _ (by omega), mul_zero]

section Differential

variable {q : Fin N → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E)

theorem factors_differentiated (i : Fin N) :
    factors (differentiated f i) x i = one (Bar.exteriorDerivative (f i)) x := by
  rw [factors, differentiated, dite_eq_left rfl, one_cast _ (raised_self q i).symm]

theorem factors_differentiated_ne {i j : Fin N} (h : j ≠ i) :
    factors (differentiated f i) x j = factors f x j := by
  rw [factors, differentiated, dite_eq_right h, one_cast _ (raised_ne q h).symm]
  rfl

end Differential

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E)

theorem factors_merged (i : Fin n) :
    factors (mergedWord f i) x i =
      factors f x i.castSucc * value (f i.succ) x +
      value (f i.castSucc) x * factors f x i.succ := by
  rw [factors, mergedWord, dite_eq_left rfl,
    one_cast _ (mergedDegree_self q i).symm, one_wedge]
  rfl

theorem factors_merged_ne {i j : Fin n} (h : j ≠ i) :
    factors (mergedWord f i) x j = factors f x (i.succ.succAbove j) := by
  rw [factors, mergedWord, dite_eq_right h, one_cast _ (mergedDegree_ne q h).symm]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
