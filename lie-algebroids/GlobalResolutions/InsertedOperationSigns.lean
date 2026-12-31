module

public import GlobalResolutions.InsertedSigns

@[expose] public section

/-!
# Factoring the bar sign at a changed slot
-/

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem sign_ne : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero

/-- The minus in the full input cancels the minus in the unary bar differential. -/
theorem raised_sign_apply (s : ℤ) (l r : List (ℤ × ℕ)) (a : ℤ × ℕ) (u : A) :
    -((-1 : ℝ) ^ (s + weight l + 1) •
        (-1 : ℝ) ^ crossing (l ++ (a.1 + 1, a.2 + 1) :: r) • u) =
      (-1 : ℝ) ^ s • (-1 : ℝ) ^ crossing (l ++ a :: r) • (-1 : ℝ) ^ excess l • u := by
  rw [zpow_add₀ sign_ne, zpow_one, mul_neg_one, neg_smul, neg_neg,
    zpow_add₀ sign_ne, mul_smul]
  apply congrArg
  rw [smul_smul, smul_smul, derivative_sign]

/-- The product piece already contains the ordinary forms-first crossing. -/
theorem joined_sign_apply (s : ℤ) (l r : List (ℤ × ℕ)) (a b : ℤ × ℕ) (u : A) :
    -((-1 : ℝ) ^ (s + weight l + a.1) •
        (-1 : ℝ) ^ crossing (l ++ (a.1 + b.1, a.2 + b.2) :: r) • u) =
      (-1 : ℝ) ^ s • (-1 : ℝ) ^ crossing (l ++ a :: b :: r) •
        (-1 : ℝ) ^ excess (l ++ [a]) • (-1 : ℝ) ^ ((a.1 - (a.2 : ℤ)) * b.2) • u := by
  rw [add_assoc, zpow_add₀ sign_ne, mul_smul, ← smul_neg, ← neg_smul]
  apply congrArg
  rw [smul_smul, smul_smul, ← merger_sign, smul_smul,
    mul_assoc _ ((-1 : ℝ) ^ ((a.1 - (a.2 : ℤ)) * b.2)), ← mul_zpow]
  simp

end GlobalResolutions.Kernel.Bar.Inserted
