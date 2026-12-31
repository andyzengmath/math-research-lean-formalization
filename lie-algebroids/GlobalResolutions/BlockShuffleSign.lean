module

public import GlobalResolutions.BlockShuffle
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# The sign of a shuffle of two blocks
-/

namespace GlobalResolutions.Kernel.Bar.BlockShuffle

variable {a b : ℕ}

/-- Only pairs crossing from the first block to the second can contribute inversions. -/
theorem sign_eq (s : BlockShuffle a b) :
    Equiv.Perm.sign s.val = (-1 : ℤˣ) ^ s.inversions := by
  have cross (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j :=
    Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_add, inversions,
    ← Finset.prod_pow_eq_pow_sum]
  refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one _)
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_ite_mem_eq, Fin.prod_univ_add, ← Finset.prod_pow_eq_pow_sum]
    refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul _)
    · refine Finset.prod_eq_one fun j _ => ?_
      split
      · rename_i h
        have hij := Finset.mem_Ioi.mp h
        exact ite_eq_left (s.property.1 hij)
      · rfl
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [ite_eq_left (Finset.mem_Ioi.mpr (cross i j)), first, second]
      rcases lt_or_gt_of_ne (s.val.injective.ne (cross i j).ne) with h | h
      · rw [ite_eq_left h, ite_eq_right h.not_gt, pow_zero]
      · rw [ite_eq_right h.not_gt, ite_eq_left h, pow_one]
  · refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    apply ite_eq_left
    cases j using Fin.addCases with
    | left k => exact ((cross k i).not_gt hj).elim
    | right k => exact s.property.2 ((Fin.natAdd_lt_natAdd_iff a).mp hj)

/-- Acting on real coefficients uses the same inversion sign. -/
theorem sign_smul {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : BlockShuffle a b) (x : A) :
    Equiv.Perm.sign s.val • x = (-1 : ℝ) ^ s.inversions • x := by
  rw [sign_eq, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]

end GlobalResolutions.Kernel.Bar.BlockShuffle
