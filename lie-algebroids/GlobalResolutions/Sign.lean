module

public import Mathlib.Algebra.Ring.Int.Parity

@[expose] public section

/-! Integer signs for cochains, including negative internal and total degrees. -/

namespace GlobalResolutions

/-- The sign of a Koszul exponent, evaluated in ℤ so it acts on any additive group. -/
def koszul (i : ℤ) : ℤ := if i % 2 = 0 then 1 else -1

@[simp] theorem koszul_zero : koszul 0 = 1 := rfl

@[simp] theorem koszul_one : koszul 1 = -1 := rfl

theorem koszul_add (i j : ℤ) : koszul (i + j) = koszul i * koszul j := by
  unfold koszul
  split <;> split <;> split <;> omega

@[simp] theorem koszul_neg (i : ℤ) : koszul (-i) = koszul i := by
  unfold koszul
  split <;> split <;> omega

theorem koszul_sub (i j : ℤ) : koszul (i - j) = koszul i * koszul j := by
  rw [sub_eq_add_neg, koszul_add, koszul_neg]

@[simp] theorem koszul_sq (i : ℤ) : koszul i * koszul i = 1 := by
  rw [← koszul_sub, sub_self, koszul_zero]

@[simp] theorem koszul_add_one (i : ℤ) : koszul (i + 1) = -koszul i := by
  rw [koszul_add, koszul_one, mul_neg_one]

@[simp] theorem koszul_sub_one (i : ℤ) : koszul (i - 1) = -koszul i := by
  rw [koszul_sub, koszul_one, mul_neg_one]

theorem koszul_natCast (n : ℕ) : koszul (n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, koszul_add_one, ih, pow_succ, mul_neg_one]

end GlobalResolutions
