module

public import GlobalResolutions.CEGrading

@[expose] public section

/-!
# Graded commutativity and odd squares

The two inductions move one letter and then a homogeneous expression
past a second expression. No relation is added on even squares.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

theorem symbol_comm (i : ℕ) (x : E i) {j : ℤ} {y : Split A E}
    (hy : Homogeneous A E j y) :
    symbol A E i x * y = koszul (degree i * j) • (y * symbol A E i x) := by
  induction hy with
  | zero => rw [mul_zero, zero_mul, zsmul_eq_mul, mul_zero]
  | coeff a => rw [mul_zero, koszul_zero, one_smul, Algebra.commutes]
  | gen j y => exact symbol_mul A E i j x y
  | add _ _ hu hv => rw [mul_add, hu, hv, add_mul, zsmul_add]
  | mul _ _ hu hv =>
    rw [← mul_assoc, hu, smul_mul_assoc, mul_assoc, hv, mul_smul_comm,
      mul_add, koszul_add, mul_smul, mul_assoc]

theorem homogeneous_comm {i j : ℤ} {x y : Split A E}
    (hx : Homogeneous A E i x) (hy : Homogeneous A E j y) :
    x * y = koszul (i * j) • (y * x) := by
  induction hx with
  | zero => rw [zero_mul, mul_zero, zsmul_eq_mul, mul_zero]
  | coeff a => rw [zero_mul, koszul_zero, one_smul, Algebra.commutes]
  | gen i x => exact symbol_comm A E i x hy
  | add _ _ hu hv => rw [add_mul, hu, hv, mul_add, zsmul_add]
  | mul _ _ hu hv =>
    rw [mul_assoc, hv, mul_smul_comm, ← mul_assoc, hu, smul_mul_assoc, mul_assoc,
      add_mul, koszul_add, mul_smul, smul_comm]

variable [Algebra ℝ A]

theorem gradedComm : (grading A E).GradedComm :=
  fun hx hy => homogeneous_comm A E hx hy

theorem odd_square {d : ℤ} {x : Split A E}
    (hx : x ∈ (grading A E).grade.part d) (hd : d % 2 = 1) : x * x = 0 := by
  have hs : koszul (d * d) = -1 := by
    unfold koszul
    rw [Int.mul_emod, hd]
    rfl
  have h := gradedComm A E hx hx
  rw [hs, neg_smul, one_smul] at h
  have h₂ : (2 : ℝ) • (x * x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  rw [← one_smul ℝ (x * x), ← inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    mul_smul, h₂, smul_zero]

end GlobalResolutions.Kernel.CE
