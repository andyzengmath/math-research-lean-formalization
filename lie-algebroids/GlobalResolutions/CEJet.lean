module

public import GlobalResolutions.CEParity
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# First-order matrices for the signed product rule

The diagonal records an element and its parity transform. The upper
right entry of the product is the signed Leibniz expression.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {R : Type*} [Ring R] [Algebra ℝ R] (γ : RingGrade R)

def jet : R × R →ₗ[ℝ] Matrix (Fin 2) (Fin 2) R where
  toFun z := !![γ.grade.parity z.1, z.2; 0, z.1]
  map_add' := by
    intro z w
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' := by
    intro a z
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp

theorem jet_one : jet γ (1, 0) = 1 := by
  change !![γ.grade.parity 1, 0; 0, (1 : R)] = _
  rw [γ.grade.parity_of_mem γ.one_mem, koszul_zero, one_smul, Matrix.one_fin_two]

theorem jet_mul (x u y v : R) :
    jet γ (x, u) * jet γ (y, v) =
      jet γ (x * y, u * y + γ.grade.parity x * v) := by
  change !![γ.grade.parity x, u; 0, x] * !![γ.grade.parity y, v; 0, y] =
    !![γ.grade.parity (x * y), u * y + γ.grade.parity x * v; 0, x * y]
  rw [Matrix.mul_fin_two, parity_mul, mul_zero, zero_mul, mul_zero, zero_mul,
    add_zero, add_zero, zero_add, add_comm]

theorem jet_entry (x u : R) : jet γ (x, u) 0 1 = u := rfl

end GlobalResolutions.Kernel.CE
