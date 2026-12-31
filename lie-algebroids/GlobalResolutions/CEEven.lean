module

public import GlobalResolutions.CEUniversal
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section

/-!
# Polynomial subalgebras in even degrees

If a functional sends an even generator to one, its polynomial algebra
is a retract of the full presentation. This holds over rings with zero
divisors as well.
-/

open Polynomial

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

theorem signed_single {T : Type*} [CommRing T] [Algebra A T] {i : ℕ}
    (he : degree i % 2 = 0) (v : E i →ₗ[A] T) : Signed A E (Pi.single i v) := by
  intro j k x y
  by_cases hj : j = i
  · subst j
    have hs : koszul (degree i * degree k) = 1 := by
      unfold koszul
      rw [Int.mul_emod, he, zero_mul]
      rfl
    rw [hs, one_smul, mul_comm]
  · rw [Pi.single_eq_of_ne hj, LinearMap.zero_apply, zero_mul, mul_zero,
      zsmul_eq_mul, mul_zero]

theorem polynomial_retract {i : ℕ} (he : degree i % 2 = 0)
    (x : E i) (l : E i →ₗ[A] A) (hl : l x = 1) :
    ∃ r : Split A E →ₐ[A] A[X], Function.LeftInverse r (aeval (symbol A E i x)) := by
  let v := l.smulRight (X : A[X])
  let r := lift A E (Pi.single i v) (signed_single A E he v)
  have hr : r (symbol A E i x) = X := by
    unfold r v
    rw [lift_symbol, Pi.single_eq_same, LinearMap.smulRight_apply, hl, one_smul]
  refine ⟨r, fun p => ?_⟩
  rw [← aeval_algHom_apply, hr, aeval_X_left_apply]

theorem even_polynomial_injective {i : ℕ} (he : degree i % 2 = 0)
    (x : E i) (l : E i →ₗ[A] A) (hl : l x = 1) :
    Function.Injective (aeval (R := A) (symbol A E i x)) := by
  obtain ⟨_, h⟩ := polynomial_retract A E he x l hl
  exact h.injective

end GlobalResolutions.Kernel.CE
