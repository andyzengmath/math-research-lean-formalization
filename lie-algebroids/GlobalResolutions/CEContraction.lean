module

public import GlobalResolutions.CEContractionAction
public import GlobalResolutions.CEWordInduction

@[expose] public section

/-!
# Linearity of contraction in the functional
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

namespace Contraction

variable (i : ℕ) (l : E i →ₗ[A] A)

theorem derivative_one : derivative A E i l 1 = 0 := by
  simpa only [map_one] using derivative_coeff A E i l 1

theorem derivative_symbol (j) (x : E j) :
    derivative A E i l (symbol A E j x) =
      algebraMap A (Split A E) (atSlot A E i j l x) := by
  have h := derivative_symbol_mul A E i l j x 1
  rw [mul_one, derivative_one, mul_zero, zsmul_eq_mul, mul_zero, add_zero,
    Algebra.smul_def, mul_one] at h
  exact h

private theorem derivative_eq (D : Module.End A (Split A E))
    (h1 : D 1 = 0)
    (hs : ∀ j (x : E j) y, D (symbol A E j x * y) =
      atSlot A E i j l x • y + koszul (degree i * degree j) • (symbol A E j x * D y)) :
    derivative A E i l = D := by
  apply LinearMap.ext
  intro z
  induction z using cons_induction A E with
  | one => rw [derivative_one, h1]
  | smul _ _ h => rw [map_smul, map_smul, h]
  | gen_mul _ _ _ h => rw [derivative_symbol_mul, hs, h]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private theorem derivative_add (k : E i →ₗ[A] A) :
    derivative A E i (l + k) = derivative A E i l + derivative A E i k := by
  apply derivative_eq
  · rw [LinearMap.add_apply, derivative_one, derivative_one, zero_add]
  · intro j x y
    rw [LinearMap.add_apply, derivative_symbol_mul, derivative_symbol_mul, map_add,
      LinearMap.add_apply, add_smul, LinearMap.add_apply, mul_add, zsmul_add, add_add_add_comm]

private theorem derivative_smul (a : A) :
    derivative A E i (a • l) = a • derivative A E i l := by
  apply derivative_eq
  · rw [LinearMap.smul_apply, derivative_one, smul_zero]
  · intro j x y
    rw [LinearMap.smul_apply, derivative_symbol_mul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_assoc, mul_smul_comm, smul_comm (koszul _) a, smul_add]

end Contraction

open Contraction

/-- Contraction by a functional on the letters in slot `i`. -/
def contract (i : ℕ) : (E i →ₗ[A] A) →ₗ[A] Module.End A (Split A E) where
  toFun := derivative A E i
  map_add' := by exact derivative_add A E i
  map_smul' := by exact fun a l => derivative_smul A E i l a

section

variable (i : ℕ) (l : E i →ₗ[A] A)

theorem contract_coeff (a : A) :
    contract A E i l (algebraMap A (Split A E) a) = 0 :=
  derivative_coeff A E i l a

theorem contract_symbol (x : E i) :
    contract A E i l (symbol A E i x) = algebraMap A (Split A E) (l x) := by
  change derivative A E i l _ = _
  rw [derivative_symbol, atSlot_same]

theorem contract_symbol_ne {j : ℕ} (h : i ≠ j) (x : E j) :
    contract A E i l (symbol A E j x) = 0 := by
  change derivative A E i l _ = _
  rw [derivative_symbol, atSlot_ne A E i l h, LinearMap.zero_apply, map_zero]

theorem contract_symbol_mul (j) (x : E j) (y : Split A E) :
    contract A E i l (symbol A E j x * y) =
      atSlot A E i j l x • y +
        koszul (degree i * degree j) • (symbol A E j x * contract A E i l y) :=
  derivative_symbol_mul A E i l j x y

end

end GlobalResolutions.Kernel.CE
