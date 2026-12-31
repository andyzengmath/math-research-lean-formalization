module

public import GlobalResolutions.Sign
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section

/-!
# Normalization of positive CE generators

A functional on the module of homological degree $i$ gives a CE symbol of
degree $i+1$. We compute its value on a suspended input, the sign of the
unary differential and the cancellation of the two binary defects in Section 2.
-/

namespace GlobalResolutions.Kernel.CE

/-- The sign of the suspended evaluation of a degree-$i$ dual functional. -/
def normSign (i : ℕ) : ℤ := koszul ((i * (i + 1) / 2 : ℕ) : ℤ)

@[simp] theorem normSign_zero : normSign 0 = 1 := rfl

theorem normSign_succ (i : ℕ) :
    normSign (i + 1) = koszul ((i : ℤ) + 1) * normSign i := by
  have step : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by
    rw [Nat.mul_comm (i + 1)]
    exact Nat.add_mul i 2 (i + 1)
  unfold normSign
  rw [step, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.cast_add, Nat.cast_succ,
    koszul_add, mul_comm]

@[simp] theorem normSign_sq (i : ℕ) : normSign i * normSign i = 1 := koszul_sq _

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]

/-- Change of convention from an unsigned dual to evaluation on suspended inputs. -/
def xi (i : ℕ) : (M →ₗ[A] A) →ₗ[A] (M →ₗ[A] A) :=
  normSign i • LinearMap.id

theorem xi_apply (i : ℕ) (l : M →ₗ[A] A) (x : M) :
    xi i l x = normSign i • l x := rfl

@[simp] theorem xi_zero (l : M →ₗ[A] A) : xi 0 l = l := by
  rw [xi, normSign_zero, one_smul, LinearMap.id_apply]

@[simp] theorem xi_involutive (i : ℕ) (l : M →ₗ[A] A) : xi i (xi i l) = l := by
  apply LinearMap.ext
  intro x
  rw [xi_apply, xi_apply, smul_smul, normSign_sq, one_smul]

/-- The sign of the unary contribution to $Q$ includes the minus in $b_1(sx)=-s(dx)$. -/
theorem xi_unary (i : ℕ) (l : M →ₗ[A] A) (d : N →ₗ[A] M) (x : N) :
    koszul ((i : ℤ) + 1 + 1) • xi i l (-d x) = xi (i + 1) (l.comp d) x := by
  rw [xi_apply, map_neg, xi_apply, LinearMap.comp_apply, normSign_succ,
    mul_smul, koszul_add_one, neg_smul, smul_neg, smul_neg, neg_neg]

/-- In the binary defect calculation the common value is the anchor derivative
of the scalar times the value of the unsigned dual functional. -/
theorem binary_defects_cancel {V : Type*} [AddCommGroup V] (i : ℕ) (z : V) :
    koszul ((i : ℤ) + (i * (i + 1) / 2 : ℕ)) • z +
      koszul ((i : ℤ) + 1 + (i * (i + 1) / 2 : ℕ)) • z = 0 := by
  rw [add_right_comm (i : ℤ) 1, koszul_add_one, neg_smul, add_neg_cancel]

end GlobalResolutions.Kernel.CE
