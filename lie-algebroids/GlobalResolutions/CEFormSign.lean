module

public import GlobalResolutions.CENormalization

@[expose] public section

/-!
# The binomial sign for ordinary forms

Converting from signed convolution on suspensions to ordinary form
coordinates uses the binomial sign in the form degree. These are the
scalar identities for that comparison.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

def formSign (p : ℕ) : ℤ :=
  koszul ((p * (p - 1) / 2 : ℕ) : ℤ)

@[simp] theorem formSign_zero : formSign 0 = 1 := rfl

theorem formSign_degree (i : ℕ) : formSign (i + 1) = normSign i := by
  rw [formSign, Nat.add_sub_cancel, Nat.mul_comm, normSign]

theorem formSign_succ (p : ℕ) : formSign (p + 1) = koszul p * formSign p := by
  cases p with
  | zero => rfl
  | succ i =>
    rw [formSign_degree, formSign_degree, Nat.cast_succ, normSign_succ]

theorem formSign_add (p q : ℕ) :
    formSign (p + q) = koszul ((p : ℤ) * q) * (formSign p * formSign q) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_add, formSign_succ, ih, formSign_succ, Nat.cast_add, Nat.cast_succ,
      koszul_add, add_mul, one_mul, koszul_add]
    ac_rfl

/-- Applied to an already suspended input, the two signs cancel. -/
theorem formSign_xi {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (i : ℕ) (l : M →ₗ[A] A) (x : M) :
    formSign (i + 1) • xi i l x = l x := by
  rw [xi_apply, formSign_degree, smul_smul, normSign_sq, one_smul]

end GlobalResolutions.Kernel.CE
