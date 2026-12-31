module

public import GlobalResolutions.CEPairing

@[expose] public section

/-!
# Multiplicity of repeated even generators

Each contraction of an even power contributes one equal term for every
remaining letter. Repeating the operation keeps the normalization sign
of every input and produces the factorial in the pairing.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A]

/-- Contraction deletes any one of the identical even letters. -/
theorem contract_symbol_pow_succ (E : ℕ → Type*)
    [∀ j, AddCommGroup (E j)] [∀ j, Module A (E j)]
    (i : ℕ) (he : degree i % 2 = 0) (l : E i →ₗ[A] A) (x : E i) (n : ℕ) :
    contract A E i l (symbol A E i x ^ (n + 1)) =
      ((↑(n + 1) : A) * l x) • (symbol A E i x ^ n) := by
  have hs : koszul (degree i * degree i) = 1 := by
    unfold koszul
    rw [Int.mul_emod, he, zero_mul]
    rfl
  induction n with
  | zero =>
    rw [pow_one, contract_symbol, Nat.cast_one, one_mul, pow_zero, Algebra.smul_def, mul_one]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), contract_symbol_mul, Contraction.atSlot_same, hs, one_smul,
      ih, mul_smul_comm, ← pow_succ', ← add_smul, Nat.cast_succ (n + 1), add_mul, one_mul,
      add_comm]

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- Repeated even letters pair with multiplicity `n!`, including the empty word. -/
theorem pairing_even_pow (i : ℕ) (he : degree i % 2 = 0)
    (l : duals A G i) (x : G i) (n : ℕ) :
    pairing A G (symbol A (duals A G) i l ^ n) (symbol A G i x ^ n) =
      (n.factorial : A) * (normSign i • l x) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pairing_one, map_one, Nat.factorial_zero, Nat.cast_one,
      pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ (symbol A G i x), pairing_last, insertInput_apply,
      contract_symbol_pow_succ A (duals A G) i he,
      map_smul, LinearMap.smul_apply, smul_eq_mul, ih, suspendedEval_apply,
      Nat.factorial_succ, Nat.cast_mul, pow_succ' (normSign i • l x)]
    ac_rfl

/-- For a normalized dual pair over a nontrivial real algebra, the even powers
pair nontrivially in every arity. -/
theorem pairing_even_pow_ne_zero [Algebra ℝ A] [Nontrivial A]
    (i : ℕ) (he : degree i % 2 = 0) (l : duals A G i) (x : G i) (hx : l x = 1) (n : ℕ) :
    pairing A G (symbol A (duals A G) i l ^ n) (symbol A G i x ^ n) ≠ 0 := by
  rw [pairing_even_pow A G i he, hx, zsmul_eq_mul, mul_one]
  have hs : IsUnit (normSign i : A) := by
    apply IsUnit.of_mul_eq_one (normSign i : A)
    rw [← Int.cast_mul, normSign_sq, Int.cast_one]
  have hf : IsUnit (n.factorial : A) := by
    have hr : IsUnit (n.factorial : ℝ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    simpa only [map_natCast] using hr.map (algebraMap ℝ A)
  exact (hf.mul (hs.pow n)).ne_zero

end GlobalResolutions.Kernel.CE
