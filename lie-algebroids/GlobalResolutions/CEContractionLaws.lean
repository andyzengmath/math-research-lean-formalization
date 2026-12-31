module

public import GlobalResolutions.CEContraction

@[expose] public section

/-!
# The graded Leibniz rule, weight shift and commutation law for contractions
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

open Contraction

section

variable (i : ℕ) (l : E i →ₗ[A] A)

/-- The left graded Leibniz rule requires only the first factor to be homogeneous. -/
theorem contract_mul {d : ℤ} {x : Split A E} (hx : Homogeneous A E d x) (y : Split A E) :
    contract A E i l (x * y) =
      contract A E i l x * y + koszul (degree i * d) • (x * contract A E i l y) := by
  induction hx generalizing y with
  | zero =>
    rw [zero_mul, map_zero, zero_mul, zero_mul, zsmul_eq_mul, mul_zero, add_zero]
  | coeff a =>
    rw [contract_coeff, zero_mul, zero_add, mul_zero, koszul_zero, one_smul,
      ← Algebra.smul_def, map_smul, Algebra.smul_def]
  | gen j x =>
    rw [contract_symbol_mul, Algebra.smul_def]
    change _ = derivative A E i l (symbol A E j x) * y + _
    rw [derivative_symbol]
  | add _ _ hu hv =>
    rw [add_mul, map_add, hu, hv, map_add, add_mul, add_mul, zsmul_add, add_add_add_comm]
  | @mul d k u v _ _ hu hv =>
    rw [mul_assoc, hu, hv, hu, mul_add (degree i), koszul_add, mul_smul,
      mul_add u, mul_smul_comm, zsmul_add, add_mul, smul_mul_assoc, mul_assoc, mul_assoc,
      mul_assoc, add_assoc]

/-- Contraction lowers cochain degree by the degree of its slot. -/
theorem contract_homogeneous {d : ℤ} {x : Split A E} (hx : Homogeneous A E d x) :
    Homogeneous A E (d - degree i) (contract A E i l x) := by
  induction hx with
  | zero =>
    rw [map_zero]
    exact .zero _
  | coeff a =>
    rw [contract_coeff]
    exact .zero _
  | gen j x =>
    by_cases h : i = j
    · subst j
      rw [contract_symbol, sub_self]
      exact .coeff _
    · rw [contract_symbol_ne A E i l h]
      exact .zero _
  | add _ _ hu hv =>
    rw [map_add]
    exact hu.add hv
  | @mul d k u v hu hv hdu hdv =>
    have first := hdu.mul hv
    have second := hu.mul hdv
    rw [sub_add_eq_add_sub] at first
    rw [← add_sub_assoc] at second
    rw [contract_mul A E i l hu]
    apply first.add
    rw [← Int.cast_smul_eq_zsmul A]
    exact second.smul _

end

/-- Two contractions interchange with the Koszul sign of their slot degrees. -/
theorem contract_comm (i j : ℕ) (l : E i →ₗ[A] A) (k : E j →ₗ[A] A) (y : Split A E) :
    contract A E i l (contract A E j k y) =
      koszul (degree i * degree j) • contract A E j k (contract A E i l y) := by
  induction y using cons_induction A E with
  | one =>
    have hi : contract A E i l 1 = 0 := derivative_one A E i l
    have hj : contract A E j k 1 = 0 := derivative_one A E j k
    rw [hi, hj, map_zero, map_zero, zsmul_eq_mul, mul_zero]
  | smul a _ h =>
    rw [map_smul, map_smul, map_smul, map_smul, h, smul_comm a (koszul _)]
  | add _ _ hu hv =>
    rw [map_add, map_add, map_add, map_add, hu, hv, zsmul_add]
  | gen_mul n x y h =>
    simp only [contract_symbol_mul, map_add, map_smul, map_zsmul]
    apply interchange
    · rw [mul_comm (degree i) (degree n), mul_comm (degree i) (degree j)]
      exact (atSlot_sign A E j k n x (degree i) _).symm
    · rw [mul_comm (degree j) (degree n)]
      exact (atSlot_sign A E i l n x (degree j) _).symm
    · rw [h, mul_smul_comm]

end GlobalResolutions.Kernel.CE
