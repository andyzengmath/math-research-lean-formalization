module

public import Submersion.PowerIdeal.Graded.Taylor

/-!
# Polynomial representatives of coefficient arrays

Each monomial has its unique normalized coefficient. Summing over a
homogeneous slice realizes the extension by zero on the whole array,
including exponents outside the cube.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

variable {N d : ℕ}

theorem power_a (p : Space) (f : Ring) (a b c k : ℕ) :
    taylor p (displacement p 0 ^ k * f) ⟨a,b,c⟩ =
      if k ≤ a then taylor p f ⟨a-k,b,c⟩ else 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, shift_a]
    cases a with
    | zero => simp [back]
    | succ a => simp only [back, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem power_b (p : Space) (f : Ring) (a b c k : ℕ) :
    taylor p (displacement p 1 ^ k * f) ⟨a,b,c⟩ =
      if k ≤ b then taylor p f ⟨a,b-k,c⟩ else 0 := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, shift_b]
    cases b with
    | zero => simp [back]
    | succ b => simp only [back, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem power_c (p : Space) (f : Ring) (a b c k : ℕ) :
    taylor p (displacement p 2 ^ k * f) ⟨a,b,c⟩ =
      if k ≤ c then taylor p f ⟨a,b,c-k⟩ else 0 := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, shift_c]
    cases c with
    | zero => simp [back]
    | succ c => simp only [back, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem constant (p : Space) (r : ℝ) (t : Exponent) :
    taylor p (scalar r) t = if t = ⟨0,0,0⟩ then r else 0 := by
  have e (i : Fin 3) : D i (scalar r) = 0 := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun _ : Space ↦ r) x (basis i) = 0
    rw [fderiv_const_apply]
    rfl
  by_cases eq : t = ⟨0,0,0⟩
  · subst t
    rw [constant_term, ite_eq_left rfl]
    rfl
  rw [ite_eq_right eq, taylor]
  cases h : letters t with
  | nil =>
    exfalso
    exact eq ((counts_letters t).symm.trans (by rw [h]; rfl))
  | cons i w =>
    change jet w (D i (scalar r)).val p / factorial t = 0
    rw [e, flat_zero p, zero_div]

def monomial (p : Space) (t : Exponent) (r : ℝ) : Ring :=
  displacement p 0 ^ t.a * (displacement p 1 ^ t.b * (displacement p 2 ^ t.c * scalar r))

theorem monomial_coeff (p : Space) (t : Exponent) (r : ℝ) (s : Exponent) :
    taylor p (monomial p t r) s = if s = t then r else 0 := by
  obtain ⟨i,j,k⟩ := t
  obtain ⟨a,b,c⟩ := s
  simp only [monomial, power_a, power_b, power_c, constant, Exponent.mk.injEq]
  split_ifs <;> first | rfl | omega

def polynomial (p : Space) (v : Piece N d) : Ring :=
  ∑ t, monomial p t.t (v t)

theorem polynomial_coeff (p : Space) (v : Piece N d) :
    taylor p (polynomial p v) = extend v := by
  classical
  funext t
  rw [polynomial, taylor_sum, Finset.sum_apply]
  by_cases h : Inside N t ∧ t.degree = d
  · let m : Mono N d := ⟨t,h.1,h.2⟩
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
    · exact (monomial_coeff _ _ _ _).trans ((ite_eq_left rfl).trans (extend_at v m).symm)
    · intro l _ ne
      rw [monomial_coeff, ite_eq_right (fun e ↦ ne (mono_ext e.symm))]
  · rw [extend, dite_eq_right h]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [monomial_coeff]
      exact ite_eq_right (fun e ↦ h (by rw [e]; exact ⟨l.inside, l.deg⟩))

theorem pure_power (p : Space) (N : ℕ) (i : Fin 3) (f : Ring) (t : Exponent)
    (mem : Inside N t) : taylor p (displacement p i ^ N * f) t = 0 := by
  obtain ⟨a,b,c⟩ := t
  fin_cases i
  · exact (power_a p f a b c N).trans (ite_eq_right (not_le.mpr mem.1))
  · exact (power_b p f a b c N).trans (ite_eq_right (not_le.mpr mem.2.1))
  · exact (power_c p f a b c N).trans (ite_eq_right (not_le.mpr mem.2.2))

end Submersion.PowerIdeal.Graded
