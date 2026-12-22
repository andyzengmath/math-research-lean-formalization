module

public import Submersion.PowerIdeal.Graded.Partial
public import Submersion.PowerIdeal.Graded.GradedMap

/-!
# Normalized Taylor coefficients

A coefficient is given by a partial derivative divided by the three
factorials. Multiplication by a translated coordinate shifts exactly
one index. The identities are valid for all smooth representatives.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

def letters (t : Exponent) : List (Fin 3) :=
  List.replicate t.a 0 ++ List.replicate t.b 1 ++ List.replicate t.c 2

def counts (w : List (Fin 3)) : Exponent := ⟨w.count 0, w.count 1, w.count 2⟩

theorem counts_letters (t : Exponent) : counts (letters t) = t := by
  cases t
  simp [counts, letters, List.count_replicate]

theorem perm_letters (w : List (Fin 3)) : w.Perm (letters (counts w)) := by
  apply List.perm_iff_count.mpr
  intro i
  fin_cases i <;> simp [counts, letters, List.count_replicate]

def factorial (t : Exponent) : ℝ := t.a.factorial * (t.b.factorial:ℝ) * t.c.factorial

theorem factorial_pos (t : Exponent) : 0 < factorial t := by
  unfold factorial
  exact mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos _)
    (by exact_mod_cast Nat.factorial_pos _)) (by exact_mod_cast Nat.factorial_pos _)

def taylor (p : Space) (f : Ring) (t : Exponent) := jet (letters t) f.val p / factorial t

variable {p : Space} {f g : Ring}

theorem taylor_germ (h : germ (𝓝 p) f = germ _ g) : taylor p f = taylor p g := by
  funext t
  rw [taylor, taylor, jet_near (germ_eq.mp h)]

theorem taylor_zero (p : Space) : taylor p 0 = 0 := by
  funext t
  rw [taylor, flat_zero _ _, zero_div, Pi.zero_apply]

theorem constant_term (p : Space) (f : Ring) : taylor p f ⟨0,0,0⟩ = f.val p := by
  simp [taylor, letters, jet, factorial]

theorem taylor_add (p : Space) (f g : Ring) :
    taylor p (f+g) = taylor p f + taylor p g := by
  funext t
  simp only [taylor, jet_add, add_div, Pi.add_apply]

theorem taylor_scale (p : Space) (a : ℝ) (f : Ring) :
    taylor p (scalar a * f) = a • taylor p f := by
  funext t
  simp only [taylor, jet_scalar, mul_div_assoc, Pi.smul_apply, smul_eq_mul]

theorem taylor_sum {ι : Type} (p : Space) (s : Finset ι) (v : ι → Ring) :
    taylor p (∑ i ∈ s, v i) = ∑ i ∈ s, taylor p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylor_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, taylor_add, ih, Finset.sum_insert ha]

theorem jet_of_zero (w : List (Fin 3)) (h : taylor p f (counts w) = 0) :
    jet w f.val p = 0 := by
  rw [jet_perm (perm_letters w)]
  exact (div_eq_zero_iff.mp h).resolve_right (factorial_pos _).ne'

theorem shift (p : Space) (f : Ring) (t : Exponent) (i : Fin 3) :
    taylor p (displacement p i * f) t =
      (List.count i (letters t) : ℝ) * jet ((letters t).erase i) f.val p / factorial t := by
  rw [taylor, jet_coordinate]

theorem shift_a (p : Space) (f : Ring) (a b c : ℕ) :
    taylor p (displacement p 0 * f) ⟨a,b,c⟩ = back a (fun u ↦ taylor p f ⟨u,b,c⟩) := by
  rw [shift]
  cases a with
  | zero => simp [letters, List.count_replicate, back]
  | succ a =>
    have perm : ((letters ⟨a+1,b,c⟩).erase 0).Perm (letters ⟨a,b,c⟩) := by
      apply List.perm_iff_count.mpr
      intro j
      fin_cases j <;> simp [letters, List.count_replicate]
    have fac : factorial ⟨a+1,b,c⟩ = (a+1:ℝ) * factorial ⟨a,b,c⟩ := by
      simp only [factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [jet_perm perm, fac, back, taylor]
    simp [letters, List.count_replicate, mul_div_mul_left, show (a+1:ℝ) ≠ 0 by positivity]

theorem shift_b (p : Space) (f : Ring) (a b c : ℕ) :
    taylor p (displacement p 1 * f) ⟨a,b,c⟩ = back b (fun u ↦ taylor p f ⟨a,u,c⟩) := by
  rw [shift]
  cases b with
  | zero => simp [letters, List.count_replicate, back]
  | succ b =>
    have perm : ((letters ⟨a,b+1,c⟩).erase 1).Perm (letters ⟨a,b,c⟩) := by
      apply List.perm_iff_count.mpr
      intro j
      fin_cases j <;> simp [letters, List.count_replicate]
    have fac : factorial ⟨a,b+1,c⟩ = (b+1:ℝ) * factorial ⟨a,b,c⟩ := by
      simp only [factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [jet_perm perm, fac, back, taylor]
    simp [letters, List.count_replicate, mul_div_mul_left, show (b+1:ℝ) ≠ 0 by positivity]

theorem shift_c (p : Space) (f : Ring) (a b c : ℕ) :
    taylor p (displacement p 2 * f) ⟨a,b,c⟩ = back c (fun u ↦ taylor p f ⟨a,b,u⟩) := by
  rw [shift]
  cases c with
  | zero => simp [letters, List.count_replicate, back]
  | succ c =>
    have perm : ((letters ⟨a,b,c+1⟩).erase 2).Perm (letters ⟨a,b,c⟩) := by
      apply List.perm_iff_count.mpr
      intro j
      fin_cases j <;> simp [letters, List.count_replicate]
    have fac : factorial ⟨a,b,c+1⟩ = (c+1:ℝ) * factorial ⟨a,b,c⟩ := by
      simp only [factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [jet_perm perm, fac, back, taylor]
    simp [letters, List.count_replicate, mul_div_mul_left, show (c+1:ℝ) ≠ 0 by positivity]

def total (p : Space) := displacement p 0 + displacement p 1 + displacement p 2

theorem total_up (p : Space) (f : Ring) :
    taylor p (total p * f) = up (taylor p f) := by
  funext t
  obtain ⟨a,b,c⟩ := t
  rw [total, add_mul, add_mul, taylor_add, taylor_add, Pi.add_apply, Pi.add_apply,
    shift_a, shift_b, shift_c]
  rfl

theorem total_times (p : Space) (f : Ring) (k : ℕ) :
    taylor p (total p ^ k * f) = times k (taylor p f) := by
  induction k with
  | zero => rw [pow_zero, one_mul, times]
  | succ k ih => rw [pow_succ', mul_assoc, total_up, ih, times]

end Submersion.PowerIdeal.Graded
