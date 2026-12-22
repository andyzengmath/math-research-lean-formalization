module

public import Submersion.PowerIdeal.Graded.Arrays

/-!
# The injective half of the strong Lefschetz property

Commuting the lowering map past powers of the raising map replaces
complete reducibility. Induct down one source degree with one more
raising step, then cancel the positive scalar in the commutator.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

def weight (N d k : ℕ) : ℝ := (k+1:ℝ) * (3 * ((N:ℝ)-1) - 2*d - k)

theorem commutator (N : ℕ) (v : Coeff) (t : Exponent) :
    down N (up v) t = up (down N v) t + (3 * ((N:ℝ)-1) - 2*t.degree) * v t := by
  obtain ⟨a,b,c⟩ := t
  cases a <;> cases b <;> cases c <;>
    simp only [down, up, back, factor, Exponent.degree, Nat.cast_add, Nat.cast_succ,
      Nat.cast_zero] <;> ring

theorem power_rule (N d k : ℕ) (v : Coeff) :
    Agree N (d+k) (down N (times (k+1) v))
      (times (k+1) (down N v) + weight N d k • times k v) := by
  induction k with
  | zero =>
    intro t _ e
    simp [times, commutator, e, weight]
  | succ k ih =>
    intro t ht e
    have h := ih.upward t ht e
    rw [up_add, up_smul] at h
    rw [times, commutator, h, e]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, times, weight, Nat.cast_add,
      Nat.cast_one]
    ring

variable {N d : ℕ} {v : Coeff}

theorem weight_pos {k : ℕ} (h : 2*d+(k+1) ≤ 3*(N-1)) : 0 < weight N d k := by
  have a : 2*d+(k+1)+3 ≤ 3*N := by omega
  have b : 2*(d:ℝ)+(k+1)+3 ≤ 3*N := by exact_mod_cast a
  exact mul_pos (by positivity) (by linarith)

private theorem cancel {k : ℕ} (h : 2*d+(k+1) ≤ 3*(N-1))
    (z : Zero N (d+(k+1)) (times (k+1) v))
    (u : Zero N (d+k) (times (k+1) (down N v))) : Zero N (d+k) (times k v) := by
  intro t ht e
  have a := power_rule N d k v t ht e
  rw [Zero.downward z t ht e, Pi.add_apply, u t ht e, Pi.zero_apply, zero_add,
    Pi.smul_apply, smul_eq_mul] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (weight_pos h).ne'

private theorem at_origin (N : ℕ) (v : Coeff) : Zero N 0 (up v) := by
  rintro ⟨a,b,c⟩ _ deg
  change a+b+c = 0 at deg
  rw [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega]
  simp [up, back]

theorem injective_degree (N d k : ℕ) (v : Coeff) (small : 2*d + k ≤ 3*(N-1))
    (z : Zero N (d+k) (times k v)) : Zero N d v := by
  induction d generalizing k v with
  | zero =>
    induction k with
    | zero => exact z
    | succ k ih =>
      apply ih (by omega)
      apply cancel small z
      rw [Nat.add_comm k 1, times_comp]
      exact (at_origin N (down N v)).lift k
  | succ d lower =>
    induction k with
    | zero => exact z
    | succ k ih =>
      apply ih (by omega)
      apply cancel small z
      have next : Zero N (d+(k+2)) (times (k+2) (down N v)) := by
        have zv : Zero N (d+(k+2)+1) (times (k+2) v) := by
          rw [show d+(k+2) = (d+1)+(k+1) by omega, times]
          exact z.upward
        intro t ht e
        have eq := power_rule N (d+1) (k+1) v t ht (by omega)
        rw [zv.downward t ht e, Pi.add_apply, Pi.smul_apply,
          z t ht (by omega), Pi.zero_apply, smul_zero, add_zero] at eq
        exact eq.symm
      have prev := lower (k+2) (down N v) (by omega) next
      rw [show d+1+k = d+(k+1) by omega]
      exact prev.lift (k+1)

end Submersion.PowerIdeal.Graded
