module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Tactic.Linarith

/-!
# Polynomial reindexing of two integer frequencies by one

First interleave positive and negative integers. The natural
pairing function then costs at most a square, and its inverse
controls each component by the single index.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

def freq (n : ℤ) : ℝ := n.natAbs + 1
def tag : ℤ × ℤ ≃ ℤ := Equiv.prodEquivOfEquivNat Equiv.intEquivNat

theorem freq_ge (n : ℤ) : 1 ≤ freq n := le_add_of_nonneg_left (by positivity)
theorem freq_pos (n : ℤ) : 0 < freq n := zero_lt_one.trans_le (freq_ge n)

theorem freq_abs (n : ℤ) : freq n = |(n:ℝ)| + 1 := by simp [freq]

theorem index_bounds (n : ℤ) :
    n.natAbs ≤ Equiv.intEquivNat n ∧ Equiv.intEquivNat n + 1 ≤ 2 * (n.natAbs + 1) := by
  cases n with
  | ofNat k =>
    change k ≤ 2*k ∧ 2*k+1 ≤ 2*(k+1)
    omega
  | negSucc k =>
    change k+1 ≤ 2*k+1 ∧ 2*k+1+1 ≤ 2*(k+1+1)
    omega

theorem tag_index (v : ℤ × ℤ) :
    Equiv.intEquivNat (tag v) = Nat.pair (Equiv.intEquivNat v.1) (Equiv.intEquivNat v.2) :=
  Equiv.apply_symm_apply _ _

theorem projections (v : ℤ × ℤ) :
    freq v.1 ≤ 2 * freq (tag v) ∧ freq v.2 ≤ 2 * freq (tag v) := by
  have e := (index_bounds (tag v)).2
  rw [tag_index] at e
  have a := (index_bounds v.1).1.trans
    (Nat.left_le_pair _ (Equiv.intEquivNat v.2))
  have b := (index_bounds v.2).1.trans
    (Nat.right_le_pair (Equiv.intEquivNat v.1) _)
  unfold freq
  constructor
  · exact_mod_cast (by omega : v.1.natAbs + 1 ≤ 2 * ((tag v).natAbs + 1))
  · exact_mod_cast (by omega : v.2.natAbs + 1 ≤ 2 * ((tag v).natAbs + 1))

theorem tag_bound (v : ℤ × ℤ) : freq (tag v) ≤ 4 * (freq v.1 * freq v.2)^2 := by
  have e := (index_bounds (tag v)).1
  rw [tag_index] at e
  have a := (index_bounds v.1).2
  have b := (index_bounds v.2).2
  have t : max (Equiv.intEquivNat v.1) (Equiv.intEquivNat v.2) + 1 ≤
      2 * ((v.1.natAbs + 1) * (v.2.natAbs + 1)) := by
    rw [← max_add_add_right]
    exact max_le (a.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))))
      (b.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega))))
  have h := (Nat.succ_le_of_lt
    (lt_of_le_of_lt e (Nat.pair_lt_max_add_one_sq _ _))).trans (Nat.pow_le_pow_left t 2)
  rw [mul_pow] at h
  unfold freq
  exact_mod_cast h

theorem summable_freq : Summable (fun n : ℤ ↦ 1 / (freq n)^2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < 2))
  apply Summable.of_nat_of_neg
  · simpa [freq] using h
  · simpa [freq] using h

end Submersion.Fiber
