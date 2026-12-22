module

public import Submersion.Interval.Local.Remainders

/-!
# Horner remainders and uniform estimates for the elementary divisors

The real and imaginary parts of every root lie in the fixed inner box.
The order of the remainder is tracked even for the zero polynomial.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {m k : ℕ} {f g : ℝ → V} {a z b B : ℝ}

namespace Below

theorem zero_of_order (k : ℕ) : Below k (fun _ ↦ (0 : V)) := by
  induction k with
  | zero => exact .zero
  | succ k ih => simpa using Below.succ 0 ih

theorem inc (h : Below k f) : Below (k+1) f := by
  induction h with
  | zero => exact zero_of_order _
  | succ c _ ih => exact Below.succ c ih

theorem raise (h : Below k f) (le : k ≤ m) : Below m f := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.inc

theorem const (v : V) (k : ℕ) : Below (k+1) (fun _ ↦ v) := by
  simpa using Below.succ v (zero_of_order k)

theorem smul (h : Below k f) (z : ℝ) : Below k (fun t ↦ z • f t) := by
  induction h with
  | zero => simpa using (Below.zero (V := V))
  | succ c _ ih => simpa only [smul_add, smul_comm z] using Below.succ (z • c) ih

theorem add (h : Below k f) (l : Below k g) : Below k (fun t ↦ f t + g t) := by
  induction h generalizing g with
  | zero =>
    cases l
    simpa using (Below.zero (V := V))
  | succ c _ ih =>
    cases l with
    | succ d tail =>
      simpa only [smul_add, add_add_add_comm c d] using Below.succ (c+d) (ih tail)

theorem shifted (h : Below k f) (z : ℝ) : Below (k+1) (fun t ↦ (t-z) • f t) := by
  have a := (Below.succ 0 h).add (h.inc.smul (-z))
  simpa only [zero_add, neg_smul, ← sub_eq_add_neg, ← sub_smul] using a

theorem quadratic (h : Below k f) (z b : ℝ) :
    Below (k+2) (fun t ↦ ((t-z)^2+b^2) • f t) := by
  have a := ((h.shifted z).shifted z).add (h.inc.inc.smul (b^2))
  simpa only [add_smul, sq, mul_smul] using a

theorem affine (c d : V) (z : ℝ) : Below 2 (fun t ↦ c + (t-z) • d) :=
  (const c 1).add ((const d 0).shifted z)

end Below

theorem constant_bound {I : Set ℝ} (m : ℕ) {c : V} (h : ‖c‖ ≤ B) :
    Bound I m (fun _ ↦ c) B := by
  have p := (norm_nonneg _).trans h
  refine ⟨fun _ _ ↦ contDiffAt_const, p, ?_⟩
  intro x _ j _
  rw [iteratedDeriv_const]
  split
  · exact h
  · simpa using p

theorem linear_bound (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (m : ℕ) :
    Bound (box (2*a)) m (fun t ↦ t-z) 2 := by
  have l : ‖z‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_lt.mpr hz).le.trans (by linarith [ha.2])
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact (identity_bound (by linarith [ha.2]) m).sub (constant_bound m l)

theorem imag_sq (ha : a ∈ Ioo (0:ℝ) (1/4)) (hb : b ∈ Ioo (0:ℝ) a) :
    ‖b^2‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hb.1.le (by linarith [hb.2, ha.2])

def quad (z b t : ℝ) := (t-z)^2+b^2

def quadCost (m : ℕ) : ℝ := 2^m * 2 * 2 + 1

theorem quad_bound (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a)
    (m : ℕ) : Bound (box (2*a)) m (quad z b) (quadCost m) := by
  have l := linear_bound ha hz m
  unfold quad quadCost
  simpa only [smul_eq_mul, ← sq] using
    (l.smul l).add (constant_bound m (imag_sq ha hb))

end Submersion.Interval.Local
