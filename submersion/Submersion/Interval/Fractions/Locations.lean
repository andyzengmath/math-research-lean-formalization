module

public import Submersion.Interval.Fractions.Regular
public import Submersion.Interval.Monic.Degree
public import Mathlib.Analysis.Polynomial.Factorization
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Nearby real factors and uniform comparison for far factors

The imaginary part of a nearby conjugate pair is at most one. A factor
outside these bounds has comparable values on the whole closed interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a z β : ℝ} {P : ℝ[X]}

inductive Near (a : ℝ) : (ℝ → ℝ) → Prop
  | linear (z : ℝ) (hz : |z| ≤ a+1) : Near a (fun t ↦ t-z)
  | quadratic (z β : ℝ) (hz : |z| ≤ a+1) (pb : 0 < β) (hb : β ≤ 1) :
      Near a (quad z β)

def room (a : ℝ) := 8*a^2 + 4*a + 4

theorem room_one (ha : 0 < a) : 1 ≤ room a := by
  unfold room
  nlinarith [sq_nonneg a]

theorem Near.value {f : ℝ → ℝ} (h : Near a f) (ha : 0 < a)
    {x : ℝ} (hx : x ∈ window a) : |f x| ≤ room a := by
  have l (z) (hz : |z| ≤ a+1) : |x-z| ≤ 2*a+1 :=
    (abs_sub x z).trans (by linarith [abs_le.mpr hx])
  cases h with
  | linear z hz =>
    unfold room
    nlinarith [l z hz, sq_nonneg a]
  | quadratic z β hz p b =>
    unfold quad room
    rw [abs_of_nonneg (by positivity)]
    nlinarith [(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (l z hz), sq_abs (x-z)]

def Far (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ window a, ∀ y ∈ window a, |f x| ≤ room a * |f y|

theorem far_distance (hz : ¬ |z| ≤ a+1) {y : ℝ} (hy : y ∈ window a) : 1 ≤ |y-z| := by
  linarith [abs_le.mpr hy, abs_sub_abs_le_abs_sub z y, abs_sub_comm z y]

theorem far_linear (ha : 0 < a) (hz : ¬ |z| ≤ a+1) : Far a (fun t ↦ t-z) := by
  intro x hx y hy
  have b := far_distance hz hy
  have l := (abs_sub x y).trans (add_le_add (abs_le.mpr hx) (abs_le.mpr hy))
  have m : 2*a+1 ≤ room a := by unfold room; nlinarith [sq_nonneg a]
  apply le_trans _ (mul_le_mul_of_nonneg_right m (abs_nonneg _))
  nlinarith [abs_sub_le x y z]

theorem far_quad (ha : 0 < a) (p : 0 < β) (h : ¬ (|z| ≤ a+1 ∧ β ≤ 1)) :
    Far a (quad z β) := by
  intro x hx y hy
  unfold quad room
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have b : 1 ≤ (y-z)^2 + β^2 := by
    by_cases hz : |z| ≤ a+1
    · nlinarith [show 1 < β from lt_of_not_ge fun hb ↦ h ⟨hz, hb⟩, sq_nonneg (y-z)]
    nlinarith [far_distance hz hy, sq_abs (y-z), sq_nonneg β]
  have l := (abs_sub x y).trans (add_le_add (abs_le.mpr hx) (abs_le.mpr hy))
  have d : (x-y)^2 ≤ (a+a)^2 := by
    rw [← sq_abs (x-y)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr l
  have e : 8*a^2 ≤ (8*a^2 + 4*a + 2)*((y-z)^2 + β^2) := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) b)
    linarith
  nlinarith only [e, d, sq_nonneg (x-y-(y-z)), sq_nonneg β]

theorem complete_square (h : P.Monic) (i : Irreducible P) (d : P.natDegree = 2) :
    ∃ z β : ℝ, 0 < β ∧ (fun t ↦ P.eval t) = quad z β := by
  let z := -P.coeff 1 / 2
  let c := P.coeff 0 - z^2
  have top : P.coeff 2 = 1 := d ▸ h.coeff_natDegree
  have eq (t : ℝ) : P.eval t = (t-z)^2+c := by
    rw [eval_eq_sum_range' (show P.natDegree < 3 by omega)]
    norm_num [Finset.sum_range_succ, top, c, z]
    ring
  have pc : 0 < c := by
    by_contra! le
    apply i.not_isRoot_of_natDegree_ne_one (by omega) (x := z + √(-c))
    rw [IsRoot.def, eq, add_sub_cancel_left, Real.sq_sqrt (by linarith)]
    ring
  exact ⟨z, √c, Real.sqrt_pos_of_pos pc, funext fun t ↦ by
    rw [eq, quad, Real.sq_sqrt pc.le]⟩

theorem location (ha : 0 < a) (h : P.Monic) (i : Irreducible P) :
    Near a (fun t ↦ P.eval t) ∨ Far a (fun t ↦ P.eval t) := by
  have p := i.natDegree_pos
  have d := i.natDegree_le_two
  by_cases e : P.natDegree = 1
  · let z := -P.coeff 0
    have he : (fun t ↦ P.eval t) = fun t ↦ t-z := by
      funext t
      unfold z
      conv_lhs => rw [h.eq_X_add_C e]
      simp
    rw [he]
    by_cases hz : |z| ≤ a+1
    · exact .inl (.linear z hz)
    exact .inr (far_linear ha hz)
  obtain ⟨z, β, pb, eq⟩ := complete_square h i (by omega)
  rw [eq]
  by_cases b : |z| ≤ a+1 ∧ β ≤ 1
  · exact .inl (.quadratic z β b.1 pb b.2)
  exact .inr (far_quad ha pb b)

end Submersion.Interval.Fractions
