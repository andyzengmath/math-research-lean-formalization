module

public import Submersion.Interval.Monic.Reciprocal

/-!
# Division of a Taylor residual by a conjugate quadratic

The two extra vanishing orders absorb the whole reciprocal cost.
The same estimate covers the center and the rest of the interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

open Assembly

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : ℝ → V} {a b x z B : ℝ} {m : ℕ}

private theorem residual_bound (s : Bound (box (2*a)) (m+2) f B) (hz : z ∈ box (2*a))
    (zero : ∀ j < m+2, iteratedDeriv j f z = 0) (hx : x ∈ box (2*a))
    {d : ℝ} (le : ‖x-z‖ ≤ d) (j : ℕ) (hj : j ≤ m) :
    ‖iteratedDeriv j f x‖ * d^j ≤ B * d^(m+2) := by
  have pd := (norm_nonneg _).trans le
  have est := (taylor_bound s hz zero hx j (by omega)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) le _) s.jets.1)
  refine (mul_le_mul_of_nonneg_right est (pow_nonneg pd j)).trans_eq ?_
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem divide_residual (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (hb : b ∈ Ioo (0:ℝ) a) (s : Bound (box (2*a)) (m+2) f B)
    (zero : ∀ j < m+2, iteratedDeriv j f z = 0) :
    Bound (box (2*a)) m (fun t ↦ reciprocal z b t • f t) (2^m * recipCost m * B) := by
  have p := s.jets.1
  have q := recip_nonneg m
  have sr := reciprocal_smooth z hb.1
  refine ⟨fun _ h ↦ sr.contDiffAt.smul (s.smooth _ h), by positivity, ?_⟩
  intro x hx j hj
  let d := max ‖x-z‖ b
  have pd : 0 < d := hb.1.trans_le (le_max_right _ _)
  have le : ‖x-z‖ ≤ d := le_max_left _ _
  have small : d ≤ 1 := by
    refine max_le ((norm_sub_le x z).trans ?_) (by linarith [hb.2, ha.2])
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_lt.mpr hx, abs_lt.mpr hz, ha.2]
  have lower : d^2 ≤ quad z b x := by
    unfold d quad
    rw [max_pow_of_nonneg (norm_nonneg _) hb.1.le, Real.norm_eq_abs, sq_abs]
    exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  have est := weighted_smul (n := j) pd (sr.contDiffAt.of_le (by simp))
    ((s.smooth _ hx).of_le (by simp))
    (fun k l ↦ reciprocal_bound hb.1 pd le lower m k (l.trans hj))
    (fun k l ↦ residual_bound s center zero hx le k (l.trans hj))
  apply le_of_mul_le_mul_right _ (pow_pos pd j)
  refine est.trans ?_
  calc
    _ = 2^j * recipCost m * B * d^m := by rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) q) p)
      (pow_le_pow_of_le_one pd.le small hj) (by positivity) (by positivity)

end Submersion.Interval.Local
