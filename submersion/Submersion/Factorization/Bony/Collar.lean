module

public import Submersion.Factorization.Bony.Packing
public import Submersion.Factorization.Bony.Phase

/-!
# Normalized input to the change of direction

All angles are constants on the individual charts. The derivative
bound keeps the whole collar in a compact part of the rotated
right half-plane.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Windows Metric

variable {n M : ℕ} {A c R W ε z x : ℝ} {F : ℝ → ℂ} {f : ℝ → ℝ}

def raw (M : ℕ) (R : ℝ) (F : ℝ → ℂ) := (R^M)⁻¹ • F

def params (M : ℕ) (R ε z : ℝ) (F : ℝ → ℂ) (t : ℝ) : Parameters :=
  (near z (ε*R) t, raw M R F t, (raw M R F z).arg)

def rotate (M : ℕ) (R ε z : ℝ) (F : ℝ → ℂ) :=
  R^M • (turn ∘ params M R ε z F)

theorem near_range (z R x : ℝ) : near z R x ∈ Icc (0:ℝ) 1 := by
  unfold near weight inside
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_, Real.sin_le_one _⟩
  · exact mul_nonneg (by positivity) bump.nonneg
  · exact (mul_le_of_le_one_right (by positivity) (bump.le_one (x := (x-z)/R))).trans
      (by linarith [Real.pi_pos])

theorem raw_norm (p : 0 < R) (M : ℕ) (F : ℝ → ℂ) (x : ℝ) :
    ‖raw M R F x‖ = (R^M)⁻¹ * ‖F x‖ := by
  rw [raw, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem raw_scaled (p : 0 < R) (le : n ≤ M) (v : LiftAt f n M A R F x) :
    Scaled n R⁻¹ A (raw M R F) x := by
  intro i hi
  rw [raw, iteratedDeriv_const_smul (v.smooth.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (R^M)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (v.jets _ hi) (by positivity : 0 ≤ (R^M)⁻¹)).trans_eq ?_
  rw [pow_sub₀ R p.ne' (hi.trans le), inv_pow]
  field_simp

theorem params_smooth (v : LiftAt f n M A R F x) (z ε : ℝ) :
    ContDiffAt ℝ ∞ (params M R ε z F) x :=
  (weight_smooth smooth_inside _ _).contDiffAt.prodMk
    ((v.smooth.const_smul (R^M)⁻¹).prodMk contDiffAt_const)

theorem params_scaled (a : 0 ≤ A) (p : 0 < R) (e : ε ∈ Ioc (0:ℝ) (1/2))
    (le : n ≤ M) (w : Profiles n W) (v : LiftAt f n M A R F x)
    (hx : dist x z < ε*R) :
    Scaled n (ε*R)⁻¹ (max W (max A Real.pi)) (params M R ε z F) x := by
  have pe := e.1
  have pr : 0 < ε*R := by positivity
  have u : Scaled n (ε*R)⁻¹ W (near z (ε*R)) x := by
    intro i hi
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact w.fresh _ _ pr x hx i hi
  have r : Scaled n (ε*R)⁻¹ A (raw M R F) x := by
    intro i hi
    refine (raw_scaled p le v i hi).trans ?_
    have l : ε*R ≤ R := mul_le_of_le_one_left p.le (by linarith [e.2])
    gcongr
  have t : Scaled n (ε*R)⁻¹ Real.pi (fun _ ↦ (raw M R F z).arg) x := by
    intro i _
    rw [iteratedDeriv_const]
    split
    · next h => simpa [h, Real.norm_eq_abs] using Complex.abs_arg_le_pi (raw M R F z)
    · rw [norm_zero]
      positivity
  have d : 0 ≤ (ε*R)⁻¹ := by positivity
  have sv : ContDiffAt ℝ ∞ (raw M R F) x := v.smooth.const_smul (R^M)⁻¹
  have st : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (raw M R F z).arg) x := contDiffAt_const
  have pair := Scaled.prod sv st (r.weaken d (le_max_left A Real.pi))
    (t.weaken d (le_max_right A Real.pi))
  exact Scaled.prod (weight_smooth smooth_inside z (ε*R)).contDiffAt (sv.prodMk st)
    (u.weaken d (le_max_left W (max A Real.pi))) (pair.weaken d (le_max_right _ _))

theorem params_region (a : 0 ≤ A) (p : 0 < R) (pe : 0 < ε) (small : A*ε ≤ c/2)
    (pn : 1 ≤ n) (le : n ≤ M) (big : c*R^M ≤ √(f z))
    (valid : ∀ y, dist y z < ε*R → LiftAt f n M A R F y) (hx : dist x z < ε*R) :
    params M R ε z F x ∈ region A (c/2) := by
  have pr : 0 < ε*R := by positivity
  have mid : dist z z < ε*R := by simpa
  let u := raw M R F
  have v := valid x hx
  have bound : ‖u x‖ ≤ A := by simpa [u] using raw_scaled p le v 0 (Nat.zero_le _)
  refine ⟨⟨near_range _ _ _, mem_closedBall.mpr (by rwa [dist_zero_right]),
    abs_le.mp (Complex.abs_arg_le_pi _)⟩, ?_⟩
  have b : c ≤ ‖u z‖ := by
    rw [← (valid z mid).square, Real.sqrt_sq (norm_nonneg _)] at big
    unfold u
    rw [raw_norm p, le_inv_mul_iff₀ (by positivity), mul_comm]
    exact big
  have smooth (y) (hy : y ∈ ball z (ε*R)) : ContDiffAt ℝ ∞ u y :=
    (valid y hy).smooth.const_smul (R^M)⁻¹
  have speed (y) (hy : y ∈ ball z (ε*R)) : ‖deriv u y‖ ≤ A*R⁻¹ := by
    simpa [u] using raw_scaled p le (valid y hy) 1 pn
  have est := (convex_ball z (ε*R)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (smooth y hy).differentiableAt (by simp)) speed
    (mem_ball_self pr) (mem_ball.mpr hx)
  have close : ‖u z-u x‖ ≤ c/2 := by
    rw [norm_sub_rev]
    rw [dist_eq_norm] at hx
    refine est.trans ((mul_le_mul_of_nonneg_left hx.le (by positivity)).trans ?_)
    rw [mul_assoc, mul_left_comm R⁻¹, inv_mul_cancel₀ p.ne', mul_one]
    exact small
  let θ := (u z).arg
  have l := Complex.re_le_norm ((u z-u x)*unit (-θ))
  rw [norm_mul, unit_norm, mul_one, sub_mul, Complex.sub_re,
    show u z * unit (-θ) = (‖u z‖ : ℂ) from axis _, Complex.ofReal_re] at l
  change c/2 ≤ (u x * unit (-θ)).re
  linarith only [b, close, l]

end Submersion.Factorization.Bony
