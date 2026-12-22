module

public import Submersion.Factorization.Obstruction.Gauges

/-!
# Exact Frobenius norm of the derivative in polar form
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Compatibility Lift

variable {p q : ℕ} {F : Fin p → Fin q → ℝ → ℝ} {δ x : ℝ} {h : ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ}

theorem pythagoras (a b : ℝ) (d : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    ∑ i, (a * n i x + b * deriv (n i) x)^2 = a^2 + b^2 * speed n x ^ 2 := by
  have expand (i) : (a * n i x + b * deriv (n i) x)^2 =
      a^2 * n i x ^ 2 + 2*a*b * (n i x * deriv (n i) x) + b^2 * deriv (n i) x ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, d.unit x hx,
    unit_deriv d.smooth d.unit hx, d.speed_sq hx, mul_zero, mul_one, add_zero]

theorem velocity_square (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) :
    mag (vel F) x ^ 2 = deriv h x ^ 2 + (h x * speed n x)^2 + (h x * speed m x)^2 := by
  have eq (i j) : vel F i j x =
      (deriv h x * n i x + h x * deriv (n i) x) * m j x +
      (h x * n i x) * deriv (m j) x := by
    apply HasDerivAt.deriv
    apply (((dh d.radial hx).fun_mul (dh (d.left.smooth i) hx)).fun_mul
      (dh (d.right.smooth j) hx)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
    exact d.split t ht i j
  rw [mag_sq, energy]
  simp_rw [eq, fun a b ↦ pythagoras a b d.right hx]
  rw [Finset.sum_add_distrib, pythagoras _ _ d.left hx, ← Finset.sum_mul]
  simp only [mul_pow, ← Finset.mul_sum, d.left.unit _ hx, mul_one]

theorem envelope_rapid : Rapid (fun x ↦
    |deriv height x| + height x * U x * V x + height x * U x * V x) := by
  have hd : Rapid (deriv height) := by simpa using height_jet 1
  apply rapid_iff.mpr
  intro N
  have b := rapid_iff.mp product_rapid N
  exact ((rapid_iff.mp hd N).abs_left.add b).add b

theorem velocity_estimate (d : Form F δ height n m) (hx : x ∈ Ioo 0 δ)
    (sp : speed n x = U x) (sq : speed m x = V x) :
    mag (vel F) x ≤ |deriv height x| + height x * U x * V x + height x * U x * V x := by
  have a := height_pos hx.1
  have l := (gauges x).1
  have r := (gauges x).2.1
  have ul : 0 ≤ U x := zero_le_one.trans l
  have vl : 0 ≤ V x := zero_le_one.trans r
  have b : height x * U x ≤ height x * U x * V x := le_mul_of_one_le_right (by positivity) r
  have c : height x * V x ≤ height x * U x * V x := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right a.le l) vl
  apply le_of_sq_le_sq _ (by positivity)
  rw [velocity_square d hx, sp, sq]
  have e := mul_nonneg (abs_nonneg (deriv height x)) (show 0 ≤ height x * U x * V x
    by positivity)
  nlinarith only [e, sq_abs (deriv height x), sq_nonneg (height x * U x * V x),
    pow_le_pow_left₀ (by positivity) b 2, pow_le_pow_left₀ (by positivity) c 2]

end Submersion.Factorization.Obstruction
