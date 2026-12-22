module

public import Submersion.Fiber.Index
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Fourier modes for the unit period

The real derivative multiplies the complex mode by its frequency
times 2πi. This controls every derivative after a linear change
of the real argument.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Real

def wave (n : ℤ) (t : ℝ) : ℂ := AddCircle.fourier n (t : AddCircle (1 : ℝ))
def speed (n : ℤ) : ℂ := 2 * π * Complex.I * n

theorem wave_eq (n : ℤ) (t : ℝ) : wave n t = Complex.exp (speed n * t) := by
  rw [wave, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
  rfl

theorem norm_wave (n : ℤ) (t : ℝ) : ‖wave n t‖ = 1 := by
  rw [wave, AddCircle.fourier_apply]
  exact Circle.norm_coe _

theorem periodic (n : ℤ) (t : ℝ) : wave n (t+1) = wave n t := by
  rw [wave, AddCircle.coe_add_period]
  rfl

theorem smooth_wave (n : ℤ) : ContDiff ℝ ∞ (wave n) := by
  rw [show wave n = fun x : ℝ ↦ Complex.exp (speed n * x) from funext (wave_eq n)]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem wave_deriv (n : ℤ) (t : ℝ) : HasDerivAt (wave n) (speed n * wave n t) t := by
  simpa only [Complex.ofReal_one, div_one, wave, speed] using!
    AddCircle.hasDerivAt_fourier 1 n t

theorem wave_jet (n : ℤ) (t : ℝ) (k : ℕ) :
    iteratedDeriv k (wave n) t = speed n ^ k * wave n t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (wave n) = _ from funext ih]
    rw [pow_succ, mul_assoc]
    exact ((wave_deriv n t).const_mul _).deriv

theorem norm_speed (n : ℤ) : ‖speed n‖ = 2 * π * |(n:ℝ)| := by
  simp [speed, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos,
    ← Complex.ofReal_intCast]

theorem speed_le (n : ℤ) : ‖speed n‖ ≤ 2 * π * freq n := by
  rw [norm_speed, freq_abs]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem freq_le {n : ℤ} (h : n ≠ 0) : freq n ≤ ‖speed n‖ := by
  have p : 1 ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  rw [norm_speed, freq_abs]
  nlinarith [Real.two_le_pi]

theorem norm_wave_jet (n : ℤ) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (wave n) t‖ = ‖speed n‖^k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, wave_jet, norm_mul, norm_wave, mul_one, norm_pow]

end Submersion.Fiber
