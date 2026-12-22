module

public import GlobalResolutions.AffineFunctions
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exponential boundary on the affine plane

The matrix obeys B² = cB. This makes the derivative of exp(tB) a scalar
multiple of B. Integrating gives the same smooth expression on the axis,
where the matrix can be nonzero and nilpotent.
-/

open scoped Matrix Matrix.Norms.Operator ContDiff
open GlobalResolutions.Smooth
open NormedSpace

noncomputable section

namespace GlobalResolutions.Affine

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Infinitesimal stabilizer attached to the syzygy (−y, x). -/
def Z (m : Plane) : Mat₂ := !![-m.2, m.1; 0, 0]

/-- Scalar factor in the upper-right entry of the exponential. -/
def phi (u : ℝ) : ℝ := mean Real.exp 0 (-u)

theorem phi_integral (u : ℝ) :
    phi u = ∫ s in (0 : ℝ)..1, Real.exp (-s * u) := by
  simp only [phi, mean, smul_eq_mul, zero_add, mul_neg, neg_mul]

@[simp] theorem phi_zero : phi 0 = 1 := by simp [phi]

theorem smooth_phi : ContDiff ℝ ∞ phi :=
  smooth_mean Real.contDiff_exp contDiff_const contDiff_id.neg

theorem exp_neg_eq (u : ℝ) : Real.exp (-u) = 1 - u * phi u := by
  have hd (t : ℝ) : fderiv ℝ Real.exp t 1 = Real.exp t :=
    (Real.hasDerivAt_exp t).deriv
  have he := sub_eq_mul_mean Real.contDiff_exp (0 : ℝ) 1 (-u)
  simp only [hd, smul_eq_mul, mul_one, zero_add, Real.exp_zero, neg_mul] at he
  rw [sub_eq_iff_eq_add.mp he, phi, sub_eq_add_neg, add_comm]

private theorem exp_quadratic (B : Mat₂) (c : ℝ) (sq : B * B = c • B) :
    exp B = 1 + mean Real.exp 0 c • B := by
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ => exp (s • B)) (Real.exp (t * c) • B) t := by
    have h : SemiconjBy B (t • B) (algebraMap ℝ Mat₂ (t * c)) := by
      change B * (t • B) = _
      rw [mul_smul_comm, sq, smul_smul, Algebra.smul_def]
    have he : B * exp (t • B) = Real.exp (t * c) • B := by
      rw [Algebra.smul_def (Real.exp _), Real.exp_eq_exp_ℝ,
        map_exp (algebraMap ℝ Mat₂) (algebraMapCLM ℝ Mat₂).continuous]
      exact h.exp_right
    rw [← he]
    exact hasDerivAt_exp_smul_const' B t
  have hc : Continuous (fun t => Real.exp (t * c) • B) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul_const, one_smul, zero_smul, exp_zero] at eq
  rw [add_comm]
  simpa only [mean, smul_eq_mul, zero_add] using (eq_sub_iff_add_eq.mp eq).symm

/-- The matrix exponential in the manuscript, without a division by y. -/
theorem exp_Z (m : Plane) (h : ℝ) :
    exp (h • Z m) = !![Real.exp (-(h * m.2)), m.1 * h * phi (h * m.2); 0, 1] := by
  have hs : (h • Z m) * (h • Z m) = -(h * m.2) • (h • Z m) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  rw [exp_quadratic _ _ hs, exp_neg_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, smul_eq_mul, phi] <;> ring

end GlobalResolutions.Affine
