import Hopf.ProfileShape

/-! # Affine dependence of the profile numerator on the quartic potential -/

noncomputable section

namespace Hopf.Ambient.Reduction.QuarticChoice

open Real (cos sin)
open ShapeCalculation (n l k₀)

abbrev Coefficients := Fin 5 → ℝ

/-- A real polynomial of degree at most four, with arbitrary constant coefficient. -/
def quartic (a : Coefficients) (C : ℝ) : ℝ :=
  a 0 + a 1*C + a 2*C^2 + a 3*C^3 + a 4*C^4

private def slope (a : Coefficients) (C : ℝ) : ℝ :=
  a 1 + 2*a 2*C + 3*a 3*C^2 + 4*a 4*C^3

private def second (a : Coefficients) (C : ℝ) : ℝ :=
  2*a 2 + 6*a 3*C + 12*a 4*C^2

private theorem quartic_derivative (a : Coefficients) (x : ℝ) :
    HasDerivAt (quartic a) (slope a x) x := by
  have h := hasDerivAt_id' x
  apply (((((h.const_mul (a 1)).const_add (a 0)).add ((h.pow 2).const_mul (a 2))).add
    ((h.pow 3).const_mul (a 3))).add ((h.pow 4).const_mul (a 4))).congr_deriv
  simp [slope]
  ring

private theorem slope_derivative (a : Coefficients) (x : ℝ) :
    HasDerivAt (slope a) (second a x) x := by
  have h := hasDerivAt_id' x
  apply ((((h.const_mul (2*a 2)).const_add (a 1)).add ((h.pow 2).const_mul (3*a 3))).add
    ((h.pow 3).const_mul (4*a 4))).congr_deriv
  simp [second]
  ring

private def coord (i : Fin 5) : Coefficients →ₗ[ℝ] ℝ := LinearMap.proj i

/-- Power coefficients of the change in the numerator, in increasing degree.
They are the coefficients of 768(6−C)(Cp′−(1−C²)p″). The constant coefficient of p drops out. -/
def coefficientChange : Coefficients →ₗ[ℝ] (ℕ → ℝ) :=
  (768 : ℝ) • LinearMap.pi fun i ↦ match i with
    | 0 => (-12 : ℝ) • coord 2
    | 1 => (6 : ℝ) • coord 1 + (2 : ℝ) • coord 2 - (36 : ℝ) • coord 3
    | 2 => -coord 1 + (24 : ℝ) • coord 2 + (6 : ℝ) • coord 3 - (72 : ℝ) • coord 4
    | 3 => (-4 : ℝ) • coord 2 + (54 : ℝ) • coord 3 + (12 : ℝ) • coord 4
    | 4 => (-9 : ℝ) • coord 3 + (96 : ℝ) • coord 4
    | 5 => (-16 : ℝ) • coord 4
    | _ + 6 => 0

/-- The sixth and seventh entries, and all higher entries, vanish. -/
theorem coefficientChange_high (a : Coefficients) (i : ℕ) :
    coefficientChange a (i + 6) = 0 := by
  simp [coefficientChange]

/-- Evaluation of the eight power coefficient changes in the angular variable. -/
theorem eval_coefficientChange (a : Coefficients) (θ : ℝ) :
    let C := cos (2*θ)
    ∑ i ∈ Finset.range 8, coefficientChange a i * C^i =
      96*(6-C)*(-2 * deriv (deriv (fun t ↦ quartic a (cos (2*t)))) θ) := by
  dsimp only
  rw [ShapeCalculation.second_cos_comp θ _ (quartic_derivative a) (slope_derivative a _)]
  simp [coefficientChange, coord, slope, second, Finset.sum_range_succ, smul_eq_mul]
  ring

/-- The fixed-plane formula with the angular potential left variable. -/
def fixedPlane (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  let C := cos (2*θ)
  (-2) * deriv (deriv (fun t ↦ f (cos (2*t)))) θ +
    2*(1+C/3)*(l C)^2 - 2*(1-C/3)*n C*k₀ C

theorem fixedPlane_perturbation (a : Coefficients) (θ : ℝ) :
    fixedPlane (fun x ↦ psi x + quartic a x) θ =
      Profile.t0 (cos (2*θ)) - 2 * deriv (deriv (fun t ↦ quartic a (cos (2*t)))) θ := by
  have hf : ContDiffAt ℝ 2 (fun t : ℝ ↦ psi (cos (2*t))) θ := by unfold psi; fun_prop
  have hg : ContDiffAt ℝ 2 (fun t : ℝ ↦ quartic a (cos (2*t))) θ := by unfold quartic; fun_prop
  have hadd := iteratedDeriv_fun_add hf hg
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hadd
  unfold fixedPlane
  dsimp only
  rw [hadd]
  linear_combination ShapeCalculation.fixed_plane_coefficient θ

/-- The cleared Schur coefficient is the actual article polynomial plus a linear change.
As in the article, the adjugate formula is used on the open interval. -/
theorem schur_perturbation (a : Coefficients) (θ : ℝ)
    (lo : -1 < cos (2*θ)) (hi : cos (2*θ) < 1) :
    let C := cos (2*θ)
    let S := sin (2*θ)
    96*(6-C)*(fixedPlane (fun x ↦ psi x + quartic a x) θ -
      Profile.adjEll C S / (4*Profile.detQ C)) =
      Profile.P C + ∑ i ∈ Finset.range 8, coefficientChange a i * C^i := by
  dsimp only
  rw [fixedPlane_perturbation, eval_coefficientChange a θ]
  have h := Profile.schurCoefficient _ _ (Real.cos_sq_add_sin_sq (2*θ)) lo hi
  have hz : (96 : ℝ)*(6-cos (2*θ)) ≠ 0 := by linarith
  linear_combination (eq_div_iff hz).mp h

end Hopf.Ambient.Reduction.QuarticChoice
