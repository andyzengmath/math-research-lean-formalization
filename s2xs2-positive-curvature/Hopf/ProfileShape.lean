import Hopf.Profile
import Hopf.ShapeRows

/-!
# Shape, Codazzi and fixed-plane coefficients of Proposition 3.1

The normal argument has arbitrary signed latitude components `r,s`. The odd
block is the single label with weights (1,0). Angular primes in the article
denote derivatives in θ, where the angular separation is 2θ.
-/

noncomputable section

namespace Hopf.Ambient.Reduction.ShapeCalculation

open Deformation
open Real (cos sin)

def n (C : ℝ) : ℝ := 1 - 11*C - 10*C^2
def l (C : ℝ) : ℝ := C^2 - C - 1
def k₀ (C : ℝ) : ℝ := 1 + C

/-- With D = -U+V and E = U+V, the combinations are DD, DE, EE in that order. -/
theorem shape_rows (C r s : ℝ) :
    let X := rowX 1 0 C r s
    let Y := rowY 1 0 C r s
    let Z := rowZ 1 0 C r s
    X - 2*Y + Z = n C * (r-s) ∧ -X + Z = l C * (r+s) ∧
      X + 2*Y + Z = k₀ C * (r-s) := by
  dsimp only
  simp only [rowX, rowY, rowZ, shapeA, shapeB, shapeY, n, l, k₀]
  constructor
  · ring
  constructor <;> ring

private theorem cos_double_derivative (θ : ℝ) :
    HasDerivAt (fun t ↦ cos (2*t)) (-2 * sin (2*θ)) θ := by
  apply ((hasDerivAt_id' θ).const_mul 2).cos.congr_deriv
  ring

private theorem sin_double_derivative (θ : ℝ) :
    HasDerivAt (fun t ↦ sin (2*t)) (2 * cos (2*θ)) θ := by
  apply ((hasDerivAt_id' θ).const_mul 2).sin.congr_deriv
  ring

/-- Equation (3.10), including the angular derivatives and both Codazzi signs. -/
theorem codazzi_coefficients (θ : ℝ) :
    let C := cos (2*θ)
    let S := sin (2*θ)
    4 * (deriv (fun t ↦ k₀ (cos (2*t))) θ + S*(k₀ C + 3*l C/4)/(3-C)) =
      Profile.ell1 C S ∧
    -4 * (deriv (fun t ↦ l (cos (2*t))) θ - S*(l C + 3*n C/4)/(3+C)) =
      Profile.ell2 C S := by
  dsimp only
  have hc := cos_double_derivative θ
  have hk := (hc.const_add 1).deriv
  have hl := (((hc.pow 2).sub hc).sub_const 1).deriv
  simp only [Pi.sub_apply, Pi.pow_apply] at hl
  have hm : 3 - cos (2*θ) ≠ 0 := by linarith [Real.cos_le_one (2*θ)]
  have hp : 3 + cos (2*θ) ≠ 0 := by linarith [Real.neg_one_le_cos (2*θ)]
  constructor
  · unfold k₀ l Profile.ell1
    rw [hk]
    field_simp [hm]
    ring
  · unfold l n Profile.ell2
    rw [hl]
    field_simp [hp]
    ring

/-- Second derivative after composing with θ ↦ cos(2θ). -/
theorem second_cos_comp {f g : ℝ → ℝ} (θ d : ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : HasDerivAt g d (cos (2*θ))) :
    deriv (deriv (fun t ↦ f (cos (2*t)))) θ =
      4*((1 - cos (2*θ)^2)*d - cos (2*θ)*g (cos (2*θ))) := by
  have first : deriv (fun t ↦ f (cos (2*t))) =
      fun x ↦ g (cos (2*x)) * (-2 * sin (2*x)) := by
    funext x
    exact ((hf _).comp (h := fun t ↦ cos (2*t)) x (cos_double_derivative x)).deriv
  rw [first]
  have a := hg.comp (h := fun t ↦ cos (2*t)) θ (cos_double_derivative θ)
  have b := (sin_double_derivative θ).const_mul (-2)
  apply ((a.mul b).congr_deriv ?_).deriv
  simp only [Function.comp_apply]
  calc
    _ = 4*(sin (2*θ)^2*d - cos (2*θ)*g (cos (2*θ))) := by ring
    _ = _ := by rw [Real.sin_sq]

private def psiSlope (x : ℝ) : ℝ := (4*x^3 - 14*x - 11)/4

private theorem psi_derivative (x : ℝ) : HasDerivAt psi (psiSlope x) x := by
  have i := hasDerivAt_id' x
  apply ((((i.pow 4).sub ((i.pow 2).const_mul 7)).sub (i.const_mul 11)).div_const 4).congr_deriv
  simp [psiSlope]
  ring

private theorem psiSlope_derivative (x : ℝ) : HasDerivAt psiSlope ((12*x^2 - 14)/4) x := by
  have i := hasDerivAt_id' x
  apply (((((i.pow 3).const_mul 4).sub (i.const_mul 14)).sub_const 11).div_const 4).congr_deriv
  simp
  ring

/-- Evaluation for the actual quartic ψ used in the metric. -/
theorem psi_second (θ : ℝ) :
    let C := cos (2*θ)
    deriv (deriv (fun t ↦ psi (cos (2*t)))) θ = -16*C^4 + 40*C^2 + 11*C - 14 := by
  dsimp only
  rw [second_cos_comp θ _ psi_derivative (psiSlope_derivative _)]
  unfold psiSlope
  ring

/-- The intrinsic second derivative and the two Gauss terms give the printed T₀. -/
theorem fixed_plane_coefficient (θ : ℝ) :
    let C := cos (2*θ);
    -2 * deriv (deriv (fun t ↦ psi (cos (2*t)))) θ +
      2*(1+C/3)*(l C)^2 - 2*(1-C/3)*n C*k₀ C = Profile.t0 C := by
  dsimp only
  rw [psi_second θ]
  unfold l n k₀ Profile.t0
  ring

end Hopf.Ambient.Reduction.ShapeCalculation
