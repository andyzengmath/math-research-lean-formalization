import Hopf.TorusPhase

/-!
# Mixed derivatives of the angular potential

The anchored phase splits into two single-parameter waves. At the center their
values and first derivatives give both orders of the mixed derivative.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

private theorem speed_zero : speed 0 = 1 := by norm_num [speed]

private theorem speed_derivative : HasDerivAt speed 0 0 := by
  have q := ((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 4
  have d := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add q).inv (by norm_num)
  apply d.congr_deriv
  norm_num

private def wave (C S a : ℝ) : ℝ := speed a * ((1 - a^2/4)*C + a*S)

private theorem wave_zero (C S : ℝ) : wave C S 0 = C := by simp [wave, speed_zero]

private theorem wave_derivative (C S : ℝ) : HasDerivAt (wave C S) S 0 := by
  have i := hasDerivAt_id' (0 : ℝ)
  have q := (i.pow 2).div_const 4
  have d := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub q).mul_const C
  apply (speed_derivative.mul (d.add (i.mul_const S))).congr_deriv
  simp [speed_zero]

private theorem phase_wave (C S a b : ℝ) :
    phase C S a b = wave (wave C S a) (wave (-S) C a) b := by
  unfold phase wave
  ring

private def psiSlope (x : ℝ) : ℝ := (4*x^3 - 14*x - 11)/4

private theorem psi_derivative (x : ℝ) : HasDerivAt psi (psiSlope x) x := by
  have i := hasDerivAt_id' x
  apply ((((i.pow 4).sub ((i.pow 2).const_mul 7)).sub (i.const_mul 11)).div_const 4).congr_deriv
  simp [psiSlope]
  ring

private theorem psiSlope_derivative (x : ℝ) :
    HasDerivAt psiSlope ((12*x^2 - 14)/4) x := by
  have i := hasDerivAt_id' x
  apply (((((i.pow 3).const_mul 4).sub (i.const_mul 14)).sub_const 11).div_const 4).congr_deriv
  simp
  ring

private def slope (μ ν x : ℝ) : ℝ := μ^2*psiSlope x - ν^2*psiSlope (-x)

private theorem slope_derivative (μ ν x : ℝ) :
    HasDerivAt (slope μ ν) ((μ^2 + ν^2)*((12*x^2 - 14)/4)) x := by
  have n := (psiSlope_derivative (-x)).comp x (hasDerivAt_id' x).neg
  apply (((psiSlope_derivative x).const_mul (μ^2)).sub (n.const_mul (ν^2))).congr_deriv
  ring

private def potential (t μ ν x : ℝ) : ℝ :=
  -3/8 + 2*t^4*(μ^2*psi x + ν^2*psi (-x))

private theorem potential_derivative (t μ ν x : ℝ) :
    HasDerivAt (potential t μ ν) (2*t^4 * slope μ ν x) x := by
  have f := (psi_derivative x).const_mul (μ^2)
  have n := (psi_derivative (-x)).comp x (hasDerivAt_id' x).neg
  have d := ((f.add (n.const_mul (ν^2))).const_mul (2*t^4)).const_add (-3/8)
  apply d.congr_deriv
  unfold slope
  ring

private theorem inner_derivative (t μ ν C S a : ℝ) :
    deriv (fun b ↦ mix t μ ν C S a b) 0 =
      2*t^4 * slope μ ν (wave C S a) * wave (-S) C a * speed a := by
  let w := wave (wave C S a) (wave (-S) C a)
  have d : HasDerivAt w (wave (-S) C a) 0 := wave_derivative _ _
  have v := (potential_derivative t μ ν (w 0)).comp 0 d
  have m := (v.mul_const (speed a)).mul speed_derivative
  have val : w 0 = wave C S a := wave_zero _ _
  change deriv (fun b ↦ potential t μ ν (phase C S a b) * speed a * speed b) 0 = _
  simp_rw [phase_wave]
  apply (m.congr_deriv ?_).deriv
  simp [val, speed_zero]

private theorem mixed_first (t μ ν C S : ℝ) (h : C^2 + S^2 = 1) :
    deriv (fun a ↦ deriv (fun b ↦ mix t μ ν C S a b) 0) 0 =
      t^4 * (μ^2 * intrinsic C + ν^2 * intrinsic (-C)) := by
  simp_rw [inner_derivative]
  have f := (slope_derivative μ ν (wave C S 0)).comp 0 (wave_derivative C S)
  have d := (((f.const_mul (2*t^4)).mul (wave_derivative (-S) C)).mul speed_derivative)
  apply (d.congr_deriv ?_).deriv
  simp only [wave_zero, speed_zero, Function.comp_apply, mul_one, mul_zero, add_zero]
  have hs : S^2 = 1 - C^2 := by linarith
  calc
    _ = 2*t^4 * (slope μ ν C * C - (μ^2 + ν^2)*((12*C^2 - 14)/4)*S^2) := by ring
    _ = _ := by rw [hs]; unfold intrinsic slope psiSlope; ring

/-- Both orders of the mixed angular derivative at the chart center. -/
theorem mixed_derivative (t μ ν C S : ℝ) (h : C^2 + S^2 = 1) :
    deriv (fun a ↦ deriv (fun b ↦ mix t μ ν C S a b) 0) 0 =
      t^4 * (μ^2 * intrinsic C + ν^2 * intrinsic (-C)) ∧
    deriv (fun b ↦ deriv (fun a ↦ mix t μ ν C S a b) 0) 0 =
      t^4 * (μ^2 * intrinsic C + ν^2 * intrinsic (-C)) := by
  refine ⟨mixed_first t μ ν C S h, ?_⟩
  have swap (a b : ℝ) : mix t μ ν C S a b = mix t μ ν C (-S) b a := by
    have e : phase C S a b = phase C (-S) b a := by unfold phase; ring
    rw [mix, mix, e]
    ring
  simp_rw [swap]
  exact mixed_first t μ ν C (-S) (by simpa using h)

end Hopf.Ambient.Deformation
