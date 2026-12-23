import Hopf.Profile
import Hopf.Analysis
import Hopf.LatitudeCalculus

/-!
# The orbit-frame scalar calculation for Proposition 3.1

The prime is the derivative in θ. The inputs from the Koszul calculation are the
scalar combinations on the left of the normal connection and slope entry identities.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace Hopf.Ambient.Reduction

def orbitC (θ : ℝ) : ℝ := cos (2 * θ)
def orbitS (θ : ℝ) : ℝ := sin (2 * θ)
def orbitA1 (θ : ℝ) : ℝ := 3 * (1 - orbitC θ) / (3 - orbitC θ)
def orbitA2 (θ : ℝ) : ℝ := 3 * (1 + orbitC θ) / (3 + orbitC θ)
def orbitLen1 (θ : ℝ) : ℝ := √(orbitA1 θ)
def orbitLen2 (θ : ℝ) : ℝ := √(orbitA2 θ)
def orbitChi (θ : ℝ) : ℝ := (orbitA1 θ + orbitA2 θ - 3/2) / 2

/-- Every open-orbit pair with S positive occurs at an angle in the chosen frame. -/
theorem orbit_angle {C S : ℝ} (lo : -1 < C) (hi : C < 1) (hs : 0 < S)
    (circle : C^2 + S^2 = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π/2 ∧ orbitC θ = C ∧ orbitS θ = S := by
  refine ⟨arccos C / 2, by linarith only [arccos_pos.mpr hi],
    by linarith only [arccos_lt_pi.mpr lo], ?_, ?_⟩
  · rw [orbitC, show 2 * (arccos C / 2) = arccos C by ring, cos_arccos lo.le hi.le]
  · rw [orbitS, show 2 * (arccos C / 2) = arccos C by ring, sin_arccos,
      show 1 - C^2 = S^2 by linarith only [circle], sqrt_sq hs.le]

private theorem orbit_den (θ : ℝ) : 0 < 3 - orbitC θ ∧ 0 < 3 + orbitC θ := by
  unfold orbitC
  constructor <;> linarith [cos_le_one (2 * θ), neg_one_le_cos (2 * θ)]

private theorem orbit_square (θ : ℝ) : orbitS θ ^ 2 = (1 - orbitC θ) * (1 + orbitC θ) := by
  unfold orbitC orbitS
  linarith [sin_sq_add_cos_sq (2 * θ)]

private theorem chi_factor (θ : ℝ) :
    orbitChi θ = 9 * (1 - orbitC θ) * (1 + orbitC θ) /
      (4 * (3 - orbitC θ) * (3 + orbitC θ)) := by
  obtain ⟨hm,hp⟩ := orbit_den θ
  unfold orbitChi orbitA1 orbitA2
  field_simp
  ring

theorem orbit_chi_formula (θ : ℝ) :
    orbitChi θ = 9 * orbitS θ ^ 2 / (4 * (9 - orbitC θ ^ 2)) := by
  rw [chi_factor, orbit_square]
  rw [show 9 - orbitC θ ^ 2 = (3 - orbitC θ) * (3 + orbitC θ) by ring]
  ring

private theorem orbit_dC (θ : ℝ) : HasDerivAt orbitC (-2 * orbitS θ) θ := by
  exact ((hasDerivAt_const_mul (x := θ) (2 : ℝ)).cos).congr_deriv (by unfold orbitS; ring)

private theorem orbit_dS (θ : ℝ) : HasDerivAt orbitS (2 * orbitC θ) θ := by
  exact ((hasDerivAt_const_mul (x := θ) (2 : ℝ)).sin).congr_deriv (by unfold orbitC; ring)

private def orbitV1 (θ : ℝ) : ℝ := 12 * orbitS θ / (3 - orbitC θ) ^ 2
private def orbitV2 (θ : ℝ) : ℝ := -12 * orbitS θ / (3 + orbitC θ) ^ 2

private theorem orbit_dA1 (θ : ℝ) : HasDerivAt orbitA1 (orbitV1 θ) θ := by
  have hd := orbit_dC θ
  have h := ((hd.const_sub 1).const_mul 3).fun_div (hd.const_sub 3) (orbit_den θ).1.ne'
  apply h.congr_deriv
  unfold orbitV1
  ring

private theorem orbit_dA2 (θ : ℝ) : HasDerivAt orbitA2 (orbitV2 θ) θ := by
  have hd := orbit_dC θ
  have h := ((hd.const_add 1).const_mul 3).fun_div (hd.const_add 3) (orbit_den θ).2.ne'
  apply h.congr_deriv
  unfold orbitV2
  ring

private theorem orbit_ddA2 (θ : ℝ) :
    HasDerivAt orbitV2 (-24 * orbitC θ / (3 + orbitC θ)^2 -
      48 * orbitS θ ^ 2 / (3 + orbitC θ)^3) θ := by
  have hp := (orbit_den θ).2
  have h := ((orbit_dS θ).const_mul (-12)).fun_div (((orbit_dC θ).const_add 3).pow 2)
    (pow_ne_zero 2 hp.ne')
  apply h.congr_deriv
  dsimp
  field_simp
  ring

private theorem log_sqrt {F : ℝ → ℝ} {t p : ℝ} (h : HasDerivAt F p t) (hp : 0 < F t) :
    deriv (fun u ↦ √(F u)) t / √(F t) = p / (2 * F t) := by
  rw [(h.sqrt hp.ne').deriv, div_div, mul_assoc, ← sq, sq_sqrt hp.le]

/-- Differentiate the square-root derivative on a neighborhood of positive values. -/
private theorem sqrt_second {F V : ℝ → ℝ} {t q : ℝ}
    (h : ∀ u, HasDerivAt F (V u) u) (hv : HasDerivAt V q t) (hp : 0 < F t) :
    √(F t) * deriv (deriv (fun u ↦ √(F u))) t = q/2 - V t ^ 2 / (4 * F t) := by
  have hs := (h t).sqrt hp.ne'
  have hr := (sqrt_pos.2 hp).ne'
  have he : deriv (fun u ↦ √(F u)) =ᶠ[𝓝 t] fun u ↦ V u / (2 * √(F u)) := by
    filter_upwards [(h t).continuousAt.eventually (lt_mem_nhds hp)] with u hu
    exact ((h u).sqrt (ne_of_gt hu)).deriv
  rw [he.deriv_eq, (hv.fun_div (hs.const_mul 2) (mul_ne_zero two_ne_zero hr)).deriv]
  change √(F t) * ((q * (2 * √(F t)) - V t * (2 * (V t / (2 * √(F t))))) /
    (2 * √(F t)) ^ 2) = _
  calc
    _ = q/2 - V t ^ 2 / (4 * √(F t)^2) := by field_simp; ring
    _ = _ := by rw [sq_sqrt hp.le]

private theorem orbit_logs {θ : ℝ} (lo : -1 < orbitC θ) (hi : orbitC θ < 1) :
    deriv orbitLen1 θ / orbitLen1 θ =
      2 * orbitS θ / ((1 - orbitC θ) * (3 - orbitC θ)) ∧
    deriv orbitLen2 θ / orbitLen2 θ =
      -2 * orbitS θ / ((1 + orbitC θ) * (3 + orbitC θ)) := by
  obtain ⟨hm,hp⟩ := orbit_den θ
  have ha : 0 < 1 - orbitC θ := by linarith
  have hb : 0 < 1 + orbitC θ := by linarith
  constructor
  · unfold orbitLen1
    rw [log_sqrt (orbit_dA1 θ) (div_pos (mul_pos (by norm_num) ha) hm)]
    unfold orbitV1 orbitA1
    field_simp
    ring
  · unfold orbitLen2
    rw [log_sqrt (orbit_dA2 θ) (div_pos (mul_pos (by norm_num) hb) hp)]
    unfold orbitV2 orbitA2
    field_simp
    ring


private theorem orbit_half_squares (θ : ℝ) :
    sin θ ^ 2 = (1 - orbitC θ)/2 ∧ cos θ ^ 2 = (1 + orbitC θ)/2 := by
  unfold orbitC
  constructor
  · rw [cos_two_mul_eq_one_sub]
    ring
  · rw [cos_two_mul]
    ring

private theorem orbit_half_ratios {θ : ℝ} (hs : 0 < orbitS θ) :
    cos θ / sin θ = orbitS θ / (1 - orbitC θ) ∧
    sin θ / cos θ = orbitS θ / (1 + orbitC θ) := by
  have hsin : sin θ ≠ 0 := by intro h; simp [orbitS, sin_two_mul, h] at hs
  have hcos : cos θ ≠ 0 := by intro h; simp [orbitS, sin_two_mul, h] at hs
  obtain ⟨ha,hb⟩ := orbit_half_squares θ
  rw [show 1 - orbitC θ = 2 * sin θ ^ 2 by linarith only [ha],
    show 1 + orbitC θ = 2 * cos θ ^ 2 by linarith only [hb], orbitS, sin_two_mul]
  constructor <;> field_simp

/-- Coefficients of ∇_D d, ∇_D e, ∇_E d, ∇_E e in the respective d, e, e, d directions.
The diagonal coefficients subtract the logarithmic derivatives of the frame scale factors. -/
theorem orbit_normal_entries {θ : ℝ} (lo : -1 < orbitC θ) (hi : orbitC θ < 1)
    (hs : 0 < orbitS θ) :
    deriv orbitLen1 θ / orbitLen1 θ - cos θ / sin θ = -orbitS θ / (3 - orbitC θ) ∧
    deriv orbitLen2 θ / orbitLen2 θ + sin θ / cos θ = orbitS θ / (3 + orbitC θ) ∧
    orbitChi θ / orbitA2 θ * (cos θ / sin θ) = 3 * orbitS θ / (4 * (3 - orbitC θ)) ∧
    -(orbitChi θ / orbitA1 θ) * (sin θ / cos θ) = -3 * orbitS θ / (4 * (3 + orbitC θ)) := by
  obtain ⟨h1,h2⟩ := orbit_logs lo hi
  obtain ⟨r1,r2⟩ := orbit_half_ratios hs
  obtain ⟨hm,hp⟩ := orbit_den θ
  have ha : 0 < 1 - orbitC θ := by linarith
  have hb : 0 < 1 + orbitC θ := by linarith
  rw [h1, h2, r1, r2, chi_factor]
  unfold orbitA1 orbitA2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Orbit curvature of the X₁, X₃ section, rescaled from X₁ to d. -/
theorem orbit_q11 {θ : ℝ} (lo : -1 < orbitC θ) (hi : orbitC θ < 1) :
    (3/2 - orbitA2 θ + orbitChi θ ^ 2 / orbitA2 θ) / sin θ ^ 2 = Profile.q11 (orbitC θ) := by
  obtain ⟨hm,hp⟩ := orbit_den θ
  have ha : 0 < 1 - orbitC θ := by linarith
  have hb : 0 < 1 + orbitC θ := by linarith
  rw [chi_factor, (orbit_half_squares θ).1]
  unfold orbitA2 Profile.q11
  field_simp
  ring

private theorem orbit_chi_prime (θ : ℝ) :
    deriv orbitChi θ = (orbitV1 θ + orbitV2 θ) / 2 := by
  exact ((((orbit_dA1 θ).add (orbit_dA2 θ)).sub_const (3/2)).div_const 2).deriv

/-- The sum of the two mixed curvature entries in the printed slope matrix. -/
theorem orbit_q12 {θ : ℝ} (lo : -1 < orbitC θ) (hi : orbitC θ < 1) (hs : 0 < orbitS θ) :
    (deriv orbitA1 θ / 2 - 2 * deriv orbitChi θ + orbitChi θ *
      (2 * (deriv orbitLen1 θ / orbitLen1 θ) + deriv orbitLen2 θ / orbitLen2 θ)) /
      (sin θ * cos θ) = Profile.q12 (orbitC θ) := by
  obtain ⟨h1,h2⟩ := orbit_logs lo hi
  obtain ⟨hm,hp⟩ := orbit_den θ
  have ha : 0 < 1 - orbitC θ := by linarith
  have hb : 0 < 1 + orbitC θ := by linarith
  have hsc : sin θ * cos θ = orbitS θ / 2 := by rw [orbitS, sin_two_mul]; ring
  rw [h1, h2, hsc, (orbit_dA1 θ).deriv, orbit_chi_prime, chi_factor]
  unfold orbitV1 orbitV2 Profile.q12
  field_simp
  ring

/-- Keep the two printed curvature summands separate before collecting the mixed coefficient. -/
theorem orbit_q12_summands {θ : ℝ} (lo : -1 < orbitC θ) (hi : orbitC θ < 1)
    (hs : 0 < orbitS θ) :
    let L₁ := deriv orbitLen1 θ / orbitLen1 θ
    let L₂ := deriv orbitLen2 θ / orbitLen2 θ
    ((-deriv orbitChi θ + orbitChi θ * (L₁ + L₂)) +
      (deriv orbitA1 θ / 2 - deriv orbitChi θ + orbitChi θ * L₁)) /
      (sin θ * cos θ) = Profile.q12 (orbitC θ) := by
  dsimp only
  rw [← orbit_q12 lo hi hs]
  ring

/-- Radial curvature uses the second θ derivative of the actual square root a₂. -/
theorem orbit_q22 {θ : ℝ} (lo : -1 < orbitC θ) :
    -(orbitLen2 θ * deriv (deriv orbitLen2) θ) / cos θ ^ 2 = Profile.q22 (orbitC θ) := by
  have hp := (orbit_den θ).2
  have hb : 0 < 1 + orbitC θ := by linarith
  have ha : 0 < orbitA2 θ := div_pos (mul_pos (by norm_num) hb) hp
  unfold orbitLen2
  rw [sqrt_second orbit_dA2 (orbit_ddA2 θ) ha, (orbit_half_squares θ).2]
  unfold orbitV2 orbitA2 Profile.q22
  rw [div_pow, mul_pow, orbit_square]
  field_simp
  ring

end Hopf.Ambient.Reduction
