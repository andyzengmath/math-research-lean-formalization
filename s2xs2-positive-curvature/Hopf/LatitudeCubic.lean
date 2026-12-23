import Hopf.LatitudeRotations
import Hopf.LatitudeTranslation

/-!
# The cubic term of the translated curvature constant
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Latitude
open Surface

private theorem curl_second (t : ℝ) (x : Param) :
    let f := rotationField .first
    Normal.curlQ (Q t) x =
      d eV (d eV (fun y ↦ (Normal.coeff (M t) y).B (f y) (f y))) x -
        t^3 * d eV (d eV (fun y : Param ↦ Real.cos y.2 ^ 2)) x := by
  have hf := smooth_rotationField .first x
  have hb := ((regular_M t x).smooth_B.clm_apply hf).clm_apply hf
  have hc : ContDiffAt ℝ ∞ (fun y : Param ↦ Real.cos y.2 ^ 2) x := by fun_prop
  have hz (i : Param) : d i (fun _ : Param ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    funext y
    simp [d]
  rw [Normal.curlQ, angularCurl, funext fun y ↦ (second_restriction t y).1,
    funext fun y ↦ (second_restriction t y).2.1, funext fun y ↦ (second_restriction t y).2.2,
    dd_sub hb (contDiffAt_const.mul hc), dd_scale hc]
  simp only [hz, add_zero, mul_zero, sub_zero]

private theorem xi_scale {f : Param → Param} {A : Param → Normal.Columns} {x : Param}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ A x) (s : ℝ) :
    Normal.Xi f (fun y ↦ s • A y) x = s * Normal.Xi f A x := by
  simp only [Normal.Xi, flux2, Prod.smul_snd, Prod.smul_fst, smul_apply, smul_eq_mul]
  rw [d_scale ((ha.snd.snd.clm_apply hf).differentiableAt (by simp)),
    d_scale ((ha.snd.fst.clm_apply hf).differentiableAt (by simp)), mul_sub]

private theorem gauss_scale (g : Normal.Data) (A : Normal.Columns) (s : ℝ) :
    Normal.G g (s • A) = s^2 * Normal.G g A := by
  simp only [Normal.G, Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_eq_mul]
  ring

/-- At each longitude pair, the translated constant has a uniform cubic coefficient. -/
theorem constant_expansion {t : ℝ} (ht : Admissible t 0) (x : Param) :
    I t x = Normal.κ * t^3 + t^4 *
      (Normal.κ * (D₄ x).2.2 (rotationField .first x) + Normal.G (Normal.coeff (M t) x) (W x)) := by
  rw [I, Normal.translationConstant, rotation_expansion ht, curl_second,
    xi_scale (smooth_rotationField .first x) (smooth_W x), gauss_scale]
  simp only [Prod.snd_add, Prod.smul_snd, add_apply, smul_apply, smul_eq_mul, D₃_vv,
    ← Xi_W .first x, show (rotationField .first x).2 = -Real.cos x.2 from rfl]
  linear_combination Normal.κ * t^3 * Surface.angle_cubic x

end Hopf.Ambient.Latitude
