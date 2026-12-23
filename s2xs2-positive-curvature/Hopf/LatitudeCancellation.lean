import Hopf.LatitudeRotations
import Hopf.LatitudeTranslation

/-!
# Cancellation on the two rotation jets in Proposition 5.4
-/

noncomputable section

namespace Hopf.Ambient.Latitude
open Surface
open Normal (Motion coeff jet)

variable {t : ℝ}

/-- The translated linear coefficient on an arbitrary motion. -/
theorem bStar_expansion (ht : Admissible t 0) (x : Param) (v : Motion) :
    bStar t x v = t ^ 2 * (Normal.L (coeff (M t) x) W x v - Normal.comm D₁ x v) -
      t ^ 3 * Normal.comm D₃ x v - t ^ 4 * Normal.comm D₄ x v := by
  have h₁ := ((smooth_D₁ x).differentiableAt (by simp)).hasFDerivAt
  have h₃ := ((smooth_D₃ x).differentiableAt (by simp)).hasFDerivAt
  have h₄ := ((smooth_D₄ x).differentiableAt (by simp)).hasFDerivAt
  have hd (a : Param) :
      d a (fun y ↦ t ^ 2 • D₁ y + t ^ 3 • D₃ y + t ^ 4 • D₄ y) x =
        t ^ 2 • d a D₁ x + t ^ 3 • d a D₃ x + t ^ 4 • d a D₄ x :=
    DFunLike.congr_fun
      (((h₁.const_smul (t ^ 2)).add (h₃.const_smul (t ^ 3))).add (h₄.const_smul (t ^ 4))).fderiv a
  rw [bStar, Normal.L_smul _ (smooth_W x), funext (rotation_expansion ht)]
  simp only [Normal.comm, hd, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- At time zero the quadratic bracket vanishes on both rotation jets. -/
theorem bStar_bracket_zero (i : AngleRotation) (x : Param) :
    let v := jet (rotationField i) x
    Normal.L (coeff (M 0) x) W x v - Normal.comm D₁ x v = 0 := by
  dsimp only
  rw [tilt i x (smooth_W x), Normal.comm_jet (smooth_rotationField i x) (smooth_D₁ x),
    contraction_W]
  ring

/-- On either rotation jet the cubic commutator vanishes identically. -/
theorem bStar_paired (ht : Admissible t 0) (i : AngleRotation) (x : Param) :
    let v := jet (rotationField i) x
    bStar t x v = t ^ 2 * Normal.crossG (coeff (M t) x)
      (Normal.J (coeff (M t)) (rotationField i) x) (W x) - t ^ 4 * Normal.comm D₄ x v := by
  dsimp only
  have ha := adapted ht x
  have hf := smooth_rotationField i x
  rw [bStar_expansion ht, Normal.L_jet _ ha.B_invertible ha.B_symmetric hf (smooth_W x),
    Normal.comm_jet hf (smooth_D₁ x), Normal.comm_jet hf (smooth_D₃ x), contraction_W, Xi_D₃]
  ring

end Hopf.Ambient.Latitude
