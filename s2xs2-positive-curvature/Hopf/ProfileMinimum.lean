import Hopf.TubeRaising
import Hopf.TubeChange

/-!
# The inverse-Hessian expression as an attained minimum
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → ℝ}

def velocityValue (f g : V → ℝ) (c : ℝ) (v : V) : ℝ :=
  Tube.hess f 0 v v / 2 + fderiv ℝ g 0 v + c

variable [FiniteDimensional ℝ V]

/-- Completion of the square for the vertical Hessian and covector. -/
theorem velocity_square (hf : ContDiffAt ℝ 2 f 0) (hp : Tube.PosHess f 0) (g : V → ℝ)
    (c : ℝ) (v : V) :
    velocityValue f g c v = Tube.coefficient f g c +
      Tube.hess f 0 (v - Tube.response f g) (v - Tube.response f g) / 2 := by
  let u := Tube.response f g
  let H := Tube.hess f 0
  have e : H u = -fderiv ℝ g 0 := by
    simp only [u, H, Tube.response, map_neg, hp.invertible.self_apply_inverse]
  have sym : H v u = H u v := (hf.isSymmSndFDerivAt (by norm_num)).eq v u
  rw [← Tube.coefficient_hessian hp]
  change H v v / 2 + fderiv ℝ g 0 v + c =
    c - 1/2 * H u u + H (v-u) (v-u) / 2
  rw [map_sub H, _root_.sub_apply, map_sub, map_sub, sym, e]
  simp only [_root_.neg_apply]
  ring

theorem velocity_minimum (hf : ContDiffAt ℝ 2 f 0) (hp : Tube.PosHess f 0)
    (g : V → ℝ) (c : ℝ) :
    velocityValue f g c (Tube.response f g) = Tube.coefficient f g c ∧
      ∀ v : V, Tube.coefficient f g c ≤ velocityValue f g c v := by
  constructor
  · rw [velocity_square hf hp]
    simp
  · intro v
    rw [velocity_square hf hp, le_add_iff_nonneg_right]
    apply div_nonneg _ (by norm_num)
    by_cases hv : v - Tube.response f g = 0
    · simp [hv]
    exact (hp _ hv).le

end Hopf.Ambient.Reduction
