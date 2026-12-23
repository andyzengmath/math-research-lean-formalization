import Hopf.SurfaceRateFormula

/-!
# Rotation contribution to the mixed derivatives
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

variable {w : Param → Param} {x : Param}

attribute [local irreducible] g gForm baseForm lieForm initial perturb

private theorem turn_tensor (t : ℝ) {p : E} (hp : unitSphereProduct p)
    (u v i j : E) (a b r s : ℝ)
    (hi : i = r • ((-s) • L u + (-a) • L p))
    (hj : j = r • ((-s) • L v + (-b) • L p)) :
    fderiv ℝ (baseForm t) p (r • ((-s) • L p)) u v +
      baseForm t p i v + baseForm t p u j =
    r * (-s * lieForm t p u v - a * baseForm t p (L p) v - b * baseForm t p (L p) u) := by
  rw [lie_slots t hp, hi, hj]
  simp only [map_smul, smul_apply, smul_eq_mul, map_add, add_apply]
  rw [base_symm t p u (L p)]
  ring

/-- The angular derivative of the phase contributes one term for each column. -/
theorem base_shear (t : ℝ) (hw : ContDiff ℝ ∞ w) (i j q y : Param) :
    d eV (fun s ↦ onFamily (baseForm t) (moving x w) i j s y) q =
      radiusSq x w q * (-offset x y * onFamily (lieForm t) (moving x w) i j q y -
        i.1 * oneForm t (moving x w) j q y - j.1 * oneForm t (moving x w) i q y) := by
  have hp := moving_smooth x hw
  have unit := moving_unit x w q y
  have hs := (family_smooth hp q y).differentiableAt (by simp)
  have hc (k : Param) := (column_smooth hp k q y).differentiableAt (by simp)
  have ha := (smooth_base_at t unit).differentiableAt (by simp)
  apply (d_pair (ha.comp q hs) (hc i) (hc j) eV).trans
  rw [d_chain (P := fun s ↦ moving x w s y) ha hs, d_turn x hw, Function.comp_apply]
  have ht (k : Param) := (d_turn_column x hw q k y).trans
    (congrArg (radiusSq x w q • ·)
      (d_rotationSpeed ((moving_slice_smooth x hw q).differentiable (by simp) y) x k))
  exact turn_tensor t unit _ _ _ _ i.1 j.1 _ _ (ht i) (ht j)

private theorem turn_deriv {r f g h : Param → ℝ}
    (hr : ContDiffAt ℝ ∞ r 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0)
    (hr₀ : r 0 = 1) (a : Param) (ha : d a r 0 = 0) (s b c : ℝ) :
    d a (fun q ↦ r q * (-s * f q - b * g q - c * h q)) 0 =
      -s * d a f 0 - b * d a g 0 - c * d a h 0 := by
  have h₁ := (hf.differentiableAt (by simp)).const_mul (-s)
  have h₂ := (hg.differentiableAt (by simp)).const_mul b
  have h₃ := (hh.differentiableAt (by simp)).const_mul c
  rw [d_mul (hr.differentiableAt (by simp)) ((h₁.fun_sub h₂).fun_sub h₃),
    d_sub (h₁.fun_sub h₂) h₃, d_sub h₁ h₂, d_scale (hf.differentiableAt (by simp)),
    d_scale (hg.differentiableAt (by simp)), d_scale (hh.differentiableAt (by simp)),
    hr₀, ha, one_mul, mul_zero, add_zero]

theorem base_rate (t : ℝ) (hw : ContDiff ℝ ∞ w) (a i j y : Param) :
    let N := field (moving x w) a
    d a (d eV (fun s ↦ onFamily (baseForm t) (moving x w) i j s y)) 0 =
      -offset x y * pullRate (lieForm t) N i j y -
        i.1 * crossRate t N j y - j.1 * crossRate t N i y := by
  have hp := moving_smooth x hw
  have hz := moving_zero x w
  have h := onFamily_smooth (smooth_lie_at t (belt y)) hp hz i j
  have hr : radiusSq x w 0 = 1 := by simp [radiusSq]
  have eq := funext (fun q ↦ base_shear (x := x) t hw i j q y)
  dsimp only
  rw [eq, turn_deriv (smooth_radius x w 0) h (oneForm_smooth t hp hz j y)
    (oneForm_smooth t hp hz i y) hr a (d_radius x w a),
    d_onFamily (smooth_lie_at t (belt y)) hp hz, d_oneForm t hp hz, d_oneForm t hp hz]

end Hopf.Ambient.Surface
