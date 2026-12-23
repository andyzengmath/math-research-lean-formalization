import Hopf.SlopeHessian
import Hopf.AreaScreen

/-!
# The scaled background curvature in the four graph slopes

Scaling the slopes by `h²` factors out `h⁴` from the true curvature. The quotient extends
smoothly across `h = 0` and has zero first derivative in the cosine and slopes at zero slope.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger Slope

/-- The background factor for graph slopes scaled by `h²`. -/
def baseQuot (h C : ℝ) (w : Four) : ℝ :=
  18 * (quadratic C w.1 w.2.1 w.2.2.1 w.2.2.2 +
    h^4 * quartic C w.1 w.2.1 w.2.2.1 w.2.2.2) /
      gram C (h^2*w.1) (h^2*w.2.1) (h^2*w.2.2.1) (h^2*w.2.2.2)

theorem baseQuot_exact {z : Anchor} (hz : z ∈ anchors) (h : ℝ) (w : Four) :
    18 * sec 0 0 (graph z hz (h^2*w.1) (h^2*w.2.1) (h^2*w.2.2.1) (h^2*w.2.2.2)) =
      h^4 * baseQuot h (dot z.1.1 z.1.2) w := by
  rw [graph_formula hz, quadratic_scale]
  unfold baseQuot quartic
  ring

theorem baseQuot_zero (C : ℝ) (w : Four) :
    baseQuot 0 C w = 4 * quadratic C w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  simp [baseQuot, gram_zero]
  ring

private theorem baseQuot_regular {h C : ℝ} {w : Four} (lo : -1 ≤ C) (hi : C ≤ 1)
    (hG : gram C (h^2*w.1) (h^2*w.2.1) (h^2*w.2.2.1) (h^2*w.2.2.2) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × Four ↦ baseQuot p.1 p.2.1 p.2.2) (h, C, w) := by
  have hp : 0 < 3 + C := by linarith
  have hm : 0 < 3 - C := by linarith
  have hd : 0 < 9 - C^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - C) (by linarith : 0 ≤ 1 + C)]
  unfold baseQuot
  refine ContDiffAt.div (g := fun p : ℝ × ℝ × Four ↦
    gram p.2.1 (p.1^2 * p.2.2.1) (p.1^2 * p.2.2.2.1)
      (p.1^2 * p.2.2.2.2.1) (p.1^2 * p.2.2.2.2.2)) ?_ ?_ hG
  · unfold quadratic quartic Profile.slopeForm Profile.q11 Profile.q12 Profile.q22
    fun_prop (disch := dsimp; (try simp only [sub_neg_eq_add, ← sub_eq_add_neg]); positivity)
  · unfold gram
    fun_prop (disch := dsimp; positivity)

theorem baseQuot_smooth {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (w : Four) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × Four ↦ baseQuot p.1 p.2.1 p.2.2) (0, C, w) := by
  apply baseQuot_regular lo hi
  norm_num [gram_zero]

private theorem baseQuot_axis (h C : ℝ) : baseQuot h C 0 = 0 := by
  simp [baseQuot, quadratic, Profile.slopeForm, quartic]

private theorem baseQuot_even (h C : ℝ) (w : Four) : baseQuot h C (-w) = baseQuot h C w := by
  simp [baseQuot, quadratic, Profile.slopeForm, quartic, gram]

theorem baseQuot_vanish (h : ℝ) {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) :
    baseQuot h C 0 = 0 ∧
    HasFDerivAt (fun p : ℝ × Four ↦ baseQuot h p.1 p.2) (0 : (ℝ × Four) →L[ℝ] ℝ) (C,0) := by
  refine ⟨baseQuot_axis h C, ?_⟩
  let f := fun p : ℝ × Four ↦ baseQuot h p.1 p.2
  let D := fderiv ℝ f (C, 0)
  have hg := baseQuot_regular (h := h) (w := 0) lo hi (by norm_num [gram_zero])
  have hd : HasFDerivAt f D (C, 0) :=
    ((hg.comp (C, 0) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasFDerivAt
  have dl := hd.comp C (hasFDerivAt_prodMk_left (𝕜 := ℝ) (f₀ := (0 : Four)) C)
  have dr := hd.comp (0 : Four) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (f₀ := (0 : Four)) C)
  -- The value along the cosine axis is constant.
  have left : D.comp (ContinuousLinearMap.inl ℝ ℝ Four) = 0 := by
    apply dl.unique
    simpa only [Function.comp_def, f, baseQuot_axis] using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) C)
  let N := -(ContinuousLinearMap.id ℝ Four)
  -- Reflection fixes the slope function, so its linear derivative equals its negative.
  have dn := dr.comp (0 : Four) (show HasFDerivAt (fun w : Four ↦ -w) N 0 by
    exact (hasFDerivAt_id (𝕜 := ℝ) (0 : Four)).neg)
  have right := dr.unique (by
    simpa only [Function.comp_def, f, baseQuot_even] using dn)
  have hz : D = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨c, w⟩
    have hc := DFunLike.congr_fun left c
    have hw := DFunLike.congr_fun right w
    change D (c, 0) = 0 at hc
    change D (0, w) = D (0, -w) at hw
    rw [show ((0, -w) : ℝ × Four) = -(0, w) by simp, map_neg] at hw
    change D (c, w) = 0
    rw [show (c, w) = ((c, 0) : ℝ × Four) + (0, w) by simp, map_add, hc]
    linarith
  rwa [hz] at hd

end Hopf.Ambient.Deformation
