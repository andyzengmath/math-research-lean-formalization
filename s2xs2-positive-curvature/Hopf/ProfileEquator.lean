import Hopf.ProfileCritical
import Hopf.ProfileEstimates

/-!
# The equatorial minimum and the centered curvature
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube

variable {L : Lifts} {b r d t : ℝ} {h : NormalDirections L}
  {hb : Window L b} {s : Motion}

theorem family_eq (L : Lifts) (z : Axes) (t : ℝ) :
    family L z t = fun w ↦ 2 * sectionGerm t (center z.val z.property) (L z.val w) := rfl

attribute [local irreducible] sec fixedFactor sectionGerm normalProfile family

theorem time_valid (hm : Minimizer (data h hb) r d s) (z : Axes) (ht : |t| < d) :
    Admissible t 0 := by
  have hr : ‖(0 : Four)‖ < r := by simpa using hm.time.trans_le hm.size
  exact hb.metric t (hm.tube z ht hr).1

theorem profile_nonneg (z : Axes) : 0 ≤ normalProfile z.val :=
  (mul_nonneg (by norm_num) (tilt_nonneg z.val)).trans (profile_lower z.property)

theorem profile_zero {z : Anchor} (hz : tiltSq z = 0) : normalProfile z = 0 := by
  unfold tiltSq at hz
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hz
  simp only [normalProfile,ha,hb,zero_mul,add_zero]

theorem center_value (L : Lifts) (z : Axes) (t : ℝ) :
    family L z t 0 = t^4 / 9 * fixedFactor t z.val := by
  let x := center z.val z.property
  simp only [family_eq, map_zero, germ_zero]
  have he : 18 * sec t 0 x = t^4 * fixedFactor t z.val :=
    torus_factor (x := x) t z.property.2.1 z.property.2.2
      (center_aligned z.property).1 (center_aligned z.property).2
  change 2 * sec t 0 x = _
  linear_combination he / 9

theorem critical_vertical (L : Lifts) {z : Axes} (ht : Admissible t 0)
    (hz : tiltSq z.val = 0) : fderiv ℝ (family L z t) 0 = 0 := by
  let x := center z.val z.property
  have hg := ((germ_smooth ht x).differentiableAt (by simp)).hasFDerivAt
  rw [(full_critical (x := x) ht (anchor_height z.property hz)).2] at hg
  have hf : HasFDerivAt (sectionGerm t x) (0 : Columns →L[ℝ] ℝ) (L z.val 0) := by rwa [map_zero]
  have hd := (hf.comp (0 : Four) (L z.val).hasFDerivAt).const_mul 2
  simp only [ContinuousLinearMap.zero_comp, smul_zero] at hd
  rw [family_eq]
  exact hd.fderiv

theorem centered_minimum (hm : Minimizer (data h hb) r d s) (ht : |t| < d)
    {z : Axes} (hz : tiltSq z.val = 0) :
    s z t = 0 ∧ reduced (family L) s z t = 0 ∧ error L s z t = 0 := by
  have ha := time_valid hm z ht
  have he := hm.zero_of_critical ht (critical_vertical L ha hz)
  have hv : reduced (family L) s z t = 0 := by
    rw [reduced, he, center_value, (fixedFactor_equator ha z.property hz).1, mul_zero]
  exact ⟨he,hv,by rw [error,hv,profile_zero hz,mul_zero,sub_zero]⟩

/-- Comparison at zero displacement. This upper bound also controls the error
itself since the quartic term subtracted from the minimum is nonnegative. -/
theorem error_upper (hm : Minimizer (data h hb) r d s) (ht : |t| < d) (z : Axes) :
    error L s z t ≤ t^4 / 9 * fixedFactor t z.val := by
  have hr := hm.time.trans_le hm.size
  have hg := hm.growth z ht (w := 0) (by simpa using hr)
  rw [center_value] at hg
  exact (sub_le_self _ (mul_nonneg (by positivity) (profile_nonneg z))).trans
    ((le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _))).trans hg)

end Hopf.Ambient.Reduction
