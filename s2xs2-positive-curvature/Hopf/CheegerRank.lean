import Hopf.CheegerGerm
import Hopf.LevelBound

/-!
# The four transverse directions at arbitrary positive time
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {t : ℝ}

attribute [local irreducible] centered F hessian areaTriple reference frameSpeed

private theorem majorant (ht : 0 < t) (x : Frame ℝ) :
    areaNormSq (areaTriple (reference ht.le x)) ≤
      (areaSq (centered t x.p 0) x.u x.v / (2 * min 1 (4*t^3))) * F t x := by
  have hm : 0 < min 1 (4*t^3) := by positivity
  have h := reference_lower ht x
  calc
    _ ≤ curvatureNum t x.p x.u x.v / min 1 (4*t^3) := (le_div_iff₀' hm).mpr h
    _ = _ := by
      have ha := area_pos ht.le x
      rw [F, sectional, value]
      field_simp

/-- A local bound on the area denominator suffices, even for unnormalized frames. -/
theorem transverse_estimate (ht : 0 < t) {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    let d := areaSq (centered t (x 0).p 0) (x 0).u (x 0).v
    2 * areaNormSq (areaSpeed (fun s ↦ reference ht.le (x s))) ≤
      ((d + 1) / (2 * min 1 (4*t^3))) * hessian t (x 0) (frameSpeed x) (frameSpeed x) := by
  let D := fun s ↦ areaSq (centered t (x s).p 0) (x s).u (x s).v
  have hD : ContinuousAt D 0 := by
    have h := (smooth_centered contDiffAt_const hx.1 contDiffAt_const ht.le
      (z := fun _ ↦ 0)).continuousAt
    have hu := hx.2.1.continuousAt
    have hv := hx.2.2.continuousAt
    exact ((h.clm_apply hu |>.clm_apply hu).mul (h.clm_apply hv |>.clm_apply hv)).sub
      ((h.clm_apply hu |>.clm_apply hv).pow 2)
  rw [← (along_curve ht hx hz).2]
  apply triple_estimate (smooth_F ht.le hx) ((curvature_zero_iff ht _).mpr hz)
    (reference_curve ht.le hx) ((reference_flat ht.le _).mpr hz)
  have hb : ∀ᶠ s in 𝓝 0, D s < D 0 + 1 := hD.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hb] with s hs
  exact (majorant ht (x s)).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs.le (by positivity)) (curvature_nonneg ht _))

theorem hessian_positive (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z)
    {w : Columns} (hw : w ∈ frameSpace z) (hn : w ∉ torusSpace z) : 0 < hessian t z w w := by
  obtain ⟨x, hx, rfl, rfl⟩ := mem_frameSpace.mp hw
  have ne := mt (reference_area_speed ht.le hx hz).mp (mt (mem_torusSpace hz _).mpr hn)
  have hp := (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne)).trans_le (area_norm_sq_le _)
  have bound := (mul_pos (by norm_num : (0 : ℝ) < 2) hp).trans_le (transverse_estimate ht hx hz)
  exact pos_of_mul_pos_right bound
    (div_nonneg (add_pos (area_pos ht.le (x 0)) zero_lt_one).le (by positivity))

theorem hessian_kernel (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z)
    (w : frameSpace z) : hessian t z w.val w.val = 0 ↔ w.val ∈ torusSpace z := by
  constructor
  · intro h
    by_contra hn
    exact (hessian_positive ht hz w.property hn).ne' h
  · exact fun h ↦ hessian_flat_velocity ht hz ((mem_torusSpace hz _).mp h)

theorem hessian_nonneg (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z) (w : frameSpace z) :
    0 ≤ hessian t z w.val w.val := by
  by_cases hw : w.val ∈ torusSpace z
  · exact ((hessian_kernel ht hz w).mpr hw).ge
  exact (hessian_positive ht hz w.property hw).le

theorem second_zero (ht : 0 < t) {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : OnTorus (x 0)) :
    deriv (deriv (fun s ↦ F t (x s))) 0 = 0 ↔ torusVelocity (x 0) (frameSpeed x) := by
  have hw : frameSpeed x ∈ frameSpace (x 0) := mem_frameSpace.mpr ⟨x, hx, rfl, rfl⟩
  rw [(along_curve ht hx hz).2, ← mem_torusSpace hz]
  exact hessian_kernel ht hz ⟨_, hw⟩

end Hopf.Ambient.Cheeger.Parametric
