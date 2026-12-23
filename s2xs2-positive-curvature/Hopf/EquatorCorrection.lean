import Hopf.EquatorVelocity
import Hopf.HeightSpace

/-!
# Correction to an equatorial frame

Subtract the vertical coordinates from a displacement before returning it to the frame space.
Near an equatorial frame this gives a specified center for a local squared distance estimate.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger Filter
open scoped Topology ContDiff

/-- Retract the displacement with its six vertical coordinates removed. -/
def equatorCorrection (z : Frame ℝ) (q : Columns) : Columns :=
  displace (columns z) (q - columns z - liftHeights (heights q))

attribute [local irreducible] displace heightSq heights liftHeights

private theorem correction_argument_limit {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    Tendsto (fun q ↦ q - columns z - liftHeights (heights q)) (𝓝 (columns z)) (𝓝 0) := by
  have hc : Continuous (fun q : Columns ↦ q - columns z - liftHeights (heights q)) :=
    (continuous_id.sub continuous_const).sub
      (liftHeights.continuous_of_finiteDimensional.comp heights.continuous_of_finiteDimensional)
  simpa only [sub_self, (heights_zero _).mpr hz, map_zero, sub_zero] using
    (hc.continuousAt (x := columns z)).tendsto

private theorem displace_smooth_zero (z : Frame ℝ) :
    ContDiffAt ℝ ∞ (displace (columns z)) 0 :=
  smooth_displace contDiffAt_const contDiffAt_id (center_usable z).1

/-- The correction tends to the base frame as the ambient columns tend to it. -/
theorem equatorCorrection_limit {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    Tendsto (equatorCorrection z) (𝓝 (columns z)) (𝓝 (columns z)) := by
  simpa only [equatorCorrection, Function.comp_def, displace_zero] using!
    (displace_smooth_zero z).continuousAt.tendsto.comp (correction_argument_limit hz)

private theorem norm_heights_sq (q : Columns) : ‖heights q‖ ^ 2 ≤ heightSq q := by
  rw [heightSq_eq, prod_norm_sq, max_le_iff, dot6]
  exact ⟨(norm_sq_le_dot _).trans (le_add_of_nonneg_right (dot_self_nonneg _)),
    (norm_sq_le_dot _).trans (le_add_of_nonneg_left (dot_self_nonneg _))⟩

/-- Near an equatorial frame the squared sum of heights bounds the squared correction distance. -/
theorem equator_correction {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 (columns z), q ∈ normalFrames →
      ∃ e : Frame ℝ, columns e = equatorCorrection z q ∧ heightSq (columns e) = 0 ∧
        ‖q - columns e‖ ^ 2 ≤ C * heightSq q := by
  let a := fun q : Columns ↦ q - columns z
  let b := fun q : Columns ↦ a q - liftHeights (heights q)
  have ha : Tendsto a (𝓝 (columns z)) (𝓝 0) := by
    have hc : Continuous a := continuous_id.sub continuous_const
    simpa only [a, sub_self] using (hc.continuousAt (x := columns z)).tendsto
  have hb : Tendsto b (𝓝 (columns z)) (𝓝 0) := correction_argument_limit hz
  have usableAt (f : Columns → Columns) (hf : Tendsto f (𝓝 (columns z)) (𝓝 0)) :
      ∀ᶠ q in 𝓝 (columns z), usable (columns z) (f q) :=
    (tendsto_const_nhds.prodMk_nhds hf).eventually (usable_near z)
  have smooth : ContDiffAt ℝ 1 (displace (columns z)) 0 := (displace_smooth_zero z).of_le (by simp)
  obtain ⟨K, U, hU, lip⟩ := smooth.exists_lipschitzOnWith
  let L : E →L[ℝ] Columns := liftHeights.toContinuousLinearMap
  let D := (K : ℝ) * ‖L‖
  refine ⟨D ^ 2 + 1, add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one, ?_⟩
  filter_upwards [usableAt a ha, usableAt b hb, ha hU, hb hU] with q hua hub hqa hqb
  intro hq
  let x : Frame ℝ := ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2.1, normal_frame q hq⟩
  have patch : chartPatch z.p x.p := by
    simpa only [a, Prod.fst_sub, add_sub_cancel] using! hua.1
  have hx : displace (columns z) (a q) = q := displace_sub z x patch
  obtain ⟨e, he⟩ := displace_frame (q := columns z) z.hp hub
  refine ⟨e, he.symm, ?_, ?_⟩
  · rw [← he]
    apply fixed_displacement hz
    apply (heights_zero _).mp
    simp only [b, a, map_sub, heights_lift, (heights_zero _).mpr hz, sub_zero, sub_self]
  · have hdist := lip.dist_le_mul (a q) hqa (b q) hqb
    rw [hx, he, dist_eq_norm, dist_eq_norm] at hdist
    have hdiff : a q - b q = liftHeights (heights q) := sub_sub_cancel _ _
    rw [hdiff] at hdist
    have hsize : ‖q - columns e‖ ≤ D * ‖heights q‖ := by
      calc
        ‖q - columns e‖ ≤ (K : ℝ) * ‖L (heights q)‖ := hdist
        _ ≤ (K : ℝ) * (‖L‖ * ‖heights q‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) K.coe_nonneg
        _ = D * ‖heights q‖ := (mul_assoc _ _ _).symm
    calc
      ‖q - columns e‖ ^ 2 ≤ (D * ‖heights q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsize 2
      _ = D ^ 2 * ‖heights q‖ ^ 2 := mul_pow _ _ _
      _ ≤ D ^ 2 * heightSq q := mul_le_mul_of_nonneg_left (norm_heights_sq q) (sq_nonneg _)
      _ ≤ (D ^ 2 + 1) * heightSq q :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (heightSq_nonneg _)

end Hopf.Ambient.Deformation
