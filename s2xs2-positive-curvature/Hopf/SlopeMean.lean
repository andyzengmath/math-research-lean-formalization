import Hopf.GraphResponse

/-!
# The mixed contribution along a slope segment

Apply the real mean value theorem on the parameter interval [0,1].
The same formula applies if either the slope or the scale vanishes.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Set

attribute [local irreducible] graphResponse slopeCovector fixedFactor sec

private theorem graphResponse_fixed {z : Anchor} (hz : z ∈ anchors)
    {t : ℝ} (ht : Admissible t 0) :
    t^2 * graphResponse t z 0 = t^4 * fixedFactor t z := by
  have a := graphResponse_smul hz t 0 0
  simp only [zero_smul, angleGraph_zero] at a
  have h := section_time ht (angularFrame z hz)
  rw [fixed_factor t hz, fixed_factor 0 hz, ← a, zero_pow (by decide : 4 ≠ 0), zero_mul,
    zero_add] at h
  exact h.symm

theorem slope_mean {z : Anchor} (hz : z ∈ anchors) {t : ℝ} (ht : Admissible t 0)
    (u : ℝ) (w : Four) :
    ∃ r ∈ Icc (0 : ℝ) 1,
      18 * sec t 0 (graphPlane z hz (u • w)) =
        18 * sec 0 0 (graphPlane z hz (u • w)) + t^4 * fixedFactor t z +
          t^2 * u * slopeCovector t z ((r*u) • w) w := by
  let f : ℝ → ℝ := fun s ↦ graphResponse t z ((s*u) • w)
  let d : ℝ → ℝ := fun s ↦ slopeCovector t z ((s*u) • w) w * u
  have h (s : ℝ) : HasDerivAt f (d s) s := by
    have a : HasDerivAt (fun r ↦ r*u) u s := by
      simpa using (hasDerivAt_id' s).mul_const u
    exact (slope_line hz ht w (s*u)).comp s a
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun s _ ↦ (h s).continuousAt.continuousWithinAt) (fun s _ ↦ h s)
  simp only [d, f, one_mul, zero_mul, zero_smul, sub_zero, div_one] at e
  refine ⟨r, Ioo_subset_Icc_self hr, ?_⟩
  rw [graph_time hz ht, ← graphResponse_fixed hz ht]
  linear_combination -t^2 * e

end Hopf.Ambient.Deformation
