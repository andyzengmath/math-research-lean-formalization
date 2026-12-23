import Hopf.ScaledResponse
import Hopf.ScaleRadius

/-!
# A uniform remainder for the first deformation in slope coordinates

Normalize the metric time by h and the slope vector by h². The mean value
parameter stays in a compact interval. Both the value and the differential
of the extended expression vanish when the tilt and the slope vanish.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Set Metric

attribute [local irreducible] sec scaledResponse slopeWeight fixedFactor fixedCoefficient
  graphQ graphL

theorem scaledResponse_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ h, |h| < d → ∀ x ∈ slopeRegion,
      |scaledResponse h x - scaledResponse 0 x| ≤ ε * slopeWeight x := by
  obtain ⟨d, hd, box⟩ := admissible_box
  apply quadratic_transfer slopeRegion compact_slopeRegion slopeWeight continuous_slopeWeight
    slope_near scaledResponse smooth_scaledResponse hd _ he
  intro h hh x hx hw
  have hk : |x.2.2.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact mem_closedBall_zero_iff.mp hx.2.2.1
  have lt : |h*x.2.2.1| < d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans_lt hh
  exact scaledResponse_vanish hx hw (box _ _ lt (by rwa [abs_zero]))

def graphPolynomial (t : ℝ) (z : Anchor) (w : Four) : ℝ :=
  4 * graphQ z w + 4 * t^2 * graphL z w + t^4 * fixedCoefficient z

private theorem graph_error {z : Anchor} (hz : z ∈ anchors) {h k : ℝ}
    (ht : Admissible (h*k) 0) (b : Four) :
    ∃ r ∈ Icc (0 : ℝ) 1,
      18 * sec (h*k) 0 (graphPlane z hz (h^2 • b)) - graphPolynomial (h*k) z (h^2 • b) =
        h^4 * (scaledResponse h (z,b,k,r) - scaledResponse 0 (z,b,k,r)) +
        (h*k)^4 * (fixedFactor (h*k) z - fixedCoefficient z) := by
  obtain ⟨r, hr, e⟩ := scaledResponse_exact hz ht b
  refine ⟨r, hr, ?_⟩
  rw [e, scaledResponse_zero hz, graphPolynomial, graphQ_smul, graphL_smul]
  ring

private theorem combine_errors {ε R u h t a b : ℝ} (he : 0 < ε)
    (ha : |a| ≤ ε/4 * R) (hb : |b| ≤ ε/2 * u)
    {W : ℝ} (hw : 0 ≤ W) (hR : h^4 * R ≤ 2 * (W + t^4*u)) :
    |h^4*a + t^4*b| ≤ ε * (W + t^4*u) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ h^4 by positivity),
    abs_of_nonneg (show 0 ≤ t^4 by positivity)]
  have k := mul_le_mul_of_nonneg_left hR he.le
  linarith only [k, mul_le_mul_of_nonneg_left ha (show 0 ≤ h^4 by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ t^4 by positivity), mul_nonneg he.le hw]

/-- Absolute error relative to the squared slope and the time-weighted squared tilt.
The same radius works at both endpoint cosines. -/
theorem graph_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ (z : Anchor) (hz : z ∈ anchors) (w : Four), ‖w‖ < δ^2 →
        |18 * sec t 0 (graphPlane z hz w) - graphPolynomial t z w| ≤
          ε * (‖w‖^2 + t^4 * tiltSq z) := by
  obtain ⟨d, hd, move⟩ := scaledResponse_uniform (show 0 < ε/4 by positivity)
  obtain ⟨p, hp, fixed⟩ := fixed_uniform (show 0 < ε/2 by positivity)
  have pos := lt_min hd hp
  refine ⟨min d p, pos, fun t ht ↦ ?_⟩
  obtain ⟨htd, htp⟩ := lt_min_iff.mp ht
  obtain ⟨ht0, fix⟩ := fixed t htp
  refine ⟨ht0, fun z hz w hw ↦ ?_⟩
  have hw' : ‖w‖ < d^2 := hw.trans_le (pow_le_pow_left₀ pos.le (min_le_left _ _) 2)
  obtain ⟨h, k, b, hh, hk, hb, et, ew, hR⟩ :=
    dilate_pair hd htd hw' (tilt_nonneg z) (tilt_le_one hz)
  obtain ⟨r, hr, e⟩ := graph_error (h := h) (k := k) hz (by rwa [← et]) b
  rw [← et, ← ew] at e
  have hx : (z,b,k,r) ∈ slopeRegion :=
    ⟨hz, mem_closedBall_zero_iff.mpr hb,
      mem_closedBall_zero_iff.mpr (by rwa [Real.norm_eq_abs]), hr⟩
  rw [e]
  have m := move h hh _ hx
  rw [slopeWeight] at m
  exact combine_errors he m (fix z hz) (sq_nonneg _) hR

end Hopf.Ambient.Deformation
