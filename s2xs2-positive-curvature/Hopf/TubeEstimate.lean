import Hopf.DirectionalMargin
import Hopf.TubeTransfer
import Hopf.Dilation

/-!
# A uniform comparison near the whole family of flat frames

The tilt in the estimate is that of the flat center. The comparison
frame can lie over a different point of the sphere product.
-/

noncomputable section
open Set Metric
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sec movingExcess fixedFactor angularData displace tiltSq

private theorem excess_at_frame {z : Anchor} (hz : z ∈ anchors) {a : Four}
    (ha : a ∈ angularWindow) {h k : ℝ} (ht : Admissible (h*k) 0) (b : Columns)
    (hs : goodSegment (angularData z a) (h^2 • b)) {x : Frame ℝ}
    (hw : columns x - angularData z a = h^2 • b) :
    ∃ r ∈ timeSquare, 18 * sec (h*k) 0 x - 18 * sec 0 0 x / 2048 =
      h^4 * (movingExcess (angularData z a) h k b r + k^4 * fixedFactor (h*k) z) := by
  obtain ⟨y, e, u, v⟩ := angularData_frame hz ha
  have p : z.1 = y.p := by rw [angularData] at e; exact congrArg Prod.fst e
  have hp : aligned z.2 y.p := p ▸ (show aligned z.2 z.1 from hz.2.2)
  rw [e] at hw hs
  have hd : displace (columns y) (h^2 • b) = columns x := by
    rw [← hw]
    apply displace_sub
    have patch := (segment_end hs).1
    rw [← hw, Prod.fst_sub, add_sub_cancel] at patch
    exact patch
  have eq := transverse_exact hz.2.1 hp u v ht b hs hd
  rw [← p, Prod.mk.eta, ← e] at eq
  exact eq

private theorem restore_scale {F B H H₀ G G₀ R ρ W h k ε : ℝ}
    (he : 0 < ε) (hw : 0 ≤ W)
    (hR : h^4 * R ≤ 2 * (W + (h*k)^4 * ρ))
    (jet : k^4 * ρ / 4 ≤ H₀ + k^4 * G₀)
    (exactValue : F - B / 2048 = h^4 * (H + k^4 * G))
    (em : |H-H₀| ≤ ε/4 * R) (ef : |G-G₀| ≤ ε/2 * ρ) :
    B / 2048 + (h*k)^4 * ρ / 4 ≤ F + ε * (W + (h*k)^4 * ρ) := by
  have a := mul_le_mul_of_nonneg_left jet (show 0 ≤ h^4 by positivity)
  have b := mul_le_mul_of_nonneg_left (abs_le.mp em).1 (show 0 ≤ h^4 by positivity)
  have c := mul_le_mul_of_nonneg_left (abs_le.mp ef).1 (show 0 ≤ (h*k)^4 by positivity)
  linarith only [a, b, c, exactValue, mul_le_mul_of_nonneg_left hR he.le, mul_nonneg he.le hw]

/-- Uniform relative error in the comparison at a nearby flat center, with
no condition on the cosine of either the center or the test frame. -/
theorem tube_estimate {ε : ℝ} (he : 0 < ε) :
    ∃ δ d : ℝ, 0 < δ ∧ 0 < d ∧ ∀ t, |t| < δ → ∀ z ∈ anchors,
      ∀ a ∈ angularWindow, ∀ x : Frame ℝ, ‖columns x - angularData z a‖ < d →
        18 * sec 0 0 x / 2048 + t^4 * tiltSq z / 4 ≤
          18 * sec t 0 x + ε * (‖columns x - angularData z a‖^2 + t^4 * tiltSq z) := by
  obtain ⟨s, hs, move⟩ := tubeExcess_uniform (show 0 < ε/4 by positivity)
  obtain ⟨p, hp, fixed⟩ := fixed_uniform (show 0 < ε/2 by positivity)
  obtain ⟨d, hd, good⟩ := segment_uniform
  refine ⟨min s p, min d (s^2), lt_min hs hp, lt_min hd (sq_pos_of_pos hs), ?_⟩
  intro t ht z hz a ha x hw
  obtain ⟨hts, htp⟩ := lt_min_iff.mp ht
  obtain ⟨hwd, hws⟩ := lt_min_iff.mp hw
  obtain ⟨h, k, b, hh, hk, hb, rfl, ew, hR⟩ :=
    dilate_displacement hs hts hws (tilt_nonneg z) (tilt_le_one hz)
  have seg := good z hz a ha _ hwd
  rw [ew] at seg
  obtain ⟨ht0, fix⟩ := fixed _ htp
  obtain ⟨r, hr, e⟩ := excess_at_frame hz ha ht0 b seg ew
  have hx : (z,b,a,k,r) ∈ tubeRegion := ⟨hz, mem_closedBall_zero_iff.mpr hb, ha,
    mem_closedBall_zero_iff.mpr (by rwa [Real.norm_eq_abs]), hr⟩
  have m := move h hh _ hx
  have f := fix z hz
  rw [← fixedFactor_zero hz] at f
  exact restore_scale he (sq_nonneg _) hR (directional_margin hz ha k b r) e m f

end Hopf.Ambient.Deformation
