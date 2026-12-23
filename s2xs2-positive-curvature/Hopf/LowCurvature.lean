import Hopf.Localization
import Hopf.ToScaled

/-!
# Localizing further to small initial curvature

Only nearby frames with b < a t⁴ need to be tested. The threshold a can
depend on the limiting frame. On the other frames continuity of the two
coefficient functions suffices. Conversely the local expansion data of
the original argument imply the two polynomial inequalities here.
-/

open Filter
open scoped Topology

namespace Hopf.Ambient

attribute [local irreducible] sec firstCoeff secondCoeff

/-- The local estimate is required only near nonpositive background frames,
at positive times and off both diagonals, with arbitrarily small local cutoff. -/
def LowControl : Prop :=
  ∀ z ∈ normalFrames, baseValue 0 z ≤ 0 → ∃ M a : ℝ, 0 < M ∧ 0 < a ∧
    ∀ᶠ p : ℝ × FrameData in 𝓝 (0, z),
      0 < p.1 → p.2 ∈ normalFrames → offDiagonal p.2.1 →
        baseValue p.1 p.2 < a*p.1^4 → scaledAt M p.1 p.2

theorem scaled_exterior {a C t b l i : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hC : 0 < C) (ht : 0 < t) (hb : a*t^4 ≤ b)
    (hl : l^2 ≤ C) (hi : (i - 16*t^3)^2 ≤ C) : Scaled (C / a^2) t b l i := by
  have hn := (mul_pos ha (pow_pos ht 4)).le.trans hb
  have h₁ : a^2*t^8 ≤ b*(2*t^12 + b) := by
    calc
      _ = (a*t^4)^2 := by ring
      _ ≤ b^2 := (sq_le_sq₀ (by positivity) hn).mpr hb
      _ ≤ _ := by linarith only [mul_nonneg hn (pow_nonneg ht.le 12)]
  have h₂ : a^2*t^4 ≤ t^12 + b := by
    have h := mul_le_mul_of_nonneg_right ha' (show 0 ≤ a*t^4 by positivity)
    linarith only [h, hb, pow_nonneg ht.le 12]
  have shift {p q r : ℝ} (hp : 0 ≤ p) (hq : q ≤ C) (hr : a^2*p ≤ r) :
      p*q ≤ C/a^2*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    calc
      _ = (a^2*p)*q := by ring
      _ ≤ (a^2*p)*C := mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ r*C := mul_le_mul_of_nonneg_right hr hC.le
      _ = _ := mul_comm _ _
  exact ⟨by rw [mul_assoc]; exact shift (by positivity) hl h₁,
    shift (by positivity) hi h₂⟩

attribute [local irreducible] baseValue linearValue quadraticValue scaledAt

private theorem bounded_near {z : FrameData} (hz : z ∈ normalFrames) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × FrameData in 𝓝 (0, z),
      (linearValue p.1 p.2)^2 ≤ C ∧ (quadraticValue p.1 p.2 - 16*p.1^3)^2 ≤ C := by
  obtain ⟨_, hl, hi⟩ := @coefficients_smooth 0 admissible_zero z hz
  let f (p : ℝ × FrameData) :=
    (linearValue p.1 p.2)^2 + (quadraticValue p.1 p.2 - 16*p.1^3)^2
  have x : ContinuousAt (fun p : ℝ × FrameData ↦ p.1) (0, z) := continuousAt_fst
  have c : ContinuousAt (fun _ : ℝ × FrameData ↦ (16 : ℝ)) (0, z) := continuousAt_const
  have hc : ContinuousAt f (0, z) :=
    (hl.continuousAt.pow 2).add ((hi.continuousAt.sub (c.mul (x.pow 3))).pow 2)
  have he : f (0, z) < f (0, z) + 1 := lt_add_one _
  refine ⟨f (0, z) + 1, by unfold f; positivity, ?_⟩
  filter_upwards [hc.eventually_lt continuousAt_const he] with p hp
  exact ⟨le_trans (le_add_of_nonneg_right (sq_nonneg _)) hp.le,
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) hp.le⟩

/-- The high-curvature branch needs only bounded coefficients. -/
theorem local_control_of_low (h : LowControl) : LocalControl := by
  intro z hz hz₀
  obtain ⟨M, a, hM, ha, low⟩ := h z hz hz₀
  obtain ⟨C, hC, bound⟩ := bounded_near hz
  let A := min a 1
  have hA : 0 < A := lt_min ha zero_lt_one
  refine ⟨max M (C/A^2), lt_max_of_lt_left hM, ?_⟩
  filter_upwards [low, bound] with p hs hc
  intro ht hp off
  unfold scaledAt
  by_cases hb : baseValue p.1 p.2 < a*p.1^4
  · have small := hs ht hp off hb
    unfold scaledAt at small
    exact small.mono hM ht (le_max_left _ _)
  · have big : A*p.1^4 ≤ baseValue p.1 p.2 :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left a 1) (by positivity)) (le_of_not_gt hb)
    have ext := scaled_exterior hA (min_le_right _ _) hC ht big hc.1 hc.2
    exact ext.mono (by positivity) ht (le_max_right _ _)

theorem low_of_spatial {a m δ : ℝ} (hc : Constants a m) (hd : 0 < δ)
    (hs : SpatialBounds a m δ) : LowControl := by
  have hM : 0 < m := by linarith only [hc.large]
  have ha := hc.pos
  intro z _ _
  refine ⟨(4*m/a)^2, a, by positivity, ha, ?_⟩
  have x : ContinuousAt (fun p : ℝ × FrameData ↦ p.1) (0, z) := continuousAt_fst
  have hb : 0 < 1/(2*m) := by positivity
  filter_upwards [x.eventually_lt continuousAt_const hd,
    x.eventually_lt continuousAt_const zero_lt_one,
    x.eventually_lt continuousAt_const hb] with p he hu hm
  intro ht hp _ small
  have htime : 2*m*p.1 ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*m)).mp hm).le
  let w := p.2
  let y : Frame ℝ := ⟨w.1, w.2.1, w.2.2, hp.1, hp.2.1, hp.2.2.1, normal_frame w hp⟩
  have alt := hs p.1 ht he y
  rw [← curve_zero] at alt
  unfold scaledAt baseValue linearValue quadraticValue
  unfold baseValue at small
  unfold firstCoeff secondCoeff at alt
  exact scaled_of_local hc ht hu.le htime (alt.resolve_left small.not_ge)

/-- The localized bounds are equivalent to the existence of the original
uniform spatial estimate, allowing the constants to change. -/
theorem low_control_iff_spatial :
    LowControl ↔ ∃ a m δ : ℝ, Constants a m ∧ 0 < δ ∧ SpatialBounds a m δ := by
  constructor
  · exact fun h ↦ spatial_of_scaled (scaledControl_of_local (local_control_of_low h))
  · rintro ⟨_, _, _, hc, hd, hs⟩
    exact low_of_spatial hc hd hs

theorem low_control_iff_scaled : LowControl ↔ ScaledControl :=
  ⟨fun h ↦ scaledControl_of_local (local_control_of_low h),
    fun h ↦ low_control_iff_spatial.mpr (spatial_of_scaled h)⟩

theorem theoremI_of_low_control (h : LowControl) : CurvatureConclusion :=
  theoremI_of_local_control (local_control_of_low h)

end Hopf.Ambient
