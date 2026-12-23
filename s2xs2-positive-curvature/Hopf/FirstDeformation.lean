import Hopf.FlatCorrection
import Hopf.TubeEstimate
import Hopf.HeightComparison

/-!
# Curvature of the first deformation on all planes

The squared displacement from a nearby flat frame costs at most a local
constant times the background curvature. Choose the error tolerance using
that constant. After absorption, the positive terms control both the
background curvature and the heights of a normalized test frame.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

private theorem absorb_height {B F W ρ H t K ε β : ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hr : 0 ≤ ρ) (hH : 0 ≤ H) (ht : |t| ≤ 1)
    (he : 0 < ε) (hs : ε ≤ 1/8) (hK : ε*K ≤ 1/8192)
    (hc : β ≤ ε/24)
    (disp : W ≤ K*B) (height : H ≤ 24 * (W + ρ))
    (tube : B/2048 + t^4*ρ/4 ≤ F + ε * (W + t^4*ρ)) :
    B/4096 + β * t^4 * H ≤ F := by
  have ht4 : t^4 ≤ 1 := by
    have h : |t|^4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    simpa only [pow_abs, abs_of_nonneg (show 0 ≤ t^4 by positivity)] using h
  have hρ : 0 ≤ t^4 * ρ := by positivity
  have h₁ : t^4 * H ≤ 24 * (W + t^4*ρ) := by
    linarith only [mul_le_mul_of_nonneg_left height (show 0 ≤ t^4 by positivity),
      mul_le_mul_of_nonneg_right ht4 hW]
  have h₂ : β * t^4 * H ≤ ε * (W + t^4*ρ) := by
    rw [mul_assoc]
    exact (mul_le_mul hc h₁ (by positivity) (by positivity)).trans_eq (by ring)
  have h₃ : ε * W ≤ B/8192 := by
    linarith only [mul_le_mul_of_nonneg_left disp he.le, mul_le_mul_of_nonneg_right hK hB]
  linarith only [tube, h₂, h₃, mul_le_mul_of_nonneg_right hs hρ]

attribute [local irreducible] sec angularData heightSq tiltSq

theorem height_local : HeightLocal := by
  intro z hn hz
  obtain ⟨K, hK, near⟩ := flat_correction hn hz
  let ε := min (1/8 : ℝ) ((1/8192)/K)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have ek : ε*K ≤ 1/8192 := (le_div_iff₀ hK).mp (min_le_right _ _)
  obtain ⟨δ, d, hδ, hd, tube⟩ := tube_estimate he
  let c : (ℝ × ℝ) × Columns := ((0,0),columns z)
  have ht : ∀ᶠ p : (ℝ × ℝ) × Columns in 𝓝 c, |p.1.1| < min δ 1 :=
    continuousAt_fst.fst.abs.eventually_lt continuousAt_const
      (by simpa [c] using lt_min hδ zero_lt_one)
  have hb : ∀ᶠ p : (ℝ × ℝ) × Columns in 𝓝 c, p.1.2 < ε/24 :=
    continuousAt_fst.snd.eventually_lt continuousAt_const (show 0 < ε/24 by positivity)
  have cp : ContinuousAt (fun p : (ℝ × ℝ) × Columns ↦ p.2) c := continuousAt_snd
  filter_upwards [ht, hb, cp.eventually (near d hd)] with p small hc ok
  intro _ h x hx
  obtain ⟨v,hv,a,ha,close,disp,height⟩ := ok h x hx
  rw [← hx] at close disp height
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp small
  exact absorb_height (mul_nonneg (by norm_num) (background_nonneg x)) (sq_nonneg _)
    (tilt_nonneg v) (heightSq_nonneg _) h₂.le he (min_le_left _ _) ek hc.le disp height
    (tube _ h₁ v hv a ha x close)

/-- One time window and one height weight on the whole normalized frame set. -/
theorem global_height : HeightComparison := height_of_local height_local

/-- Nonnegativity and all equality cases for the first deformation on every
independent tangent pair, including both collinear loci. -/
theorem first_deformation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → Admissible t 0 ∧
      ∀ x : Frame ℝ, sec 0 0 x / 4096 ≤ sec t 0 x ∧ 0 ≤ sec t 0 x ∧
        (sec t 0 x = 0 ↔ (t = 0 ∧ OnTorus x) ∨
          (aligned eC x.p ∧ aligned eC x.u ∧ aligned eC x.v)) :=
  curvature_of_height global_height

end Hopf.Ambient.Deformation
