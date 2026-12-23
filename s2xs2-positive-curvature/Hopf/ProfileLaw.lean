import Hopf.ProfileBounds
import Hopf.ProfileBernstein

/-!
# Proposition 3.1 on the full plane bundle
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

/-- One open disk, one time interval and one smooth section. The bounds hold
on the closed interval of radius δ, inside the interval of smoothness. -/
structure ProfileLaw {b : ℝ} (hb : Window directions b) (r δ C : ℝ) (s : Motion) : Prop where
  time : 0 < δ
  constant : 0 < C
  disk : NormalDisk hb r
  section_min : Minimizer (data directions_normal hb) r (2*δ) s
  bounds : ∀ t : ℝ, |t| ≤ δ → Bounds hb s r C t
  derivatives : ∀ e, AxisChart e → ∀ K : Set Four, IsCompact K → K ⊆ e.target →
    BaseEstimate (fun p ↦ remainderOn hb s (onFlat (e.symm p.1)) p.2) 5 K δ

variable {b r δ C t : ℝ} {hb : Window directions b} {s : Motion}

theorem profile_law (hb : Window directions b) :
    ∃ r δ C s, ProfileLaw hb r δ C s := by
  obtain ⟨r,d,s,hd,hm⟩ := common_disk hb
  obtain ⟨C,δ,hC,hδ,he,hw⟩ := common_time hd hm
  have hm' := short_time hm (show 0 < 2*δ by positivity) (by linarith only [he])
  refine ⟨r,δ,C,s,hδ,hC,hd,hm',hw,fun e he K hk hs ↦ ?_⟩
  simpa only [mul_div_cancel_left₀ δ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    actual_derivatives hm' he hk hs

namespace ProfileLaw

theorem inside (law : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) : |t| < 2*δ := by
  linarith only [ht,law.time]

/-- The actual minimum, written in either representative of the axis. -/
theorem expansion (law : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (z : Axes) :
    |2 * familySection t 0 (project hb (z,s z t)) - t^4 * normalProfile z.val| ≤
      C * |t|^5 * tiltSq z.val := by
  have hw := (law.bounds t ht).weighted z
  rw [remainderOn, minimizingPlane_eq law.section_min (law.inside ht), coefficient_eq] at hw
  exact hw

theorem growth (law : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (z : Axes)
    {v : Four} (hv : ‖v‖ < r) :
    curvature (minimizingPlane hb s (onFlat z) t) t + r * ‖v - s z t‖^2 ≤
      curvature (project hb (z,v)) t := by
  rw [minimizingPlane_eq law.section_min (law.inside ht)]
  exact actual_growth law.section_min (law.inside ht) z hv

theorem lower (law : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (z : Axes)
    {v : Four} (hv : ‖v‖ < r) :
    min r (4/63) * (‖v - s z t‖^2 + t^4 * tiltSq z.val) ≤
      curvature (project hb (z,v)) t :=
  actual_lower law.section_min (law.inside ht) z ((law.bounds t ht).lower z) hv

theorem zero (law : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (hne : t ≠ 0) (z : Axes)
    {v : Four} (hv : ‖v‖ < r) :
    (curvature (project hb (z,v)) t = 0 ↔ v = 0 ∧ tiltSq z.val = 0) ∧
    (curvature (project hb (z,v)) t = 0 ↔ Equatorial (project hb (z,v))) :=
  actual_zero law.section_min (law.inside ht) hne z ((law.bounds t ht).lower z) hv

end ProfileLaw

/-- Proposition 3.1. The same constants include x = y and x = -y.
The coefficient is in the normalization F = twice sectional curvature. -/
theorem proposition31 :
    (∀ c : ℝ, -1 ≤ c → c ≤ 1 → 8/63 ≤ Profile.j c) ∧
    ∃ (b : ℝ) (hb : Window directions b) (r δ C : ℝ) (s : Motion),
      ProfileLaw hb r δ C s ∧
      ∀ t : ℝ, |t| ≤ δ → ∀ z : Axes,
        |2 * familySection t 0 (project hb (z,s z t)) -
          t^4 * ((dot eA z.val.2)^2 * Profile.j (dot z.val.1.1 z.val.1.2) +
            (dot eB z.val.2)^2 * Profile.j (-dot z.val.1.1 z.val.1.2))| ≤
              C * |t|^5 * tiltSq z.val := by
  obtain ⟨b,hb⟩ := directions_normal.radius
  obtain ⟨r,δ,C,s,h⟩ := profile_law hb
  exact ⟨fun _ ↦ rational_lower,b,hb,r,δ,C,s,h,fun _ ht ↦ h.expansion ht⟩

end Hopf.Ambient.Reduction
