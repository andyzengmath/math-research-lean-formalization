import Hopf.CommonTilt
import Hopf.IncidentCurves
import Hopf.FlagDifferential
import Hopf.FrameRealization

/-!
# Kernel of the second variation and curves in the zero set

A first-order tilt of the common axis can be integrated together with both
sphere points. Varying the four angular coefficients on that moving axis then
produces a curve of flat frames with all the required derivatives.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

attribute [local irreducible] sec flags projectFlags areaSpeed flagSpeed frameSpeed
attribute [local irreducible] weight energy areaX areaY areaRot chartMetric

/-- Velocities of frame paths lying entirely in the common-axis locus. -/
def torusVelocity (z : Frame ℝ) (w : Columns) : Prop :=
  ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ y 0 = z ∧ frameSpeed y = w ∧ ∀ s, OnTorus (y s)

private def moving (M : ℝ → Vec) (a c da dc s : ℝ) : E :=
  axial (M s) (a + s*da) (c + s*dc)

private theorem axial_through {M : ℝ → Vec} {m ξ : Vec} (hM : Through M m ξ)
    (a c da dc : ℝ) : Through (moving M a c da dc) (axial m a c)
      (axial ξ a c + axial m da dc) := by
  have h (r dr : ℝ) : Through (fun s ↦ (r + s*dr) • M s) (r • m) (r • ξ + dr • m) := by
    have u := ((hasDerivAt_id' (0 : ℝ)).mul_const dr).const_add r
    refine ⟨(contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).smul hM.1,
      by simp [hM.2.1], ?_⟩
    apply (u.smul hM.2.2).congr_deriv
    simp [hM.2.1]
  exact ⟨(h a da).1.prodMk (h c dc).1, Prod.ext (h a da).2.1 (h c dc).2.1,
    (h a da).2.2.prodMk (h c dc).2.2⟩

private theorem moving_tangent {M : ℝ → Vec} {P : ℝ → E} (h : ∀ s, aligned (M s) (P s))
    (a c da dc s : ℝ) : tangentAt (P s) (moving M a c da dc s) := by
  have aux (x : Vec) (hx : dot (M s) x = 0) (r : ℝ) : dot x (r • M s) = 0 := by
    change dot x (scale3 r (M s)) = 0
    rw [dot_scale_right, dot_comm x, hx, mul_zero]
  exact ⟨aux _ (h s).1 _, aux _ (h s).2 _⟩

private theorem common_curve {z : Frame ℝ} {m : Vec} {a b c d : ℝ} {dp dA dB : E}
    (hm : dot m m = 1) (hp : aligned m z.p) (hu : aligned m z.u) (hv : aligned m z.v)
    (hA : flags z.p z.u = axial m a c) (hB : flags z.p z.v = axial m b d)
    (hD : a*d - b*c ≠ 0) (h : flagRate z.p (axial m a c) (axial m b d) dp dA dB)
    (h₀ : areaRate (axial m a c) (axial m b d) dA dB = 0) :
    ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ y 0 = z ∧ flagSpeed y = (dp, dA, dB) ∧
      ∀ s, OnTorus (y s) := by
  obtain ⟨ξ, da, db, dc, dd, hξ, f, g⟩ := areaRate_kernel hm hp hD h h₀
  obtain ⟨P, M, hP, hM, up, um, ha⟩ := axisRate_realized z.hp hm hp h.1 hξ
  have eA : Through (moving M a c da dc) (flags z.p z.u) dA := by
    rw [hA, f]
    exact axial_through hM _ _ _ _
  have eB : Through (moving M b d db dd) (flags z.p z.v) dB := by
    rw [hB, g]
    exact axial_through hM _ _ _ _
  obtain ⟨y, hy, he, hs, hk⟩ := project_curve hP eA eB up (moving_tangent ha _ _ _ _)
    (moving_tangent ha _ _ _ _)
  refine ⟨y, hy, he, hs, fun s ↦ ?_⟩
  rcases hk s with hz | hz
  · rw [hz]
    exact ⟨m, hm, hp, hu, hv⟩
  · change ∃ n, dot n n = 1 ∧ aligned n (columns (y s)).1 ∧
      aligned n (columns (y s)).2.1 ∧ aligned n (columns (y s)).2.2
    rw [hz]
    exact ⟨M s, um s, ha s, axial_project (um s) (ha s) _ _, axial_project (um s) (ha s) _ _⟩

theorem areaSpeed_zero_iff_torusVelocity {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) : areaSpeed x = 0 ↔ torusVelocity (x 0) (frameSpeed x) := by
  constructor
  · intro h₀
    obtain ⟨m, hm, hp, hu, hv⟩ := hz
    obtain ⟨a, b, c, d, hA, hB, hD⟩ := flag_basis hm hp hu hv
    have h := flagSpeed_valid hx
    rw [areaSpeed_eq hx] at h₀
    rw [hA, hB] at h h₀
    obtain ⟨y, hy, he, hs, hf⟩ := common_curve hm hp hu hv hA hB hD h h₀
    exact ⟨y, hy, he, (frameSpeed_iff hy hx he).mpr hs, hf⟩
  · rintro ⟨y, hy, he, hs, hf⟩
    rw [← areaSpeed_eq_of_frameSpeed hy hx he hs, ← second_zero_iff_areaSpeed hy (hf 0)]
    have h (s : ℝ) : sec 0 0 (y s) = 0 := (background_zero_iff_torus _).mpr (hf s)
    simp only [h, deriv_const']

/-- Vanishing is equivalent to matching all three ambient velocities with a flat path. -/
theorem second_zero_iff_torusVelocity {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 = 0 ↔ torusVelocity (x 0) (frameSpeed x) :=
  (second_zero_iff_areaSpeed hx hz).trans (areaSpeed_zero_iff_torusVelocity hx hz)

/-- Strict positivity of the second variation in every transverse direction. -/
theorem second_pos_iff_transverse {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    0 < deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 ↔ ¬ torusVelocity (x 0) (frameSpeed x) := by
  have h : 0 ≤ deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 := by
    rw [(background_second hx hz).2]
    exact mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (weight_pos (x 0)).le)
      (energy_nonneg (x 0).hp _ _ _)
  rw [← second_zero_iff_torusVelocity hx hz]
  exact ⟨fun a ↦ a.ne', fun k ↦ lt_of_le_of_ne h (Ne.symm k)⟩

end Hopf.Ambient.Cheeger
