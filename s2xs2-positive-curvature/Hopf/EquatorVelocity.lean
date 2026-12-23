import Hopf.FixedHessian

/-!
# Velocities in the equatorial zero set

A frame velocity whose six height rates vanish is realized by a curve
of actual equatorial frames. The curve uses the corrected straight line
while its columns are independent, and the initial frame elsewhere.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

def equatorVelocity (z : Frame ℝ) (w : Columns) : Prop :=
  ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ frameSpeed x = w ∧
    ∀ s, heightSq (columns (x s)) = 0

attribute [local irreducible] displace heightSq reflectColumns

private theorem fixed_speed {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (h : ∀ s, heightSq (columns (x s)) = 0) : heightSq (frameSpeed x) = 0 := by
  let y := fun s ↦ columns (x s)
  have d : HasDerivAt y (frameSpeed x) 0 :=
    (((columns_smooth_iff x).mpr hx).differentiableAt (by simp)).hasDerivAt
  have e : reflectColumns ∘ y = y := funext (fun s ↦ fixed_columns.mpr (h s))
  have hd := reflectColumns.hasFDerivAt.comp_hasDerivAt 0 d
  rw [e] at hd
  exact fixed_columns.mp (hd.unique d)

private theorem corrected_line {z : Frame ℝ} {w : Columns}
    (hz : heightSq (columns z) = 0) (hm : w ∈ frameSpace z) (hw : heightSq w = 0) :
    equatorVelocity z w := by
  classical
  let y := fun s : ℝ ↦ displace (columns z) (s • w)
  let x : ℝ → Frame ℝ := fun s ↦
    if h : usable (columns z) (s • w) then
      Classical.choose (displace_frame (q := columns z) z.hp h)
    else z
  have eq (s : ℝ) (h : usable (columns z) (s • w)) : columns (x s) = y s := by
    dsimp only [x]
    rw [dite_eq_left h]
    exact (Classical.choose_spec (displace_frame (q := columns z) z.hp h)).symm
  have line : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have lim : Tendsto (fun s : ℝ ↦ (columns z,s • w)) (𝓝 0) (𝓝 (columns z,0)) := by
    simpa only [zero_smul] using (continuousAt_const (y := columns z)).prodMk
      line.continuousAt |>.tendsto
  have exactLine : (fun s ↦ columns (x s)) =ᶠ[𝓝 0] y :=
    (lim.eventually (usable_near z)).mono (fun s h ↦ eq s h)
  have h0 : columns (x 0) = columns z := by
    rw [exactLine.eq_of_nhds]
    simp [y, displace_zero]
  have hs : ContDiffAt ℝ ∞ (displace (columns z)) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable z).1
  have hd : ContDiffAt ℝ ∞ y 0 :=
    smooth_displace contDiffAt_const (contDiffAt_id.smul contDiffAt_const)
      (by simpa using (center_usable z).1)
  have vel : HasDerivAt y w 0 := by
    have a := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line
      (by simp)
    rw [displace_velocity hm] at a
    exact a
  refine ⟨x, (columns_smooth_iff x).mp (hd.congr_of_eventuallyEq exactLine),
    Frame.ext (congrArg Prod.fst h0) (congrArg (fun p ↦ p.2.1) h0)
      (congrArg (fun p ↦ p.2.2) h0), (vel.congr_of_eventuallyEq exactLine).deriv, ?_⟩
  intro s
  by_cases h : usable (columns z) (s • w)
  · rw [eq s h]
    exact fixed_displacement hz (fixed_columns.mp (by rw [map_smul, fixed_columns.mpr hw]))
  · rw [show x s = z from dite_eq_right h]
    exact hz

theorem equatorVelocity_iff {z : Frame ℝ} (hz : heightSq (columns z) = 0) (w : Columns) :
    equatorVelocity z w ↔ w ∈ frameSpace z ∧ heightSq w = 0 := by
  constructor
  · rintro ⟨x, hx, rfl, rfl, h⟩
    exact ⟨mem_frameSpace.mpr ⟨x, hx, rfl, rfl⟩, fixed_speed hx h⟩
  exact fun h ↦ corrected_line hz h.1 h.2

end Hopf.Ambient.Deformation
