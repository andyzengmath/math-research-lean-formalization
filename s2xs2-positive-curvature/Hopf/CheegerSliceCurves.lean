import Hopf.CheegerNormalize

/-!
# Velocities of calibrated frame curves

Normalization fixes the affine space of columns with identity rows. Its differential
therefore fixes every velocity whose rows vanish, including the velocities of flat curves.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {L : Probe} {z : Frame ℝ}

private theorem normalize_velocity (h : calibrates L z) {w : Columns} (hw : rows L w = 0) :
    fderiv ℝ (normalize L) (columns z) w = w := by
  let q : ℝ → Columns := fun s ↦ columns z + s • w
  have dq : HasDerivAt q w 0 := by
    simpa [q] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (columns z))
  have fixed : normalize L ∘ q = q := by
    funext s
    apply normalize_fixed
    simp [q, calibrated_rows h, hw]
  have hn := normalize_smooth (ne_zero_of_eq_one (calibrated_minor h))
  have d := (hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dq (by simp [q])
  rw [fixed] at d
  exact d.unique dq

private theorem calibrated_speed {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (h : ∀ s, calibrates L (x s)) : rows L (frameSpeed x) = 0 := by
  have dx := (((columns_smooth_iff x).mpr hx).differentiableAt (by simp)).hasDerivAt
  have d := (rows L).hasFDerivAt.comp_hasDerivAt 0 dx
  have fixed : (rows L) ∘ (fun s ↦ columns (x s)) = fun _ ↦ ((1,0,0,1) : Four) :=
    funext fun s ↦ calibrated_rows (h s)
  rw [fixed] at d
  exact d.unique (hasDerivAt_const _ _)

theorem normalize_curve {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (h : calibrates L (x 0)) (hw : rows L (frameSpeed x) = 0) :
    ∃ y : ℝ → Frame ℝ, FrameCurve y ∧ y 0 = x 0 ∧ frameSpeed y = frameSpeed x ∧
      ∀ s, calibrates L (y s) ∧ (y s = x 0 ∨ SamePlane (y s) (x s)) := by
  classical
  let q := fun s ↦ columns (x s)
  let y (s : ℝ) := if d : minor L (q s) ≠ 0 then normalizedFrame (x s) d else x 0
  have hs : ContDiffAt ℝ ∞ q 0 := (columns_smooth_iff x).mpr hx
  have h₀ : minor L (q 0) ≠ 0 := ne_zero_of_eq_one (calibrated_minor h)
  have hc : ContinuousAt (minor L ∘ q) 0 :=
    (minor_smooth L).continuous.continuousAt.comp hs.continuousAt
  have he : (fun s ↦ columns (y s)) =ᶠ[𝓝 0] normalize L ∘ q := by
    filter_upwards [hc.eventually_ne h₀] with s hd
    change minor L (q s) ≠ 0 at hd
    dsimp only [y]
    rw [dite_eq_left hd]
    rfl
  have hn := normalize_smooth h₀
  have dy := (hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (hs.differentiableAt (by simp)).hasDerivAt
  refine ⟨y, (columns_smooth_iff y).mp ((hn.comp 0 hs).congr_of_eventuallyEq he), ?_, ?_, ?_⟩
  · dsimp only [y]
    rw [dite_eq_left h₀]
    exact calibrated_unique (normalized_calibrates h₀) h (normalized_same h₀)
  · exact (dy.congr_of_eventuallyEq he).deriv.trans (normalize_velocity h hw)
  · intro s
    dsimp only [y]
    split_ifs with d
    · exact ⟨normalized_calibrates d, Or.inr (normalized_same d)⟩
    · exact ⟨h, Or.inl rfl⟩

theorem slice_curves (h : calibrates L z) (w : Columns) :
    (∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ frameSpeed x = w ∧
      ∀ s, calibrates L (x s)) ↔ w ∈ frameSpace z ∧ rows L w = 0 := by
  constructor
  · rintro ⟨x, hx, rfl, rfl, hc⟩
    exact ⟨mem_frameSpace.mpr ⟨x, hx, rfl, rfl⟩, calibrated_speed hx hc⟩
  · rintro ⟨hm, hw⟩
    obtain ⟨x, hx, rfl, rfl⟩ := mem_frameSpace.mp hm
    obtain ⟨y, hy, h₀, hv, hc⟩ := normalize_curve hx h hw
    exact ⟨y, hy, h₀, hv, fun s ↦ (hc s).1⟩

theorem flat_slice_curves (h : calibrates L z) (hz : OnTorus z) (w : Columns) :
    (∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ frameSpeed x = w ∧
      ∀ s, calibrates L (x s) ∧ OnTorus (x s)) ↔ w ∈ torusSpace z ∧ rows L w = 0 := by
  constructor
  · rintro ⟨x, hx, rfl, rfl, hc⟩
    exact ⟨(mem_torusSpace hz _).mpr ⟨x, hx, rfl, rfl, fun s ↦ (hc s).2⟩,
      calibrated_speed hx fun s ↦ (hc s).1⟩
  · rintro ⟨hm, hw⟩
    obtain ⟨x, hx, rfl, rfl, ht⟩ := (mem_torusSpace hz _).mp hm
    obtain ⟨y, hy, h₀, hv, hc⟩ := normalize_curve hx h hw
    refine ⟨y, hy, h₀, hv, fun s ↦ ⟨(hc s).1, ?_⟩⟩
    rcases (hc s).2 with e | e
    · rwa [e]
    · exact e.onTorus (ht s)

end Hopf.Ambient.Cheeger.Parametric
