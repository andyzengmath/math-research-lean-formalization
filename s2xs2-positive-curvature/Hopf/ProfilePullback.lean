import Hopf.ProfileEndpoints
import Hopf.ProfileTime
import Hopf.CheegerFamily

/-!
# Twice sectional curvature on a transverse family
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {z : Anchor} {hz : z ∈ anchors} {φ : X → Columns}

def shifted (z : Anchor) (u : Columns) : Columns := displace (origin z) u

def twice (t : ℝ) (q : Columns) : ℝ := 2 * sectionValue t 0 q.1 q.2.1 q.2.2

theorem twice_plane (x : Frame ℝ) (t : ℝ) :
    twice t (columns x) = 2 * Parametric.familySection t 0 (Parametric.plane x) := by
  rw [Parametric.family_section]
  rfl

theorem shifted_zero (hz : z ∈ anchors) : shifted z 0 = origin z :=
  displace_zero (center z hz)

theorem actual_frame (hz : z ∈ anchors) {u : Columns} (h : usable (origin z) u) :
    ∃ x : Frame ℝ, shifted z u = columns x :=
  displace_frame (q := origin z) hz.1 h

theorem Vertical.at_center (h : Vertical hz φ) :
    shifted z (φ 0) = columns (center z hz) := by
  rw [h.zero,shifted_zero hz,center_columns]

theorem Vertical.vanishing (h : Vertical hz φ) :
    secondValue (shifted z (φ 0)) = 0 ∧ thirdValue (shifted z (φ 0)) = 0 ∧
      fourthValue (shifted z (φ 0)) = fixedCoefficient z / 9 := by
  rw [h.at_center]
  exact fixed_values (x := center z hz) hz.2.1 hz.2.2
    (center_aligned hz).1 (center_aligned hz).2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem initial_function (z : Anchor) (φ : X → Columns) :
    (fun v ↦ twice 0 (shifted z (φ v))) = atZero z ∘ φ := by
  funext v
  simp only [twice, shifted, atZero, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    frameBackground]
  ring

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem second_function (z : Anchor) (φ : X → Columns) :
    (fun v ↦ secondValue (shifted z (φ v))) = atSecond z ∘ φ := by
  funext v
  simp only [secondValue, shifted, atSecond, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    frameResponse]
  ring

theorem Vertical.fourth [FiniteDimensional ℝ X] (h : Vertical hz φ) :
    Tube.coefficient (fun v ↦ twice 0 (shifted z (φ v)))
      (fun v ↦ secondValue (shifted z (φ v))) (fourthValue (shifted z (φ 0))) =
        normalProfile z := by
  rw [initial_function,second_function,h.vanishing.2.2]
  exact h.coefficient

/-- The parametrization gives actual tangent planes throughout a neighborhood of the origin. -/
theorem Vertical.valid (h : Vertical hz φ) :
    ∀ᶠ v in 𝓝 (0 : X), ∃ x : Frame ℝ, shifted z (φ v) = columns x := by
  have k : ContinuousAt (fun v ↦ (origin z,φ v)) 0 :=
    continuousAt_const.prodMk h.smooth.continuousAt
  have e : ∀ᶠ p in 𝓝 (origin z,φ 0), usable p.1 p.2 := by
    rw [h.zero]
    exact usable_near (center z hz)
  exact (k.eventually e).mono fun _ hv ↦ actual_frame hz hv

end Hopf.Ambient.Reduction
