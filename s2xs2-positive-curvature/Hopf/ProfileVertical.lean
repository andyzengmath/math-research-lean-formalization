import Hopf.ProfileMinimum
import Hopf.ProfileTransverse

/-!
# The reduced coefficient in an arbitrary transverse parametrization
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z : Anchor} {hz : z ∈ anchors} {φ : V → Columns}

/-- The argument of the frame retraction is the displacement from the center. -/
structure Vertical {z : Anchor} (hz : z ∈ anchors) (φ : V → Columns) : Prop where
  smooth : ContDiffAt ℝ 2 φ 0
  zero : φ 0 = 0
  lift : Transverse hz (fderiv ℝ φ 0)

theorem normal_vertical (hz : z ∈ anchors) : Vertical hz (normalLift z) :=
  ⟨(normalLift z).contDiff.contDiffAt, map_zero _, by
    rw [ContinuousLinearMap.fderiv]; exact normal_transverse hz⟩

/-- The first two spatial functions in the time expansion of twice curvature. -/
def atZero (z : Anchor) : Columns → ℝ := (1/9 : ℝ) • frameBackground (origin z)

def atSecond (z : Anchor) : Columns → ℝ := (1/9 : ℝ) • frameResponse 0 (origin z)

theorem zero_smooth (hz : z ∈ anchors) : ContDiffAt ℝ ∞ (atZero z) 0 := by
  have h : ContDiffAt ℝ ∞ (frameBackground (origin z)) 0 :=
    smooth_frameBackground contDiffAt_const contDiffAt_id hz.1 (origin_usable hz)
  exact h.const_smul (1/9 : ℝ)

theorem zero_critical (hz : z ∈ anchors) : fderiv ℝ (atZero z) 0 = 0 := by
  have h := (background_minimum (center_flat hz)).2
  rw [center_columns] at h
  rw [atZero, fderiv_const_smul_field, Pi.smul_apply, h, smul_zero]

theorem second_smooth (hz : z ∈ anchors) : ContDiffAt ℝ ∞ (atSecond z) 0 := by
  have h : ContDiffAt ℝ ∞ (frameResponse 0 (origin z)) 0 :=
    smooth_frameResponse contDiffAt_const contDiffAt_const contDiffAt_id admissible_zero
      hz.1 (origin_usable hz)
  exact h.const_smul (1/9 : ℝ)

attribute [local irreducible] frameBackground frameResponse origin

theorem Vertical.hessian (h : Vertical hz φ) (v : V) :
    let w := fderiv ℝ φ 0 v
    Tube.hess (atZero z ∘ φ) 0 v v = backgroundHess (origin z) 0 w w / 9 := by
  rw [Tube.hess_comp_of_critical ((zero_smooth hz).of_le (by simp))
    (zero_critical hz) h.smooth h.zero]
  simp only [ContinuousLinearMap.bilinearComp_apply, Tube.hess, atZero,
    fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, backgroundHess]
  ring

theorem Vertical.positive (h : Vertical hz φ) : Tube.PosHess (atZero z ∘ φ) 0 := by
  intro v hv
  rw [h.hessian]
  exact div_pos (h.lift.positive hv) (by norm_num)

theorem Vertical.jet (h : Vertical hz φ) (v : V) :
    velocityValue (atZero z ∘ φ) (atSecond z ∘ φ) (fixedCoefficient z / 9) v =
      planeJet z (fderiv ℝ φ 0 v) / 9 := by
  rw [velocityValue, h.hessian, Tube.fderiv_comp_at_zero
    ((second_smooth hz).differentiableAt (by simp))
    (h.smooth.differentiableAt (by norm_num)) h.zero]
  simp only [ContinuousLinearMap.comp_apply, atSecond, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply, smul_eq_mul, planeJet, responseDiff]
  ring

def transverseValue (z : Anchor) (φ : V → Columns) : ℝ :=
  Tube.coefficient (atZero z ∘ φ) (atSecond z ∘ φ) (fixedCoefficient z / 9)

theorem Vertical.minimum [FiniteDimensional ℝ V] (h : Vertical hz φ) :
    (∀ w ∈ frameSpace (center z hz), 9 * transverseValue z φ ≤ planeJet z w) ∧
      ∃ w ∈ frameSpace (center z hz), planeJet z w = 9 * transverseValue z φ := by
  have hf : ContDiffAt ℝ 2 (atZero z ∘ φ) 0 := by
    have e : ContDiffAt ℝ 2 (atZero z) (φ 0) := by
      rw [h.zero]
      exact (zero_smooth hz).of_le (by simp)
    exact e.comp 0 h.smooth
  obtain ⟨attain,lower⟩ := velocity_minimum hf h.positive (atSecond z ∘ φ)
    (fixedCoefficient z / 9)
  unfold transverseValue
  constructor
  · intro w hw
    obtain ⟨v,hv⟩ := h.lift.values hw
    have le := lower v
    rw [h.jet] at le
    rw [hv]
    linarith only [le]
  · refine ⟨_, h.lift.tangent (Tube.response (atZero z ∘ φ) (atSecond z ∘ φ)), ?_⟩
    rw [h.jet] at attain
    linarith only [attain]

end Hopf.Ambient.Reduction
