import Hopf.ProfileVertical
import Hopf.AnchorLimits

/-!
# The reduced coefficient along the two collinear loci
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {z : Anchor}

def smoothValue (z : Anchor) : ℝ := transverseValue z (normalLift z)

attribute [local irreducible] origin normalLift atZero atSecond planeJet

theorem value_smooth (hz : z ∈ anchors) : ContDiffAt ℝ ∞ smoothValue z := by
  let f (p : Anchor × Four) := atZero p.1 (normalLift p.1 p.2)
  let g (p : Anchor × Four) := atSecond p.1 (normalLift p.1 p.2)
  have hl : ContDiffAt ℝ ∞ (fun p : Anchor × Four ↦ normalLift p.1 p.2) (z,0) :=
    ((normalLift_smooth hz).comp (z,(0 : Four)) contDiffAt_fst).clm_apply contDiffAt_snd
  have hq : ContDiffAt ℝ ∞ (fun p : Anchor × Four ↦ origin p.1) (z,0) :=
    (origin_smooth z).comp _ contDiffAt_fst
  have hu : usable (origin z) (normalLift z 0) := by rw [map_zero]; exact origin_usable hz
  have hp : unitSphereProduct (origin z).1 := by rw [← center_columns hz]; exact (center z hz).hp
  have hf : ContDiffAt ℝ ∞ f (z,0) := by
    unfold f atZero
    exact (smooth_frameBackground hq hl hp hu).const_smul (1/9 : ℝ)
  have hg : ContDiffAt ℝ ∞ g (z,0) := by
    unfold g atSecond
    exact (smooth_frameResponse contDiffAt_const hq hl admissible_zero hp hu).const_smul
      (1/9 : ℝ)
  have hH : ContDiffAt ℝ ∞ (fun y ↦ Tube.hess (atZero y ∘ normalLift y) 0) z :=
    (Tube.smooth_fiberHessian hf).comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (atSecond y ∘ normalLift y) 0) z :=
    (Tube.smooth_gradient hg).comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hc : ContDiffAt ℝ ∞ fixedCoefficient z := by
    unfold fixedCoefficient Profile.t0 dot
    fun_prop
  have inv := (normal_vertical hz).positive.invertible.contDiffAt_map_inverse.comp z hH
  exact (hc.div_const 9).sub (contDiffAt_const.mul (hd.clm_apply (inv.clm_apply hd)))

private theorem min_unique {A : Type} {S : Set A} {f : A → ℝ} {a b : ℝ}
    (ha : (∀ w ∈ S, 9 * a ≤ f w) ∧ ∃ w ∈ S, f w = 9 * a)
    (hb : (∀ w ∈ S, 9 * b ≤ f w) ∧ ∃ w ∈ S, f w = 9 * b) : a = b := by
  obtain ⟨h,u,hu,eu⟩ := ha
  obtain ⟨k,v,hv,ev⟩ := hb
  linarith only [h v hv,k u hu,eu,ev]

theorem smoothValue_interior (hz : z ∈ anchors) (hc : |dot z.1.1 z.1.2| < 1) :
    smoothValue z = normalProfile z :=
  min_unique (normal_vertical hz).minimum (jet_minimum_interior hz hc)

/-- Density with the axis held fixed identifies the smooth minimum at both endpoints.
Only the open-interval calculation inverts the fixed-base slope matrix. -/
theorem smoothValue_eq (hz : z ∈ anchors) : smoothValue z = normalProfile z := by
  have hc := ((value_smooth hz).continuousAt.sub (profile_smooth hz).continuousAt).abs
  have h := extend_anchors (f := fun y ↦ -|smoothValue y - normalProfile y|) z hz hc.neg
    (fun y hy hi ↦ by simp [smoothValue_interior hy hi])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (neg_nonneg.mp h))

theorem jet_minimum (hz : z ∈ anchors) :
    (∀ w ∈ frameSpace (center z hz), 9 * normalProfile z ≤ planeJet z w) ∧
      ∃ w ∈ frameSpace (center z hz), planeJet z w = 9 * normalProfile z := by
  rw [← smoothValue_eq hz]
  exact (normal_vertical hz).minimum

theorem Vertical.coefficient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {hz : z ∈ anchors} {φ : V → Columns} (h : Vertical hz φ) :
    transverseValue z φ = normalProfile z :=
  min_unique h.minimum (jet_minimum hz)

end Hopf.Ambient.Reduction
