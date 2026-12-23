import Hopf.ProfileCurves
import Hopf.ProfilePolynomial

/-!
# The velocity polynomial on the tangent space modulo the flat directions
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {z : Anchor}

attribute [local irreducible] backgroundHess responseDiff frameSpeed sec

theorem hessian_symmetric (hz : z ∈ anchors) (u v : Columns) :
    backgroundHess (origin z) 0 u v = backgroundHess (origin z) 0 v u := by
  have h : ContDiffAt ℝ ∞ (frameBackground (origin z)) 0 :=
    smooth_frameBackground contDiffAt_const contDiffAt_id hz.1 (origin_usable hz)
  unfold backgroundHess
  exact (h.isSymmSndFDerivAt (by simp)).eq u v

theorem jet_eq (hz : z ∈ anchors) {u v : Columns}
    (hv : u - v ∈ torusSpace (center z hz)) : planeJet z u = planeJet z v := by
  obtain ⟨h,l⟩ := vanish_tangent (center_flat hz) hv
  rw [center_columns] at h l
  have e := hessian_symmetric hz v (u-v)
  rw [h] at e
  have step (w : Columns) (hw : backgroundHess (origin z) 0 w = 0)
      (he : backgroundHess (origin z) 0 v w = 0) (hl : responseDiff 0 (origin z) 0 w = 0) :
      planeJet z (v+w) = planeJet z v := by
    unfold planeJet
    rw [map_add (backgroundHess (origin z) 0), hw, add_zero, map_add, he, add_zero,
      map_add, hl, add_zero]
  simpa using step (u-v) h e l

theorem slope_tangent (hz : z ∈ anchors) (v : Four) :
    slopeVector z.2 v ∈ frameSpace (center z hz) := by
  obtain ⟨a,b,c,d⟩ := v
  exact mem_frameSpace.mpr ⟨_,graph_curve hz a b c d,by simp [center],graph_speed hz a b c d⟩

theorem slope_jet (hz : z ∈ anchors) (v : Four) :
    planeJet z (slopeVector z.2 v) = slopeTerm z v := by
  obtain ⟨a,b,c,d⟩ := v
  let x := fun s : ℝ ↦ graph z hz (s*a) (s*b) (s*c) (s*d)
  have h₀ : x 0 = center z hz := by simp [x,center]
  have hx : FrameCurve x := graph_curve hz a b c d
  have hf : OnTorus (x 0) := by rw [h₀]; exact center_flat hz
  have hv : frameSpeed x = slopeVector z.2 (a,b,c,d) := graph_speed hz a b c d
  have A := (hessian_curve hx hf).trans (graph_second hz a b c d).2.2
  have B := (response_curve hx).trans (mixed_coefficient hz a b c d)
  rw [h₀,center_columns,hv] at A B
  unfold planeJet
  dsimp only [slopeTerm]
  linarith only [A,B]

theorem jet_minimum_interior (hz : z ∈ anchors) (hc : |dot z.1.1 z.1.2| < 1) :
    (∀ w ∈ frameSpace (center z hz), 9 * normalProfile z ≤ planeJet z w) ∧
      ∃ w ∈ frameSpace (center z hz), planeJet z w = 9 * normalProfile z := by
  obtain ⟨lb,u,he⟩ := slope_minimum hz hc
  refine ⟨?_,_,slope_tangent hz u,(slope_jet hz _).trans he⟩
  intro w hw
  obtain ⟨q,hq,_⟩ := slope_complement hz (abs_lt.mp hc).1 (abs_lt.mp hc).2 w hw
  rw [jet_eq hz hq,slope_jet hz]
  exact lb q

end Hopf.Ambient.Reduction
