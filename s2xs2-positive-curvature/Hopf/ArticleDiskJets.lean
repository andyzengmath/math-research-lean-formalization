import Hopf.ArticleRates

/-!
# Linear time jets along the actual disk fibers
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

attribute [local irreducible] linearValue quadraticValue

variable {z : Anchor}

/-- Differentiating in the disk direction recovers the transverse lift itself. -/
theorem diskColumns_deriv (hz : z ∈ anchors) (w : Four) :
    fderiv ℝ diskColumns (z,0) (0,w) = directions z w := by
  let x := Reduction.center z hz
  have h : ContDiffAt ℝ ∞ (displace (columns x)) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable x).1
  have hd : DifferentiableAt ℝ (displace (columns x)) (directions z 0) := by
    rw [map_zero]
    exact h.differentiableAt (by simp)
  have h₁ := ((diskColumns_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hdisk : HasFDerivAt (displace (columns x) ∘ directions z)
      ((fderiv ℝ diskColumns (z,0)).comp (ContinuousLinearMap.inr ℝ Anchor Four)) 0 :=
    h₁.comp (0 : Four) (hasFDerivAt_prodMk_right z (0 : Four))
  have he := hdisk.fderiv.symm
  rw [fderiv_comp 0 hd (directions z).differentiableAt, map_zero,
    ContinuousLinearMap.fderiv] at he
  exact (congrArg (fun L : Four →L[ℝ] Columns ↦ L w) he).trans
    (displace_velocity ((directions_normal.transverse z hz).tangent w))

/-- The first r-coefficient has vanishing time jets of orders zero and one in
every vertical direction at the equatorial anchors. -/
theorem disk_jets (hz : z ∈ anchors) (he : tiltSq z = 0) (w : Four) :
    jetZero 2 (fun t ↦ fderiv ℝ (linearDisk t) (z,0) (0,w)) := by
  let x := Reduction.center z hz
  have h₀ : heightSq (columns x) = 0 := anchor_height hz he
  have hJ := frame_jets h₀ (rotation_jets_iff.mp Surface.rotation_identities x h₀)
    ((directions_normal.transverse z hz).tangent w)
  have e : (fun t ↦ fderiv ℝ (linearDisk t) (z,0) (0,w)) =ᶠ[𝓝 0]
      shearSlope x (directions z w) := by
    have near := ((shear_coefficients x).1.of_le (m := 1) (by simp)).eventually (by simp)
    have hc : ContinuousAt (fun t : ℝ ↦ (t,columns x)) 0 := by fun_prop
    filter_upwards [hc.eventually near] with t ht
    have hd : DifferentiableAt ℝ (linearValue t) (diskColumns (z,0)) := by
      rw [diskColumns_zero hz]
      exact ht.differentiableAt_one.comp (columns x)
        (f := fun y : Columns ↦ (t,y)) (by fun_prop)
    change fderiv ℝ (linearValue t ∘ diskColumns) (z,0) (0,w) = _
    rw [fderiv_comp _ hd ((diskColumns_smooth hz).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,diskColumns_deriv hz,diskColumns_zero hz]
    rfl
  intro i hi
  rw [e.iteratedDeriv_eq i]
  exact hJ i hi

end Hopf.Ambient.Article
