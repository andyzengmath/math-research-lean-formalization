import Hopf.NormalRiemann
import Hopf.Riemann

/-!
# Curvature of a metric restricted to a linear subspace

When the ambient Christoffel symbol takes tangent vectors into the image of the
inclusion, the curvature commutator restricts to that of the pulled-back metric.
-/

noncomputable section
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric
open Normal

/-- Pull back a coordinate metric along a fixed continuous linear map. -/
def restrictMetric (H : E → Form) (L : Space →L[ℝ] E) : Tensor :=
  fun z ↦ (H (L z)).bilinearComp L L

private def pullForm (L : Space →L[ℝ] E) : Form →L[ℝ] Normal.Metric :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ A.bilinearComp L L
    map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  }

theorem restrict_smooth (H : E → Form) (L : Space →L[ℝ] E) (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (restrictMetric H L) :=
  (pullForm L).contDiff.comp (h.comp L.contDiff)

private theorem restrict_first (H : E → Form) (L : Space →L[ℝ] E) {z : Space}
    (h : DifferentiableAt ℝ H (L z)) (a b c : Space) :
    fderiv ℝ (restrictMetric H L) z a b c = fderiv ℝ H (L z) (L a) (L b) (L c) := by
  have hd := (pullForm L).hasFDerivAt.comp z (h.hasFDerivAt.comp z L.hasFDerivAt)
  exact congrArg (fun D : First ↦ D a b c) hd.fderiv

/-- The ambient symbol restricts whenever its value has a preimage under the inclusion. -/
theorem restrict_gamma (H : E → Form) (L : Space →L[ℝ] E) {z : Space}
    (h : DifferentiableAt ℝ H (L z)) (hi : (H (L z)).IsInvertible)
    (hj : (restrictMetric H L z).IsInvertible) (a b : Space)
    (ht : ∃ c : Space, L c = Ambient.gamma H (L z) (L a) (L b)) :
    L (gamma4 (restrictMetric H L) z a b) = Ambient.gamma H (L z) (L a) (L b) := by
  obtain ⟨c, hc⟩ := ht
  apply Eq.trans _ hc
  apply congrArg L
  apply hj.injective
  rw [gamma4_lower hj]
  apply ContinuousLinearMap.ext
  intro w
  change lowered a b _ w = H (L z) (L c) (L w)
  rw [hc, Ambient.gamma, christoffel_lower hi, lowered_apply, lower_apply]
  simp only [restrict_first H L h]

theorem restrict_riemann (H : E → Form) (L : Space →L[ℝ] E) (h : ContDiff ℝ ∞ H)
    (hi : (H 0).IsInvertible) (hj : (restrictMetric H L 0).IsInvertible)
    (ht : ∀ z, (H (L z)).IsInvertible → ∀ a b : Space,
      ∃ c : Space, L c = Ambient.gamma H (L z) (L a) (L b))
    (a b c : Space) :
    L (Normal.riemann (restrictMetric H L) 0 a b c) =
      Ambient.curvature H 0 (L a) (L b) (L c) := by
  let M := restrictMetric H L
  have hm : ContDiffAt ℝ ∞ M 0 := (restrict_smooth H L h).contDiffAt
  have hiL : (H (L 0)).IsInvertible := by simpa only [map_zero] using hi
  have hg (u v : Space) : (fun z ↦ L (gamma4 M z u v)) =ᶠ[𝓝 0]
      (fun z ↦ Ambient.gamma H (L z) (L u) (L v)) := by
    filter_upwards [(h.continuous.comp L.continuous).continuousAt.eventually hiL.eventually_nhds,
      hm.continuousAt.eventually hj.eventually_nhds] with z hH hM
    exact restrict_gamma H L (h.differentiable (by simp) _) hH hM u v (ht z hH u v)
  have hg₀ (u v : Space) : L (gamma4 M 0 u v) = Ambient.gamma H 0 (L u) (L v) := by
    simpa only [map_zero] using (hg u v).self_of_nhds
  have hd (u v w : Space) : L (Surface.d w (fun z ↦ gamma4 M z u v) 0) =
      fderiv ℝ (fun y ↦ Ambient.gamma H y (L u) (L v)) 0 (L w) := by
    have hc : ContDiffAt ℝ ∞ (fun z ↦ gamma4 M z u v) 0 :=
      (hj.contDiffAt_map_inverse.comp 0 hm).clm_apply
        ((lowered u v).contDiff.contDiffAt.comp 0 (hm.fderiv_right (by simp)))
    have hH : ContDiffAt ℝ ∞ H (L 0) := h.contDiffAt
    have hG : ContDiffAt ℝ ∞ (Ambient.gamma H) (L 0) :=
      smooth_christoffel hH (hH.fderiv_right (by simp)) hiL
    have ha : DifferentiableAt ℝ (fun y ↦ Ambient.gamma H y (L u) (L v)) (L 0) :=
      ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h₁ := L.hasFDerivAt.comp 0 (hc.differentiableAt (by simp)).hasFDerivAt
    have h₂ := ha.hasFDerivAt.comp 0 L.hasFDerivAt
    have eq := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq (hg u v))) w
    simpa only [ContinuousLinearMap.comp_apply, map_zero, Surface.d] using eq
  change L (Normal.riemann M 0 a b c) = _
  simp only [Normal.riemann, Ambient.curvature, map_sub, map_add, hd, hg₀]

end Hopf.Ambient.Cheeger.Parametric
