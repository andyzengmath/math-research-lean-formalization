import Hopf.LatitudeExtension

/-!
# Global realization of a prescribed first variation
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Tensor hor)

theorem D_extend {B : Tensor} (hb : periodic B) :
    Normal.D (pull (extend B)) = Normal.D B := by
  funext x
  simp only [Normal.D, Normal.columns, Normal.shape, (pull_extend_germ hb x).fderiv_eq]

/-- Realize an arbitrary smooth periodic array as a global perturbation. The pullback
has the prescribed angular formula throughout the latitude chart. -/
theorem global_prescription {W : Param → Normal.Columns} (hw : ContDiff ℝ ∞ W)
    (hu : Function.Periodic W (2 * Real.pi, 0)) (hv : Function.Periodic W (0, 2 * Real.pi))
    {δ : ℝ} (hd : 0 < δ) (hr : δ < Real.pi / 2) :
    ∃ A : E → Form, (∀ p, unitSphereProduct p → ContDiffAt ℝ ∞ A p) ∧
      (∀ p, Symmetric (A p)) ∧ (∀ p, δ^2 ≤ latitudeSq p → A p = 0) ∧
      (∀ y, inside y.2 → pull A y = Normal.prescribe W (Normal.latitudeCutoff δ) y) ∧
      (∀ x, A (belt x) = 0) ∧ (∀ x, Normal.TangentZero (pull A) x) ∧ Normal.D (pull A) = W := by
  let χ := Normal.latitudeCutoff δ
  let B := Normal.prescribe W χ
  have hc := Normal.smooth_latitudeCutoff δ
  obtain ⟨hb,hs⟩ := prescribe_periodic_sym χ hu hv
  have hz : Supported B δ := fun _ _ h ↦
    Normal.prescribe_zero_of_cutoff W χ (Normal.latitudeCutoff_outside hd _ h)
  have hA : ∀ p, unitSphereProduct p → ContDiffAt ℝ ∞ (extend B) p :=
    fun _ hp ↦ smooth_extend hb (Normal.smooth_prescribe hw hc) hd hr hz hp
  have ha (x : Param) : extend B (belt x) = 0 := by
    have h₀ : lat (belt x) = 0 := by simp [lat, belt]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [extend_apply, h₀]
    exact DFunLike.congr_fun
      (DFunLike.congr_fun (Normal.prescribe_on_equator W χ _) _) _
  refine ⟨extend B, hA, extend_sym hs, fun _ h ↦ extend_zero hz h,
    fun _ h ↦ pull_extend hb h, ha, fun x ↦ ?_, ?_⟩
  · refine ⟨⟨Eventually.of_forall fun y ↦ smooth_pull (hA _ (unit y)),
      Eventually.of_forall fun _ ↦ pull_sym (extend_sym hs _)⟩,
      Eventually.of_forall fun y i j ↦ ?_⟩
    rw [Normal.restriction, pull_apply, chart_hor, ha]
    rfl
  · rw [D_extend hb]
    funext x
    exact Normal.D_prescribe hw.contDiffAt hc.contDiffAt
      (Normal.latitudeCutoff_near δ).self_of_nhds

end Hopf.Ambient.Latitude
