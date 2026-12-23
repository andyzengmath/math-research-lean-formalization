import Hopf.LatitudeCurvature
import Hopf.LatitudeFrames
import Hopf.TheoremII

/-!
# The Hessian of twice sectional curvature in latitude coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface Cheeger Deformation

private def displacement (x : Param) (a : Normal.Motion) : Columns :=
  graphCols x a - columns (angularFrame x)

private theorem curvature_germ {t : ℝ} (ht : Admissible t 0) (x : Param) :
    Normal.F (M t) x =ᶠ[𝓝 0] (2 : ℝ) • (sectionGerm t (angularFrame x) ∘ displacement x) := by
  have c : Continuous (Normal.point x) := by unfold Normal.point; fun_prop
  have e : Nonpolar (Normal.point x 0) := by rw [Normal.point_zero]; exact nonpolar_hor x
  have nonpolar : ∀ᶠ a in 𝓝 (0 : Normal.Motion), Nonpolar (Normal.point x a) :=
    ((Real.continuous_cos.comp c.snd.fst).continuousAt.eventually_ne e.1).and
      ((Real.continuous_cos.comp c.snd.snd).continuousAt.eventually_ne e.2)
  have patch : ∀ᶠ a in 𝓝 (0 : Normal.Motion), chartPatch (angularFrame x).p (graphCols x a).1 := by
    apply (smooth_graphCols x).continuous.fst.continuousAt.eventually
    change ∀ᶠ y in 𝓝 (graphCols x 0).1, chartPatch (angularFrame x).p y
    rw [graphCols_zero]
    exact (isOpen_chartPatch _).eventually_mem (center_patch (angularFrame x).hp)
  filter_upwards [nonpolar, patch] with a ha hp
  have h := displace_sub (angularFrame x) (frame x a ha) hp
  exact (F_eq ht x a ha).trans (congrArg (2 * ·) (germ_value h t).symm)

/-- The graph coordinates pull back the full mixed normal Hessian. -/
theorem hessian_eq {t : ℝ} (ht : Admissible t 0) (hn : ∀ z : Frame ℝ, 0 ≤ sec t 0 z)
    (x : Param) (u v : Normal.Motion) :
    Normal.planeHessian (M t) x u v =
      2 * normalForm t (angularFrame x) (heightsMap u) (heightsMap v) := by
  have hz : heightSq (columns (angularFrame x)) = 0 :=
    angular_height _ (belt_unit x) (zs_belt x) (zt_belt x)
  have hY : ContDiffAt ℝ ∞ (displacement x) 0 :=
    (smooth_graphCols x).contDiffAt.sub contDiffAt_const
  have h0 : displacement x 0 = 0 := by simp [displacement, graphCols_zero]
  have hG : ContDiffAt ℝ ∞ (sectionGerm t (angularFrame x)) (displacement x 0) := by
    rw [h0]
    exact germ_smooth ht _
  have speed (a : Normal.Motion) : d a (displacement x) 0 = liftHeights (heightsMap a) := by
    unfold displacement d
    rw [fderiv_sub_const]
    exact derivative_graphCols x a
  have h := curvature_germ ht x
  rw [Normal.planeHessian, (h.fderiv (𝕜 := ℝ)).fderiv_eq, fderiv_const_smul_field,
    fderiv_const_smul_field]
  change 2 * fderiv ℝ (fderiv ℝ (sectionGerm t (angularFrame x) ∘ displacement x)) 0 u v = _
  rw [← d_d (hG.comp 0 hY), dd_chain hG hY, h0, equator_critical ht hn hz, zero_apply, add_zero,
    speed, speed]
  rfl

/-- One signed time interval gives positivity in every nonzero latitude motion. -/
theorem hessian_pos :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → t ≠ 0 → ∀ (x : Param) (v : Normal.Motion),
      v ≠ 0 → 0 < Normal.planeHessian (M t) x v v := by
  obtain ⟨δ, hδ, H⟩ := theoremII
  refine ⟨δ, hδ, fun t ht hne x v hv ↦ ?_⟩
  obtain ⟨ha, _, h, _⟩ := H t ht hne
  have hz : heightSq (columns (angularFrame x)) = 0 :=
    angular_height _ (belt_unit x) (zs_belt x) (zt_belt x)
  have pos := ((h (angularFrame x)).2.2 hz).1.2.1
  rw [hessian_eq ha (fun z ↦ (h z).1)]
  exact mul_pos (by norm_num) (pos _ (heightsMap.toLinearEquiv.map_ne_zero_iff.mpr hv))

end Hopf.Ambient.Latitude
