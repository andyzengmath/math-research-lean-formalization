import Hopf.SpatialTaylor

/-!
# Spatial differences at a common value of the parameter

We take the differential in the second variable, leaving time fixed.
The neighborhood and the constant work as both endpoints and time vary.
-/

namespace Hopf.Ambient.Deformation

open Filter
open scoped Topology ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X → ℝ} {a : X}

theorem spatial_derivative_smooth
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ f p.1 p.2) (0,a)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ fderiv ℝ (f p.1) p.2) (0,a) := by
  let g (p : ℝ × X) (x : X) := f p.1 x
  have h : ContDiffAt ℝ ∞ (Function.uncurry g) ((0,a),a) :=
    hs.comp ((0,a),a) (f := fun p : (ℝ × X) × X ↦ (p.1.1,p.2)) (by fun_prop)
  exact h.fderiv (g := fun p : ℝ × X ↦ p.2) contDiffAt_snd (by simp)

theorem spatial_slice (hs : ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ f p.1 p.2) (0,a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × X × X in 𝓝 (0,a,a),
      |f p.1 p.2.2 - f p.1 p.2.1| ≤ C * ‖p.2.2 - p.2.1‖ ∧
      |f p.1 p.2.2 - f p.1 p.2.1 - fderiv ℝ (f p.1) p.2.1 (p.2.2 - p.2.1)| ≤
        C * ‖p.2.2 - p.2.1‖^2 := by
  let F := fun p : ℝ × X ↦ f p.1 p.2
  obtain ⟨C,hC,h⟩ := spatial_taylor (f := F) hs
  have l : ContinuousAt (fun p : ℝ × X × X ↦ (p.1,p.2.1)) (0,a,a) := by fun_prop
  have r : ContinuousAt (fun p : ℝ × X × X ↦ (p.1,p.2.2)) (0,a,a) := by fun_prop
  have near : ∀ᶠ p in 𝓝 ((0 : ℝ),a), ContDiffAt ℝ 1 F p :=
    (hs.of_le (m := 1) (by simp)).eventually (by simp)
  refine ⟨C,hC,?_⟩
  filter_upwards [(l.prodMk r).eventually h, l.eventually near] with p k hp
  have d : HasFDerivAt (f p.1) ((fderiv ℝ F (p.1,p.2.1)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)) p.2.1 :=
    hp.differentiableAt_one.hasFDerivAt.comp p.2.1 (hasFDerivAt_prodMk_right p.1 p.2.1)
  rw [d.fderiv]
  simpa only [F, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
    Real.norm_eq_abs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using k

end Hopf.Ambient.Deformation
