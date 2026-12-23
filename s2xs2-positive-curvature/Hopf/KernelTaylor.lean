import Hopf.SpatialTaylor
import Hopf.KernelDistance

/-!
# Approximate tangent vectors at moving centers

At two nearby points x and y, the residual of a submersion and a
quadratic error bound the distance from y - x to the tangent kernel at x.
-/

namespace Hopf.Ambient.Deformation

open Filter
open scoped Topology ContDiff

theorem approximate_kernel {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] {f : X → Y} {a : X} (hs : ContDiffAt ℝ ∞ f a)
    (hr : Function.Surjective (fderiv ℝ f a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : X × X in 𝓝 (a,a),
      Function.Surjective (fderiv ℝ f p.1) ∧ ∃ v : X, fderiv ℝ f p.1 v = 0 ∧
        ‖p.2 - p.1 - v‖ ≤ C * (‖f p.2 - f p.1‖ + ‖p.2 - p.1‖^2) := by
  obtain ⟨A,hA,near⟩ := kernel_distance hr
  obtain ⟨B,hB,bound⟩ := spatial_taylor hs
  have dc : ContinuousAt (fun p : X × X ↦ fderiv ℝ f p.1) (a,a) :=
    (hs.continuousAt_fderiv (by simp)).comp continuousAt_fst
  refine ⟨A * (1+B), by positivity, ?_⟩
  filter_upwards [dc.eventually near,bound] with p k h
  obtain ⟨v,zero,hv⟩ := k.2 (p.2 - p.1)
  refine ⟨k.1,v,zero,hv.trans ?_⟩
  have n := norm_le_norm_add_norm_sub (f p.2 - f p.1) (fderiv ℝ f p.1 (p.2 - p.1))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hsq : 0 ≤ ‖p.2 - p.1‖^2 := sq_nonneg _
  exact n.trans (by linarith only [h.2, mul_nonneg hB.le (norm_nonneg (f p.2 - f p.1)), hsq])

end Hopf.Ambient.Deformation
