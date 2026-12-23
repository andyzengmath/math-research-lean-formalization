import Hopf.TensorDerivative
import Hopf.StereographicJet

/-!
# The connection coefficient at order two on the angular plane

The first change of the metric is the sum of a direct tensor and the
pullback of a second tensor by the antipodal map in one sphere. We
differentiate the actual chart restriction, including the moving vectors.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

attribute [local irreducible] timeBlock chartMetric dLabel

private theorem chart_rate (p w u : E) :
    radialRate (chart p (proj p ((0 : ℝ) • w))) (fun s : ℝ ↦ velocity p (s • w) u) := by
  rw [zero_smul, map_zero, chart_zero]
  exact ⟨_, _, velocity_derivative p w u⟩

theorem block_first {p : E} (hp : unitSphereProduct p) (w u v : E) :
    let W := proj p w
    let U := proj p u
    let V := proj p v
    fderiv ℝ (timeBlock 0 p) 0 w u v = dLabel eA p W U V +
      dLabel eB (iota p) (iota W) (iota U) (iota V) := by
  have hl : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hs := ((timeBlock_smooth 0 hp).differentiable (by simp) 0).hasFDerivAt
  have hd := hs.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h := (hd.clm_apply (hasDerivAt_const (0 : ℝ) u)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hv (x : E) : velocity p 0 x = proj p x := by simp [velocity, chart_fderiv_zero]
  have k := firstTensor_deriv (chart_center p w) (chart_rate p w u) (chart_rate p w v)
  simp only [Function.comp_def, timeBlock_zero, map_zero, add_zero] at h
  simp only [zero_smul, map_zero, chart_zero, hv] at k
  exact h.unique k

/-- The two shape covectors in the chart metric, with the input vectors projected. -/
theorem block_lower {p : E} (hp : unitSphereProduct p) (u v w : E) :
    let U := proj p u
    let V := proj p v
    let W := proj p w
    lower (fderiv ℝ (timeBlock 0 p) 0) u v w =
      shape eA p U V W + shape eB (iota p) (iota U) (iota V) (iota W) := by
  simp only [lower_apply, block_first hp, shape]
  ring

end Hopf.Ambient.Deformation
