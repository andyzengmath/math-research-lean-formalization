module

public import GlobalResolutions.UpperTrace
import GlobalResolutions.StokesCoordinates

@[expose] public section

/-!
# Regularized integrals on each closed cut

Each piece is compact and its height substitution takes values in
the closed cube. The restricted convergence theorem therefore
applies on each piece separately.
-/

open MeasureTheory Set Filter GlobalResolutions.Kernel.Upper GlobalResolutions.Kernel.Stokes
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (s : ℕ) (j : Fin (m + 1))

include hf hx

/-- Convergence at a fixed height on each individual product of ordered domains. -/
theorem tendsto_upperCut (k : Fin (n + 2)) :
    Tendsto (fun l => upperCut (smoothTheta l) f s x j k) atTop
      (𝓝 (upperCut theta f s x j k)) := by
  have : (volume : Measure (Times (n + 1) × Times m)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hk := (isCompact_domain (n + 1) m).of_isClosed_subset
    (isClosed_part _ _ k.val (seam j.val (m - j.val))) (part_subset_domain _ _ _ _)
  simp only [upperCut_eq_integral]
  refine tendsto_integral_restrictedTop (μ := volume) hf hx s direction
    (heightFace (n + 1) j 1 0) (heightTangent (n + 1) j) hk ?_
  intro w hw
  rw [← heightFace_affine]
  exact (mapsTo_heightFace (n + 1) j (right_mem_Icc.mpr zero_le_one) hw.1).2

/-- The regularized full integral converges to the sum of the clipped cut contributions. -/
theorem tendsto_upper_height :
    Tendsto (fun l => ∫ w, heightTop (smoothTheta l) f s x j 1 w ∂measure (n + 1) m)
      atTop (𝓝 (∑ k : Fin (n + 2), upperCut theta f s x j k)) := by
  simp only [integral_smooth_upper_height hf hx]
  exact tendsto_finsetSum _ fun k _ => tendsto_upperCut hf hx s j k

end GlobalResolutions.Kernel.TimeShuffle.Raw
