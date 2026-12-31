module

public import GlobalResolutions.UpperChart
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

/-!
# The derivative of a chart for the upper face

The joint derivative scales the two time blocks before collecting
all time coordinates ahead of the heights.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Upper

/-- The volume-preserving reordering as a continuous linear map. -/
def joinLinear (l r a b : ℕ) :
    (Times l × Times a) × (Times r × Times b) →L[ℝ] Times (l + r) × Times (a + b) :=
  LinearMap.toContinuousLinearMap
    { toFun := join l r a b
      map_add' := by
        intro v w
        apply Prod.ext <;> funext i <;> cases i using Fin.addCases <;> simp [join_apply]
      map_smul' := by
        intro s v
        apply Prod.ext <;> funext i <;> cases i using Fin.addCases <;> simp [join_apply] }

theorem joinLinear_apply {l r a b : ℕ} (v : (Times l × Times a) × (Times r × Times b)) :
    joinLinear l r a b v = join l r a b v := rfl

/-- Linear part of the parametrization at a fixed seam. -/
def chartTangent (l r a b : ℕ) (c : ℝ) :
    (Times l × Times a) × (Times r × Times b) →L[ℝ] Times (l + r) × Times (a + b) :=
  (joinLinear l r a b).comp (dilation l r a b c)

theorem chartTangent_apply {l r a b : ℕ} (c : ℝ) (v : (Times l × Times a) × (Times r × Times b)) :
    chartTangent l r a b c v =
      (Fin.append ((1 - c) • v.1.1) (c • v.2.1), Fin.append v.1.2 v.2.2) :=
  join_apply (dilation l r a b c v)

theorem hasFDerivAt_chart (l r a b : ℕ) (c : ℝ) (w : (Times l × Times a) × (Times r × Times b)) :
    HasFDerivAt (chart l r a b c) (chartTangent l r a b c) w :=
  (joinLinear l r a b).hasFDerivAt.comp w (hasFDerivAt_rescale l r a b c w)

end GlobalResolutions.Kernel.Upper
