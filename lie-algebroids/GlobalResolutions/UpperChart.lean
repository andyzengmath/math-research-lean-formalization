module

public import GlobalResolutions.UpperRescale
public import GlobalResolutions.UpperJoin
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# A parametrization for one cut

The two smaller ordered domains supply the later and earlier times
respectively. After the affine change the time blocks are concatenated,
and then the heights in their original order.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Upper

/-- The times above the seam come first in decreasing time order. -/
def chart (l r a b : ℕ) (c : ℝ) :
    (Times l × Times a) × (Times r × Times b) → Times (l + r) × Times (a + b) :=
  join l r a b ∘ rescale l r a b c

theorem chart_apply {l r a b : ℕ} (c : ℝ) (w : (Times l × Times a) × (Times r × Times b)) :
    chart l r a b c w =
      (Fin.append (frontTime c ∘ w.1.1) (backTime c ∘ w.2.1), Fin.append w.1.2 w.2.2) :=
  join_apply (rescale l r a b c w)

variable (l r a b : ℕ) {c : ℝ}

theorem bijective_chart (hc : c ∈ Ioo (0 : ℝ) 1) :
    Function.Bijective (chart l r a b c) :=
  (join l r a b).bijective.comp (bijective_rescale l r a b hc)

theorem measurable_rescale (c : ℝ) : Measurable (rescale l r a b c) :=
  Continuous.measurable (continuous_iff_continuousAt.mpr fun w =>
    (hasFDerivAt_rescale l r a b c w).continuousAt)

theorem measurableEmbedding_chart (hc : c ∈ Ioo (0 : ℝ) 1) :
    MeasurableEmbedding (chart l r a b c) :=
  ((join l r a b).measurable.comp (measurable_rescale l r a b c)).measurableEmbedding
    (bijective_chart l r a b hc).injective

end GlobalResolutions.Kernel.Upper
